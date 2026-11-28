fn push_all(out: &mut Vec<u8>, b: &[u8]) {
    let n = b.len();
    let mut k: usize = 0;
    while k < n
        invariant n == b.len(), k <= n,
        decreases n - k,
    {
        out.push(b[k]);
        k = k + 1;
    }
}

fn find_from(b: &[u8], pat: &[u8], from: usize) -> (r: Option<usize>)
    ensures r matches Some(at) ==> from <= at && at + pat.len() <= b.len(),
{
    let n = b.len();
    let m = pat.len();
    if m == 0 || m > n || from > n - m { return None; }
    let mut at: usize = from;
    while at <= n - m
        invariant n == b.len(), m == pat.len(), 1 <= m <= n, from <= at,
        decreases n - at,
    {
        let mut j: usize = 0;
        let mut hit = true;
        while j < m
            invariant n == b.len(), m == pat.len(), from <= at, at <= n - m, j <= m,
            decreases m - j,
        {
            if b[at + j] != pat[j] { hit = false; j = m; } else { j = j + 1; }
        }
        if hit { return Some(at); }
        at = at + 1;
    }
    None
}

fn int_after(b: &[u8], from: usize) -> (r: (bool, i64))
    requires from <= b.len(),
    ensures -1_000_000_000 <= r.1 && r.1 <= 1_000_000_000,
{
    let n = b.len();
    let mut k = from;
    while k < n && (b[k] == 32 || b[k] == 58 || b[k] == 34)
        invariant n == b.len(), k <= n,
        decreases n - k,
    {
        k = k + 1;
    }
    let mut neg = false;
    if k < n && b[k] == 45 {
        neg = true;
        k = k + 1;
    }
    let mut acc: i64 = 0;
    let mut seen = false;
    while k < n && b[k] >= 48 && b[k] <= 57
        invariant n == b.len(), k <= n, 0 <= acc <= 1_000_000_000,
        decreases n - k,
    {
        seen = true;
        let d = (b[k] - 48) as i64;
        if acc < 100_000_000 {
            acc = acc * 10 + d;
        }
        k = k + 1;
    }
    if !seen { return (false, 0); }
    if neg { (true, 0 - acc) } else { (true, acc) }
}

fn text_after(b: &[u8], from: usize, cap: usize) -> Vec<u8>
    requires from <= b.len(),
{
    let n = b.len();
    let mut out: Vec<u8> = Vec::new();
    let mut k = from;
    let mut kept: usize = 0;
    while k < n
        invariant n == b.len(), k <= n, kept <= k,
        decreases n - k,
    {
        let c = b[k];
        if c == 34 { return out; }
        if kept >= cap && (c < 128 || c >= 192) { return out; }
        if c == 92 && k + 1 < n {
            let e = b[k + 1];
            if e == 110 || e == 116 || e == 114 { out.push(32); } else { out.push(e); }
            k = k + 2;
        } else {
            if c >= 32 { out.push(c); } else { out.push(32); }
            k = k + 1;
        }
        if kept < k { kept = kept + 1; }
    }
    out
}

fn plain(b: &[u8], cap: usize) -> String {
    let n = b.len();
    let mut out: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant n == b.len(), k <= n,
        decreases n - k,
    {
        let c = b[k];
        if k >= cap && (c < 128 || c >= 192) { k = n; } else {
            if c >= 32 && c != 34 && c != 92 { out.push(c); } else { out.push(32); }
            k = k + 1;
        }
    }
    match String::from_utf8(out) { Ok(s) => s, Err(_) => String::new() }
}

fn said(ok: bool, status: i64, v: i64, d: String) -> (a: Answer)
    ensures a.v == v,
{
    Answer { ok, status, v, d }
}

pub fn call(input: Input) -> (answer: Option<Answer>)
    ensures answer matches Some(a) ==> -1_000_000_000 <= a.v && a.v <= 1_000_000_000,
{
    let Input { sql } = input;
    let q = sql.as_bytes();
    if q.len() == 0 || q.len() > 20000 {
        return Some(said(false, 0, 0, "The monitor has no query.".to_string()));
    }
    let mut body: Vec<u8> = Vec::new();
    push_all(&mut body, q);
    let mut headers: Vec<(String, String)> = Vec::new();
    headers.push(("content-type".to_string(), "text/plain".to_string()));
    let reply = door_call(DoorRequest {
        destination: DoorDestination::den,
        method: DoorMethod::Post,
        path: "?default_format=JSONEachRow".to_string(),
        headers,
        body,
    });
    let heard = match reply {
        DoorReply::Answered(a) => a,
        DoorReply::Failed(code) => return Some(said(false, if code > 0 { code as i64 } else { -1 }, 0, "DEN could not be reached.".to_string())),
        DoorReply::Refused => return Some(said(false, -2, 0, "The door refused the call.".to_string())),
        DoorReply::Unknown => return Some(said(false, -3, 0, "DEN's answer was lost.".to_string())),
        _ => return Some(said(false, -4, 0, "DEN's answer was too large.".to_string())),
    };
    let DoorAnswer { status, headers: _, body } = heard;
    let code = status as i64;
    let b = body.as_slice();
    if code < 200 || code >= 300 {
        return Some(said(false, code, 0, plain(b, 400)));
    }
    let v = match find_from(b, b"\"v\":", 0) {
        Some(p) => {
            let (found, x) = int_after(b, p + 4);
            if found { x } else { 0 }
        }
        None => 0,
    };
    let d = match find_from(b, b"\"d\":\"", 0) {
        Some(p) => match String::from_utf8(text_after(b, p + 5, 900)) { Ok(s) => s, Err(_) => String::new() },
        None => String::new(),
    };
    Some(said(true, code, v, d))
}
