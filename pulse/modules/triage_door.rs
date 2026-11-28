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

fn push_escaped(out: &mut Vec<u8>, b: &[u8], cap: usize) {
    let n = b.len();
    let mut k: usize = 0;
    while k < n
        invariant n == b.len(), k <= n,
        decreases n - k,
    {
        let c = b[k];
        if k >= cap && (c < 128 || c >= 192) {
            k = n;
        } else {
            if c == 34 || c == 92 {
                out.push(92);
                out.push(c);
            } else if c >= 32 {
                out.push(c);
            } else {
                out.push(32);
            }
            k = k + 1;
        }
    }
}

fn push_int(out: &mut Vec<u8>, x: i64) {
    if x < 0 {
        out.push(45);
    }
    let mut left: i64 = if x < 0 { if x < -1_000_000_000_000 { 1_000_000_000_000 } else { 0 - x } } else { x };
    let mut backwards: Vec<u8> = Vec::new();
    while left > 0
        invariant left >= 0,
        decreases left,
    {
        backwards.push(48 + ((left % 10) as u8));
        left = left / 10;
    }
    if backwards.len() == 0 {
        backwards.push(48);
    }
    let mut at: usize = backwards.len();
    while at > 0
        invariant at <= backwards.len(),
        decreases at,
    {
        at = at - 1;
        out.push(backwards[at]);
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

fn milli_at(b: &[u8], from: usize) -> (r: (bool, i64))
    requires from <= b.len(),
    ensures 0 <= r.1 <= 10_000_000,
{
    let n = b.len();
    let mut k = from;
    while k < n && (b[k] == 32 || b[k] == 58)
        invariant n == b.len(), k <= n,
        decreases n - k,
    {
        k = k + 1;
    }
    let mut whole: i64 = 0;
    let mut seen = false;
    while k < n && b[k] >= 48 && b[k] <= 57
        invariant n == b.len(), k <= n, 0 <= whole <= 9999,
        decreases n - k,
    {
        seen = true;
        if whole < 999 {
            whole = whole * 10 + ((b[k] - 48) as i64);
        }
        k = k + 1;
    }
    let mut frac: i64 = 0;
    let mut places: i64 = 0;
    if k < n && b[k] == 46 {
        k = k + 1;
        while k < n && b[k] >= 48 && b[k] <= 57
            invariant n == b.len(), k <= n, 0 <= places <= 3, places == 0 ==> frac == 0, places == 1 ==> 0 <= frac <= 9, places == 2 ==> 0 <= frac <= 99, places == 3 ==> 0 <= frac <= 999,
            decreases n - k,
        {
            seen = true;
            if places < 3 {
                frac = frac * 10 + ((b[k] - 48) as i64);
                places = places + 1;
            }
            k = k + 1;
        }
    }
    let scaled = if places == 1 { frac * 100 } else if places == 2 { frac * 10 } else { frac };
    if !seen { return (false, 0); }
    (true, whole * 1000 + scaled)
}

fn answer_of(b: &[u8], key: &[u8], field: &[u8]) -> (r: (bool, i64))
    ensures 0 <= r.1 <= 10_000_000,
{
    match find_from(b, key, 0) {
        Some(p) => match find_from(b, field, p) {
            Some(q) => milli_at(b, q + field.len()),
            None => (false, 0),
        },
        None => (false, 0),
    }
}

fn push_two(out: &mut Vec<u8>, milli: i64)
    requires 0 <= milli <= 10_000_000,
{
    let h = (milli + 5) / 10;
    push_int(out, h / 100);
    out.push(46);
    let f = h % 100;
    if f < 10 {
        out.push(48);
    }
    push_int(out, f);
}

fn clean(b: &[u8], cap: usize) -> String {
    let n = b.len();
    let mut out: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant n == b.len(), k <= n,
        decreases n - k,
    {
        let c = b[k];
        if k >= cap && (c < 128 || c >= 192) {
            k = n;
        } else {
            if c >= 32 && c != 34 && c != 92 { out.push(c); } else { out.push(32); }
            k = k + 1;
        }
    }
    match String::from_utf8(out) { Ok(s) => s, Err(_) => String::new() }
}

fn none(model: &str) -> (a: Answer)
    ensures a.severity == 0,
{
    Answer { ok: false, real: false, severity: 0, summary: String::new(), model: model.to_string() }
}

pub fn call(input: Input) -> (answer: Option<Answer>)
    ensures answer matches Some(a) ==> 0 <= a.severity && a.severity <= 3,
{
    let Input { title, area, value, threshold, evidence, calib } = input;
    let model = "jev-1.13.0";
    let mut body: Vec<u8> = Vec::new();
    push_all(&mut body, b"{\"model\":\"");
    push_all(&mut body, model.as_bytes());
    push_all(&mut body, b"\",\"state\":\"A monitor on the owner's software platform (UniKon apps and the Katagami design library) fired on a sliding-window query over live telemetry. Monitor: ");
    push_escaped(&mut body, title.as_bytes(), 200);
    push_all(&mut body, b" (");
    push_escaped(&mut body, area.as_bytes(), 60);
    push_all(&mut body, b"). Value now ");
    push_int(&mut body, value);
    push_all(&mut body, b" against a threshold of ");
    push_int(&mut body, threshold);
    push_all(&mut body, b". What it saw: ");
    push_escaped(&mut body, evidence.as_bytes(), 1500);
    push_all(&mut body, b". The owner's past verdicts on this monitor: ");
    push_escaped(&mut body, calib.as_bytes(), 300);
    push_all(&mut body, b"\",\"questions\":{\"real\":{\"type\":\"noul\",\"instructions\":\"This alert shows a real struggle or incident worth interrupting the owner for, not expected background such as agents probing, a single retry or a known steady level; when the owner has marked this monitor noise more often than real, it is real only if the evidence is clearly worse.\"},\"investigate\":{\"type\":\"noul\",\"instructions\":\"A deeper investigation into the cause, with follow-up queries over the telemetry, is worth running now.\"},\"severity\":{\"type\":\"score\",\"instructions\":\"How severe is what this alert shows, counting the people and apps affected rather than raw error volume?\",\"criteria\":[\"harmless background\",\"minor\",\"people or apps are affected\",\"an outage or data at risk\"]}}}");
    let mut headers: Vec<(String, String)> = Vec::new();
    headers.push(("content-type".to_string(), "application/json".to_string()));
    let reply = door_call(DoorRequest {
        destination: DoorDestination::jev,
        method: DoorMethod::Post,
        path: "systemone".to_string(),
        headers,
        body,
    });
    let heard = match reply {
        DoorReply::Answered(a) => a,
        _ => return Some(none(model)),
    };
    let DoorAnswer { status, headers: _, body } = heard;
    let code = status as i64;
    let b = body.as_slice();
    if code < 200 || code >= 300 {
        return Some(Answer { ok: false, real: false, severity: 0, summary: clean(b, 300), model: model.to_string() });
    }
    let (has_real, real_m) = answer_of(b, b"\"real\"", b"\"noul\":");
    let (has_dig, dig) = answer_of(b, b"\"investigate\"", b"\"noul\":");
    let (has_sev, sev) = answer_of(b, b"\"severity\"", b"\"score\":");
    if !has_real || !has_dig || !has_sev {
        return Some(Answer { ok: false, real: false, severity: 0, summary: clean(b, 300), model: model.to_string() });
    }
    let rounded = (sev + 500) / 1000;
    let severity: i64 = if rounded > 3 { 3 } else { rounded };
    let is_real = real_m >= 500;
    let mut said: Vec<u8> = Vec::new();
    push_all(&mut said, if is_real { b"Real to Jev: real " as &[u8] } else { b"Noise to Jev: real " as &[u8] });
    push_two(&mut said, real_m);
    push_all(&mut said, b", investigate ");
    push_two(&mut said, dig);
    push_all(&mut said, b", severity ");
    push_two(&mut said, sev);
    push_all(&mut said, b" of 3.");
    let summary = match String::from_utf8(said) { Ok(t) => t, Err(_) => String::new() };
    Some(Answer { ok: true, real: is_real, severity, summary, model: model.to_string() })
}
