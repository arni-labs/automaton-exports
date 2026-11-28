
fn same_bytes(a: &[u8], b: &[u8]) -> bool {
    let n = a.len();
    if n != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant n == a.len(), n == b.len(), i <= n,
        decreases n - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

fn find_secret(secrets: &Vec<(String, Vec<u8>)>, key_name: &String) -> Option<String> {
    let n = secrets.len();
    let mut j: usize = 0;
    while j < n
        invariant n == secrets.len(), j <= n,
        decreases n - j,
    {
        if same_bytes(secrets[j].0.as_bytes(), key_name.as_bytes()) {
            return match String::from_utf8(secrets[j].1.clone()) {
                Ok(s) => Some(s),
                Err(_) => None,
            };
        }
        j = j + 1;
    }
    None
}

fn push_slice(out: &mut Vec<u8>, b: &[u8]) {
    let n = b.len();
    let mut i: usize = 0;
    while i < n
        invariant n == b.len(), i <= n,
        decreases n - i,
    {
        out.push(b[i]);
        i = i + 1;
    }
}

fn push_json_escaped(out: &mut Vec<u8>, b: &[u8]) {
    let n = b.len();
    let mut i: usize = 0;
    while i < n
        invariant n == b.len(), i <= n,
        decreases n - i,
    {
        let c = b[i];
        if c == 34 || c == 92 {
            out.push(92);
            out.push(c);
        } else if c == 10 {
            out.push(92);
            out.push(110);
        } else if c == 13 {
            out.push(92);
            out.push(114);
        } else if c == 9 {
            out.push(92);
            out.push(116);
        } else if c >= 32 {
            out.push(c);
        }
        i = i + 1;
    }
}

fn bytes_match_at(t: &Vec<u8>, at: usize, pat: &[u8]) -> bool {
    let m = pat.len();
    if at > t.len() || t.len() - at < m {
        return false;
    }
    let mut k: usize = 0;
    while k < m
        invariant m == pat.len(), at + m <= t.len(), k <= m,
        decreases m - k,
    {
        if t[at + k] != pat[k] {
            return false;
        }
        k = k + 1;
    }
    true
}

fn find_pat(t: &Vec<u8>, pat: &[u8]) -> (r: Option<usize>)
    ensures r matches Some(idx) ==> idx + pat.len() <= t.len(),
{
    let n = t.len();
    let m = pat.len();
    if m == 0 || m > n {
        return None;
    }
    let mut i: usize = 0;
    while i <= n - m
        invariant n == t.len(), m == pat.len(), 1 <= m <= n, i <= n - m + 1,
        decreases (n - m + 1) - i,
    {
        if bytes_match_at(t, i, pat) {
            return Some(i);
        }
        i = i + 1;
    }
    None
}

fn inject_env_json(body: Vec<u8>, var_name: &String, val: &String) -> Option<Vec<u8>> {
    let mut guard_pat: Vec<u8> = Vec::new();
    guard_pat.push(34);
    push_slice(&mut guard_pat, var_name.as_bytes());
    guard_pat.push(34);
    if find_pat(&body, guard_pat.as_slice()).is_some() {
        return None;
    }
    let anchor: &[u8] = b"\"env\":{";
    let at = match find_pat(&body, anchor) {
        Some(p) => p,
        None => return None,
    };
    let split = at + anchor.len();
    let n = body.len();
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < split
        invariant split <= n, n == body.len(), i <= split,
        decreases split - i,
    {
        out.push(body[i]);
        i = i + 1;
    }
    out.push(34);
    push_json_escaped(&mut out, var_name.as_bytes());
    push_slice(&mut out, b"\":\"");
    push_json_escaped(&mut out, val.as_bytes());
    out.push(34);
    if split < n && body[split] != 125 {
        out.push(44);
    }
    let mut j = split;
    while j < n
        invariant n == body.len(), j <= n,
        decreases n - j,
    {
        out.push(body[j]);
        j = j + 1;
    }
    Some(out)
}

fn maybe_inject_env(body: Vec<u8>, secrets: &Vec<(String, Vec<u8>)>, ek: Option<String>, ev: Option<String>) -> Option<Vec<u8>> {
    match ek {
        Some(k_name) => {
            match ev {
                Some(v_name) => {
                    let s = match find_secret(secrets, &k_name) {
                        Some(s) => s,
                        None => return None,
                    };
                    inject_env_json(body, &v_name, &s)
                }
                None => None,
            }
        }
        None => Some(body),
    }
}

pub fn call(input: Input) -> (answer: Option<Answer>) {
    let Input { request, params, secrets, now: _, random: _ } = input;
    let mut k0: Option<String> = None;
    let mut h0: Option<String> = None;
    let mut p0 = String::new();
    let mut k1: Option<String> = None;
    let mut h1: Option<String> = None;
    let mut p1 = String::new();
    let mut e0: Option<String> = None;
    let mut ev0: Option<String> = None;
    let mut e1: Option<String> = None;
    let mut ev1: Option<String> = None;
    let mut e2: Option<String> = None;
    let mut ev2: Option<String> = None;
    let mut e3: Option<String> = None;
    let mut ev3: Option<String> = None;
    let mut e4: Option<String> = None;
    let mut ev4: Option<String> = None;
    let mut e5: Option<String> = None;
    let mut ev5: Option<String> = None;

    let pn = params.len();
    let mut at: usize = 0;
    while at < pn
        invariant pn == params.len(), at <= pn,
        decreases pn - at,
    {
        let key = params[at].0.as_bytes();
        if same_bytes(key, b"k0") {
            k0 = Some(params[at].1.clone());
        } else if same_bytes(key, b"h0") {
            h0 = Some(params[at].1.clone());
        } else if same_bytes(key, b"p0") {
            p0 = params[at].1.clone();
        } else if same_bytes(key, b"k1") {
            k1 = Some(params[at].1.clone());
        } else if same_bytes(key, b"h1") {
            h1 = Some(params[at].1.clone());
        } else if same_bytes(key, b"p1") {
            p1 = params[at].1.clone();
        } else if same_bytes(key, b"e0") {
            e0 = Some(params[at].1.clone());
        } else if same_bytes(key, b"ev0") {
            ev0 = Some(params[at].1.clone());
        } else if same_bytes(key, b"e1") {
            e1 = Some(params[at].1.clone());
        } else if same_bytes(key, b"ev1") {
            ev1 = Some(params[at].1.clone());
        } else if same_bytes(key, b"e2") {
            e2 = Some(params[at].1.clone());
        } else if same_bytes(key, b"ev2") {
            ev2 = Some(params[at].1.clone());
        } else if same_bytes(key, b"e3") {
            e3 = Some(params[at].1.clone());
        } else if same_bytes(key, b"ev3") {
            ev3 = Some(params[at].1.clone());
        } else if same_bytes(key, b"e4") {
            e4 = Some(params[at].1.clone());
        } else if same_bytes(key, b"ev4") {
            ev4 = Some(params[at].1.clone());
        } else if same_bytes(key, b"e5") {
            e5 = Some(params[at].1.clone());
        } else if same_bytes(key, b"ev5") {
            ev5 = Some(params[at].1.clone());
        }
        at = at + 1;
    }

    let k0_name = match k0 { Some(s) => s, None => return None };
    let h0_name = match h0 { Some(s) => s, None => return None };
    let s0 = match find_secret(&secrets, &k0_name) { Some(s) => s, None => return None };

    let Input_request { method, path, headers, mut body } = request;
    let mut sent: Vec<Answer_headers_item> = Vec::new();
    let hn = headers.len();
    let mut hi: usize = 0;
    while hi < hn
        invariant hn == headers.len(), hi <= hn,
        decreases hn - hi,
    {
        sent.push(Answer_headers_item {
            name: headers[hi].name.clone(),
            value: headers[hi].value.clone(),
        });
        hi = hi + 1;
    }

    let mut v0 = p0;
    v0.push_str(s0.as_str());
    sent.push(Answer_headers_item { name: h0_name, value: v0 });

    match k1 {
        Some(k1_name) => {
            match h1 {
                Some(h1_name) => {
                    let s1 = match find_secret(&secrets, &k1_name) { Some(s) => s, None => return None };
                    let mut v1 = p1;
                    v1.push_str(s1.as_str());
                    sent.push(Answer_headers_item { name: h1_name, value: v1 });
                }
                None => return None,
            }
        }
        None => {}
    }

    body = match maybe_inject_env(body, &secrets, e0, ev0) { Some(b) => b, None => return None };
    body = match maybe_inject_env(body, &secrets, e1, ev1) { Some(b) => b, None => return None };
    body = match maybe_inject_env(body, &secrets, e2, ev2) { Some(b) => b, None => return None };
    body = match maybe_inject_env(body, &secrets, e3, ev3) { Some(b) => b, None => return None };
    body = match maybe_inject_env(body, &secrets, e4, ev4) { Some(b) => b, None => return None };
    body = match maybe_inject_env(body, &secrets, e5, ev5) { Some(b) => b, None => return None };

    Some(Answer { method, path, headers: sent, body })
}
