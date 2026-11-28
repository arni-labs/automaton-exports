
fn same_bytes(a: &[u8], b: &[u8]) -> bool {
    let n = a.len();
    if n != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == a.len(),
            n == b.len(),
            i <= n,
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
        invariant
            n == secrets.len(),
            j <= n,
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

pub fn call(input: Input) -> (answer: Option<Answer>) {
    let Input { request, params, secrets, now: _, random: _ } = input;
    let mut k0: Option<String> = None;
    let mut h0: Option<String> = None;
    let mut p0 = String::new();
    let mut k1: Option<String> = None;
    let mut h1: Option<String> = None;
    let mut p1 = String::new();

    let pn = params.len();
    let mut at: usize = 0;
    while at < pn
        invariant
            pn == params.len(),
            at <= pn,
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
        }
        at = at + 1;
    }

    let k0_name = match k0 {
        Some(s) => s,
        None => return None,
    };
    let h0_name = match h0 {
        Some(s) => s,
        None => return None,
    };
    let s0 = match find_secret(&secrets, &k0_name) {
        Some(s) => s,
        None => return None,
    };

    let Input_request { method, path, headers, body } = request;
    let mut sent: Vec<Answer_headers_item> = Vec::new();
    let hn = headers.len();
    let mut hi: usize = 0;
    while hi < hn
        invariant
            hn == headers.len(),
            hi <= hn,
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
                    let s1 = match find_secret(&secrets, &k1_name) {
                        Some(s) => s,
                        None => return None,
                    };
                    let mut v1 = p1;
                    v1.push_str(s1.as_str());
                    sent.push(Answer_headers_item { name: h1_name, value: v1 });
                }
                None => {}
            }
        }
        None => {}
    }

    Some(Answer { method, path, headers: sent, body })
}

