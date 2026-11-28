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

pub fn call(input: Input) -> (answer: Option<Answer>) {
    let Input { title, area, severity, summary, evidence } = input;
    let mut body: Vec<u8> = Vec::new();
    push_all(&mut body, b"{\"title\":\"[Pulse] ");
    push_escaped(&mut body, title.as_bytes(), 160);
    push_all(&mut body, b"\",\"text\":\"Runbook: open the alert in Pulse, read System 1's verdict and System 2's dig, then mark it real or noise.\\n\\nhttps://a1l5yfb10v8q.unikon.app/alerts\\n\\n");
    push_escaped(&mut body, summary.as_bytes(), 400);
    push_all(&mut body, b"\\n\\nWhat the monitor saw: ");
    push_escaped(&mut body, evidence.as_bytes(), 1500);
    push_all(&mut body, b"\",\"alert_type\":\"error\",\"source_type_name\":\"pulse\",\"aggregation_key\":\"pulse-");
    push_escaped(&mut body, area.as_bytes(), 40);
    push_all(&mut body, b"\",\"tags\":[\"pulse-alert:real\",\"service:pulse\",\"env:production\",\"area:");
    push_escaped(&mut body, area.as_bytes(), 40);
    push_all(&mut body, b"\",\"pulse-monitor:");
    push_escaped(&mut body, title.as_bytes(), 60);
    push_all(&mut body, b"\",\"severity:");
    push_int(&mut body, severity);
    push_all(&mut body, b"\"]}");
    let mut headers: Vec<(String, String)> = Vec::new();
    headers.push(("content-type".to_string(), "application/json".to_string()));
    let reply = door_call(DoorRequest {
        destination: DoorDestination::dd_events,
        method: DoorMethod::Post,
        path: "events".to_string(),
        headers,
        body,
    });
    let heard = match reply {
        DoorReply::Answered(a) => a,
        _ => return Some(Answer { ok: false, status: 0, note: "Datadog did not answer.".to_string() }),
    };
    let DoorAnswer { status, headers: _, body } = heard;
    let code = status as i64;
    if code < 200 || code >= 300 {
        return Some(Answer { ok: false, status: code, note: clean(body.as_slice(), 200) });
    }
    Some(Answer { ok: true, status: code, note: "Told on-call through Datadog.".to_string() })
}
