fn push_all(out: &mut Vec<u8>, b: &[u8]) {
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

fn push_json_str(out: &mut Vec<u8>, b: &[u8]) {
    out.push(34);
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
    out.push(34);
}

fn push_i64(out: &mut Vec<u8>, v: i64) {
    let mut m: i64 = if v < 0 { 0 } else if v > 99_999 { 99_999 } else { v };
    if m == 0 {
        out.push(48);
        return;
    }
    let mut rev: Vec<u8> = Vec::new();
    let mut steps: usize = 0;
    while m > 0 && steps < 10
        invariant 0 <= m <= 99_999, steps <= 10,
        decreases 10 - steps,
    {
        let d = (m % 10) as u8;
        rev.push(48 + d);
        m = m / 10;
        steps = steps + 1;
    }
    let len = rev.len();
    let mut k: usize = 0;
    while k < len
        invariant len == rev.len(), k <= len,
        decreases len - k,
    {
        out.push(rev[len - 1 - k]);
        k = k + 1;
    }
}

fn find_bytes(hay: &[u8], pat: &[u8]) -> (r: Option<usize>)
    ensures r matches Some(idx) ==> idx + pat.len() <= hay.len(),
{
    let n = hay.len();
    let m = pat.len();
    if m == 0 || m > n { return None; }
    let mut i: usize = 0;
    while i <= n - m
        invariant n == hay.len(), m == pat.len(), 1 <= m <= n, i <= n - m + 1,
        decreases (n - m + 1) - i,
    {
        let mut j: usize = 0;
        let mut ok = true;
        while j < m
            invariant n == hay.len(), m == pat.len(), i <= n - m, j <= m,
            decreases m - j,
        {
            if hay[i + j] != pat[j] {
                ok = false;
                j = m;
            } else {
                j = j + 1;
            }
        }
        if ok { return Some(i); }
        i = i + 1;
    }
    None
}

fn extract_json_field(body: &[u8], key: &[u8]) -> String {
    let mut pat: Vec<u8> = Vec::new();
    pat.push(34);
    push_all(&mut pat, key);
    push_all(&mut pat, b"\":\"");
    let start = match find_bytes(body, pat.as_slice()) {
        Some(p) => p + pat.len(),
        None => return String::new(),
    };
    let n = body.len();
    let mut out: Vec<u8> = Vec::new();
    let mut k = start;
    while k < n && body[k] != 34 && out.len() < 160
        invariant n == body.len(), k <= n,
        decreases n - k,
    {
        out.push(body[k]);
        k = k + 1;
    }
    match String::from_utf8(out) {
        Ok(s) => s,
        Err(_) => String::new(),
    }
}

fn find_header(headers: &Vec<(String, String)>, needle: &[u8]) -> String {
    let n = headers.len();
    let mut i: usize = 0;
    while i < n
        invariant n == headers.len(), i <= n,
        decreases n - i,
    {
        let kb = headers[i].0.as_bytes();
        if kb.len() == needle.len() {
            let mut j: usize = 0;
            let mut same = true;
            while j < kb.len()
                invariant kb.len() == needle.len(), j <= kb.len(),
                decreases kb.len() - j,
            {
                let a = if kb[j] >= 65 && kb[j] <= 90 { kb[j] + 32 } else { kb[j] };
                let b = if needle[j] >= 65 && needle[j] <= 90 { needle[j] + 32 } else { needle[j] };
                if a != b {
                    same = false;
                    j = kb.len();
                } else {
                    j = j + 1;
                }
            }
            if same { return headers[i].1.clone(); }
        }
        i = i + 1;
    }
    String::new()
}

fn truncate_err(body: &[u8]) -> String {
    let n = body.len();
    let lim = if n < 220 { n } else { 220 };
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < lim
        invariant lim <= n, n == body.len(), i <= lim,
        decreases lim - i,
    {
        let c = body[i];
        out.push(if c >= 32 && c < 127 { c } else { 32 });
        i = i + 1;
    }
    match String::from_utf8(out) {
        Ok(s) => s,
        Err(_) => String::new(),
    }
}

fn status_i64(s: u64) -> i64 {
    if s < 10_000 { s as i64 } else { 9999 }
}

fn pulse_prompt_md() -> &'static [u8] {
    b"You are System 2, the investigator for Pulse, Rita's monitoring app for the UniKon and Katagami platform (a Temper V2 app). A monitor fired and System 1 (Jev) judged it real. Read run.json in this folder: title, area, what the monitor saw (evidence) and System 1's read (summary).\n\n1. Find the investigation. Read Investigation records and pick the one in status Digging whose title is run.json's title (the newest started_at if more than one). Send your TEMPER_RUN_PASS through curl's stdin, never print it or write it to disk:\n  printf 'Authorization: Bearer %s\\n' \"$TEMPER_RUN_PASS\" | curl -sS -H @- \"$TEMPER_NODE/apps/$TEMPER_APP/tdata/Investigation\"\n  The Alert with the same id, and the Monitor it names, are there too (tdata/Alert('<id>'), tdata/Monitor('<id>'), which holds the monitor's SQL).\n\n2. Dig in DEN, Datadog's SQL over live telemetry (ClickHouse dialect, read only). Send DD_API_KEY the same way:\n  printf 'DD-API-KEY: %s\\n' \"$DD_API_KEY\" | curl -sS -H @- -X POST 'https://den.datadoghq.com/?default_format=TSVWithNames' --data-binary \"SELECT ...\"\n  Tables: production_platform.otel_spans, production_platform.otel_logs, production_platform.otel_metrics (the platform), and production_<app id>.otel_spans and .otel_logs for each app. Each row has `at` (a time) and `data` (JSON: service, name, app_id, trace_id, status, status_message, duration_ms, http_status, attributes). Always bound `at` to the last hour or less and LIMIT 50. Start from the monitor's own SQL, then narrow to the worst service, operation and app, then read a few of its traces.\n\n3. Report only through this route with your TEMPER_RUN_PASS, never through any other tool or connector; if it answers an error, say so in your last message and stop. Report once, as a move on that investigation, with a unique Idempotency-Key:\n  printf 'Authorization: Bearer %s\\n' \"$TEMPER_RUN_PASS\" | curl -sS -H @- -H 'Content-Type: application/json' -H 'Idempotency-Key: <unique>' -X POST \"$TEMPER_NODE/apps/$TEMPER_APP/tdata/Investigation('<id>')/App.found\" -d '{\"ok\":true,\"root_cause\":\"...\",\"next_step\":\"...\",\"app_id\":\"...\",\"trace_id\":\"...\",\"findings\":\"...\",\"queries\":<how many DEN queries you ran>,\"model\":\"codex\"}'\n  Then advance the matching alert so it no longer reads Investigating:\n  printf 'Authorization: Bearer %s\\n' \"$TEMPER_RUN_PASS\" | curl -sS -H @- -H 'Content-Type: application/json' -H 'Idempotency-Key: <unique-alert>' -X POST \"$TEMPER_NODE/apps/$TEMPER_APP/tdata/Alert('<id>')/App.cause_found\" -d '{}'\n  root_cause: one or two sentences naming the service, operation, app id, error type or slow call. next_step: the one step that would fix or confirm it. findings: the numbers that back it, in plain words. app_id and trace_id: the worst app and one trace that shows it, or \"\".\n  If the data does not show a cause, post App.stuck instead with the same fields (root_cause \"\"), findings saying what you checked.\n  Move inputs are in GET $TEMPER_NODE/apps/$TEMPER_APP/openapi.json.\n\nNever invent numbers. Plain words for a busy founder, no markdown in the fields, no em dashes. Change nothing else.\n"
}

pub fn call(input: Input) -> Option<Answer> {
    let secs: i64 = 1800;
    let proc_secs: i64 = 1740;

    let mut run_json: Vec<u8> = Vec::new();
    push_all(&mut run_json, b"{\"title\":");
    push_json_str(&mut run_json, input.title.as_bytes());
    push_all(&mut run_json, b",\"area\":");
    push_json_str(&mut run_json, input.area.as_bytes());
    push_all(&mut run_json, b",\"evidence\":");
    push_json_str(&mut run_json, input.evidence.as_bytes());
    push_all(&mut run_json, b",\"summary\":");
    push_json_str(&mut run_json, input.summary.as_bytes());
    push_all(&mut run_json, b",\"harness\":\"codex\"}");

    let mut body: Vec<u8> = Vec::new();
    push_all(&mut body, b"{\"image\":\"unikon-agent\",\"resources\":{\"cpus\":1,\"memory_mb\":1024},\"wait\":true,\"timeout_secs\":");
    push_i64(&mut body, secs);
    push_all(&mut body, b",\"entrypoint\":[\"/bin/sh\",\"-c\",");
    push_json_str(&mut body, b"d=/home/tl-user/pulse-run; mkdir -p \"$d\"; printf '%s' \"$1\" > \"$d/run.json\"; printf '%s' \"$2\" > \"$d/prompt.md\"; exec sleep infinity");
    push_all(&mut body, b",\"pulse-run\",");
    push_json_str(&mut body, run_json.as_slice());
    push_all(&mut body, b",");
    push_json_str(&mut body, pulse_prompt_md());
    push_all(&mut body, b"]}");

    let mut hdrs: Vec<(String, String)> = Vec::new();
    hdrs.push(("Content-Type".to_string(), "application/json".to_string()));
    let sb_id = match door_call(DoorRequest {
        destination: DoorDestination::tensorlake,
        method: DoorMethod::Post,
        path: "sandboxes".to_string(),
        headers: hdrs,
        body,
    }) {
        DoorReply::Answered(ans) => {
            if ans.status < 200 || ans.status >= 300 {
                return Some(Answer { ok: false, status: status_i64(ans.status), run_id: String::new(), error: truncate_err(ans.body.as_slice()) });
            }
            let id = extract_json_field(ans.body.as_slice(), b"sandbox_id");
            if id.len() > 0 { id } else { extract_json_field(ans.body.as_slice(), b"id") }
        }
        DoorReply::Refused => return Some(Answer { ok: false, status: -403, run_id: String::new(), error: "Tensorlake refused the sandbox (tensorlake_key)".to_string() }),
        _ => return Some(Answer { ok: false, status: -504, run_id: String::new(), error: "Tensorlake did not make the sandbox".to_string() }),
    };

    if sb_id.len() == 0 {
        return Some(Answer { ok: false, status: 502, run_id: String::new(), error: "Tensorlake returned no sandbox id".to_string() });
    }

    let mut pbody: Vec<u8> = Vec::new();
    push_all(&mut pbody, b"{\"name\":\"pulse-codex\",\"restart\":{\"policy\":\"never\"},\"working_dir\":\"/home/tl-user/pulse-run\",\"command\":\"agent-run\",\"args\":[\"codex\",\"prompt.md\"],\"env\":{\"PULSE_SECS\":\"");
    push_i64(&mut pbody, proc_secs);
    push_all(&mut pbody, b"\"}}");

    let mut phdrs: Vec<(String, String)> = Vec::new();
    phdrs.push(("Content-Type".to_string(), "application/json".to_string()));
    phdrs.push(("x-tensorlake-sandbox-id".to_string(), sb_id.clone()));

    match door_call(DoorRequest {
        destination: DoorDestination::agent_investigator,
        method: DoorMethod::Post,
        path: "processes".to_string(),
        headers: phdrs,
        body: pbody,
    }) {
        DoorReply::Answered(ans) => {
            let ok = ans.status >= 200 && ans.status < 300;
            let err = if ok { String::new() } else { truncate_err(ans.body.as_slice()) };
            Some(Answer { ok, status: status_i64(ans.status), run_id: sb_id, error: err })
        }
        DoorReply::Refused => Some(Answer { ok: false, status: -403, run_id: sb_id, error: "The agent process was refused (run_pass_investigator, temper_node, codex_auth_json)".to_string() }),
        _ => Some(Answer { ok: false, status: -504, run_id: sb_id, error: "The agent process did not start".to_string() }),
    }
}
