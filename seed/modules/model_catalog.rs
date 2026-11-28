// model_catalog does one thing: it answers the models a person can pick for an agent, one line per model:
//   <id> TAB <name> TAB <context length> TAB <prompt price per token> TAB <completion price per token>
// Seed runs on the person's own sign-ins, so the list is fixed and needs no outside call: Codex (their ChatGPT plan,
// Codex's default model), then the OpenAI and Anthropic models their own keys can call. A price of 0 means the
// person's plan or key pays, not Seed.

const MODELS: &'static str = "codex\tCodex: your ChatGPT plan (Codex's default model)\t0\t0\t0\n\
gpt-6-luna\tOpenAI: GPT-6 Luna\t1050000\t0\t0\n\
claude-sonnet-4-5\tAnthropic: Claude Sonnet 4.5\t200000\t0\t0";
const COUNT: i64 = 3;

pub fn call(input: Input) -> Option<Answer> {
    let _ = input;
    Some(Answer { models: MODELS.to_string(), count: COUNT })
}
