const {readFileSync,writeFileSync}=require("node:fs");
const {isAscii}=require("node:buffer");
require("node:v8").setFlagsFromString("--max-opt=1");
const {run}=require("./solve.js");

const inputDir = process.env.MAKEFUN_INPUT_DIR || "/input";
const outputDir = process.env.MAKEFUN_OUTPUT_DIR || "/output";
const bytes = readFileSync(inputDir + "/cases.json");
// For ASCII input Latin-1 and UTF-8 are identical. JSON.parse decodes JSON
// escapes (including UTF-16 surrogates) in either branch.
const cases = JSON.parse(bytes.toString(isAscii(bytes) ? "latin1" : "utf8"));
const answers = cases.map(c => run(c.input));
writeFileSync(outputDir + "/answers.json", JSON.stringify(answers));
