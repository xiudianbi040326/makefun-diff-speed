import fs from "node:fs";
import path from "node:path";
import { run } from "./solve.js";

const inputFile = path.join(process.env.MAKEFUN_INPUT_DIR || "/input", "cases.json");
const outputFile = path.join(process.env.MAKEFUN_OUTPUT_DIR || "/output", "answers.json");
const inputs = JSON.parse(fs.readFileSync(inputFile, "utf8"));
const answers = inputs.map(c => run(c.input));
fs.writeFileSync(outputFile, JSON.stringify(answers));
