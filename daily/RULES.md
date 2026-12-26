# Rules of the daily check (written on 25 and 26 December 2026, before the first day)

Changes are added at the end with a date; earlier text is not rewritten.

## Sample

1. The day is a calendar day in UTC. The first day is 2026-12-24.
2. The papers of a day are all identifiers that the Hexagon site map lists with a first version (`v1`) and that date. A paper revised before the list is read is therefore missing from it.
3. They are sorted and then shuffled with Python's `random.Random(seed).shuffle`, where the seed is the first 16 hex digits of SHA-256 of the string `hundred-papers-daily:YYYY-MM-DD`. Nobody chooses it.
4. Going down the shuffled list, only papers with the subject math.CO are read further, unless the primary subject is math.NT, cs.CR or cs.CC.
5. Two models, Gemini and DeepSeek, read title and abstract separately, in groups of eight, and say whether the abstract names a finite claim that a computation can check (the same wording of the rule as for the first hundred papers). A paper is taken only if both say yes. The first five taken are the sample of the day.
6. The list of the day and the answers of both models are published (`daily/YYYY-MM-DD/sample.json`) before any paper is checked.

## One paper

1. A model (the executor) reads the paper, quotes its main finite claim and writes a program of its own from the definitions. The program must also reject a spoiled object. The authors' programs are never run.
2. The program runs on a separate machine without network access: one core, ten minutes, 6 GB.
3. A model of another family (the referee) compares claim, program and output, up to four attempts.
4. The first round has Gemini as executor and DeepSeek as referee. If the claim is not confirmed in full, a second round swaps them; the second program does not see the first. If the usual referee cannot answer, Codex, then Claude may referee. A verdict is final only when the rounds it needs have run; one exception: a second round may confirm a paper when the first stopped only because the lab's filter would not let its text out, and no program of that paper said "fails".
5. E-mail addresses, telephone-like and other long numbers are masked before anything goes to DeepSeek, and lines of a paper that the lab's filter flags (for example long hexadecimal strings) are not sent to it.
6. Claims are taken from the first version of a paper, and so are its files.

## Verdicts

- **confirmed**: the whole main finite claim came out the same in a new program, the referee agrees, and no accepted program said otherwise.
- **in part**: part of it was confirmed.
- **could not be checked**: no data, out of reach, or the checks disagreed with each other. A disagreement is not a finding about the paper.
- **does not hold**: the programs of both rounds, written by two different families, say the claim is false, each referee agrees, and a third family that refereed neither round, after rereading the definitions and both programs, agrees too. It still means only that our computation does not match the stated claim.
- A failure of a model, a quota or the machine is **not a verdict**. The paper stays unchecked and is retried.

## Control

Each day one spoiled copy of a paper (main number or object changed) goes through the same path, without the models being told. If it comes out "confirmed", or cannot be run, no verdicts of that day are published.

## Added on 26 December 2026, before any verdict

- When DeepSeek cannot answer (its prepaid balance ran out this night), Codex takes its place: as the second reader of abstracts, as the executor of the second round and as referee of the first. The sample of 2026-12-24 was drawn and published with Gemini and DeepSeek.
- If only one model family answers, nothing is checked and no verdict is published.
- No verdicts are published until this pipeline has caught at least 13 of 16 spoiled copies of papers (the earlier, longer procedure caught 13).
- A third family for "does not hold" is one that neither wrote a program nor refereed for that paper.

## Added on 26 December 2026, after the first exam and still before any verdict

- The first exam caught 12 of 16, below the 13 required, so nothing was published. It showed a defect of the pipeline: the lab's filter took fractions and identifiers for telephone numbers and then blanked hundreds of numbers of a paper before sending it to Codex, without putting them back.
- The defect was fixed and the exam is run again on all 16 copies, not only on the missed ones. The threshold stays 13. The first result stays on record (`daily/exam-run1.json`).

## Added on 26 December 2026, evening, before any verdict

- Programs now run on a shared Linux machine of the lab instead of a temporary one: unprivileged user, network closed by a system-call filter, one core, ten minutes, 6 GB. The run starts only after a probe has shown that the network is closed. Other folders of that user are not sealed off; it holds nothing secret, and a program that names a path outside its own folder is refused.
