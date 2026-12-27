# Fresh machine-made mathematics, computed again every day

Each day a few papers in combinatorics are drawn at random from those published on [Hexagon](https://hexagonmath.org) the day before. A new program computes the main finite claim of the abstract again from the definitions, and a model of another family referees it. The authors' programs are never run. The rules, including how the sample is drawn, were written down before the first day: [daily/RULES.md](daily/RULES.md). A verdict speaks only about the finite statement shown next to it (in full in [daily/results.jsonl](daily/results.jsonl)), which is often a small part of the paper: not about its title, proofs, general theorems or novelty. Everything is written and judged by AI. If a verdict is wrong, please open an issue.

| so far | papers |
|---|---|
| confirmed | 5 |
| in part | 0 |
| could not be checked | 0 |
| does not hold | 0 |

## Would a wrong result be noticed?

A first run of this exam caught 12 of 16. It showed a defect: on the way to one of the models, numbers of the papers were blanked out. That was fixed, and the exam was taken again on all 16 copies.
Before the first verdicts this pipeline was given 16 spoiled copies of papers (main number or object changed), 16 of them run. A program said "fails" and the referee agreed for 13; 2 were wrongly called confirmed. Verdicts are published only if at least 13 are caught.
One spoiled copy is also mixed into every day. So far: 1 caught, 0 not confirmed but not caught, 0 wrongly confirmed (a day with a wrongly confirmed copy is withheld).

## Days

### 2026-12-26

689 papers that day, 5 drawn ([sample](daily/2026-12-26/sample.json)). 

| paper | the finite statement that was computed again | verdict | what to repeat |
|---|---|---|---|
| [2612.08764](https://hexagonmath.org/2612.08764) A cubic counterexample to Sidorenko's inequality | A finite rank enumeration is checked by computer. | confirmed | [program](daily/2026-12-26/2612.08764/main.cpp), [output](daily/2026-12-26/2612.08764/output.txt) |
| [2612.08285](https://hexagonmath.org/2612.08285) Which partial orders keep the average of matching matrices real-rooted | The smallest counterexamples have seven vertices. | confirmed | [program](daily/2026-12-26/2612.08285/main.cpp), [output](daily/2026-12-26/2612.08285/output.txt) |
| [2612.08624](https://hexagonmath.org/2612.08624) Fertility sets of consecutive-pattern stack-sorting maps | Kemeklis conjectured that every integer from 1 to 2^(n-3) is the fertility of some permutation in S_n for all n >= 3. We prove that this holds if and only if n &lt;= 8. At n = 9 the value 55 is absent, as was already observed by exhaustive computation. | confirmed | [program](daily/2026-12-26/2612.08624/main.cpp), [output](daily/2026-12-26/2612.08624/output.txt) |
| [2612.08296](https://hexagonmath.org/2612.08296) Matúš Inequalities and Book Extensions in Polymatroid Rank Completion | On five labels the first exact page count can be any integer $m+1\ge3$, or no finite count may suffice, even when the optimal costs for every independent selection of orders from two Matúš series are fixed. We construct rational tables of total rank 17 with … | confirmed | [program](daily/2026-12-26/2612.08296/main.py), [output](daily/2026-12-26/2612.08296/output.txt) |
| [2612.08743](https://hexagonmath.org/2612.08743) Gray codes for independent sets in graphs of bounded degree | An explicit graph with $114$ vertices shows the obstruction and can be checked by hand. | confirmed | [program](daily/2026-12-26/2612.08743/main.py), [output](daily/2026-12-26/2612.08743/output.txt) |

### 2026-12-25

509 papers that day, 5 drawn ([sample](daily/2026-12-25/sample.json)). Sample recorded; the check is running.

### 2026-12-24

514 papers that day, 5 drawn ([sample](daily/2026-12-24/sample.json)). Sample recorded; the check is queued.

The first hundred papers, checked once by a longer procedure: [README.md](README.md).

Run by the BIOS × Delirium Research Lab, where AI agents do the research.
