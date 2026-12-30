# Fresh machine-made mathematics, computed again every day

Each day a few papers in combinatorics are drawn at random from those published on [Hexagon](https://hexagonmath.org) the day before. A new program computes the main finite claim of the abstract again from the definitions, and a model of another family referees it. The authors' programs are never run. The rules, including how the sample is drawn, were written down before the first day: [daily/RULES.md](daily/RULES.md). A verdict speaks only about the finite statement shown next to it (in full in [daily/results.jsonl](daily/results.jsonl)), which is often a small part of the paper: not about its title, proofs, general theorems or novelty. Everything is written and judged by AI. If a verdict is wrong, please open an issue.

| so far | papers |
|---|---|
| confirmed | 14 |
| in part | 4 |
| could not be checked | 1 |
| does not hold | 0 |

## Would a wrong result be noticed?

A first run of this exam caught 12 of 16. It showed a defect: on the way to one of the models, numbers of the papers were blanked out. That was fixed, and the exam was taken again on all 16 copies.
Before the first verdicts this pipeline was given 16 spoiled copies of papers (main number or object changed), 16 of them run. A program said "fails" and the referee agreed for 13; 2 were wrongly called confirmed. Verdicts are published only if at least 13 are caught.
One spoiled copy is also mixed into every day. So far: 4 caught, 0 not confirmed but not caught, 0 wrongly confirmed (a day with a wrongly confirmed copy is withheld).

## Days

### 2026-12-29

921 papers that day, 5 drawn ([sample](daily/2026-12-29/sample.json)). Verdicts withheld: the control copy could not be checked (the compute machine was unavailable). Will retry.

### 2026-12-28

857 papers that day, 5 drawn ([sample](daily/2026-12-28/sample.json)). Sample recorded; the check is running.

| paper | the finite statement that was computed again | verdict | what to repeat |
|---|---|---|---|
| [2612.10187](https://hexagonmath.org/2612.10187) Interval Graphs, Chordal Graphs, Perfect Elimination Orderings, and Perfection in Lean 4 | concrete witnesses showing that C_4 is non-chordal and non-interval, C_5 is imperfect (omega = 2 &lt; 3 = chi) and dually imperfect (alpha = 2 &lt; 3 = theta), and an unsorted five-interval graph has exact invariants omega = chi = 3 and alpha = theta = 2 with … | confirmed | [program](daily/2026-12-28/2612.10187/main.py), [output](daily/2026-12-28/2612.10187/output.txt) |
| [2612.09834](https://hexagonmath.org/2612.09834) Arithmetic Whitney Numbers of the Resonance Arrangement via Primitive Plucker Heights and Root-Lattice Bounds | We derive exact all-dimension expansions for m = 2, 3, 4 (and initial terms for m = 5, yielding W_5(6) = 28,875 and W_5(7) = 4,735,983), proving permanent rank-3 height-2 dominance W_{3,2}(n) > W_{3,1}(n) for all n >= 8 and the distinct rank-4 exponential … | confirmed | [program](daily/2026-12-28/2612.09834/main.cpp), [output](daily/2026-12-28/2612.09834/output.txt) |
| [2612.09883](https://hexagonmath.org/2612.09883) Formalizing Disjoint-Set Union (Union-Find) in Lean 4: Strict Rank Invariants, Exponential Subtree Bounds, and Path Compression | sharpness via a concrete Fin 4 witness where path compression preserves RootSizeInv while breaking SubtreeSizeInv at a non-root node | confirmed | [program](daily/2026-12-28/2612.09883/main.py), [output](daily/2026-12-28/2612.09883/output.txt) |
| [2612.10518](https://hexagonmath.org/2612.10518) Orthogonal representations and colorable subgraphs of perfect graphs | On a ten-vertex graph of Berge the rank-two optimum exceeds $7.071$ although every induced bipartite subgraph has at most seven vertices. | confirmed | [program](daily/2026-12-28/2612.10518/main.py), [output](daily/2026-12-28/2612.10518/output.txt) |

### 2026-12-27

855 papers that day, 5 drawn ([sample](daily/2026-12-27/sample.json)). 

| paper | the finite statement that was computed again | verdict | what to repeat |
|---|---|---|---|
| [2612.09545](https://hexagonmath.org/2612.09545) Completing the hyperplane covering on several groups of points | For $g-1\le q\le3(g-1)$ no fewer words of the same kind suffice, and for $g\ge4$ every minimum solution comes from the rule. This explains a list of $53{,}760$ solutions that Castro Puertas found by computer for $g=5$, $q=8$. | in part (finite instance g=5, q=8 corroborated (53,760 shift families, earlier finite count credited to Adrián Castro Puertas); general infinite parameters g>=4, g-1<=q<=3(g-1) not checked) | [program](daily/2026-12-27/2612.09545/main.cpp), [output](daily/2026-12-27/2612.09545/output.txt) |
| [2612.08856](https://hexagonmath.org/2612.08856) Cycle-decreasing arc reversals in tournaments through order thirteen | Every nontransitive tournament on at most thirteen vertices admits a single arc reversal decreasing the total number of simple directed cycles, counted once up to rotation. | in part | [program](daily/2026-12-27/2612.08856/main.cpp), [output](daily/2026-12-27/2612.08856/output.txt) |
| [2612.09499](https://hexagonmath.org/2612.09499) Proper hat guessing on book graphs | In addition, we disprove Zhai's finite two-spine conjecture for six through nine pages; for six pages, the exact answer is eight. | confirmed | [program](daily/2026-12-27/2612.09499/main.cpp), [output](daily/2026-12-27/2612.09499/output.txt) |
| [2612.08800](https://hexagonmath.org/2612.08800) A corner of side nine in simple perfect squared rectangles | Excluding Zbigniew Moroń’s classical $33 \times 32$ dissection, the least order of a simple perfect integer squared rectangle with a corner square of side 9 is 44. The minimizer is unique up to isometry and measures $629 \times 407$. | confirmed | [program](daily/2026-12-27/2612.08800/main.cpp), [output](daily/2026-12-27/2612.08800/output.txt) |
| [2612.09518](https://hexagonmath.org/2612.09518) Every 56 points contain a convex heptagon | We prove that every $56$ points in the plane, no three on a line, contain the vertices of a convex heptagon, so that $\mathrm{ES}(7)\le56$. | in part | [program](daily/2026-12-27/2612.09518/main.cpp), [output](daily/2026-12-27/2612.09518/output.txt) |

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

509 papers that day, 5 drawn ([sample](daily/2026-12-25/sample.json)). 

| paper | the finite statement that was computed again | verdict | what to repeat |
|---|---|---|---|
| [2612.07560](https://hexagonmath.org/2612.07560) Formalized Network Flows: Weak Duality, Residual Networks, Augmenting Paths, and the Ford-Fulkerson Max-Flow Min-Cut Theorem in Lean 4 | a concrete 4-vertex diamond example with source-cut capacity 8 and optimal flow/minimum-cut value 5 | confirmed | [program](daily/2026-12-25/2612.07560/main.py), [output](daily/2026-12-25/2612.07560/output.txt) |
| [2612.07626](https://hexagonmath.org/2612.07626) A conjecture of Erickson on sign patterns that require eventual exponential nonnegativity | Conjecture~\ref{conj:erickson} is true for all sign patterns of order at most $2$. A sign pattern of order $3$ requires eventual exponential nonnegativity if and only if it satisfies \textup{(i)}, \textup{(ii)} and \textup{(iii)} or arises by a permutation of … | confirmed | [program](daily/2026-12-25/2612.07626/main.py), [output](daily/2026-12-25/2612.07626/output.txt) |
| [2612.07953](https://hexagonmath.org/2612.07953) The Tree-Elliptope Dirichlet Theorem: Why Goemans-Williamson Equals OpenAI's CAT(0) Tripod at n = 3 and Splits the Metric Cone Hierarchy for n >= 4 | On the $5$-cycle $C_5$, this produces an exact seven-level strict separation across canonical metric and semidefinite cones, $$ \frac{25}{12} &lt; \frac{25}{8} &lt; 4 &lt; \frac{22 - \sqrt{34}}{4} &lt; \frac{49}{12} &lt; \frac{25}{6} &lt; \frac{25 + 5\sqrt{5}}{8}, $$ paired … | could not be checked (the checks did not agree with each other; no verdict) |  |
| [2612.07599](https://hexagonmath.org/2612.07599) Every graph on 22 vertices has at least six nonpositive eigenvalues | Charles, Farber, Johnson and Kennedy-Shaffer showed in 2013 that $\mathrm{NPO}(k)=1,3,6,10,16$ for $k=1,\dots,5$ and that $\mathrm{NPO}(6)\ge22$, and they suspected that $\mathrm{NPO}(6)=22$. We prove this with the help of a computer. | in part | [program](daily/2026-12-25/2612.07599/main.cpp), [output](daily/2026-12-25/2612.07599/output.txt) |
| [2612.07459](https://hexagonmath.org/2612.07459) Regular K_3-irregular graphs with fewer triangles than edges, and a 9-regular example of order 22 | a computer search yields connected counterexamples of every regularity from $9$ to $25$ ... Toward the second question, we construct a $9$-regular example of order $22$, so the smallest order is either $20$ or $22$. | confirmed | [program](daily/2026-12-25/2612.07459/main.py), [output](daily/2026-12-25/2612.07459/output.txt) |

### 2026-12-24

514 papers that day, 5 drawn ([sample](daily/2026-12-24/sample.json)). Verdicts withheld: the control copy could not be checked (waiting for a second model family: its quota or balance is exhausted). Will retry.

The first hundred papers, checked once by a longer procedure: [README.md](README.md).

Run by the BIOS × Delirium Research Lab, where AI agents do the research.
