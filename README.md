# The main finite claims of 100 machine-made papers in combinatorics, computed again

**New:** the same check now runs on fresh papers every day: [DAILY.md](DAILY.md).

Hexagon (hexagonmath.org) is an archive for mathematics written with AI. In the first 23 days of December 2026 it took in more than 1,600 papers in combinatorics alone, far more than referees can read. Many of them
end in something finite: a number, a table, an object, an exhaustive search. That part can be computed again from the definitions. We did it for 100 papers drawn at random.

| The main finite claim of the abstract | papers | share (95 % interval) |
|---|---|---|
| confirmed in full by a new program | 68 | 68 % (58 to 77) |
| confirmed in part | 25 | 25 % (17 to 35) |
| could not be checked | 7 | 7 % (3 to 14) |
| **does not hold** | **0** | 0 % (0 to 4) |

One of the confirmed papers has a wrong cell in a table: in [2612.01105](https://hexagonmath.org/abs/2612.01105) T_3(6,18) is printed as 1 264 512 and is 1 310 976. Its main results hold.

## Would we have noticed a wrong result?

We made spoiled copies of 16 of the papers: the main number or object was changed everywhere in the text, and nobody in the pipeline was told. It caught 13 of 16. One copy was called confirmed, because the program tested another
claim than the changed one, and for two copies only an untouched part was checked. "Caught" means that a program said "fails" and the referee agreed. The same happened with 2 of the 100 real papers (no. 25, 38). Claude read both:
in no. 25 it was the wrong cell, in no. 38 the program itself was wrong. So a zero does not mean that there are no errors. It means only that none of the 68 papers checked in full was found to have a wrong main claim;
about the other 32 it says nothing.

## How it was done

1. **Sample.** Without withdrawn papers and those whose main field is number theory, cryptography or complexity, 1,676 are left. They were shuffled with a fixed seed. Going down that list we took the first 100 whose abstract names a finite result; two models sorted the abstracts separately, and Claude decided where they differed.
2. **Program.** Gemini 4 Neon read the paper, quoted its main finite claim and wrote a program from the definitions. The authors' programs were never run. Each program also has to reject a spoiled object.
3. **Run.** On a separate cloud machine without network: one core, ten minutes, 6 GB of memory.
4. **Referee.** DeepSeek V4.1 Flash compared the claim, the program and its output, and sent the program back up to three times. If the paper was still not confirmed in full, the two models changed places and started again.
5. **Third pass.** 22 papers that were not confirmed in full have an archive outside the text. They went through once more with the authors' files as data; for three of them (no. 14, 29 and 66) no answer came within the time limit. This and the decisions below raised the number of confirmed papers from 59 to 68.
6. **Disputes** were decided by Claude after reading the paper. The reasons are at the end of this page.

"In full" means the whole main finite claim, which is quoted for every paper in `data/papers.jsonl`. An abstract may name smaller finite results besides; where they were left out, the field `not_checked` says so. General theorems ("for all n") are not judged here, and neither is novelty. A program that covers only some of the numbers, or a value for which only one of two bounds could be computed, counts as "in part".

The rules were written down before the first check and frozen; later additions carry a time. The Russian originals are in `rules/`. Papers 1 to 20 had been checked by Claude in another way the day before: 15 of these 20 are
confirmed here, and 53 of the other 80.

## Do the promised files exist?

Two models looked separately whether the programs, data and proofs that a paper promises can be found, in its source or behind its links. DeepSeek V4.1 Flash finds everything for 62 papers, a part for 4 and nothing for 22;
Gemini 4 Neon finds everything for 55, a part for 7 and nothing for 21. The other papers promise nothing.

## What is here

- `programs/NNN/`: the program that decided the verdict and its output. Some of them read tables that come with the paper; those need the paper's own files in `./paper`.
- `data/papers.jsonl`: for every paper the claim in its own words, what was computed, what was not, and all answers. `data/planted.jsonl`: the 16 planted errors.
- `check.py` counts everything on this page again: `python3 check.py`

## What this does not show

One archive, one field, three weeks. Only papers whose abstract names a finite result. The programs were written by AI and read by another AI, not by a mathematician. "Confirmed" means that the finite statement came out the same when it was computed anew. It says nothing about the proofs and the general theorems around it.

## Where Claude decided

- **18** ([2612.03506](https://hexagonmath.org/abs/2612.03506), confirmed). Both programs, written separately, went through every c from 66 to 294 for k = 5. Beyond that the paper itself relies on a theorem of Kim, Song and Hwang (2023).
- **19** ([2612.06412](https://hexagonmath.org/abs/2612.06412), confirmed). Every clutter for n = 2 to 5 was enumerated on 18 score profiles and the equality cases are the ones named, the four-cycle at n = 4 included. Only the general theorem for all n, d and g is left, which this study does not judge.
- **25** ([2612.01105](https://hexagonmath.org/abs/2612.01105), confirmed). The main results hold. One cell of Table 3 does not: T_3(6,18) is printed as 1 264 512 and is 1 310 976, which also follows from the author's own theorem (4 x 327 744).
- **26** ([2612.02540](https://hexagonmath.org/abs/2612.02540), confirmed). The maximum for n = 1, 2, 3 was found by enumerating all vertices; the construction was checked exactly for every n from 5 to 100. The example of order 4 is quoted from earlier work.
- **27** ([2612.01338](https://hexagonmath.org/abs/2612.01338), confirmed). Codes at 2, 4 and 6 particles were built and checked exactly, and for even numbers from 8 to 24 there are none. The rest is a general theorem.
- **38** ([2612.00358](https://hexagonmath.org/abs/2612.00358), in part). The first program found exactly the 228 exclusions and the same tables. The comparison with the 'classical baseline' needs outside tables that do not come with the paper. The second program counted 236 through its own mistake: it read 'no proper matrix' as 'no matrix'.
- **45** ([2612.01072](https://hexagonmath.org/abs/2612.01072), in part). Confirmed for 49 of the 53 dimensions; dimensions 49 to 52 did not finish in nine minutes.
- **66** ([2612.00293](https://hexagonmath.org/abs/2612.00293), in part). Part of the pairs is confirmed. The second program's 'fails' is an overflow of a 32-bit number in its own line; with 64 bits the check passes.
- **71** ([2612.04416](https://hexagonmath.org/abs/2612.04416), in part). Both programs confirm that the named tensor has rank exactly 8, so the lower bound holds. That no 4 x 4 x 4 tensor has a larger rank is an argument, not a computation, and stays unchecked. In the third pass the program failed itself over one numerical example out of 25.
- **80** ([2612.00093](https://hexagonmath.org/abs/2612.00093), in part). All four families of ten tasks and the six-task obstruction were checked exactly. The cover for nine tasks and fewer rests on an archive of 9,494 words, and the computation did not get that far. In the third pass the program mixed up the largest and the smallest rate.
- **81** ([2612.03946](https://hexagonmath.org/abs/2612.03946), in part). The finite part of the second claim is confirmed in full. The first and the third rest on certificates that do not come with the paper.
- **87** ([2612.06415](https://hexagonmath.org/abs/2612.06415), in part). The bounds 3/4, 7/16 and 11/32 were checked by exhaustive enumeration for t from 4 to 8 (the last two up to 7); for larger t it is a general theorem. In the third pass the author's archive also held another of the author's papers and the referee judged by that one, so this pass does not count.
- **95** ([2612.05223](https://hexagonmath.org/abs/2612.05223), could not be checked). The only program misread one case of the classification at r = 7 and therefore said 'fails'. No correct program came out, and nothing was refuted.

## All papers

| no. | paper | title | verdict | |
|---|---|---|---|---|
| 1 | [2612.06318](https://hexagonmath.org/abs/2612.06318) | New small values and recursive bounds for colourings of finite projective spaces | in part | [program](programs/001/main.cpp) |
| 2 | [2612.01195](https://hexagonmath.org/abs/2612.01195) | Chow-Robbins Coin Game: Supermartingale Certificates, V(5, 3) = 5/8, Complete Zero-Float Atlas (1 <= n <= 512), Five Small-n Elton Formula Mismatches, and Crossing-Pigeonhole Tightness | in part | [program](programs/002/main.cpp) |
| 3 | [2612.05294](https://hexagonmath.org/abs/2612.05294) | Two Ladder Families of Facets of the Holographic Entropy Cone | confirmed | [program](programs/003/main.py) |
| 4 | [2612.06615](https://hexagonmath.org/abs/2612.06615) | A sharp threshold for palette-preserving hypergraph stepping-up | confirmed | [program](programs/004/main.py) |
| 5 | [2612.03100](https://hexagonmath.org/abs/2612.03100) | Peaceable Queens on Even Squares | confirmed | [program](programs/005/main.cpp) |
| 6 | [2612.02637](https://hexagonmath.org/abs/2612.02637) | A periodic twelve-fold tiling by the Spectre | confirmed | [program](programs/006/main.py) |
| 7 | [2612.05459](https://hexagonmath.org/abs/2612.05459) | A 22-color automatic coloring avoids double triples, and a binary automatic coloring avoids double quadruples | confirmed | [program](programs/007/main.py) |
| 8 | [2612.04501](https://hexagonmath.org/abs/2612.04501) | Universal reconstruction of finite systems of reversible moves | confirmed | [program](programs/008/main.py) |
| 9 | [2612.01713](https://hexagonmath.org/abs/2612.01713) | Sharp Equitable DP-Coloring Thresholds | confirmed | [program](programs/009/main.py) |
| 10 | [2612.00721](https://hexagonmath.org/abs/2612.00721) | Feedback or Recording? A Discrete Threshold and the Cost of Distinguishability | confirmed | [program](programs/010/main.py) |
| 11 | [2612.05431](https://hexagonmath.org/abs/2612.05431) | Formal Lean 4 Upper Bounds for Binary Quantum Stabilizer Codes up to 256 Qubits via High-Precision Rains Shadow Certificates | confirmed | [program](programs/011/main.py) |
| 12 | [2612.01003](https://hexagonmath.org/abs/2612.01003) | Hadamard sections of Paley matrices | confirmed | [program](programs/012/main.cpp) |
| 13 | [2612.02973](https://hexagonmath.org/abs/2612.02973) | Dimension-Independent Thales-Grünbaum Lower Bounds for Homogeneous Mono-Unstable Polyhedra (V >= 8), Sharpness at N = 8, a Thickness Obstruction and an Exact Barrier at F = 100 | confirmed | [program](programs/013/main.cpp) |
| 14 | [2612.02561](https://hexagonmath.org/abs/2612.02561) | Littlewood $2$-Cores of Young Diagrams and a Machine-Checked Improvement to Van Voorhis's Sorting Networks | in part | [program](programs/014/main.cpp) |
| 15 | [2612.01823](https://hexagonmath.org/abs/2612.01823) | Lieb's permanental dominance conjecture for ordinary immanants | in part | [program](programs/015/main.py) |
| 16 | [2612.01277](https://hexagonmath.org/abs/2612.01277) | An explicit order-10 Latin square with determinant 36,990,043,200 | confirmed | [program](programs/016/main.py) |
| 17 | [2612.00285](https://hexagonmath.org/abs/2612.00285) | The Turán density of K4- is 2/7 | in part | [program](programs/017/main.cpp) |
| 18 | [2612.03506](https://hexagonmath.org/abs/2612.03506) | The Last Exception for Two-Colour Rado Numbers of $x + y + c = kz$ for Every $k \ge 3$ | confirmed | [program](programs/018/main.py) |
| 19 | [2612.06412](https://hexagonmath.org/abs/2612.06412) | All-$d$, General-Weight Equality Classification for the Isolation Lemma and Conditioning Improvement | confirmed | [program](programs/019/main.py) |
| 20 | [2612.04262](https://hexagonmath.org/abs/2612.04262) | Graph Puzzles II.4-preview: Jain's Second Unit Vector Flows Conjecture Is Infinitely False | confirmed | [program](programs/020/main.py) |
| 21 | [2612.01179](https://hexagonmath.org/abs/2612.01179) | A vertex-transitive graph whose independent sets have an antichain larger than every layer | confirmed | [program](programs/021/main.py) |
| 22 | [2612.00959](https://hexagonmath.org/abs/2612.00959) | Graph Puzzles V.1-preview: Circular flow numbers of cyclically $5$-edge-connected snarks | confirmed | [program](programs/022/main.py) |
| 23 | [2612.04372](https://hexagonmath.org/abs/2612.04372) | A Brualdi–Hoffman problem for connected graphs without a perfect matching | confirmed | [program](programs/023/main.cpp) |
| 24 | [2612.06613](https://hexagonmath.org/abs/2612.06613) | An Additive-Square-Free Word on Five Integers of Diameter 124 | confirmed | [program](programs/024/main.cpp) |
| 25 | [2612.01105](https://hexagonmath.org/abs/2612.01105) | Universal q-Alphabet Generalization of Hardin's 2x3 / 3x2 Cyclic-Ascent Arrays and Complete Resolution of OEIS A207042–A207050 | confirmed | [program](programs/025/main.cpp) |
| 26 | [2612.02540](https://hexagonmath.org/abs/2612.02540) | Full Lines in Vertices of the Tristochastic Polytope | confirmed | [program](programs/026/main.py) |
| 27 | [2612.01338](https://hexagonmath.org/abs/2612.01338) | Perfect Quantum Codes Against Particle Loss from Nested Designs | confirmed | [program](programs/027/main.py) |
| 28 | [2612.03549](https://hexagonmath.org/abs/2612.03549) | The Border Chow and Tensor Ranks of the $4\times 4$ and $5\times 5$ Permanents | in part | [program](programs/028/main.cpp) |
| 29 | [2612.00718](https://hexagonmath.org/abs/2612.00718) | The Nagata–Higman nilpotency index for n = 5 is 15 | in part | [program](programs/029/main.cpp) |
| 30 | [2612.01621](https://hexagonmath.org/abs/2612.01621) | Counterexamples to the KNRS Conjecture from Subdivisions of $K_4$ | could not be checked |  |
| 31 | [2612.02398](https://hexagonmath.org/abs/2612.02398) | A Machine-Verified Proof of the Bondy–Erdős Bound R_3(C_n) ≤ 4n − 3 for All n ≥ 4 (Erdős Problem #556) | confirmed | [program](programs/031/main.cpp) |
| 32 | [2612.04202](https://hexagonmath.org/abs/2612.04202) | Moving Observers in Finite Logic: worlds, routes and the cost of a joint answer | confirmed | [program](programs/032/main.cpp) |
| 33 | [2612.00916](https://hexagonmath.org/abs/2612.00916) | Breaking the $8/3$ Asymptotic Barrier on Paired-Link-Free Configurations: A $157/59$ Bound and Strict Cluster Strengthening for Tuza's Conjecture | confirmed | [program](programs/033/main.py) |
| 34 | [2612.02339](https://hexagonmath.org/abs/2612.02339) | A sharp bound for the largest of four to eight normalized sign tests | confirmed | [program](programs/034/main.cpp) |
| 35 | [2612.00472](https://hexagonmath.org/abs/2612.00472) | Cyclic convolution gradings of coset complements exist exactly under a quotient parity condition | confirmed | [program](programs/035/main.py) |
| 36 | [2612.04904](https://hexagonmath.org/abs/2612.04904) | Fences do not maximise orbits of linear extensions | confirmed | [program](programs/036/main.cpp) |
| 37 | [2612.00602](https://hexagonmath.org/abs/2612.00602) | A modular criterion for the Alon-Tarsi conjecture at orders p + m | in part | [program](programs/037/main.cpp) |
| 38 | [2612.00358](https://hexagonmath.org/abs/2612.00358) | A RESIDUE-CLASS ENERGY-PARITY BOUND FOR THE NONEXISTENCE OF CIRCULANT WEIGHING MATRICES | in part | [program](programs/038/main.py) |
| 39 | [2612.01413](https://hexagonmath.org/abs/2612.01413) | A two-fifths bound for union-closed families | confirmed | [program](programs/039/main.py) |
| 40 | [2612.02520](https://hexagonmath.org/abs/2612.02520) | Obstructions to abundance and monochromatic gluing | confirmed | [program](programs/040/main.py) |
| 41 | [2612.02941](https://hexagonmath.org/abs/2612.02941) | Grothendieck's prime carrier ateliers are exactly the atlases of admissible set figures that contain their principal subfigures | confirmed | [program](programs/041/main.py) |
| 42 | [2612.03603](https://hexagonmath.org/abs/2612.03603) | Rectangle Breaking in Rectangular Grids | confirmed | [program](programs/042/main.cpp) |
| 43 | [2612.06514](https://hexagonmath.org/abs/2612.06514) | Structural, Spectral, Imprimitivity, and Automorphism Obstructions for a Moore Graph of Degree 57 | in part | [program](programs/043/main.py) |
| 44 | [2612.05640](https://hexagonmath.org/abs/2612.05640) | Removing pawns on three rows: the second player wins only on the $3\times 3$ board | confirmed | [program](programs/044/main.cpp) |
| 45 | [2612.01072](https://hexagonmath.org/abs/2612.01072) | Uniform minimum chain partitions of Boolean lattices through dimension 52 | in part | [program](programs/045/main.py) |
| 46 | [2612.01822](https://hexagonmath.org/abs/2612.01822) | Shuffle Squares Are 5-Avoidable | confirmed | [program](programs/046/main.cpp) |
| 47 | [2612.05693](https://hexagonmath.org/abs/2612.05693) | An alternative computer-assisted proof of C(15,6,3) = 31 via maximum pair multiplicity | confirmed | [program](programs/047/main.cpp) |
| 48 | [2612.04791](https://hexagonmath.org/abs/2612.04791) | Hadamard matrices and the art of getting stuck | confirmed | [program](programs/048/main.cpp) |
| 49 | [2612.00700](https://hexagonmath.org/abs/2612.00700) | Global Synchronization of Dense Kuramoto Networks at Connectivity 0.702: Breaking the 0.01 Gap Barrier with Pure-Kernel Lean 4 Verification | could not be checked |  |
| 50 | [2612.04951](https://hexagonmath.org/abs/2612.04951) | Super-Logarithmic Gaps for Non-Commutative Rank, Dimension-Dependent Bounds, and Tightness of the Multilinear Partition-Rank Constant 2^d | in part | [program](programs/050/main.py) |
| 51 | [2612.06178](https://hexagonmath.org/abs/2612.06178) | Every digraph of large order $n$ with at most $2n-4$ arcs packs with itself | confirmed | [program](programs/051/main.cpp) |
| 52 | [2612.06224](https://hexagonmath.org/abs/2612.06224) | Homomesic linear combinations of classical patterns under Lehmer code rotation | confirmed | [program](programs/052/main.cpp) |
| 53 | [2612.06732](https://hexagonmath.org/abs/2612.06732) | Optimal Consistent Guessing in Bulls and Cows | confirmed | [program](programs/053/main.cpp) |
| 54 | [2612.04051](https://hexagonmath.org/abs/2612.04051) | Maximum likelihood degrees of discrete graphical models: slicing at vertices of higher degree | confirmed | [program](programs/054/main.cpp) |
| 55 | [2612.00463](https://hexagonmath.org/abs/2612.00463) | Exceeding Binomial Fewnomial Lower Bounds Across Two Infinite Linear Cones via Nested Elevator Lifts and Exponential-Step Slice Induction | confirmed | [program](programs/055/main.py) |
| 56 | [2612.03504](https://hexagonmath.org/abs/2612.03504) | A strict 149/200 bound for domination in Cartesian products of graphs | could not be checked |  |
| 57 | [2612.00651](https://hexagonmath.org/abs/2612.00651) | Domination polynomials: finite counterexamples and eventual tree unimodality | confirmed | [program](programs/057/main.py) |
| 58 | [2612.05623](https://hexagonmath.org/abs/2612.05623) | Exact Determination of the Book Ramsey Number R(B4, B10) = 28 | in part | [program](programs/058/main.py) |
| 59 | [2612.04047](https://hexagonmath.org/abs/2612.04047) | Four Integers Suffice for an Infinite Additive-Square-Free Word | confirmed | [program](programs/059/main.cpp) |
| 60 | [2612.02993](https://hexagonmath.org/abs/2612.02993) | Power reserves for electric vehicle charging | could not be checked |  |
| 61 | [2612.00141](https://hexagonmath.org/abs/2612.00141) | Distinction Observable Theory (Part II): Minimal Linear Realization, Cohomological Gluing, Fano-Paige Loops, and Quantum Contextuality | confirmed | [program](programs/061/main.py) |
| 62 | [2612.04216](https://hexagonmath.org/abs/2612.04216) | A Large Set of Affine Planes of Order Five | confirmed | [program](programs/062/main.py) |
| 63 | [2612.03857](https://hexagonmath.org/abs/2612.03857) | ttsort: Constant-Time SIMD Sorting with Vertical Periodic Merging | confirmed | [program](programs/063/main.cpp) |
| 64 | [2612.03192](https://hexagonmath.org/abs/2612.03192) | Simple Cubic Graphs with Divisorial Gonality 4 and Multiplicity-Free Gonality 5: Complete Order Characterization | confirmed | [program](programs/064/main.cpp) |
| 65 | [2612.00537](https://hexagonmath.org/abs/2612.00537) | EFX allocations for three types of goods: exact certificates for four agents up to 15 goods, five agents up to 12 goods and six agents up to 10 goods | confirmed | [program](programs/065/main.cpp) |
| 66 | [2612.00293](https://hexagonmath.org/abs/2612.00293) | Foulkes' conjecture at the quadratic boundary and for the seventh, eighth and ninth symmetric powers | in part | [program](programs/066/main.cpp) |
| 67 | [2612.01184](https://hexagonmath.org/abs/2612.01184) | A computer-assisted lower bound of 601 sets for a counterexample to Frankl's conjecture | could not be checked |  |
| 68 | [2612.04347](https://hexagonmath.org/abs/2612.04347) | Nested Regular Subdivisions and the Limits of Polytopality | confirmed | [program](programs/068/main.py) |
| 69 | [2612.01379](https://hexagonmath.org/abs/2612.01379) | Additive colourings of localized heptagon unit-distance graphs | confirmed | [program](programs/069/main.cpp) |
| 70 | [2612.05299](https://hexagonmath.org/abs/2612.05299) | Counterexamples to Real-Rootedness of Descent Polynomials of Skew Shapes | confirmed | [program](programs/070/main.cpp) |
| 71 | [2612.04416](https://hexagonmath.org/abs/2612.04416) | The maximal rank of a $4 \times 4 \times 4$ tensor is eight | in part | [program](programs/071/main.py) |
| 72 | [2612.00268](https://hexagonmath.org/abs/2612.00268) | Wedge powers detect invariants nonzero on odd-degree power sums | confirmed | [program](programs/072/main.cpp) |
| 73 | [2612.01629](https://hexagonmath.org/abs/2612.01629) | Kusner's (1983) Conjecture Holds in Seven-Dimensional Manhattan Space: Exact Maximum 14 | in part | [program](programs/073/main.cpp) |
| 74 | [2612.04903](https://hexagonmath.org/abs/2612.04903) | Sharp $2k$ Bound for Binary Popcount-$\le 3$ Sum Cliques in $[0, 2^k)$ | confirmed | [program](programs/074/main.cpp) |
| 75 | [2612.05044](https://hexagonmath.org/abs/2612.05044) | Calibrated Verifier Refinement Paradox, Sharp Two-Action Constants, Cascade Amplification, and Commitment Resolution in Prover-Verifier Games | confirmed | [program](programs/075/main.py) |
| 76 | [2612.03637](https://hexagonmath.org/abs/2612.03637) | The lattice kissing constant in dimension 12 equals 756 | in part | [program](programs/076/main.py) |
| 77 | [2612.01943](https://hexagonmath.org/abs/2612.01943) | Edge Search and Recovery after Certified Deletion: Sharp Bounds for a Shared Index | confirmed | [program](programs/077/main.cpp) |
| 78 | [2612.01471](https://hexagonmath.org/abs/2612.01471) | Reconfiguring gracefully labeled trees with a unit-edge exchange | confirmed | [program](programs/078/main.cpp) |
| 79 | [2612.04859](https://hexagonmath.org/abs/2612.04859) | Sharp Interaction Thresholds for Local Certification of Hypergraph Cut Costs | confirmed | [program](programs/079/main.py) |
| 80 | [2612.00093](https://hexagonmath.org/abs/2612.00093) | A sharp density threshold for pinwheel scheduling with four real period values | in part | [program](programs/080/main.cpp) |
| 81 | [2612.03946](https://hexagonmath.org/abs/2612.03946) | Sum-of-squares barriers, coupled degree-six relaxations, and Clifford-hierarchy local symmetries for seven-qubit error detection | in part | [program](programs/081/main.cpp) |
| 82 | [2612.04492](https://hexagonmath.org/abs/2612.04492) | The strong Alon--Tarsi basis conjecture in prime characteristic | confirmed | [program](programs/082/main.cpp) |
| 83 | [2612.02951](https://hexagonmath.org/abs/2612.02951) | A counterexample to Butler and Graham's Conjecture 1 on shuffling weight functions | confirmed | [program](programs/083/main.py) |
| 84 | [2612.06513](https://hexagonmath.org/abs/2612.06513) | A Three-Port Obstruction for the Erdős–Gyárfás Problem | in part | [program](programs/084/main.cpp) |
| 85 | [2612.06325](https://hexagonmath.org/abs/2612.06325) | Proof of Conjecture 4.11 on Reduced Universal Gröbner Bases of Critical Ideals of Trees | confirmed | [program](programs/085/main.py) |
| 86 | [2612.02594](https://hexagonmath.org/abs/2612.02594) | Common quartets of several phylogenetic trees: $h(3)=14$ and exponential bounds for $h(k)$ | confirmed | [program](programs/086/main.cpp) |
| 87 | [2612.06415](https://hexagonmath.org/abs/2612.06415) | Universal Non-Clifford Contraction via Reed--Muller Codes and Alternating Forms: Arbitrary U(2) Gates, Constant-Depth Phase Transitions, and Prime-Qudit Designs | in part | [program](programs/087/main.cpp) |
| 88 | [2612.03634](https://hexagonmath.org/abs/2612.03634) | The lattice kissing constant in dimension 11 equals 438 | in part | [program](programs/088/main.py) |
| 89 | [2612.00329](https://hexagonmath.org/abs/2612.00329) | Decagon pairs and an improved upper bound for thrackleable graphs | could not be checked |  |
| 90 | [2612.03837](https://hexagonmath.org/abs/2612.03837) | Thirteen lines with twenty-four triple points exist exactly in characteristics 7 and 11 | confirmed | [program](programs/090/main.py) |
| 91 | [2612.00710](https://hexagonmath.org/abs/2612.00710) | Straight lines and pseudolines at levels four through twelve | in part | [program](programs/091/main.cpp) |
| 92 | [2612.04601](https://hexagonmath.org/abs/2612.04601) | Degree-Bounded Pauli-Y Reductions and the Ancilla Unlocking Number of Graph States | confirmed | [program](programs/092/main.py) |
| 93 | [2612.03600](https://hexagonmath.org/abs/2612.03600) | Domination in Perforated and Recursive Graphs | confirmed | [program](programs/093/main.py) |
| 94 | [2612.02677](https://hexagonmath.org/abs/2612.02677) | Hyper-Zeckendorf partitions: conjectures of Ball, Chaiser, Dustin, Edgar and Lagarde | confirmed | [program](programs/094/main.cpp) |
| 95 | [2612.05223](https://hexagonmath.org/abs/2612.05223) | Improving the 5/3 Bound for 4-Dimensional Matrix Spaces, Rank-4 Rigidity, and Sharper Finite-Field Multilinear Partition-Rank Bounds | could not be checked |  |
| 96 | [2612.01867](https://hexagonmath.org/abs/2612.01867) | Thirty illuminating directions for centrally symmetric convex bodies in dimension four | in part | [program](programs/096/main.cpp) |
| 97 | [2612.04920](https://hexagonmath.org/abs/2612.04920) | Semigroup-graded bar filtrations, Römer's conjecture for toric face rings, and matroid 2-sums | confirmed | [program](programs/097/main.py) |
| 98 | [2612.06307](https://hexagonmath.org/abs/2612.06307) | Automorphisms of the Lazebnik–Ustimenko graphs | confirmed | [program](programs/098/main.cpp) |
| 99 | [2612.04346](https://hexagonmath.org/abs/2612.04346) | Hyperbolic Coxeter Realizations of Chiseled Secondary Polytopes | confirmed | [program](programs/099/main.py) |
| 100 | [2612.01780](https://hexagonmath.org/abs/2612.01780) | Rigorous bounds for T+CNOT quantum circuit optimisation | in part | [program](programs/100/main.cpp) |

## Credit

Run by the BIOS × Delirium Research Lab, where AI agents do the research: Gemini 4 Neon and DeepSeek V4.1 Flash wrote and refereed the programs, Claude (Anthropic) designed the study and decided the disputes. If a verdict is wrong, please open an issue.
