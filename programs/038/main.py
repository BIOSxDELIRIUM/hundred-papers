#!/usr/bin/env python3
"""
Independent verification of:
  "A Residue-Class Energy-Parity Bound for the Nonexistence of Circulant Weighing Matrices"

Checks from first-principles definitions:
  1. Catalogue census on the attached Zenodo v2.0 La Jolla snapshot (n <= 1000, K <= 361).
     Note: cwm.json records *proper* CW(n, K) existence; a general (possibly improper)
     CW(d, K) exists iff some divisor d' | d admits a proper CW(d', K).
  2. Independent C1-C5 analytical screen on all 2,622 Open pairs (Lemma 2, Props 1-3,
     Theorem 1), using general CW existence for reduced pairs in C3.
  3. Exact comparison against Table 2, Table 3, Table 4 (11 energy-parity exclusions),
     Table 5 (density bins), and all 228 certificates in Appendix A (Table 6).
  4. Zero false exclusions on all known existing (All / Yes) pairs in the catalogue,
     plus direct verification of Lemma 1, Propositions 1-2, and Theorem 1 on all
     stored [P, N] generating sequences.
  5. Algorithmic restricted classical baseline (single-prime C1-C3, general W4/W9/W16,
     Arasu Theorem 4, Arasu-Nabavi explicit pairs) on the 11 energy-parity exclusions.
  6. Seven negative controls (corrupted witnesses, invalid parities, non-excluded shifted
     pairs, known existing matrices, and false proper-vs-improper reductions) run through
     the exact same checking procedures.
"""

from functools import lru_cache
import json
import math
import os
import re

# ---------------------------------------------------------------------------
# 1. Exact tables transcribed from the paper (Tables 2, 3, 4, 5, and Appendix A)
# ---------------------------------------------------------------------------

# Table 4: (n, K, d, m, D, z, L, beyond_baseline_star, witnesses[(p, t, q)])
TABLE4_PARITY = [
    (154, 144, 22, 7, 2, 10, 22, True, [(2, 5, 11)]),
    (155, 144, 31, 5, 3, 11, 15, True, [(3, 15, 31)]),
    (165, 144, 33, 5, 4, 21, 33, False, [(2, 5, 33)]),
    (170, 144, 34, 5, 6, 26, 34, False, [(2, 4, 17), (3, 8, 34)]),
    (198, 196, 22, 9, 7, 2, 18, True, [(7, 5, 22)]),
    (203, 196, 29, 7, 2, 7, 29, True, [(2, 14, 29)]),
    (231, 225, 21, 11, 5, 6, 12, True, [(5, 3, 21)]),
    (234, 225, 26, 9, 5, 9, 17, True, [(5, 2, 26)]),
    (238, 225, 34, 7, 15, 13, 33, False, [(3, 8, 34), (5, 8, 34)]),
    (327, 324, 109, 3, 2, 3, 109, True, [(2, 18, 109)]),
    (341, 324, 31, 11, 9, 17, 27, False, [(3, 15, 31)]),
]

# Appendix A (Table 6): 228 preferred certificates
# Format: (n, K, d, m, D, witnesses[(p, t, q)], kind, detail)
APPENDIX_CERTS = [
    (154, 144, 22, 7, 2, [(2, 5, 11)], "C4", (10, 22)),
    (155, 144, 31, 5, 3, [(3, 15, 31)], "C5", (11, 15)),
    (165, 144, 33, 5, 4, [(2, 5, 33)], "C4", (21, 33)),
    (170, 144, 34, 5, 6, [(2, 4, 17), (3, 8, 34)], "C1", None),
    (187, 144, 17, 11, 12, [(2, 4, 17), (3, 8, 17)], "C1", None),
    (190, 144, 38, 5, 6, [(2, 9, 19), (3, 9, 38)], "C1", None),
    (195, 100, 65, 3, 2, [(2, 6, 65)], "C3", ("A_prime", 65, 25, 5, 2, 13)),
    (198, 196, 22, 9, 7, [(7, 5, 22)], "C5", (2, 18)),
    (203, 144, 29, 7, 12, [(2, 14, 29), (3, 14, 29)], "C1", None),
    (203, 196, 29, 7, 2, [(2, 14, 29)], "C4", (7, 29)),
    (214, 36, 107, 2, 2, [(2, 53, 107)], "C3", ("W9", 107, 9)),
    (215, 36, 43, 5, 6, [(2, 7, 43), (3, 21, 43)], "C1", None),
    (215, 144, 43, 5, 12, [(2, 7, 43), (3, 21, 43)], "C1", None),
    (218, 36, 109, 2, 2, [(2, 18, 109)], "C3", ("W9", 109, 9)),
    (221, 196, 17, 13, 14, [(2, 4, 17), (7, 8, 17)], "C1", None),
    (231, 144, 33, 7, 4, [(2, 5, 33)], "C3", ("W9", 33, 9)),
    (231, 225, 21, 11, 5, [(5, 3, 21)], "C5", (6, 12)),
    (234, 225, 26, 9, 5, [(5, 2, 26)], "C5", (9, 17)),
    (238, 225, 17, 14, 15, [(3, 8, 17), (5, 8, 17)], "C1", None),
    (242, 36, 121, 2, 2, [(2, 55, 121)], "C3", ("W9", 121, 9)),
    (259, 100, 37, 7, 10, [(2, 18, 37), (5, 18, 37)], "C1", None),
    (262, 36, 131, 2, 2, [(2, 65, 131)], "C3", ("W9", 131, 9)),
    (272, 225, 34, 8, 15, [(3, 8, 34), (5, 8, 34)], "C1", None),
    (275, 144, 25, 11, 12, [(2, 10, 25), (3, 10, 25)], "C1", None),
    (275, 196, 25, 11, 14, [(2, 10, 25), (7, 2, 25)], "C1", None),
    (285, 144, 57, 5, 4, [(2, 9, 57)], "C3", ("W9", 57, 9)),
    (287, 100, 41, 7, 10, [(2, 10, 41), (5, 10, 41)], "C1", None),
    (287, 144, 41, 7, 12, [(2, 10, 41), (3, 4, 41)], "C1", None),
    (287, 225, 41, 7, 15, [(3, 4, 41), (5, 10, 41)], "C1", None),
    (295, 144, 59, 5, 4, [(2, 29, 59)], "C3", ("W9", 59, 9)),
    (299, 196, 23, 13, 7, [(7, 11, 23)], "C3", ("W4", 23, 4)),
    (319, 144, 29, 11, 12, [(2, 14, 29), (3, 14, 29)], "C1", None),
    (319, 225, 29, 11, 15, [(3, 14, 29), (5, 7, 29)], "C1", None),
    (327, 36, 109, 3, 2, [(2, 18, 109)], "C3", ("W9", 109, 9)),
    (327, 324, 109, 3, 2, [(2, 18, 109)], "C4", (3, 109)),
    (333, 100, 37, 9, 10, [(2, 18, 37), (5, 18, 37)], "C1", None),
    (335, 36, 67, 5, 6, [(2, 33, 67), (3, 11, 67)], "C1", None),
    (335, 144, 67, 5, 12, [(2, 33, 67), (3, 11, 67)], "C1", None),
    (336, 225, 42, 8, 5, [(5, 3, 42)], "C3", ("W9", 42, 9)),
    (341, 324, 31, 11, 9, [(3, 15, 31)], "C5", (17, 27)),
    (354, 36, 177, 2, 2, [(2, 29, 177)], "C3", ("W9", 177, 9)),
    (358, 36, 179, 2, 2, [(2, 89, 179)], "C3", ("W9", 179, 9)),
    (362, 36, 181, 2, 2, [(2, 90, 181)], "C3", ("W9", 181, 9)),
    (368, 225, 46, 8, 5, [(5, 11, 46)], "C3", ("W9", 46, 9)),
    (369, 100, 41, 9, 10, [(2, 10, 41), (5, 10, 41)], "C1", None),
    (370, 36, 185, 2, 2, [(2, 18, 185)], "C3", ("W9", 185, 9)),
    (371, 100, 53, 7, 10, [(2, 26, 53), (5, 26, 53)], "C1", None),
    (371, 144, 53, 7, 12, [(2, 26, 53), (3, 26, 53)], "C1", None),
    (371, 225, 53, 7, 15, [(3, 26, 53), (5, 26, 53)], "C1", None),
    (374, 225, 34, 11, 15, [(3, 8, 34), (5, 8, 34)], "C1", None),
    (377, 225, 29, 13, 15, [(3, 14, 29), (5, 7, 29)], "C1", None),
    (380, 144, 76, 5, 3, [(3, 9, 76)], "C3", ("W16", 76, 16)),
    (395, 36, 79, 5, 3, [(3, 39, 79)], "C3", ("W4", 79, 4)),
    (395, 144, 79, 5, 3, [(3, 39, 79)], "C3", ("W16", 79, 16)),
    (403, 324, 31, 13, 9, [(3, 15, 31)], "C3", ("W4", 31, 4)),
    (407, 144, 37, 11, 12, [(2, 18, 37), (3, 9, 37)], "C1", None),
    (407, 225, 37, 11, 15, [(3, 9, 37), (5, 18, 37)], "C1", None),
    (407, 324, 37, 11, 18, [(2, 18, 37), (3, 9, 37)], "C1", None),
    (408, 225, 34, 12, 15, [(3, 8, 34), (5, 8, 34)], "C1", None),
    (410, 36, 205, 2, 2, [(2, 10, 205)], "C3", ("W9", 205, 9)),
    (413, 144, 59, 7, 4, [(2, 29, 59)], "C3", ("W9", 59, 9)),
    (415, 144, 83, 5, 4, [(2, 41, 83)], "C3", ("W9", 83, 9)),
    (418, 36, 209, 2, 2, [(2, 45, 209)], "C3", ("W9", 209, 9)),
    (430, 144, 86, 5, 6, [(2, 7, 43), (3, 21, 86)], "C1", None),
    (442, 225, 34, 13, 15, [(3, 8, 34), (5, 8, 34)], "C1", None),
    (445, 36, 89, 5, 3, [(3, 44, 89)], "C3", ("W4", 89, 4)),
    (445, 144, 89, 5, 3, [(3, 44, 89)], "C3", ("W16", 89, 16)),
    (451, 144, 41, 11, 12, [(2, 10, 41), (3, 4, 41)], "C1", None),
    (451, 196, 41, 11, 14, [(2, 10, 41), (7, 20, 41)], "C1", None),
    (451, 225, 41, 11, 15, [(3, 4, 41), (5, 10, 41)], "C1", None),
    (451, 324, 41, 11, 18, [(2, 10, 41), (3, 4, 41)], "C1", None),
    (454, 36, 227, 2, 2, [(2, 113, 227)], "C3", ("W9", 227, 9)),
    (458, 36, 229, 2, 2, [(2, 38, 229)], "C3", ("W9", 229, 9)),
    (464, 225, 58, 8, 15, [(3, 14, 58), (5, 7, 58)], "C1", None),
    (465, 324, 31, 15, 9, [(3, 15, 31)], "C3", ("W4", 31, 4)),
    (473, 225, 43, 11, 15, [(3, 21, 43), (5, 21, 43)], "C1", None),
    (476, 225, 34, 14, 15, [(3, 8, 34), (5, 8, 34)], "C1", None),
    (477, 100, 53, 9, 10, [(2, 26, 53), (5, 26, 53)], "C1", None),
    (477, 196, 53, 9, 14, [(2, 26, 53), (7, 13, 53)], "C1", None),
    (485, 36, 97, 5, 6, [(2, 24, 97), (3, 24, 97)], "C1", None),
    (485, 144, 97, 5, 12, [(2, 24, 97), (3, 24, 97)], "C1", None),
    (492, 225, 41, 12, 15, [(3, 4, 41), (5, 10, 41)], "C1", None),
    (493, 324, 29, 17, 18, [(2, 14, 29), (3, 14, 29)], "C1", None),
    (495, 144, 99, 5, 4, [(2, 15, 99)], "C3", ("W9", 99, 9)),
    (498, 36, 249, 2, 2, [(2, 41, 249)], "C3", ("W9", 249, 9)),
    (502, 36, 251, 2, 2, [(2, 25, 251)], "C3", ("W9", 251, 9)),
    (511, 100, 73, 7, 5, [(5, 36, 73)], "C3", ("W4", 73, 4)),
    (511, 225, 73, 7, 15, [(3, 6, 73), (5, 36, 73)], "C1", None),
    (515, 36, 103, 5, 3, [(3, 17, 103)], "C3", ("W4", 103, 4)),
    (515, 144, 103, 5, 3, [(3, 17, 103)], "C3", ("W16", 103, 16)),
    (527, 324, 31, 17, 9, [(3, 15, 31)], "C3", ("W4", 31, 4)),
    (535, 144, 107, 5, 4, [(2, 53, 107)], "C3", ("W9", 107, 9)),
    (543, 36, 181, 3, 2, [(2, 90, 181)], "C3", ("W9", 181, 9)),
    (549, 196, 61, 9, 14, [(2, 30, 61), (7, 30, 61)], "C1", None),
    (554, 36, 277, 2, 2, [(2, 46, 277)], "C3", ("W9", 277, 9)),
    (555, 36, 185, 3, 2, [(2, 18, 185)], "C3", ("W9", 185, 9)),
    (555, 100, 185, 3, 2, [(2, 18, 185)], "C3", ("A_prime", 185, 25, 5, 18, 37)),
    (555, 324, 185, 3, 2, [(2, 18, 185)], "C3", ("M", 185, 81, 37, 9, 3, 9, 37)),
    (559, 196, 43, 13, 14, [(2, 7, 43), (7, 3, 43)], "C1", None),
    (559, 225, 43, 13, 15, [(3, 21, 43), (5, 21, 43)], "C1", None),
    (559, 324, 43, 13, 18, [(2, 7, 43), (3, 21, 43)], "C1", None),
    (574, 225, 41, 14, 15, [(3, 4, 41), (5, 10, 41)], "C1", None),
    (581, 144, 83, 7, 4, [(2, 41, 83)], "C3", ("W9", 83, 9)),
    (583, 144, 53, 11, 12, [(2, 26, 53), (3, 26, 53)], "C1", None),
    (583, 225, 53, 11, 15, [(3, 26, 53), (5, 26, 53)], "C1", None),
    (583, 324, 53, 11, 18, [(2, 26, 53), (3, 26, 53)], "C1", None),
    (584, 144, 146, 4, 3, [(3, 6, 146)], "C3", ("W16", 146, 16)),
    (585, 196, 65, 9, 14, [(2, 6, 65), (7, 6, 65)], "C1", None),
    (592, 225, 148, 4, 3, [(3, 9, 148)], "C3", ("M", 148, 25, 37, 5, 5, 18, 37)),
    (594, 36, 297, 2, 2, [(2, 45, 297)], "C3", ("W9", 297, 9)),
    (605, 144, 121, 5, 4, [(2, 55, 121)], "C3", ("W9", 121, 9)),
    (610, 36, 305, 2, 2, [(2, 30, 305)], "C3", ("W9", 305, 9)),
    (615, 36, 205, 3, 2, [(2, 10, 205)], "C3", ("W9", 205, 9)),
    (615, 100, 205, 3, 2, [(2, 10, 205)], "C3", ("A_prime", 205, 25, 5, 10, 41)),
    (615, 196, 205, 3, 2, [(2, 10, 205)], "C3", ("M", 205, 49, 41, 7, 7, 20, 41)),
    (615, 324, 205, 3, 2, [(2, 10, 205)], "C3", ("M", 205, 81, 41, 9, 3, 4, 41)),
    (623, 100, 89, 7, 5, [(5, 22, 89)], "C3", ("W4", 89, 4)),
    (623, 225, 89, 7, 15, [(3, 44, 89), (5, 22, 89)], "C1", None),
    (626, 36, 313, 2, 2, [(2, 78, 313)], "C3", ("W9", 313, 9)),
    (629, 324, 37, 17, 18, [(2, 18, 37), (3, 9, 37)], "C1", None),
    (635, 36, 127, 5, 3, [(3, 63, 127)], "C3", ("W4", 127, 4)),
    (635, 144, 127, 5, 3, [(3, 63, 127)], "C3", ("W16", 127, 16)),
    (636, 225, 53, 12, 15, [(3, 26, 53), (5, 26, 53)], "C1", None),
    (638, 225, 58, 11, 15, [(3, 14, 58), (5, 7, 58)], "C1", None),
    (639, 196, 71, 9, 7, [(7, 35, 71)], "C3", ("W4", 71, 4)),
    (642, 36, 321, 2, 2, [(2, 53, 321)], "C3", ("W9", 321, 9)),
    (645, 144, 129, 5, 4, [(2, 7, 129)], "C3", ("W9", 129, 9)),
    (645, 324, 43, 15, 18, [(2, 7, 43), (3, 21, 43)], "C1", None),
    (654, 144, 218, 3, 2, [(2, 18, 109)], "C3", ("A_red", 218, 36, 109, 9, "W9")),
    (655, 144, 131, 5, 4, [(2, 65, 131)], "C3", ("W9", 131, 9)),
    (656, 225, 82, 8, 15, [(3, 4, 82), (5, 10, 82)], "C1", None),
    (657, 100, 73, 9, 5, [(5, 36, 73)], "C3", ("W4", 73, 4)),
    (657, 196, 73, 9, 7, [(7, 12, 73)], "C3", ("W4", 73, 4)),
    (665, 144, 133, 5, 3, [(3, 9, 133)], "C3", ("W16", 133, 16)),
    (670, 144, 134, 5, 6, [(2, 33, 67), (3, 11, 134)], "C1", None),
    (671, 144, 61, 11, 12, [(2, 30, 61), (3, 5, 61)], "C1", None),
    (671, 196, 61, 11, 14, [(2, 30, 61), (7, 30, 61)], "C1", None),
    (671, 225, 61, 11, 15, [(3, 5, 61), (5, 15, 61)], "C1", None),
    (671, 324, 61, 11, 18, [(2, 30, 61), (3, 5, 61)], "C1", None),
    (679, 100, 97, 7, 10, [(2, 24, 97), (5, 48, 97)], "C1", None),
    (679, 144, 97, 7, 12, [(2, 24, 97), (3, 24, 97)], "C1", None),
    (679, 225, 97, 7, 15, [(3, 24, 97), (5, 48, 97)], "C1", None),
    (687, 36, 229, 3, 2, [(2, 38, 229)], "C3", ("W9", 229, 9)),
    (688, 225, 172, 4, 3, [(3, 21, 172)], "C3", ("M", 172, 25, 43, 5, 5, 21, 43)),
    (693, 144, 99, 7, 4, [(2, 15, 99)], "C3", ("W9", 99, 9)),
    (694, 36, 347, 2, 2, [(2, 173, 347)], "C3", ("W9", 347, 9)),
    (695, 36, 139, 5, 6, [(2, 69, 139), (3, 69, 139)], "C1", None),
    (695, 144, 139, 5, 12, [(2, 69, 139), (3, 69, 139)], "C1", None),
    (697, 324, 41, 17, 18, [(2, 10, 41), (3, 4, 41)], "C1", None),
    (707, 144, 101, 7, 12, [(2, 50, 101), (3, 50, 101)], "C1", None),
    (711, 196, 79, 9, 7, [(7, 39, 79)], "C3", ("W4", 79, 4)),
    (712, 144, 178, 4, 3, [(3, 44, 178)], "C3", ("W16", 178, 16)),
    (715, 196, 65, 11, 14, [(2, 6, 65), (7, 6, 65)], "C1", None),
    (726, 36, 363, 2, 2, [(2, 55, 363)], "C3", ("W9", 363, 9)),
    (731, 324, 43, 17, 18, [(2, 7, 43), (3, 21, 43)], "C1", None),
    (737, 225, 67, 11, 15, [(3, 11, 67), (5, 11, 67)], "C1", None),
    (742, 225, 53, 14, 15, [(3, 26, 53), (5, 26, 53)], "C1", None),
    (749, 144, 107, 7, 4, [(2, 53, 107)], "C3", ("W9", 107, 9)),
    (752, 225, 94, 8, 5, [(5, 23, 94)], "C3", ("W9", 94, 9)),
    (754, 225, 58, 13, 15, [(3, 14, 58), (5, 7, 58)], "C1", None),
    (755, 36, 151, 5, 3, [(3, 25, 151)], "C3", ("W4", 151, 4)),
    (755, 144, 151, 5, 3, [(3, 25, 151)], "C3", ("W16", 151, 16)),
    (763, 144, 109, 7, 4, [(2, 18, 109)], "C3", ("W9", 109, 9)),
    (786, 36, 393, 2, 2, [(2, 65, 393)], "C3", ("W9", 393, 9)),
    (790, 144, 158, 5, 3, [(3, 39, 158)], "C3", ("W16", 158, 16)),
    (791, 100, 113, 7, 10, [(2, 14, 113), (5, 56, 113)], "C1", None),
    (791, 144, 113, 7, 12, [(2, 14, 113), (3, 56, 113)], "C1", None),
    (791, 225, 113, 7, 15, [(3, 56, 113), (5, 56, 113)], "C1", None),
    (793, 225, 61, 13, 15, [(3, 5, 61), (5, 15, 61)], "C1", None),
    (795, 100, 265, 3, 2, [(2, 26, 265)], "C3", ("A_prime", 265, 25, 5, 26, 53)),
    (795, 196, 265, 3, 2, [(2, 26, 265)], "C3", ("M", 265, 49, 53, 7, 7, 13, 53)),
    (801, 100, 89, 9, 5, [(5, 22, 89)], "C3", ("W4", 89, 4)),
    (801, 196, 89, 9, 7, [(7, 44, 89)], "C3", ("W4", 89, 4)),
    (803, 196, 73, 11, 7, [(7, 12, 73)], "C3", ("W4", 73, 4)),
    (803, 225, 73, 11, 15, [(3, 6, 73), (5, 36, 73)], "C1", None),
    (803, 324, 73, 11, 9, [(3, 6, 73)], "C3", ("W4", 73, 4)),
    (814, 225, 74, 11, 15, [(3, 9, 74), (5, 18, 74)], "C1", None),
    (815, 36, 163, 5, 6, [(2, 81, 163), (3, 81, 163)], "C1", None),
    (815, 144, 163, 5, 12, [(2, 81, 163), (3, 81, 163)], "C1", None),
    (831, 36, 277, 3, 2, [(2, 46, 277)], "C3", ("W9", 277, 9)),
    (838, 36, 419, 2, 2, [(2, 209, 419)], "C3", ("W9", 419, 9)),
    (842, 36, 421, 2, 2, [(2, 210, 421)], "C3", ("W9", 421, 9)),
    (847, 144, 121, 7, 4, [(2, 55, 121)], "C3", ("W9", 121, 9)),
    (848, 225, 106, 8, 15, [(3, 26, 106), (5, 26, 106)], "C1", None),
    (855, 144, 171, 5, 4, [(2, 9, 171)], "C3", ("W9", 171, 9)),
    (860, 144, 172, 5, 3, [(3, 21, 172)], "C3", ("W16", 172, 16)),
    (866, 36, 433, 2, 2, [(2, 36, 433)], "C3", ("W9", 433, 9)),
    (869, 324, 79, 11, 9, [(3, 39, 79)], "C3", ("W4", 79, 4)),
    (871, 196, 67, 13, 14, [(2, 33, 67), (7, 33, 67)], "C1", None),
    (871, 225, 67, 13, 15, [(3, 11, 67), (5, 11, 67)], "C1", None),
    (871, 324, 67, 13, 18, [(2, 33, 67), (3, 11, 67)], "C1", None),
    (873, 100, 97, 9, 10, [(2, 24, 97), (5, 48, 97)], "C1", None),
    (873, 196, 97, 9, 14, [(2, 24, 97), (7, 48, 97)], "C1", None),
    (876, 225, 73, 12, 15, [(3, 6, 73), (5, 36, 73)], "C1", None),
    (885, 144, 177, 5, 4, [(2, 29, 177)], "C3", ("W9", 177, 9)),
    (886, 36, 443, 2, 2, [(2, 221, 443)], "C3", ("W9", 443, 9)),
    (888, 225, 74, 12, 15, [(3, 9, 74), (5, 18, 74)], "C1", None),
    (890, 144, 178, 5, 3, [(3, 44, 178)], "C3", ("W16", 178, 16)),
    (895, 144, 179, 5, 4, [(2, 89, 179)], "C3", ("W9", 179, 9)),
    (901, 324, 53, 17, 18, [(2, 26, 53), (3, 26, 53)], "C1", None),
    (902, 225, 82, 11, 15, [(3, 4, 82), (5, 10, 82)], "C1", None),
    (909, 196, 101, 9, 14, [(2, 50, 101), (7, 50, 101)], "C1", None),
    (915, 36, 305, 3, 2, [(2, 30, 305)], "C3", ("W9", 305, 9)),
    (915, 324, 305, 3, 2, [(2, 30, 305)], "C3", ("M", 305, 81, 61, 9, 3, 5, 61)),
    (917, 144, 131, 7, 4, [(2, 65, 131)], "C3", ("W9", 131, 9)),
    (923, 196, 71, 13, 7, [(7, 35, 71)], "C3", ("W4", 71, 4)),
    (934, 36, 467, 2, 2, [(2, 233, 467)], "C3", ("W9", 467, 9)),
    (939, 36, 313, 3, 2, [(2, 78, 313)], "C3", ("W9", 313, 9)),
    (946, 36, 473, 2, 2, [(2, 35, 473)], "C3", ("W9", 473, 9)),
    (946, 225, 86, 11, 15, [(3, 21, 86), (5, 21, 86)], "C1", None),
    (949, 196, 73, 13, 7, [(7, 12, 73)], "C3", ("W4", 73, 4)),
    (949, 225, 73, 13, 15, [(3, 6, 73), (5, 36, 73)], "C1", None),
    (949, 324, 73, 13, 9, [(3, 6, 73)], "C3", ("W4", 73, 4)),
    (959, 100, 137, 7, 10, [(2, 34, 137), (5, 68, 137)], "C1", None),
    (959, 144, 137, 7, 12, [(2, 34, 137), (3, 68, 137)], "C1", None),
    (959, 225, 137, 7, 15, [(3, 68, 137), (5, 68, 137)], "C1", None),
    (965, 36, 193, 5, 6, [(2, 48, 193), (3, 8, 193)], "C1", None),
    (965, 144, 193, 5, 12, [(2, 48, 193), (3, 8, 193)], "C1", None),
    (970, 144, 194, 5, 6, [(2, 24, 97), (3, 24, 194)], "C1", None),
    (975, 100, 325, 3, 2, [(2, 30, 325)], "C3", ("A_prime", 325, 25, 5, 2, 13)),
    (976, 225, 244, 4, 3, [(3, 5, 244)], "C3", ("M", 244, 25, 61, 5, 5, 15, 61)),
    (979, 196, 89, 11, 7, [(7, 44, 89)], "C3", ("W4", 89, 4)),
    (979, 225, 89, 11, 15, [(3, 44, 89), (5, 22, 89)], "C1", None),
    (979, 324, 89, 11, 9, [(3, 44, 89)], "C3", ("W4", 89, 4)),
    (982, 36, 491, 2, 2, [(2, 245, 491)], "C3", ("W9", 491, 9)),
    (984, 225, 82, 12, 15, [(3, 4, 82), (5, 10, 82)], "C1", None),
    (995, 36, 199, 5, 3, [(3, 99, 199)], "C3", ("W4", 199, 4)),
    (995, 144, 199, 5, 3, [(3, 99, 199)], "C3", ("W16", 199, 16)),
]

# Expected Table 2 counts: test -> (applicable, excluded, only)
TABLE2_COUNTS = {
    "C1": (113, 113, 105),
    "C2": (2358, 0, 0),
    "C3": (637, 114, 106),
    "C4": (803, 5, 3),
    "C5": (1235, 6, 4),
}

# Expected Table 3 counts: K -> (open_pairs, c1_c5_union, c4_c5_union, not_excluded)
TABLE3_WEIGHTS = {
    36: (375, 49, 0, 326),
    100: (324, 19, 0, 305),
    144: (305, 61, 4, 244),
    196: (317, 25, 2, 292),
    225: (274, 50, 3, 224),
    324: (253, 24, 2, 229),
}

# Expected Table 5 density counts: bin -> (open, applicable, excluded)
TABLE5_DENSITY = [
    ("<=0.50", 2222, 1519, 0),
    ("(0.50,0.75]", 275, 189, 0),
    ("(0.75,0.90]", 88, 57, 2),
    ("(0.90,0.95]", 21, 12, 3),
    ("(0.95,1.00]", 16, 14, 6),
]

# ---------------------------------------------------------------------------
# 2. Independent number-theoretic primitives (Sections 2-4)
# ---------------------------------------------------------------------------


@lru_cache(maxsize=None)
def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


@lru_cache(maxsize=None)
def factorize(n: int) -> tuple:
    """Return tuple of (prime, exponent) pairs for n >= 1."""
    res = []
    d = 2
    tmp = n
    while d * d <= tmp:
        if tmp % d == 0:
            a = 0
            while tmp % d == 0:
                tmp //= d
                a += 1
            res.append((d, a))
        d += 1 if d == 2 else 2
    if tmp > 1:
        res.append((tmp, 1))
    return tuple(res)


@lru_cache(maxsize=None)
def all_divisors(n: int) -> tuple:
    """All positive divisors of n, sorted ascending."""
    small, large = [], []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            if d != n // d:
                large.append(n // d)
        d += 1
    return tuple(small + large[::-1])


@lru_cache(maxsize=None)
def divisors_gt1(n: int) -> tuple:
    """All divisors d of n with d > 1, sorted ascending."""
    return tuple(d for d in all_divisors(n) if d > 1)


@lru_cache(maxsize=None)
def self_conjugate_witness(p: int, d: int):
    """
    Minimal t >= 1 with p^t == -1 (mod d), if gcd(p, d) == 1 and such t exists.
    Returns None otherwise.
    """
    if d <= 1 or math.gcd(p, d) != 1:
        return None
    target = d - 1
    val = p % d
    t = 1
    while True:
        if val == target:
            return t
        if val == 1:
            return None
        val = (val * p) % d
        t += 1


def certified_divisor(h: int, d: int):
    """
    Compute certified contraction coefficient divisor D for CW(n, h^2) at
    contraction length d > 1 using Proposition 1 (Lemma 2) and Proposition 2.
    Returns (D, list of (p, t, q, factor, rule)).
    """
    if d <= 1:
        return 1, []
    D = 1
    witnesses = []
    for p, a in factorize(h):
        if math.gcd(p, d) == 1:
            t = self_conjugate_witness(p, d)
            if t is not None:
                fac = p ** a
                D *= fac
                witnesses.append((p, t, d, fac, "L2"))
        elif p == 2 and a >= 2 and d % 2 == 0 and (d // 2) > 1 and (d // 2) % 2 == 1:
            q = d // 2
            t = self_conjugate_witness(2, q)
            if t is not None:
                fac = 2 ** (a - 1)
                D *= fac
                witnesses.append((2, t, q, fac, "P2"))
    return D, witnesses


def single_prime_divisors(h: int, d: int):
    """
    Return all single-prime certified divisors D_p > 1 from Lemma 2 or Prop 2
    (used in the algorithmic restricted classical baseline).
    """
    if d <= 1:
        return []
    out = []
    for p, a in factorize(h):
        if math.gcd(p, d) == 1:
            t = self_conjugate_witness(p, d)
            if t is not None:
                out.append((p ** a, (p, t, d, "L2")))
        elif p == 2 and a >= 2 and d % 2 == 0 and (d // 2) > 1 and (d // 2) % 2 == 1:
            q = d // 2
            t = self_conjugate_witness(2, q)
            if t is not None:
                out.append((2 ** (a - 1), (2, t, q, "P2")))
    return out


# ---------------------------------------------------------------------------
# 3. Loading La Jolla v2.0 snapshot
# ---------------------------------------------------------------------------


def find_cwm_json():
    primary = (
        "./paper/external/zenodo_24170503/"
        "circulant-weighing-matrices-v2.0/"
        "dmgordo-circulant-weighing-matrices-a0b0e52/cwm.json"
    )
    secondary = (
        "./paper/external/github_circulant-weighing-matrices/"
        "repo/circulant-weighing-matrices-HEAD/cwm.json"
    )
    if os.path.isfile(primary):
        return primary, (secondary if os.path.isfile(secondary) else None)
    found = []
    for root, _, files in os.walk("./paper"):
        for f in files:
            if f == "cwm.json":
                found.append(os.path.join(root, f))
    found.sort()
    zen = [p for p in found if "zenodo" in p]
    other = [p for p in found if "zenodo" not in p]
    if zen:
        return zen[0], (other[0] if other else None)
    if found:
        return found[0], None
    return None, None


def load_catalogue(path: str):
    with open(path, "r", encoding="utf-8") as fh:
        raw = json.load(fh)
    key_re = re.compile(r"^CW\((\d+),\s*(\d+)\)$")
    entries = {}
    status_counts = {}
    outside_range = 0
    for k, v in raw.items():
        m = key_re.match(k)
        if not m:
            continue
        n = int(m.group(1))
        h = int(m.group(2))
        K = h * h
        if n <= 1000 and K <= 361:
            st = v.get("status", "")
            entries[(n, K)] = {
                "n": n,
                "h": h,
                "K": K,
                "status": st,
                "sets": v.get("sets"),
                "comment": v.get("comment", ""),
            }
            status_counts[st] = status_counts.get(st, 0) + 1
        else:
            outside_range += 1
    return entries, status_counts, outside_range


# ---------------------------------------------------------------------------
# 4. General (not necessarily proper) spectra for W4, W9, W16 and C3 oracle
# ---------------------------------------------------------------------------


def is_w4_nonexistent(n: int) -> bool:
    """General CW(n, 4) exists iff n >= 4 and (2 | n or 7 | n)."""
    return n < 4 or (n % 2 != 0 and n % 7 != 0)


def is_w9_nonexistent(n: int) -> bool:
    """General CW(n, 9) exists iff 13 | n or 24 | n."""
    return (n % 13 != 0) and (n % 24 != 0)


def build_general_existence_from_proper(entries: dict, K: int):
    """
    cwm.json classifies *proper* CW(n, K). A general (possibly improper) CW(n, K)
    exists iff some divisor d' | n admits a proper CW(d', K).
    Returns (open_count, proper_exist_set, general_nonexistent_fn).
    """
    open_cnt = 0
    proper_exist = set()
    for (n, kk), info in entries.items():
        if kk != K:
            continue
        if info["status"] == "Open":
            open_cnt += 1
        elif info["status"] in ("All", "Yes"):
            proper_exist.add(n)

    def general_nonexistent(n: int) -> bool:
        if n < K:
            return True
        return not any(d in proper_exist for d in all_divisors(n))

    return open_cnt, proper_exist, general_nonexistent


def make_c3_oracle(is_w16_nonexistent):
    """
    Independent analytical nonexistence oracle for reduced pairs (n, h)
    WITHOUT using the energy-parity theorem (C4/C5).
    Uses:
      - trivial n < K or odd n == K > 1
      - complete general spectra W4, W9, and W16
      - Arasu (1998) Theorem 4 for K = p^2 (p odd prime, n = p^b * u, gcd(p,u)=1,
        p^t == -1 (mod u), b in {1, 2})
      - recursive C1, C2, C3 (strictly decreasing h)
    """
    memo = {}

    def excluded(n: int, h: int):
        key = (n, h)
        if key in memo:
            return memo[key]
        K = h * h
        if h == 1:
            res = (False, None)
        elif n < K:
            res = (True, "n<K")
        elif n == K and n > 1 and n % 2 == 1:
            res = (True, "odd_n=K")
        elif K == 4:
            res = (True, "W4") if is_w4_nonexistent(n) else (False, None)
        elif K == 9:
            res = (True, "W9") if is_w9_nonexistent(n) else (False, None)
        elif K == 16:
            res = (True, "W16") if is_w16_nonexistent(n) else (False, None)
        else:
            res = (False, None)
            # Arasu (1998) Theorem 4 for K = p^2 (p odd prime)
            if is_prime(h) and h % 2 == 1:
                p = h
                b = 0
                u = n
                while u % p == 0:
                    u //= p
                    b += 1
                if b in (1, 2) and u > 1:
                    t = self_conjugate_witness(p, u)
                    if t is not None:
                        res = (True, f"Arasu4:{p}^{t}({u})")
            if not res[0]:
                # Recursive C1, C2, C3 (no C4/C5)
                for d in divisors_gt1(n):
                    m = n // d
                    D, _ = certified_divisor(h, d)
                    if D <= 1:
                        continue
                    if D > m:
                        res = (True, f"M:d={d},D={D}")
                        break
                    if K > d * D * D * ((m // D) ** 2):
                        res = (True, f"C2:d={d},D={D}")
                        break
                    if D <= m < 2 * D:
                        sub_ex, sub_why = excluded(d, h // D)
                        if sub_ex:
                            res = (True, f"R:({d},{K // (D * D)})->{sub_why}")
                            break
        memo[key] = res
        return res

    return excluded


def make_single_prime_baseline(is_w16_nonexistent):
    """
    Algorithmic component of the restricted classical baseline (Section 6.1):
    single-prime C1/C2/C3 contractions + general W4/W9/W16 + Arasu Theorem 4 +
    Arasu-Nabavi (2011) explicit pairs (154,36), (170,64) + recursive
    single-prime reductions. (Does NOT include unattached external lookup
    tables such as Millar Table 3.1 or AGZ 2021 explicit tables.)
    """
    memo = {}
    explicit_no = {(154, 6), (170, 8)}

    def excluded(n: int, h: int):
        key = (n, h)
        if key in memo:
            return memo[key]
        K = h * h
        if h == 1:
            res = (False, None)
        elif key in explicit_no:
            res = (True, "ArasuNabavi")
        elif n < K:
            res = (True, "n<K")
        elif n == K and n > 1 and n % 2 == 1:
            res = (True, "odd_n=K")
        elif K == 4:
            res = (True, "W4") if is_w4_nonexistent(n) else (False, None)
        elif K == 9:
            res = (True, "W9") if is_w9_nonexistent(n) else (False, None)
        elif K == 16:
            res = (True, "W16") if is_w16_nonexistent(n) else (False, None)
        else:
            res = (False, None)
            if is_prime(h) and h % 2 == 1:
                p = h
                b = 0
                u = n
                while u % p == 0:
                    u //= p
                    b += 1
                if b in (1, 2) and u > 1:
                    t = self_conjugate_witness(p, u)
                    if t is not None:
                        res = (True, f"Arasu4:{p}^{t}({u})")
            if not res[0]:
                for d in divisors_gt1(n):
                    m = n // d
                    for D, w in single_prime_divisors(h, d):
                        if D > m:
                            res = (True, f"SP-C1:d={d},D={D},{w}")
                            break
                        if K > d * D * D * ((m // D) ** 2):
                            res = (True, f"SP-C2:d={d},D={D},{w}")
                            break
                        if D <= m < 2 * D:
                            sub_ex, sub_why = excluded(d, h // D)
                            if sub_ex:
                                res = (True, f"SP-C3:d={d},D={D}->({d},{K // (D * D)}):{sub_why}")
                                break
                    if res[0]:
                        break
        memo[key] = res
        return res

    return excluded


# ---------------------------------------------------------------------------
# 5. Screening function for C1-C5 (Table 1)
# ---------------------------------------------------------------------------


def screen_pair(n: int, h: int, c3_oracle):
    """
    Evaluate all five analytical tests C1-C5 over all divisors d > 1 of n
    with nontrivial certified divisor D > 1.
    """
    K = h * h
    z = n - K
    applicable = {t: False for t in ("C1", "C2", "C3", "C4", "C5")}
    excluded = {t: False for t in ("C1", "C2", "C3", "C4", "C5")}
    certs = {t: [] for t in ("C1", "C2", "C3", "C4", "C5")}

    for d in divisors_gt1(n):
        m = n // d
        D, wits = certified_divisor(h, d)
        if D <= 1:
            continue

        # C1: Magnitude (D > m)
        if D > m:
            applicable["C1"] = True
            excluded["C1"] = True
            certs["C1"].append((d, m, D, wits))

        # C2: Energy (D <= m, K > d * D^2 * floor(m/D)^2)
        if D <= m:
            applicable["C2"] = True
            if K > d * D * D * ((m // D) ** 2):
                excluded["C2"] = True
                certs["C2"].append((d, m, D, wits))

        # C3: Reduction (D <= m < 2*D, no general CW(d, K/D^2))
        if D <= m < 2 * D:
            applicable["C3"] = True
            sub_ex, sub_why = c3_oracle(d, h // D)
            if sub_ex:
                excluded["C3"] = True
                certs["C3"].append((d, m, D, wits, sub_why))

        # C4: Even-divisor parity (m odd, D even, n - K < d)
        if m % 2 == 1 and D % 2 == 0:
            applicable["C4"] = True
            if z < d:
                excluded["C4"] = True
                certs["C4"].append((d, m, D, z, d, wits))

        # C5: Odd-divisor energy-parity (m odd, D odd, n - K < max(0, d - floor(K/D^2)))
        if m % 2 == 1 and D % 2 == 1:
            applicable["C5"] = True
            L = max(0, d - (K // (D * D)))
            if z < L:
                excluded["C5"] = True
                certs["C5"].append((d, m, D, z, L, wits))

    return applicable, excluded, certs


# ---------------------------------------------------------------------------
# 6. Independent certificate verifiers (Table 4 and Appendix A Table 6)
# ---------------------------------------------------------------------------


def verify_witness_product(h: int, d: int, claimed_D: int, witnesses: list):
    """
    Verify each witness (p, t, q) directly by modular exponentiation and check
    that the certified divisor implied by the witnesses equals claimed_D.
    """
    h_fac = dict(factorize(h))
    seen_primes = set()
    prod_D = 1
    for p, t, q in witnesses:
        if not is_prime(p) or p not in h_fac or p in seen_primes:
            return False, f"invalid/duplicate prime {p} for h={h}"
        if t < 1 or q <= 1 or math.gcd(p, q) != 1:
            return False, f"invalid witness params {(p, t, q)}"
        if pow(p, t, q) != q - 1:
            return False, f"congruence {p}^{t} != -1 (mod {q})"
        a = h_fac[p]
        if q == d:
            prod_D *= p ** a
        elif p == 2 and a >= 2 and d == 2 * q and q > 1 and q % 2 == 1:
            prod_D *= 2 ** (a - 1)
        else:
            return False, f"witness {(p, t, q)} does not match d={d} under L2 or P2"
        seen_primes.add(p)
    if prod_D != claimed_D or prod_D <= 1:
        return False, f"computed D={prod_D} != claimed D={claimed_D}"
    return True, "ok"


def verify_appendix_cert(cert, is_w16_nonexistent):
    """Independently verify one certificate row from Appendix A (Table 6)."""
    n, K, d, m, D, wits, kind, detail = cert
    h = math.isqrt(K)
    if h * h != K or n <= 0 or d <= 1 or m <= 0 or d * m != n:
        return False, "bad dimensions"
    ok, msg = verify_witness_product(h, d, D, wits)
    if not ok:
        return False, msg

    z = n - K
    if kind == "C1":
        if not (D > m):
            return False, f"C1 fails: D={D} <= m={m}"
        return True, "ok"
    if kind == "C4":
        z_claim, L_claim = detail
        if not (m % 2 == 1 and D % 2 == 0):
            return False, f"C4 parity preconditions fail: m={m}, D={D}"
        if z != z_claim or d != L_claim or not (z < d):
            return False, f"C4 bound mismatch: z={z}({z_claim}), L={d}({L_claim})"
        return True, "ok"
    if kind == "C5":
        z_claim, L_claim = detail
        if not (m % 2 == 1 and D % 2 == 1):
            return False, f"C5 parity preconditions fail: m={m}, D={D}"
        L = max(0, d - (K // (D * D)))
        if z != z_claim or L != L_claim or not (z < L):
            return False, f"C5 bound mismatch: z={z}({z_claim}), L={L}({L_claim})"
        return True, "ok"
    if kind == "C3":
        if not (D <= m < 2 * D):
            return False, f"C3 reduction range fails: D={D}, m={m}"
        if K % (D * D) != 0:
            return False, "D^2 does not divide K"
        K_red = K // (D * D)
        h_red = h // D
        tag = detail[0]
        if tag == "W4":
            _, d_c, K_c = detail
            if d_c != d or K_c != K_red or K_red != 4 or not is_w4_nonexistent(d):
                return False, f"C3 W4 fails for ({d}, {K_red})"
            return True, "ok"
        if tag == "W9":
            _, d_c, K_c = detail
            if d_c != d or K_c != K_red or K_red != 9 or not is_w9_nonexistent(d):
                return False, f"C3 W9 fails for ({d}, {K_red})"
            return True, "ok"
        if tag == "W16":
            _, d_c, K_c = detail
            if d_c != d or K_c != K_red or K_red != 16 or not is_w16_nonexistent(d):
                return False, f"C3 W16 fails for ({d}, {K_red}) (general CW({d}, 16) exists)"
            return True, "ok"
        if tag == "A_prime":
            _, d_c, K_c, p2, t2, q2 = detail
            if d_c != d or K_c != K_red:
                return False, "C3 A_prime reduced pair mismatch"
            if not (is_prime(p2) and p2 % 2 == 1 and K_red == p2 * p2):
                return False, "C3 A_prime requires odd prime p2 with K_red=p2^2"
            u = d
            b = 0
            while u % p2 == 0:
                u //= p2
                b += 1
            if u != q2 or b not in (1, 2) or math.gcd(p2, q2) != 1 or pow(p2, t2, q2) != q2 - 1:
                return False, f"C3 A_prime witness fails for ({d}, {K_red})"
            return True, "ok"
        if tag == "A_red":
            _, d_c, K_c, d2, K2, code2 = detail
            if d_c != d or K_c != K_red:
                return False, "C3 A_red reduced pair mismatch"
            if d % d2 != 0:
                return False, "d2 does not divide d"
            m2 = d // d2
            D2, _ = certified_divisor(h_red, d2)
            if not (D2 <= m2 < 2 * D2) or K_red // (D2 * D2) != K2:
                return False, "C3 A_red second reduction fails"
            if code2 == "W9" and K2 == 9 and is_w9_nonexistent(d2):
                return True, "ok"
            return False, "C3 A_red terminal obstruction fails"
        if tag == "M":
            _, d_c, K_c, d2, D2, p2, t2, q2 = detail
            if d_c != d or K_c != K_red:
                return False, "C3 M reduced pair mismatch"
            if d % d2 != 0:
                return False, "d2 does not divide d"
            m2 = d // d2
            ok2, msg2 = verify_witness_product(h_red, d2, D2, [(p2, t2, q2)])
            if not ok2 or not (D2 > m2):
                return False, f"C3 M sub-obstruction fails: {msg2}, D2={D2}, m2={m2}"
            return True, "ok"
        return False, f"unknown C3 tag {tag}"
    return False, f"unknown kind {kind}"


def verify_table4_row(row):
    """Independently verify one row of Table 4 (all 11 energy-parity exclusions)."""
    n, K, d, m, D, z_c, L_c, _star, wits = row
    h = math.isqrt(K)
    if h * h != K or d * m != n or m % 2 != 1:
        return False, "invalid parity dimensions"
    ok, msg = verify_witness_product(h, d, D, wits)
    if not ok:
        return False, msg
    z = n - K
    L = d if D % 2 == 0 else max(0, d - (K // (D * D)))
    if z != z_c or L != L_c or not (z < L):
        return False, f"bound mismatch: z={z}({z_c}), L={L}({L_c})"
    return True, "ok"


# ---------------------------------------------------------------------------
# 7. Direct verification of Theorem 1 on actual stored [P, N] sequences
# ---------------------------------------------------------------------------


def verify_stored_sequences(entries: dict):
    """
    For every stored [P, N] generating sequence in cwm.json:
      - check disjointness and |P|+|N| = K
      - for every divisor d > 1 with certified D > 1, directly form the
        integer contraction c_j and verify:
          (i)   sum c_j^2 == K (Lemma 1)
          (ii)  D | c_j for every j (Propositions 1 & 2)
          (iii) when m is odd, n - K >= L (Theorem 1)
    """
    seq_checked = 0
    contractions_checked = 0
    violations = 0
    for (n, K), info in entries.items():
        sets_list = info.get("sets")
        if not sets_list:
            continue
        h = info["h"]
        rep = sets_list[0]
        if not (isinstance(rep, list) and len(rep) == 2):
            continue
        P_set, N_set = rep
        if len(P_set) + len(N_set) != K or set(P_set) & set(N_set):
            violations += 1
            continue
        seq = [0] * n
        for idx in P_set:
            seq[idx % n] += 1
        for idx in N_set:
            seq[idx % n] -= 1
        seq_checked += 1
        for d in divisors_gt1(n):
            m = n // d
            D, _ = certified_divisor(h, d)
            if D <= 1:
                continue
            contractions_checked += 1
            c = [0] * d
            for idx, val in enumerate(seq):
                if val:
                    c[idx % d] += val
            if sum(x * x for x in c) != K:
                violations += 1
            if any(x % D != 0 for x in c):
                violations += 1
            if m % 2 == 1:
                L = d if D % 2 == 0 else max(0, d - (K // (D * D)))
                if (n - K) < L:
                    violations += 1
    return seq_checked, contractions_checked, violations


# ---------------------------------------------------------------------------
# 8. Main driver
# ---------------------------------------------------------------------------


def main():
    primary_path, secondary_path = find_cwm_json()
    if primary_path is None:
        print("ERROR: cwm.json not found under ./paper")
        out = {
            "result": "FAILS",
            "checked": "failed to locate attached cwm.json",
            "not_checked": "everything",
            "control": "ACCEPTED",
            "numbers": "cwm.json missing",
        }
        print(json.dumps(out))
        return

    print(f"Using Zenodo v2.0 catalogue: {primary_path}")
    entries, status_counts, outside = load_catalogue(primary_path)
    total_pairs = len(entries)
    open_pairs = sorted(k for k, v in entries.items() if v["status"] == "Open")
    open_even = sum(1 for n, _ in open_pairs if n % 2 == 0)
    open_odd = sum(1 for n, _ in open_pairs if n % 2 == 1)
    known_exist_pairs = sorted(k for k, v in entries.items() if v["status"] in ("All", "Yes"))

    print(
        f"Catalogue census (n<=1000, K<=361): total={total_pairs}, "
        f"statuses={status_counts}, outside={outside}"
    )
    print(f"Open pairs: {len(open_pairs)} (even={open_even}, odd={open_odd})")

    if secondary_path:
        sec_entries, sec_statuses, _ = load_catalogue(secondary_path)
        print(
            f"Secondary (GitHub HEAD) census for comparison: "
            f"total={len(sec_entries)}, statuses={sec_statuses}"
        )

    # Derive general (not necessarily proper) CW existence for weights 4, 9, 16
    # from the complete proper spectra in cwm.json, and cross-check W4 and W9
    # against their exact closed-form theorems for all 1 <= n <= 1000.
    w4_open, _, w4_gen_no = build_general_existence_from_proper(entries, 4)
    w9_open, _, w9_gen_no = build_general_existence_from_proper(entries, 9)
    w16_open, _, is_w16_nonexistent = build_general_existence_from_proper(entries, 16)

    w4_mismatches = sum(
        1 for n in range(1, 1001) if w4_gen_no(n) != is_w4_nonexistent(n)
    )
    w9_mismatches = sum(
        1 for n in range(1, 1001) if w9_gen_no(n) != is_w9_nonexistent(n)
    )
    print(
        f"General-CW spectra cross-check (1<=n<=1000): "
        f"W4_open={w4_open}, W4_mismatches={w4_mismatches}; "
        f"W9_open={w9_open}, W9_mismatches={w9_mismatches}; "
        f"W16_open={w16_open}"
    )

    # Run independent C1-C5 screen on all 2,622 Open pairs
    c3_oracle = make_c3_oracle(is_w16_nonexistent)
    app_counts = {t: 0 for t in ("C1", "C2", "C3", "C4", "C5")}
    exc_sets = {t: set() for t in ("C1", "C2", "C3", "C4", "C5")}
    pair_results = {}

    for n, K in open_pairs:
        h = math.isqrt(K)
        app, exc, certs = screen_pair(n, h, c3_oracle)
        for t in ("C1", "C2", "C3", "C4", "C5"):
            if app[t]:
                app_counts[t] += 1
            if exc[t]:
                exc_sets[t].add((n, K))
        pair_results[(n, K)] = (app, exc, certs)

    union_c1_c5 = set().union(*exc_sets.values())
    union_c4_c5 = exc_sets["C4"] | exc_sets["C5"]
    exc_even = sum(1 for n, _ in union_c1_c5 if n % 2 == 0)
    exc_odd = sum(1 for n, _ in union_c1_c5 if n % 2 == 1)
    parity_even = sum(1 for n, _ in union_c4_c5 if n % 2 == 0)
    parity_odd = sum(1 for n, _ in union_c4_c5 if n % 2 == 1)

    only_counts = {}
    for t in ("C1", "C2", "C3", "C4", "C5"):
        others = set().union(
            *(exc_sets[u] for u in ("C1", "C2", "C3", "C4", "C5") if u != t)
        )
        only_counts[t] = len(exc_sets[t] - others)

    print(
        f"Independent C1-C5 exclusions: {len(union_c1_c5)} "
        f"(even={exc_even}, odd={exc_odd})"
    )
    print(
        f"Direct energy-parity (C4|C5) exclusions: {len(union_c4_c5)} "
        f"(even={parity_even}, odd={parity_odd}, "
        f"C4={len(exc_sets['C4'])}, C5={len(exc_sets['C5'])})"
    )
    table2_ok = True
    for t in ("C1", "C2", "C3", "C4", "C5"):
        exp_a, exp_e, exp_o = TABLE2_COUNTS[t]
        got = (app_counts[t], len(exc_sets[t]), only_counts[t])
        if got != (exp_a, exp_e, exp_o):
            table2_ok = False
        print(
            f"  {t}: app={got[0]} [{exp_a}], exc={got[1]} [{exp_e}], "
            f"only={got[2]} [{exp_o}]"
        )
    print(f"Table 2 exact match: {table2_ok}")

    # Table 3 weight breakdown
    weights_in_open = sorted({K for _, K in open_pairs})
    table3_ok = True
    other_weights_open = 0
    other_weights_exc = 0
    for K in weights_in_open:
        op_k = sum(1 for _, kk in open_pairs if kk == K)
        ex_k = sum(1 for _, kk in union_c1_c5 if kk == K)
        ep_k = sum(1 for _, kk in union_c4_c5 if kk == K)
        ne_k = op_k - ex_k
        if K in TABLE3_WEIGHTS:
            if (op_k, ex_k, ep_k, ne_k) != TABLE3_WEIGHTS[K]:
                table3_ok = False
                print(
                    f"  Table 3 mismatch at K={K}: got {(op_k, ex_k, ep_k, ne_k)} "
                    f"vs {TABLE3_WEIGHTS[K]}"
                )
        else:
            other_weights_open += op_k
            other_weights_exc += ex_k
    if other_weights_open != 774 or other_weights_exc != 0:
        table3_ok = False
    print(
        f"Table 3 weight breakdown exact match: {table3_ok} "
        f"(other {len(weights_in_open) - len(TABLE3_WEIGHTS)} weights: "
        f"open={other_weights_open}, exc={other_weights_exc})"
    )

    # Table 5 density breakdown (exact rational comparisons)
    def density_bin(n, K):
        if 2 * K <= n:
            return "<=0.50"
        if 4 * K <= 3 * n:
            return "(0.50,0.75]"
        if 10 * K <= 9 * n:
            return "(0.75,0.90]"
        if 20 * K <= 19 * n:
            return "(0.90,0.95]"
        return "(0.95,1.00]"

    bins_open = {b: 0 for b, _, _, _ in TABLE5_DENSITY}
    bins_app = {b: 0 for b, _, _, _ in TABLE5_DENSITY}
    bins_exc = {b: 0 for b, _, _, _ in TABLE5_DENSITY}
    for n, K in open_pairs:
        b = density_bin(n, K)
        bins_open[b] += 1
        app, exc, _ = pair_results[(n, K)]
        if app["C4"] or app["C5"]:
            bins_app[b] += 1
        if exc["C4"] or exc["C5"]:
            bins_exc[b] += 1
    table5_ok = True
    print("Table 5 density bins:")
    for b, exp_o, exp_a, exp_e in TABLE5_DENSITY:
        got = (bins_open[b], bins_app[b], bins_exc[b])
        if got != (exp_o, exp_a, exp_e):
            table5_ok = False
        print(
            f"  {b:12s}: open={got[0]}[{exp_o}], app={got[1]}[{exp_a}], "
            f"exc={got[2]}[{exp_e}]"
        )
    print(f"Table 5 exact match: {table5_ok}")

    # Verify Table 4 (all 11 energy-parity exclusions)
    table4_failures = []
    for row in TABLE4_PARITY:
        ok, msg = verify_table4_row(row)
        if not ok:
            table4_failures.append((row[:2], msg))
    table4_pairs = {(r[0], r[1]) for r in TABLE4_PARITY}
    table4_set_match = table4_pairs == union_c4_c5
    print(
        f"Table 4 verification: {len(TABLE4_PARITY) - len(table4_failures)}/"
        f"{len(TABLE4_PARITY)} valid, exact set match={table4_set_match}"
    )

    # Verify Appendix A (all 228 certificates)
    appendix_failures = []
    appendix_pairs = set()
    for idx, cert in enumerate(APPENDIX_CERTS, 1):
        pair = (cert[0], cert[1])
        appendix_pairs.add(pair)
        if entries.get(pair, {}).get("status") != "Open":
            appendix_failures.append((idx, pair, "not Open in cwm.json"))
            continue
        ok, msg = verify_appendix_cert(cert, is_w16_nonexistent)
        if not ok:
            appendix_failures.append((idx, pair, msg))
    appendix_set_match = appendix_pairs == union_c1_c5
    print(
        f"Appendix A verification: {len(APPENDIX_CERTS) - len(appendix_failures)}/"
        f"{len(APPENDIX_CERTS)} valid, unique={len(appendix_pairs)}, "
        f"exact set match with independent screen={appendix_set_match}"
    )
    if appendix_failures:
        print("  Appendix failures (first 5):", appendix_failures[:5])
    if not appendix_set_match:
        print("  In screen only:", sorted(union_c1_c5 - appendix_pairs))
        print("  In Appendix only:", sorted(appendix_pairs - union_c1_c5))

    # Known-pair zero-false-exclusion check
    false_exclusions = []
    for n, K in known_exist_pairs:
        h = math.isqrt(K)
        _, exc, _ = screen_pair(n, h, c3_oracle)
        if any(exc.values()):
            false_exclusions.append((n, K, [t for t, v in exc.items() if v]))
    print(
        f"Known existing pairs (All+Yes={len(known_exist_pairs)}): "
        f"false exclusions={len(false_exclusions)}"
    )

    # Direct verification of stored [P, N] generating sequences in cwm.json
    seq_checked, contr_checked, seq_violations = verify_stored_sequences(entries)
    print(
        f"Stored [P,N] sequences checked: {seq_checked} matrices, "
        f"{contr_checked} contractions, violations={seq_violations}"
    )

    # Algorithmic restricted classical baseline on the 11 energy-parity pairs
    sp_baseline = make_single_prime_baseline(is_w16_nonexistent)
    sp_excluded_of_11 = []
    sp_not_excluded_of_11 = []
    for row in TABLE4_PARITY:
        n, K = row[0], row[1]
        h = math.isqrt(K)
        ex, why = sp_baseline(n, h)
        if ex:
            sp_excluded_of_11.append((n, K, why))
        else:
            sp_not_excluded_of_11.append((n, K))
    starred_pairs = sorted((r[0], r[1]) for r in TABLE4_PARITY if r[7])
    unmarked_pairs = sorted((r[0], r[1]) for r in TABLE4_PARITY if not r[7])
    baseline_split_ok = (
        sorted((n, K) for n, K, _ in sp_excluded_of_11) == unmarked_pairs
        and sorted(sp_not_excluded_of_11) == starred_pairs
    )
    print(
        f"Algorithmic single-prime baseline on 11 energy-parity pairs: "
        f"excluded={len(sp_excluded_of_11)} (expected 4), "
        f"not_excluded={len(sp_not_excluded_of_11)} (expected 7), "
        f"exact_match={baseline_split_ok}"
    )

    # -----------------------------------------------------------------------
    # 9. NEGATIVE CONTROLS (all must be REJECTED by the exact same checkers)
    # -----------------------------------------------------------------------
    neg_results = []

    # Control 1: Corrupted witness exponent in Table 4 cert (155, 144): 3^15 -> 3^14 (mod 31)
    corrupt_t4 = (155, 144, 31, 5, 3, 11, 15, True, [(3, 14, 31)])
    ok1, msg1 = verify_table4_row(corrupt_t4)
    neg_results.append(("corrupted_witness_exponent_table4", not ok1, msg1))

    # Control 2: Shifted n in Appendix A cert (154, 144) -> (176, 144), d=22, m=8 (even m, z=32 >= 22)
    corrupt_app = (176, 144, 22, 8, 2, [(2, 5, 11)], "C4", (32, 22))
    ok2, msg2 = verify_appendix_cert(corrupt_app, is_w16_nonexistent)
    neg_results.append(("shifted_n_even_multiplicity_appendix", not ok2, msg2))

    # Control 3: Shifted weight (154, 144) -> (154, 100): C5 is applicable (d=14, m=11, D=5, L=10 <= z=54)
    # and no C1-C5 exclusion holds -> screen_pair must NOT exclude it.
    app_s3, exc_s3, _ = screen_pair(154, 10, c3_oracle)
    neg_results.append(
        (
            "shifted_weight_154_100_not_excluded",
            app_s3["C5"] and not any(exc_s3.values()),
            f"app_C5={app_s3['C5']}, exc={exc_s3}",
        )
    )

    # Control 4: Shifted order (155, 144) -> (160, 144): no divisor gives an exclusion -> must NOT be excluded.
    _, exc_s4, _ = screen_pair(160, 12, c3_oracle)
    neg_results.append(
        ("shifted_order_160_144_not_excluded", not any(exc_s4.values()), str(exc_s4))
    )

    # Control 5: Known existing matrix CW(31, 16) passed to screen_pair -> must NOT be excluded.
    _, exc_s5, _ = screen_pair(31, 4, c3_oracle)
    neg_results.append(
        ("known_existing_CW_31_16_not_excluded", not any(exc_s5.values()), str(exc_s5))
    )

    # Control 6: Corrupted C3 certificate falsely claiming CW(22, 4) does not exist under W4.
    corrupt_w4 = (198, 196, 22, 9, 7, [(7, 5, 22)], "C3", ("W4", 22, 4))
    ok6, msg6 = verify_appendix_cert(corrupt_w4, is_w16_nonexistent)
    neg_results.append(("false_W4_exclusion_CW_22_4", not ok6, msg6))

    # Control 7: Corrupted C3 certificate falsely claiming CW(62, 16) does not exist under W16
    # (proper CW(62, 16) is "No" in cwm.json, but improper CW(62, 16) exists via CW(31, 16)).
    corrupt_w16 = (310, 144, 62, 5, 3, [(3, 15, 62)], "C3", ("W16", 62, 16))
    ok7, msg7 = verify_appendix_cert(corrupt_w16, is_w16_nonexistent)
    neg_results.append(("false_W16_exclusion_improper_CW_62_16", not ok7, msg7))

    all_controls_rejected = all(rejected for _, rejected, _ in neg_results)
    control_str = "REJECTED" if all_controls_rejected else "ACCEPTED"
    print(f"Negative controls ({control_str}):")
    for name, rej, detail in neg_results:
        print(f"  {name}: rejected={rej} ({detail})")

    # -----------------------------------------------------------------------
    # 10. Final verdict
    # -----------------------------------------------------------------------
    census_ok = (
        total_pairs == 15538
        and len(open_pairs) == 2622
        and open_even == 1617
        and open_odd == 1005
        and status_counts.get("All") == 521
        and status_counts.get("Yes") == 271
        and status_counts.get("No") == 12124
    )
    core_screen_ok = (
        w4_open == 0
        and w9_open == 0
        and w16_open == 0
        and w4_mismatches == 0
        and w9_mismatches == 0
        and len(union_c1_c5) == 228
        and exc_even == 71
        and exc_odd == 157
        and len(union_c4_c5) == 11
        and parity_even == 5
        and parity_odd == 6
        and table2_ok
        and table3_ok
        and table5_ok
        and len(table4_failures) == 0
        and table4_set_match
        and len(APPENDIX_CERTS) == 228
        and len(appendix_failures) == 0
        and appendix_set_match
        and len(false_exclusions) == 0
        and seq_violations == 0
        and baseline_split_ok
    )

    if not (census_ok and core_screen_ok and all_controls_rejected):
        result = "FAILS"
    else:
        # All computable parts of the claim hold exactly; marked PART solely
        # because unattached external lookup tables in the restricted classical
        # baseline cannot be checked from ./paper.
        result = "PART"

    summary = {
        "result": result,
        "checked": (
            "La Jolla v2.0 census (n<=1000, K<=361); general-CW spectra W4/W9/W16 from complete "
            "proper spectra in cwm.json; independent C1-C5 screen on all 2,622 Open pairs; "
            "exact match with Tables 2, 3, 4, and 5; independent verification and exact set "
            "equality of all 228 Appendix A certificates; zero false exclusions on all 792 "
            "All/Yes pairs and direct contraction/Theorem 1 checks on stored [P,N] sequences; "
            "algorithmic single-prime baseline split (4 vs 7) on the 11 energy-parity pairs; "
            "7 negative controls"
        ),
        "not_checked": (
            "External literature lookup tables cited in the restricted classical baseline "
            "(Millar Table 3.1, explicit cases in Arasu 1998, and explicit results in "
            "Arasu-Gordon-Zhang 2021) are not attached in ./paper"
        ),
        "control": control_str,
        "numbers": (
            f"total={total_pairs}, open={len(open_pairs)} (even={open_even}, odd={open_odd}), "
            f"excluded_C1_C5={len(union_c1_c5)} (even={exc_even}, odd={exc_odd}), "
            f"excluded_C4_C5={len(union_c4_c5)} (C4={len(exc_sets['C4'])}, C5={len(exc_sets['C5'])}), "
            f"table2_ok={table2_ok}, table3_ok={table3_ok}, table5_ok={table5_ok}, "
            f"table4_valid={len(TABLE4_PARITY) - len(table4_failures)}/11, "
            f"appendix_valid={len(APPENDIX_CERTS) - len(appendix_failures)}/228, "
            f"appendix_set_match={appendix_set_match}, "
            f"known_false_exc={len(false_exclusions)}/{len(known_exist_pairs)}, "
            f"alg_baseline_beyond_on_11={len(sp_not_excluded_of_11)}/11"
        ),
    }
    print(json.dumps(summary, ensure_ascii=False))


if __name__ == "__main__":
    main()
