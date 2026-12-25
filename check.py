#!/usr/bin/env python3
"""Counts everything on the page again from data/. Standard library only.    python3 check.py [--spoil]
--spoil turns one verdict round first: then the check must fail."""
import collections, json, math, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); read = lambda name: [json.loads(l) for l in open(os.path.join(HERE, 'data', name), encoding='utf-8')]


def interval(k, n, a=.05):
    """exact 95 % interval of Clopper and Pearson, by bisection"""
    tail = lambda p, lo, hi: sum(math.comb(n, i) * p**i * (1 - p)**(n - i) for i in range(lo, hi + 1))

    def root(small):
        lo, hi = 0., 1.
        for _ in range(60): m = (lo + hi) / 2; lo, hi = (m, hi) if small(m) else (lo, m)
        return lo
    return 0. if k == 0 else root(lambda p: tail(p, k, n) < a / 2), 1. if k == n else root(lambda p: tail(p, 0, k) > a / 2)


Z, X, page, bad = read('papers.jsonl'), read('planted.jsonl'), open(os.path.join(HERE, 'README.md'), encoding='utf-8').read(), []
if '--spoil' in sys.argv: Z[20]['verdict'] = 'in part' if Z[20]['verdict'] == 'confirmed' else 'confirmed'
def on_the_page(text):
    print('   ' if text in page else 'NOT ON THE PAGE', text)
    if text not in page: bad.append(text)
share = lambda k, n: '{:.0f} % ({:.0f} to {:.0f})'.format(100 * k / n, *(100 * x for x in interval(k, n)))
c = collections.Counter(z['verdict'] for z in Z); before = collections.Counter(z['before_the_third_pass'] for z in Z); full = c['confirmed']; caught = sum(x['caught'] for x in X)
if [z['no'] for z in Z] != list(range(1, 101)) or len({z['paper'] for z in Z}) != 100: bad.append('not a hundred different papers')
for name, verdict in (('confirmed in full by a new program', 'confirmed'), ('confirmed in part', 'in part'), ('could not be checked', 'could not be checked')): on_the_page(f'| {name} | {c[verdict]} | {share(c[verdict], 100)} |')
on_the_page(f"| **does not hold** | **{c['does not hold']}** | {share(c['does not hold'], 100)} |"); on_the_page(f'It caught {caught} of {len(X)}.')
on_the_page(f'most likely below {math.ceil(100 * (1 - .05 ** (1 / full)) / (caught / len(X)))} %'); on_the_page(f"the number of confirmed papers from {before['confirmed']} to {full}")
flag = [z for z in Z if any('fails' in a[2] for a in z['answers'])]; on_the_page(f"The same happened with {len(flag)} of the 100 real papers (no. {', '.join(str(z['no']) for z in flag)})")
if any(not z['decided_by_claude'] for z in flag): bad.append('a paper with "fails" and no decision')
A, B = [sum(z['verdict'] == 'confirmed' for z in Z if lo <= z['no'] <= hi) for lo, hi in ((1, 20), (21, 100))]; on_the_page(f'{A} of these 20 are\nconfirmed here, and {B} of the other 80')
D, G = [collections.Counter(z['promised_files_found'][w] for z in Z) for w in ('DeepSeek V4.1 Flash', 'Gemini 4 Neon')]; on_the_page(f"DeepSeek V4.1 Flash finds everything for {D['all']} papers, a part for {D['part']} and nothing for {D['none']};\nGemini 4 Neon finds everything for {G['all']}, a part for {G['part']} and nothing for {G['none']}.")
for z in Z:
    if f"| {z['no']} | [{z['paper']}](https://hexagonmath.org/abs/{z['paper']}) |" not in page or f"| {z['verdict']} | " not in page: bad.append(f"paper {z['no']} is not in the table")
    if (z['verdict'] in ('confirmed', 'in part')) != bool(z['program']) or z['program'] and not os.path.exists(os.path.join(HERE, z['program'])): bad.append(f"paper {z['no']}: verdict without a program")
    row = next((l for l in page.splitlines() if l.startswith(f"| {z['no']} | [")), '')
    if f"| {z['verdict']} |" not in row: bad.append(f"paper {z['no']}: the page says another verdict")
print('ALL CHECKS PASSED' if not bad else 'FAILED: ' + '; '.join(bad)); sys.exit(bool(bad))
