#!/usr/bin/env python3
"""Page texts of total-f-text: general forms of the two unprovability theorems first, existence forms as corollaries. texts.py: checks that each old text occurs exactly once; --show; --apply writes the page, for the main thread only."""
import pathlib, sys
R = pathlib.Path(__file__).resolve().parents[4]
OT = 'lanes/main/OPEN-TARGETS.md'
T = [
(OT, "Z₂ with all true Σ¹₁ sentences does not derive that every valid tape has a rank, for any arithmetical formula for the calls (`main_ranks`, `sigma_not_proves`).",
     "Z₂ with all true Σ¹₁ sentences does not derive that every valid tape has a rank. Exactly: for any coding of the tapes by numbers and any arithmetical formula φ whose relation contains the calls, \"every non-empty set of numbers has a minimal element for φ\" is not derivable (`sigma_not_proves`). If φ defines exactly the calls, this sentence is true if and only if every valid tape has a rank (`calls_true`); such a φ exists (`calls_form`; corollary `main_ranks`)."),
(OT, "Z₂ with all true Π⁰₁ sentences does not prove it either [Lean,",
     "Z₂ with all true Π⁰₁ sentences does not prove it either. Exactly: for any coding of the tapes and any bounded Q such that Q(e,m,w) implies a value f(T,m) ≤ w for the tape T with code e and m > 0, the sentence ∀e ∀m ∃w Q(e,m,w) is not derivable (`total_not_provable`); for one such Q it is true if and only if f is total (`QiForm.exists_form`; corollary `main`) [Lean,"),
]
if __name__ == '__main__':
    a = sys.argv[1:]; ap, sh = '--apply' in a, '--show' in a
    S, bad = {}, 0
    for f, o, n in T:
        s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
        if c != 1: bad += 1; print('BAD', f, c, repr(o[:90]))
        else: S[f] = s.replace(o, n)
        if sh: print(f'--- {f}\n- {o}\n+ {n}\n')
    print('texts', len(T), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
