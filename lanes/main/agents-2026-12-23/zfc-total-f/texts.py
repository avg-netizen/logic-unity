#!/usr/bin/env python3
"""Page texts of zfc-total-f. texts.py: checks that each old text occurs exactly once; --show; --apply writes the pages, for the main thread only. LOGTEXT: paragraph for LOG.md."""
import pathlib, sys
R = pathlib.Path(__file__).resolve().parents[4]
OT, MO = 'lanes/main/OPEN-TARGETS.md', 'lanes/main/cross-root/MODULES.md'
N = 'N:zfc-total-f'
T = {}
T['targets'] = [
(OT, "One single tape with a rank at least that large: not decided (N:zfc-one-tape); the encoding used here cannot give one [hand], because it never adds matrix rows.",
     f"One single tape with a rank at least that large: not decided (N:zfc-one-tape); the encoding used here cannot give one [hand], because it never adds matrix rows. The statement on long rows that was to exclude a wider method is false; a weaker one, a bound for the number of tops at one bottom, is open ({N}, section 4). **Qi's f ({N}):** Z₂ with all true Π⁰₁ sentences does not prove that f is total [Lean, checked in the sandbox on the T14 together with the outside theorems on formal proofs, which are built by us; everything on f and on matrices is in our library, `QiForm.no_certificate_pair`]."),
]
T['modules'] = [
(MO, "`MatrixTapeCore.rankWitness_lt_core` *(N:zfc-lower-lean)*",
     f"`MatrixTapeCore.rankWitness_lt_core` *(N:zfc-lower-lean)*\n- **`MatrixValue, QiControl, QiUnprovable, BoundedForm, QiForm`** (ours) Qi's f on matrices is monotone in the argument, under prefixes and under covers; it bounds the length of paths of expansions with growing indices; so no Bashicu matrix controls the search for bounds of f. \"f is total\" as a sentence ∀e ∀m ∃w Q with Q bounded. `MatrixTape.Value.le_cover`, `MatrixTape.walk_le`, `BoundedForm.sg_of_partrec`, `QiForm.exists_form`, `QiForm.no_certificate_pair` *({N})*"),
]
LOGTEXT = f"""**zfc-total-f** (25 December 2026, Claude, Opus 5.6; components 4, 8) [Lean, no second reader; the final theorem outside our library]. Z₂ with all true sentences ∀z p(z), p bounded, does not prove that Qi's f is total: this holds for every bounded Q(e,m,w) that implies a value f(T,m) ≤ w for the tape T with code e and m > 0, and there is such a Q for which ∀e ∀m ∃w Q is true if and only if f is total (`total_not_provable`, `main`, checked in the sandbox on the T14). From outside come the calculus and Z₂ (Goucher, z2_eq_bm4) and the way from a proof to a certificate by a matrix (hzyhhzy, laver-table-results, `first-row-unprovability`); both built by us, proofs not read. New here with own proofs: no good matrix has an infinite path of calls (`callsEnd`), f is monotone under covers, and f bounds the length of paths of expansions (`MatrixValue`, `QiControl`, `QiUnprovable`, `BoundedForm`, `QiForm`). Also: statement (d) of N:zfc-one-tape is false (a tape with 7 rows, by computation); no lower bound for the rank of a single tape was found."""
if __name__ == '__main__':
    a = sys.argv[1:]; ap, sh = '--apply' in a, '--show' in a; ks = [x for x in a if not x.startswith('--')] or list(T)
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
            if sh: print(f'--- {k} {f}\n- {o}\n+ {n}\n')
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
