#!/usr/bin/env python3
"""Page texts of zfc-theorem-one. texts.py: checks that each old text occurs exactly once; --show; --apply writes the pages, for the main thread only. LOGTEXT: paragraph for LOG.md.
Key 'double' is a repair: MODULES.md has two lines for the modules of zfc-total-f; the shorter one goes, its one extra fact is kept in the other."""
import pathlib, sys
R = pathlib.Path(__file__).resolve().parents[4]
OT, MO, SH = 'lanes/main/OPEN-TARGETS.md', 'lanes/main/cross-root/MODULES.md', 'lanes/main/agents-2026-12-23/novelty/SHORTLIST.md'
N = 'N:zfc-theorem-one'
T = {}
T['targets'] = [
(OT, "**All tapes at once, lower bound (25 December 2026, N:zfc-lower), provisional [hand, one author, no second reader; uses outside Lean, part of which was only read, not built].** Z₂ with all true Σ¹₁ sentences does not prove that every valid tape has a rank: the tapes R_K with 4K+6 rows (K ≥ 2) have ranks, with supremum the ordinal of Z₂. Before, only ACA₀ and ATR₀.",
     f"**All tapes at once, lower bound (25 December 2026, N:zfc-lower, {N}) [Lean, checked in the sandbox on the T14 together with Goucher's theorems, which are built by us; not part of our library].** Z₂ with all true Σ¹₁ sentences does not derive that every valid tape has a rank, for any arithmetical formula for the calls (`main_ranks`, `sigma_not_proves`). The tapes R_K with 4K+6 rows (K ≥ 2) have ranks, with supremum the ordinal of Z₂ as Goucher defines it (`rankWitness_z2`). Before, only ACA₀ and ATR₀."),
(OT, "Still by citation: the order type of BM4 is the ordinal of Z₂ (Goucher), Kreisel's theorem; by hand: that ACA₀ is enough for the way there.",
     f"From outside, built by us and not read: the order type of BM4 is the ordinal of Z₂, and a derivation of a minimum principle gives a decreasing map into the matrices below one seed (Goucher). Kreisel's step for true Σ¹₁ sentences now has a Lean proof of ours (`bounded_of_true_sigma`). That ACA₀ is enough for the way from ranks to matrices is no longer needed. The table of all steps and whose they are: {N}, section 1."),
(OT, "Z₂ with all true Π⁰₁ sentences does not prove that f is total [Lean,",
     "Qi has shown in substance that Peano arithmetic does not prove that f is total (arXiv 2501.06733v5, Theorem 3.23). Z₂ with all true Π⁰₁ sentences does not prove it either [Lean,"),
(OT, "For unprovability the height of the tree of calls is enough in place of the rank (N:zfc-d-lower).",
     f"For unprovability the height of the tree of calls is enough in place of the rank (N:zfc-d-lower; now Lean in the sandbox, `one_tape_height`, {N})."),
]
T['shortlist'] = [
(SH, "sizes [Lean]; Z₂ from outside Lean (Goucher, built by us) and Kreisel's theorem; last steps [hand]",
     f"all [Lean] in one environment with Goucher's theorems (built by us, proofs not read), Kreisel's step included ({N})"),
]
T['double'] = [
(MO, "so no Bashicu matrix controls the search for bounds of f. \"f is total\" as a sentence",
     "no good matrix has an infinite path of calls; so no Bashicu matrix controls the search for bounds of f. \"f is total\" as a sentence"),
(MO, "- **`MatrixValue, QiControl, QiUnprovable`** (3 modules, ours) Qi's f on matrices is monotone under covers; no good matrix has an infinite path of calls, without hypothesis; expansions with growing indices are bounded by f; the search for a bound of f has no certificate of the kind that a proof in Z₂ would give. The theorem on proofs in Z₂ stands outside Lean. `MatrixValue.callsEnd`, `MatrixValue.Value.le_cover`, `QiControl.walk_le`, `QiUnprovable.no_certificate` *(N:zfc-total-f)*\n", ""),
]
LOGTEXT = f"""**zfc-theorem-one** (25 December 2026, Claude, Opus 5.6; components 4, 8) [Lean, no second reader; outside our library, in the sandbox on the T14]. Theorem 1 of N:zfc-lower from end to end. The supremum of the ranks of the tapes R_K is the ordinal of Z₂ as Goucher defines it (`rankWitness_z2`). Z₂ with all true Σ¹₁ sentences as further axioms does not derive "every valid tape has a rank", for any coding of the tapes and any arithmetical formula for the calls (`sigma_not_proves`, `main_ranks`). On the way, Kreisel's theorem for Z₂: with all true Σ¹₁ sentences no arithmetical relation with a derivable minimum principle has ranks beyond an ordinal below that of Z₂ (`bounded_of_true_sigma`). From outside: `z2_eq_bm4` and the map from a derivation into the matrices below a seed (Goucher; built by us, proofs not read). It does not use Theorem 2, nor that ACA₀ is enough for the way from ranks to matrices. One table for Theorems 1 and 2, with whose each step is, in the note. Credit added: Qi's Theorem 3.23 (arXiv 2501.06733v5) shows in substance that Peano arithmetic does not prove that f is total."""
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
