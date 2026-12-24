# check-gemini-3: `GeminiCrossRootFreeBaseVeblen`, and root files for five tracks

24 December 2026, Claude (Opus 5.6), subagent. No existing module and no page was changed.

## 1. Verdict

**Holds as stated**, for the Lean theorems and for the table in the author's memo (`inbox-2026-12-24/receipts/2026-12-24-0250-…`). None of the three open statements is settled; the memo says so itself ("strictly partial"). `scratch/Check.lean` restates the results with mathlib's `veblen` and with `FreeBase`, `InCone`, `stair`, `tw` written out, and derives them (exit 0, the usual three axioms).

**Where words go further than the theorems**

1. *Header:* "Advances … past every finite Veblen level φ(k+1,·) up to … φ(ω,0)". What is covered is every fixed point, or index, **below φ(ω,0)**, not the values φ(k+1,a) for all a.
2. *Memo, last point of the scope:* φ(ω,0) as a base "requires a higher-order witness tape beyond the 2-hop `phiOmegaTape`". Nothing is proved about that; it is an opinion.
3. *Easy to misread, though the definition is ours:* `FixedRule` speaks only of ζ_(i+1). For a fixed point ζ_λ with λ a limit the module gives the sequence only at φ(k+2,0) (`fs_fVeb_zero`) and at φ(ω,0) (`fs_phi_omega`). So "the sequences at all fixed points below φ(ω,0) are known" would be wrong.
4. The docstring of `core_entries_phi_omega` leaves out the third part (no entry is a rank of `OrdW`); there it says less than the theorem.
5. The memo calls the work a "sub-item of row 1" of the blocked list. Row 1 is the translation of recognized Mixed tapes into chain names; the module proves nothing about that, and the check led into no blocked row.

**What is proved, in words** (N = 2^(n+1); x[n] is `CNam.fs`)

| Statement | Theorem there | In `Check.lean` |
|---|---|---|
| For z = ε_z < φ(ω,0) there is a nonempty list of rows whose tape has rank z, and every number of rounds of `feedTwo` over it is reached by calls from a tape of the chain | `bases_below_phi_omega` | `bases` |
| ε_(y+1)[n] is N+1 powers of ω over ε_y·2, for y < φ(ω,0) | `succ_rule_below_phi_omega` | `successors` |
| ζ_(i+1)[n] = ε_x, with x reached from ζ_i by N steps x ↦ x+ε_x, if ζ_(i+1) < φ(ω,0) | `fixed_rule_below_phi_omega` | `fixed` |
| φ(ω,0)[n] = φ(N,0) | `fs_phi_omega` | `at_omega` |
| φ(k+2,0)[n] = φ(k+1,s), with s reached from 0 by N−1 steps x ↦ x+φ(k+1,x) | `fs_fVeb_zero` | read, not restated |
| φ(ω,0) ≤ C[n] < C, and C[n] is no rank of `OrdW` | `core_entries_phi_omega` | read, not restated |

**Against `RoadCrossRootWqoOpen`** (all in `Check.lean`)

- *The functions are the usual ones:* `fVeb k = veblen (k+1)`, `phiOmega = veblen ω 0` (`level`, `omega_level`).
- *No empty case:* each ε_(y+1) with y < φ(ω,0) has a name (`names`), and ζ_i < φ(ω,0) for every i < φ(ω,0) (`many`). Known before were bases at ζ_0 and ζ_1, the successor rule for y+1 < ζ_0 and above C, and the rule at ζ_1 and ζ_2.
- *What stays open, exactly:* `BasesBelow` is the same question for φ(ω,0) ≤ z < C, and `FixedBelow` for φ(ω,0) ≤ ζ_(i+1) < C; both ranges contain points (`bases_rest`, `bases_first`, `fixed_rest`, `fixed_first`). `SuccAll` is the same question for y ≥ φ(ω,0) (`succ_rest`), where `succ_up` covers a part above C.

**The proof.** I read it from beginning to end; Lean checks the steps. By induction on k the rows `feed k` raise the index of φ(k+1,·) (`level_bundle`), a descent as with Cantor normal forms finds the tape with the wanted index (`last_segK`, `segK_close_at`, `veb_bases`), and one tape of four rows, two calls from the tape of C, starts it. That walk is a finite computation by the kernel (`decide +kernel`); I also evaluated it, with the same result. No other module with the prefix `Gemini` is used. Sixteen known by note are (`scratch/Deps.lean`; among them `PointerCoverExactCompare`), the same sixteen as under `mainResults`, so they come with our own library of names; Dot's modules on gaps are used too. I did not read the statements of either.

**Texts that may now go to the pages** (each old text occurs once)

- `cross-root/EXPOSITION.md`, section 7. Old: "For the first three fixed points of a ↦ ε_a there is a formula for x[n] [`fs_fixed_three`], appendix F. For the others, such as C, none is known." New: "For the fixed points ζ_0 and ζ_(i+1) of a ↦ ε_a below φ(ω,0), and for φ(ω,0) itself, there is a formula for x[n] [`fs_fixed_three`; `GeminiCrossRootFreeBaseVeblen.fixed_rule_below_phi_omega`, `fs_phi_omega`, by Gemini, second reader N:check-gemini-3], appendix F. For C none is known, nor for the ζ_(i+1) from φ(ω,0) on."
- Same file, appendix F. Old: "All entries of the sequence of C are below C and not below the third fixed point of a ↦ ε_a [`core_entries`]; no formula is known." New: "All entries of the sequence of C are below C and not below φ(ω,0) [`GeminiCrossRootFreeBaseVeblen.core_entries_phi_omega`, by Gemini, second reader N:check-gemini-3]; no formula is known."
- `cross-root/README.md`, row "What is open". Old: "`core_entries`, `no_base_core`)." New: "`core_entries`, `no_base_core`; the three hold below φ(ω,0): `GeminiCrossRootFreeBaseVeblen`, second reader N:check-gemini-3)."

## 2. Root files

`lean/LogicUnity/CrossRepo/RoadRoot*.lean`, written by `scratch/roots.py`. Official build of all five: exit 0, no `sorry`. They load together (`scratch/All5.lean`): 5,811 modules of the project.

| File | End modules | Modules of the track | Modules in all | By Gemini: prefix, by note | By Dot |
|---|---|---|---|---|---|
| `RoadRootWeakBase` (after `kruskal-above`) | 20 | 279 | 3,823 | 4, 95 | 404 |
| `RoadRootMixed` | 7 | 52 | 3,919 | 4, 97 | 404 |
| `RoadRootOneMeasure` | 51 | 525 | 3,953 | 0, 95 | 404 |
| `RoadRootTrackA` | 3 | 36 | 2,059 | 0, 27 | 3 |
| `RoadRootCrossRoot` | 41 | 697 | 5,013 | 0, 116 | 420 |

- An end module is one that no other module *of the same track* imports, so each file reaches its whole track by itself. That is why some numbers are larger than in `explore-1/B.md`; `CrossRoot` now also has the modules `RoadCrossRootMain*` outside the two measure and Track A families.
- None names a module by Gemini or Dot. The head of each says which come in through others: Gemini's by name, Dot's by number and first word; full lists in `scratch/through.txt`. To be imported is not to be used in a proof; for that see `explore-1/B.md`, section 2.
- Only committed modules are listed. The four `RoadWeakBaseKpi*` of another lane were not committed; **run `roots.py write` after they are.** Without `write` it says whether the files are up to date. The list of Gemini's modules known by note is `scratch/gemini-list.json`, of 24 December; new ones have to be added there.
- Not covered: other `Road*` modules (finite proof, rank, witnesses, Wilken), and all modules that only other agents use.

**Default target.** `lean/lakefile.toml` builds the library `LogicUnity`, whose root `LogicUnity.lean` does not import ours. Needed: a second `lean_lib` with these five modules as `roots`, or five more imports in `LogicUnity.lean`. The first is better, because the old root still has about 610 modules that were never compiled here. With it, `lake build <new library>` checks the five tracks. Neither was tried.

**CI** needs more:
1. the branch in the list `on: push: branches`;
2. its own package `lean/verification/lakefile.toml` lists its targets by hand, and `check_formalization.py` stops at every import that is not from Mathlib, the project, or two upstream modules. Ours also import `Alexander313` (17 modules), `R1Calculator` (8) and `Proofs` (53), from the neighbouring repository `../inverse`, and `Std`. CI would need those sources, pinned as the two are now;
3. time: it builds one module after another within 90 minutes. The fresh build of 23 December took 71 minutes for 6,635 jobs on this machine; these five roots have 14,829 jobs, Mathlib's included. So a cache, or a run by hand or at night, would be needed.
