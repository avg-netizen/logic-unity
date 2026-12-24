# audit-combined-30: second reading of `lower-phi` (commit a899b46)

24 December 2026, Claude (Opus 5.6), subagent. Read: `RoadWeakBaseLop{Not,Std,Sen}.lean`, `PROOF.md`, the note, and the texts that cite them.

## Limits of this reading

1. **I am the author of `RoadWeakBaseFin*`**, so of the comparators `cE`, `cC` and of `rea`, on which `cC_sV` and the map stand. The definitions of legal source and canonical code were not read again.
2. The library's transfinite Veblen functions (`TransfiniteVeblenCodeSem`, `FiniteArityVeblen`) were read only as far as needed for the meaning of φ(1,0,0,0); see `least_fixed` below, which does not rely on the order of the list [1,0,0].
3. The kernel replay was not repeated; `lower-phi/scratch/replay.out` shows exit 0 for the three modules.

## Result: no error in statements or proofs

Own checks: `scratch/AudLop.lean`, exit 0, axioms propext, Classical.choice, Quot.sound.

**The clauses.** `CV` is the lexicographic comparison of sums, and on first terms the usual comparison of φ(a,b,c) with X = φ(a′,b′,c′); `tv_tv` writes it out. `cmp_tri` proves that these clauses compare the values for all ordinals. `cV_unique`: every comparison of the model with these clauses is `cV`.

**Fixed points.** If b = X, the clause for a < a′ answers "=" for c = 0 and ">" otherwise, and this is right (φ(a,X,0) = X). The comparator of the codes gives the same answer on the images. So `cC_sV` needs no normal forms. They are used only in `eq_of_cV`, where "=" must mean equality, in `leg_ph`, where the sum must be sorted, and on ℕ for the order of the values.

**Normal forms in each model.**
* `nfv_unique`, `zo_unique`: `NFV` and `Z1` are determined by their clauses.
* **`a_below`: a < φ(a,b,c) for every normal a, in every model.** So the condition on the first argument in `NFV` excludes nothing. This settles item 5 under "Weak or missing" in A's note, there [hand] and only for ℕ.
* `towers`, `below_gate`: 0, φ(0,0,0), φ(φ(0,0,0),0,0), … is a function of the model, its values are notations and increase, and each notation x is below the member number x + 1. `below_gam`: the same for `Z1` with 0, φ(0,0,0), φ(0,φ(0,0,0),0), …. So "below φ(1,0,0,0)" and "below Γ₀" are right in each model, with heights from the model.

**On ℕ.** `tri_veblen` identifies φ(0,b,c) with `veblen b c` of mathlib. `least_fixed`: `FiniteArityVeblen.V (ω^·) [1,0,0] 0` is the least x with φ(x,0,0) = x, so it is φ(1,0,0,0) as the texts mean it, over φ(0,0,c) = ω^c. `ev_lt_top` and `ev_ex` give exactly the ordinals below it, `ev_lt_gam` and `zo_of_lt` exactly those below Γ₀; hence `phi_type`, `gam_type`.

**The sentences** say in each model of RCA₀ what the texts say (`tru_*`); `phiWOSent` and `gamWOSent` contain the linear order, which is provable. `phi_map_prv` states one function for all notations. `prevSent_not` is a real control: it uses the notations 0, 1, 2, …, which have `Z1`; so it refutes the reversed sentence already below Γ₀.

## Wording

ROADMAP.md says "there is one implication" and then names three; see the first text. The RCA₀ page said "these forms include nonstandard ones" after notations had been added; now "the forms and notations".

## Texts for the main thread (each old text occurs once)

**ROADMAP.md**
Old: `(from below there is one implication over RCA₀:`
New: (from below there are three implications over RCA₀:

**ROADMAP.md**
Old: `[Lean, no second reader, N:lower-phi]`
New: [Lean, second reader N:audit-combined-30; N:lower-phi]

**ROADMAP-DETAILS.md**
Old: `[Lean, no second reader: `lanes/main/agents-2026-12-23/lower-phi/NOTE.md`]`
New: [Lean: `lanes/main/agents-2026-12-23/lower-phi/NOTE.md`; read by `audit-combined-30`]

The fourth text of A is on the RCA₀ page; the reader is entered there and on the Mixed page.
