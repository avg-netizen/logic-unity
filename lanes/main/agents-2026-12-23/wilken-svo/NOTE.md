# Agreement at all indices below SVO

Lean: `RoadWilkenSvoNative` (229 lines), `RoadWilkenSvoRepaired` (265), `RoadWilkenSvo` (118), all new; no existing module was changed.

## 1. Errors, weak points, what is missing

- Second reader: `../audit-wilken/NOTE.md` (its report of 24 December is entered here: section 2, ν; section 5). No error in the statement.
- The theorem has no user in the programme (N:wilken-scope).
- The target is the *repaired* version of Wilken's functions, not the printed one (section 5). I did not compare the two; the second reader did (section 5).
- Not proved: anything at SVO itself or above; the tracking chains of single ordinals (Theorem 4.2 of the paper); a program that computes the functions.
- At an index that is not an epsilon number the theorem speaks of κ and the wall only, not of μ and ν.
- My estimate in N:wilken-scope was wrong: 1500 to 2500 lines and a chance of 70 %. It took 612 lines, because the list theorems of A-R2317/2323 and the normal form theorem `FiniteArityVeblenSurj.exists_nf` already covered the parts I had counted as new.

## 2. Statement

R is any presentation of the two rows ≤₁, ≤₂ of pure R₂ (`presents (· ≤ 2) false R`). κ_x is the first point of the x-th ≤₁-component, its wall `lhVal x` the last point; ν enumerates the ≤₂-minimal *multiples of κ_x* in the component, and μ_x is the index of the last of them (ε₀+1 is ≤₂-minimal in the component of ε₀, but no ν-point). SVO is the small Veblen ordinal.

**Theorem [Lean] (`complete_below_svo`, written out in `below_svo_unfolded`).** For every presentation R and every x < SVO:
- κ_x = `fixedOps.kappa [] x`, and the wall of x is `(trackingPair [] x).total`;
- if x is an epsilon number, also μ_x = `muBase 1 x`, and ν_x(j) = `fixedOps.nu [x] j` for all j ≤ μ_x.

The only hypothesis is `presents (· ≤ 2) false R`. The canonical presentation satisfies it (checked in `AxSvo.lean`). No large cardinal.

## 3. The test: one equation for every finite number of coordinates

Let a = φ(k, …, δ, i) in the finite Veblen functions over ω^x, with 0 < k, at least one coordinate between k and δ, a < BHO, and *all coordinates and i below a*. Let w be the list of nonzero places before δ: the entry c with n−1 entries between it and δ has degree n, so the entry next to δ has degree 1. Let c₀ be the last nonzero entry, d its degree, and "log" the exponent of the last term in the Cantor normal form.

| | Value | Lean |
|---|---|---|
| exponent of μ, both sides | Σ aⁿ·c + δ′, where δ′ = 1+δ if log c₀ = 0, else δ | `list_native_exact`, `list_repaired_wall` |
| ρ | log c₀ if δ = 0, else log δ | `listRes_formula` |
| native wall | ν(μ) + a·(Σ aⁿ·c + d + δ) + wall(ρ) + wall(log i) | `list_native_exact` |
| repaired wall | the same with the repaired totals at ρ and log i | `list_repaired_wall` |

So `Agreement R a` holds iff wall(ρ) + wall(log i) = total(ρ) + total(log i) (`list_agreement_iff_residuals`). Both ρ and log i are below a. The quaternary theorem (`quart_agreement_iff_residuals`) needs k ≥ 2; here k ≥ 1 is enough.

## 4. Proof

1. *Native side.* A room of the last cell with index ρ+η exists at a iff η = 0 or ω^η divides i (i > 0). One direction is `list_arithmetic_position_bound` (A-R2323); the other is new for lists (`list_position_lower`), by induction on η with the two-way successor recurrence. Since i < a, the exponent i+1 is impossible, which bounds μ, and η = log i is the largest, which gives the wall. If a coordinate equals the first value of the function, the enumeration is moved by one; log i does not change.
2. *Repaired side.* `local_list`: induction on the list with `local_degree_all`. The part a·n + total of each higher place is absorbed by the next one. The argument of the wall comes from `finite_parameters`.
3. *Coordinates.* An epsilon number a < SVO is below some `svoStep d`. By `exists_nf` it is φ(l, i) with all entries and i below a; leading zeros are removed (`eps_coordinates`).
4. *Step* (`svo_step`). With at least three coordinates before i, use section 3 and the exact walls below a. With one or two, a is not a value of φ(1,0,0,·) (`not_cube`), and the older step `all_lower_arity_wall_step` applies.
5. *Assembly.* `WilkenInterval.assemble` turns the step into the statement for all x < SVO.

The risk named in N:wilken-scope, a last coefficient that is a limit, needs no separate case: it is contained in δ′ and in the recurrence for lists.

## 5. Which version of Wilken's functions

Target: G. Wilken, *Pure Σ₂-elementarity beyond the core* (2021, arXiv 1710.01870v5), Definitions 3.6, 3.37, 3.76, in the repaired version of our files. As filed, it differs from these printed statements:
- Lemma 3.29(3), and parts (2) and (3) of Theorem 3.36, with the rule in Case 4 of Definition 3.35, fail as printed (A-R1177, A-R1203); the choice of the covering is repaired (A-R1204 and following);
- a clause of Lemma 3.80(7b) (A-R1395). It is about the depth of tracking chains and is not used in κ, μ, ν or the wall, so it does not separate this target from the paper [second reader].

A-R1290 repaired an import error of ours, not of the paper. I read these reports but did not compare them with the paper.

**Second reader's comparison** with the local text of the paper (3.3, 3.6, 3.11, 3.16 to 3.44): the only real change is the covering in Definitions 3.28 and 3.35. Below the Bachmann-Howard ordinal it has no effect, since the only covering from a to b is (a, b) [Lean, `same_cover`, `same_h` in `../audit-wilken/scratch/OneCover.lean`]. That the two evaluation functions are then equal is a proof by hand with computation, not Lean. I have not checked this comparison.

The full correspondence between R₂ and tracking chains is a published theorem: Carlson and Wilken, *Tracking chains of Σ₂-elementarity* (APAL 163, 2012), Theorem 7.9; Wilken 2021, Theorem 4.2, which says that it corrects a flaw in the earlier proof [source; statements read, proofs not checked]. The theorem here checks part of the consequences in Lean, along another route.

## 6. What a reader must check

- `CompleteBelow`, `ExactWall`, `Agreement` (WilkenIntervalBeforeGammaFixed, WilkenLocationResidual, WilkenLocationLandmarks): `below_svo_unfolded` avoids the three names.
- `fixedOps`, `trackingPair`, `muBase` against the paper: done by the second reader, see section 5.
- In section 3: the coordinates and i must be below a. The formulas are not claimed without that.

## 7. Checks

- Official build: 6130 jobs, exit 0, no warning in the three modules (`build-summary.log`).
- Axioms: all 21 declarations use only propext, Classical.choice, Quot.sound (`AxSvo.log`); this covers the older lemmas they use. No `sorry`, no `native_decide`.
- `leanchecker` on the three modules: exit 0 (`kernel-summary.log`). The older modules were not replayed.
- Examples in `AxSvo.lean`: the canonical presentation, and the known point φ(1,0,0,0,0) as an instance.

Not checked by me: the repaired definitions against the paper; the proofs of the older modules by reading. Rows 1 to 23 of the blocked list were not touched.

## 8. Suggested texts

`scratch/corr.py`: WILKEN-BRIDGE in `ROADMAP-DETAILS.md` (four places) and `ROADMAP.md` (one). The next gap is SVO to BHO. It is not started, and I do not propose it as a target: it has no user either.
