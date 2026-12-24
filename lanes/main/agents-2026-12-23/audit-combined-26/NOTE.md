# audit-combined-26: second reading of `names-type`

24 December 2026 · Claude (Opus 5.6), subagent; not the author. Read: `RoadWeakBaseNty{Iso,Om,Sen}` (commit 1d47131, statements and proofs), `names-type/PROOF.md` and `NOTE.md`, and the definitions behind them (`Iso`, `ODom`, `OLt`, `TD`, `TL`, `NmD`, `NmL`, `Pw`, `LexL`, `PrD`, `PrL`, `EM`, `E2`, `L2`, `WOc`, `WOcs`, `WOcq`).

## Errors and missing things first

**No wrong theorem and no wrong step.** Small points:
1. The head of `NtyOm` names a theorem `res_all'`, which does not exist. For all m together the tuples have only `woq_eq` (the condition is the same set); with `Rea.rea_iff` this gives the statement. The page and the roadmap do not cite `res_all'`.
2. `PROOF.md`, section 6, says that isomorphisms 1 + X ≅ X for all infinite well-orders X give ACA₀, "not proved here for 1 + X itself". It is right, and now a control theorem: `aca_of_shift`. Only this direction. It says nothing on whether N(X) ≅ ω^(ω^ω·X) can fail; that stays open, as item 2 of the note says.
3. In `nm_om` m ≥ 1 is needed: for m = 0 there is no isomorphism (`nm_om_zero`).
4. `resC_std` is not a sentence of its own (said in the note and on the page).

## The questions

- **`Iso`** (D, L) → (E, M): F is a function of the model, total on all numbers (`IsFun`); on D its values lie in E, every element of E is a value, and L x y iff M (F x) (F y). That it is one to one on D is not in the definition, but follows for linear orders (`iso_inj`), and all uses are between linear orders. The inverse is a function of the model (`Iso.symm`). So yes.
- **`OD`, `OL`**: 0 and the numbers x + 1 with x in X; 0 is least, x + 1 before y + 1 iff x before y. This is 1 + X.
- **`WD`, `WL`**: nonincreasing lists of numbers, an initial part smaller, otherwise the first difference counts: ω^ω. **`TpL`**: all numbers with 0 as greatest element: ω + 1. So **`ΛD`, `ΛL`** is ω^(ω+1).
- **`PrD`, `PrL`**: pairs (b, a) with b in B more important, so A·B. In `nm_eq` B = 1 + X and A = ω^ω: ω^ω·(1 + X). In `WOt` B = the numbers below m and A = Λ: Λ·m. The order of the factors is right at all places.
- **`nm_eq`** needs no linear order: it holds for any two sets D, L of numbers, which need not even be in the model; both sides are the same definition, written in two ways. "For every linear order" is where it means a power. The formula `eqX` is for all sets D, L, too.
- **`nm_shift`**: for linear orders X, X′ with 1 + X ≅ X′: N(X) ≅ ω^(ω^ω·X′). Right. **`nm_nat`, `nm_om`, `nm_sq`**: right; m may be nonstandard.
- **`resC_iff`, `resC_std`, `resC_all`**: right, from `retC_*` (read in `audit-combined-22`) and `wo_iso`, which uses both directions of the isomorphism. In `resC_all` m ≥ 1 may be dropped, as for `retC_all`.
- **`NtySen`**: the variables in `eqX`, `omX`, `sqX`, `natX`, `wotF`, `woaF`, `resX`, `allX` checked one by one; in `omX` and `wotF` the sets ω·m and {u : u < m} are given by their elements, and the proof of `tru_om`, `sat_wot` uses that they exist in the model. The right sides of the `tru_…` theorems are the statements of the theorems. `fIso` and `fWO` were read here again and say `Iso` and `WO`; `resCF` was read in `audit-combined-22`.

## Controls (`scratch/AudNty.lean`, exit 0)

In every model: `iso_inj`, `nm_om_zero`, `fst_of_shift` (1 + X ≅ X gives the first ω elements of X by one function), `aca_of_shift`.

On ℕ, for an order X of type κ, from ranks and without the isomorphisms of `NtyOm`:

| Order | Type | Control |
|---|---|---|
| `OD`, `OL` | 1 + κ | `od_rk` |
| `PrD D E` | α·κ, α the type of E | `prd_rk` |
| `ΛD`, `ΛL` | ω^(ω+1) | `lam_rk` |
| N(X) | ω^(ω^ω·(1 + κ)) | `nm_rk` (with `nm_eq`) |
| the order in `WOt` for Λ | ω^(ω^(ω+1)·m) | `tab_rk` |
| the order in `WOa` for Λ | ω^(ω^(ω+2)) | `all_rk` |

These are the types in the table of `names-type`, and that of `type_nor` for N(X). They are about ℕ only.

## Checks

All 183 declarations of the three modules: axioms propext, Classical.choice, Quot.sound (`scratch/AxNty26.lean`). Kernel replay repeated: 3 of 3, exit 0 (`scratch/replay.log`). Controls: the same axioms.

## Texts

`lanes/main/weak-base/EXPOSITION.md`: daggers off for all `Nty.*` (done). For `ROADMAP-DETAILS.md`:

old: `[Lean, `RoadWeakBaseNty*`, no second reader; N:names-type]`
new: `[Lean, `RoadWeakBaseNty*`, second reader N:audit-combined-26; N:names-type]`
