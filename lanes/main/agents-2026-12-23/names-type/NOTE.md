# names-type: the names N(X) are ω^Y, and the restriction table has one form

24 December 2026, Claude (Opus 5.6), subagent. Order types of explicit orders only.

**Answer: yes, and more than an isomorphism.** For every linear order X of a model of RCA₀, N(X) *is* ω^Y for Y = ω^ω·(1 + X): the same set of numbers with the same relation (`nm_eq`). For X = ω·m with m ≥ 1 there is an isomorphism, a function of the model, N(ω·m) ≅ ω^(ω^(ω+1)·m) (`nm_om`). No embedding in one direction only is left over.

So both tables have the form "ω^(Λ·m) is a well-order":

| Points m ≥ 1 | Condition | Tuples of names, no map or ω·ξ: Λ = ω | Closed sets, sums and marks: Λ = ω^(ω+1) |
|---|---|---|---|
| one standard m | ω^Λ | ω^ω | ω^(ω^(ω+1)) |
| one m of the model | ω^(Λ·m) | ω^(ω·m) | ω^(ω^(ω+1)·m) |
| all m | ω^(Λ·ω) | ω^(ω²) | ω^(ω^(ω+1)·ω) |

## Weak or missing

1. No second reader for the three modules.
2. **For infinite X in general** N(X) ≅ ω^(ω^ω·X) is not available in every model: it was proved from an isomorphism 1 + X ≅ X (`nm_shift`), and for some well-orders X the model need not have one. That N(X) ≅ ω^(ω^ω·X) itself can fail was not examined.
3. m = 0 is excluded: N(∅) = ω^(ω^ω).
4. In the last row Λ·ω is written as pairs. That it is ω^(ω+2) is said for ordinals only; the isomorphism would be proved as `lam_iso`, but was not.
5. The rows with β + ξ are not touched: their conditions are BΣ⁰₂ and well-orders ω^ω, ω^(ω·m), ω^(ω²), already of this form.
6. For a standard m the theorem (`resC_std`) is not written as a sentence.

## What was known

`clos-rest`: three clauses for N(X) by recursion on X, and "it is not proved that they determine the order" (its item 5). On the ordinals: `type_nor`, type ω^(ω^ω·(1 + type X)), and `type_nor_nat`, ω^(ω^(ω+1)) for ω. `nm_eq` is the same formula for the orders themselves, so it replaces the three clauses as a description; `ord_succ` and `ord_lim` stay useful as laws. `named-strength` has names without marks only, and says nothing on N(X).

## Statements

| Module | Statement |
|---|---|
| `NtyIso` | `nm_eq`; `iso_mk`, `Iso.symm`, `Iso.trans`, `wo_iso`; `pw_iso` (X ≅ X′ gives ω^X ≅ ω^X′); `prd_iso`; `nm_shift` |
| `NtyOm` | `one_om`, `one_sq`, `one_nat`; `lam_iso` (ω^ω·ω ≅ ω^(ω+1)); **`nm_om`, `nm_sq`, `nm_nat`**; **`resC_iff`, `resC_std`, `resC_all`**; `res_iff'`, `wom_eq`, `woq_eq` |
| `NtySen` | derivable in RCA₀: `eq_prv` (nm_eq), `om_prv`, `sq_prv`, `nat_prv`, **`resC_prv`** (m a variable), **`resC_all_prv`** |

Proof on paper: `PROOF.md`.

## Checks

Official build exit 0; kernel replay of the three modules exit 0 (`scratch/replay.log`); axioms propext, Classical.choice, Quot.sound (`scratch/AxNty.lean`); no `sorry`, no `native_decide`. No existing module changed.

## Texts

`lanes/main/weak-base/EXPOSITION.md`, section 4, the table for the closed sets: conditions in the new form, two sentences before it; marked †.

**ROADMAP-DETAILS.md**, old (once):
> For the closed sets of names with sums and marks it is, for m ≥ 1, "N(ω·m) is a well-order" (`retC_iff`, `retC_prv`), for standard m ≥ 1 "N(ω) is a well-order" (`retC_std`), for all m together "N(ω²) is a well-order" (`retC_all`) [Lean, `RoadWeakBaseRet*`, second reader `lanes/main/agents-2026-12-23/audit-combined-22/NOTE.md`, `lanes/main/agents-2026-12-23/restriction-table/NOTE.md`].

new: the same, and after it
> The names over X are ω^(ω^ω·(1 + X)), for every linear order X of a model of RCA₀, as the same set with the same relation (`Nty.nm_eq`); N(ω·m) is isomorphic to ω^(ω^(ω+1)·m) for m ≥ 1, by a function of the model (`Nty.nm_om`). So the three conditions are that ω^(ω^(ω+1)·m), ω^(ω^(ω+1)) and ω^(ω^(ω+1)·ω) are well-orders (`Nty.resC_iff`, `Nty.resC_std`, `Nty.resC_all`): those for tuples of names, with ω^(ω+1) in the place of ω [Lean, `RoadWeakBaseNty*`, no second reader; `lanes/main/agents-2026-12-23/names-type/NOTE.md`].
