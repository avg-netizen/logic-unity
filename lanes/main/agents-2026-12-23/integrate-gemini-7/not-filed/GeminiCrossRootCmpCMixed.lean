import LogicUnity.CrossRepo.RoadCrossRootOpsMeet
import LogicUnity.CrossRepo.RoadCrossRootEpsTabNames
import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.GeminiCrossRootCompareGap

/-!
# CROSS-ROOT: Mixed `HasT` vs `HasN` pairs in `OrdC` for `cmpC tabU` and `cmpC tabS`

Addresses the open sub-item of `BLOCKED-OPUS56.md` Row 17 (`N:check-compare-gap` §1.4):
whether `cmpC` answers on pairs `(P, Q)` in `OrdC` where one tape has a term (`HasT`) and
the other has a name (`HasN`).

Main results:
1. **For `tabU`** (`ordP_sub_namedC_tabU`, `hasT_imp_hasN_tabU`, `no_term_only_tabU`,
   `cmpC_tabU_mixed`): Every `OrdP` tape is in `NamedC tabU` (`HasT P → HasN tabU P`), so
   there are no term-only tapes for `tabU`, and `cmpC tabU` answers on every `(P, Q)` with
   `HasT P` and `HasN tabU Q` via the name-name branch.
2. **For `tabS`, positive criterion** (`cmpC_tabS_of_mid_rank`): If `P ∈ OrdP` has rank `x`
   and some tape `R ∈ OrdP ∩ NamedC tabS` has rank `z` between `x` and `y` (in particular
   if `z = x`, e.g., when all leaves of `P` have ranks in `Cl tabS`), then `cmpC tabS`
   answers on `(P, Q)` for every `Q` with `HasN tabS Q` and rank `y`.
3. **For `tabS`, exact characterization of equal-rank mixed pairs** (`cmpC_tabS_mixed_same_rank`):
   If `P` has `HasT P ∧ ¬ HasN tabS P`, `Q` has `HasN tabS Q ∧ ¬ HasT Q`, and both have the
   same rank `x`, then `(∃ f, (cmpC tabS f P Q).isSome = true) ↔ ∃ R, OrdP R ∧ HasN tabS R ∧ HasRankRaw R x`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootCmpCMixed

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
  (Some' AtomsOk Cl Te cl_low cl_pos cl_eps cl_op)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab
  (tabU tabU_ok tabU_spec cl_core cl_more)
open LogicUnity.CrossRepo.RoadCrossRoot.Comp (hasT_iff_ordP)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## 1. For `tabU`: `OrdP ⊆ NamedC tabU`, no term-only tapes, and `cmpC tabU` answers on all mixed pairs -/

theorem desc_rank_cl_tabU {D : Gen.Desc} (ok : D.Ok) (hi : D.rank < height εF) : Cl tabU D.rank := by
  cases D with
  | low f =>
    exact cl_more (cl_low [] (base_step.normal.strictMono (ONote.repr_lt_epsilon0 f.1)))
  | idx c =>
    have hge : coreBound ≤ cnfVal εF c := ok.2.2.ge
    have hge' : coreBound ≤ ε_ (cnfVal εF c) := hge.trans base_step.normal.strictMono.le_apply
    exact cl_core hge' hi

theorem blkM_to_blkA_tabU {U : Pat} (h : BlkM U) : BlkA tabU U ∧ ∃ x, Block U x ∧ Cl tabU x := by
  have hg : BlkG (fun V => LeafC V ∧ ∃ x, Block V x ∧ Cl tabU x) U := by
    induction h with
    | @tree V ht =>
      obtain ⟨D, hD⟩ := ht
      have hL : LeafC V := .tree ht
      obtain ⟨y, ry, hy⟩ := OrdK.low hL.ordK
      have hrank : y = D.rank := hasRankRaw_unique ry hD.block.rank
      rw [hrank] at hy
      exact .leaf ⟨hL, D.rank, hD.block, desc_rank_cl_tabU hD.ok hy⟩
    | @asm V x ha =>
      exact .leaf ⟨.asm ha, x, ha.block, cl_more (cl_low [] (ha.bound.trans_le power_low))⟩
    | mul _ _ ihu ihv => exact .mul ihu ihv
    | pow _ _ l ihu ihv => exact .pow ihu ihv l
    | self _ l ihu => exact .self ihu l
  exact hg.named tabU_ok

/-- Every tape in `OrdP` is in `NamedC tabU`. -/
theorem ordP_sub_namedC_tabU {P : Pat} (h : OrdP P) : NamedC tabU P := by
  induction h with
  | block hb =>
    obtain ⟨hA, _, b, _⟩ := blkM_to_blkA_tabU hb
    exact .extra b.root.valid (.inr ⟨_, rfl, hA⟩)
  | clear v c => exact .extra v (.inl (.inr (.inl c)))
  | add _ _ s h ihu ihv => exact .add ihu ihv s h
  | times _ s h l ihu => exact .times ihu s h l
  | back _ v w ihq => exact .back ihq v w

/-- Every tape with a term (`HasT`) also has a `tabU`-name (`HasN tabU`). -/
theorem hasT_imp_hasN_tabU {P : Pat} (h : HasT P) : HasN tabU P :=
  (ordP_sub_namedC_tabU (hasT_iff_ordP.mp h)).hasN tabU_ok

/-- For `tabU`, there are no term-only tapes (`HasT ∧ ¬ HasN tabU`). -/
theorem no_term_only_tabU : ¬ ∃ P, HasT P ∧ ¬ HasN tabU P := by
  rintro ⟨P, hT, hN⟩
  exact hN (hasT_imp_hasN_tabU hT)

/-- `cmpC tabU` answers on every pair `(P, Q)` where one has a term and the other has a `tabU`-name. -/
theorem cmpC_tabU_mixed {P Q : Pat} (hP : HasT P) (hQ : HasN tabU Q) :
    ∃ f, (cmpC tabU f P Q).isSome = true :=
  (cmpC_iff tabU_ok).mpr (.inl ⟨hasT_imp_hasN_tabU hP, hQ⟩)

/-! ## 2. For `tabS`: positive criterion and exact characterization of equal-rank mixed pairs -/

/-- If `P` is in `OrdP`, `Q` has a `tabS`-name, and some tape `R` in `OrdP ∩ NamedC tabS` has rank
    between theirs (e.g., `R` has the same rank as `P`), then `cmpC tabS` answers on `(P, Q)`. -/
theorem cmpC_tabS_of_mid {P Q R : Pat} {x y z : O}
    (hP : OrdP P) (hQ : HasN tabS Q) (hRP : OrdP R) (hRN : NamedC tabS R)
    (rP : HasRankRaw P x) (rQ : HasRankRaw Q y) (rR : HasRankRaw R z)
    (hord : (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)) :
    ∃ f, (cmpC tabS f P Q).isSome = true :=
  (cmpC_iff tabS_ok).mpr (.inr (.inr (.inl
    ⟨hP.hasT, hQ, R, hRP.hasT, hRN.hasN tabS_ok, x, y, z, rP, rQ, rR, hord⟩)))

/-- If `P` is term-only and `Q` is name-only for `tabS` and both have the same rank `x`,
    then `cmpC tabS` answers on `(P, Q)` iff some tape of rank `x` lies in `OrdP ∩ HasN tabS`. -/
theorem cmpC_tabS_mixed_same_rank {P Q : Pat} {x : O}
    (hPT : HasT P) (hPN : ¬ HasN tabS P)
    (hQN : HasN tabS Q) (hQT : ¬ HasT Q)
    (rP : HasRankRaw P x) (rQ : HasRankRaw Q x) :
    (∃ f, (cmpC tabS f P Q).isSome = true) ↔
      ∃ R, OrdP R ∧ HasN tabS R ∧ HasRankRaw R x := by
  rw [cmpC_iff tabS_ok]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩ | h | h)
    · exact absurd h hPN
    · exact absurd h hQT
    · obtain ⟨_, _, R, hRT, hRN, x', y', z, rx', ry', rz, hord⟩ := h
      obtain rfl := hasRankRaw_unique rx' rP
      obtain rfl := hasRankRaw_unique ry' rQ
      have hzx : z = x := by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact le_antisymm h2 h1
        · exact le_antisymm h2 h1
      subst hzx
      exact ⟨R, hasT_iff_ordP.mp hRT, hRN, rz⟩
    · exact absurd h.1 hQT
  · rintro ⟨R, hRP, hRN, rR⟩
    exact .inr (.inr (.inl ⟨hPT, hQN, R, hRP.hasT, hRN, x, x, x, rP, rQ, rR, .inl ⟨le_rfl, le_rfl⟩⟩))

end LogicUnity.CrossRepo.GeminiCrossRootCmpCMixed

#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCMixed.ordP_sub_namedC_tabU
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCMixed.hasT_imp_hasN_tabU
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCMixed.no_term_only_tabU
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCMixed.cmpC_tabU_mixed
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCMixed.cmpC_tabS_of_mid
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCMixed.cmpC_tabS_mixed_same_rank
