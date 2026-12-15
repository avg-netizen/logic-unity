import LogicUnity.CrossRepo.Gain2PtRankLimit
import LogicUnity.CrossRepo.Gain2HeadCountWitness

/-! **`rank(T15) ≥ ptValue`, hence `Wd < gain 2`** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-PTRANK-draft.md`).

A-R1027 reduced `Wd < gain 2` to the rank inequality `rank(T15) ≥ ptValue`
(`Gain2HeadCountWitness.wd_lt_gain_of_ptRank`). Here it is discharged with the per-point
valuation `evp` (`evp_le_rank`): in `T15 = wrap (copy (copy nil L1) L1)` the inner head's
list `L1 = req 0 k' nil` has prefix `k'`, so `evp` reads the inner head at least as the
per-point chain `Xω = ptStem δ Delta 0`, and the outer head over it at least as
`deepStem (incr L1 0) Xω 0`.

* `ptValue_le_evp`: `ptValue ≤ (evp T15 []).val 0`;
* `T15_rank_ge`: every rank of `T15` is at least `ptValue`;
* **`Wd_lt_gain_two`**: `Wd = D 1 (Λ 1) 1 < gain 2`, no hypotheses;
* `ptValue_le_gain_two`, `evp_T15_le_gain_two`: the new lower bounds for gain 2. -/
namespace LogicUnity.CrossRepo.Gain2PtRankWitness

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (Val Val.act_zero pStem incr)
open LogicUnity.CrossRepo.DeepRequests (Term Items Body Roots Top)
open LogicUnity.CrossRepo.DeepRequestsBound (TLe kfop kfop_good deepStem_le_same wrap)
open LogicUnity.CrossRepo.Gain2PtRankValue
open LogicUnity.CrossRepo.Gain2HeadCountOmega (Xω Xω_good Xω_raises ptStem_refl δ_mono)
open LogicUnity.CrossRepo.Gain2HeadCountWitness (T15 L1 ptValue desc_T15 wd_lt_gain_of_ptRank)
open LogicUnity.CrossRepo.Gain2ExactClosed1 (δ)
open LogicUnity.CrossRepo.Gain2CalibrationChain (k')
open LogicUnity.CrossRepo.Gain2Level2Upper (Wd)
open LogicUnity.CrossRepo.Gain2StrictDesc (desc0_inv)

private abbrev O := Ordinal.{0}

/-- On the copy-free list `k'`, `evp` reads the increment `δ`. -/
theorem incrp_k' : incrp k' [] = δ := funext fun _ => rfl

theorem incrp_L1 : incrp L1 [] = incr L1 [] := funext fun _ => rfl

theorem evp_wrap (b : Body) : (evp (wrap b) []).val 0 = ω^ω^((evp b []).act kfop 0) := by
  change 0 + ω^(0 + ω^((evp b []).act kfop 0)) = _
  simp only [zero_add]

/-- The inner head of `T15` is read by `evp` at least as the per-point chain `Xω`. -/
theorem inner_ge (σ : O) : TLe σ Xω (evp (.copy .nil L1 : Body) []).stem := by
  rw [copy_stem]
  have e : preA L1 [] = some δ := by
    change some (incrp k' []) = some δ; rw [incrp_k']
  rw [e]
  intro g h hg hh gh x hx
  have hR := ptStem_refl (V := fun _ => 0) LogicUnity.CrossRepo.DeepRequestsBound.Delta_good
    (raises_B 0) LogicUnity.CrossRepo.DeepRequestsBound.Delta_refl δ_mono monotone_const σ
  exact (hR g h hg hh gh x hx).trans (le_max_right _ _)

/-- **`ptValue ≤ evp T15`.** -/
theorem ptValue_le_evp : ptValue ≤ (evp T15 []).val 0 := by
  rw [T15, evp_wrap]
  refine le_trans ?_ ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0))
  rw [copy_act]
  refine le_trans ?_ (le_max_left _ _)
  change deepStem (incr L1 [] 0) Xω 0 kfop 0 ≤ deepStem (incrp L1 [] 0) _ 0 kfop 0
  rw [incrp_L1]
  exact deepStem_le_same _ Xω_good Xω_raises (copy_raises _ _ _) (inner_ge 0) le_rfl
    kfop kfop kfop_good kfop_good.1 (fun _ _ => le_rfl) 0 le_rfl

theorem T15_ok : T15.Ok Top 0 :=
  (desc0_inv desc_T15 DeepRequests.Block.blockRoot_ok Gain2Strict.c0_valid Gain2Strict.c0_stable
    DeepRequests.Block.blockRoot_rank).1

/-- **Every rank of `T15` is at least `ptValue`** (A-R1027's blocking lemma). -/
theorem T15_rank_ge (β : O) (hr : HasRankRaw T15.rows β) : ptValue ≤ β :=
  ptValue_le_evp.trans (evp_le_rank T15 T15_ok hr)

/-- **`Wd = D 1 (Λ 1) 1 < gain 2`.** -/
theorem Wd_lt_gain_two : Wd < BOCutSeries.gain 2 := wd_lt_gain_of_ptRank T15_rank_ge

/-- `evp` of every `Step0`-descendant of `block` is at most gain 2. -/
theorem evp_desc0_le {u : Roots}
    (h : Relation.ReflTransGen LogicUnity.CrossRepo.Gain2StrictDesc.Step0
      DeepRequests.Block.blockRoot u) :
    (evp u []).val 0 ≤ BOCutSeries.gain 2 := by
  obtain ⟨hok, _, _, β, hβ, hr⟩ := desc0_inv h DeepRequests.Block.blockRoot_ok
    Gain2Strict.c0_valid Gain2Strict.c0_stable DeepRequests.Block.blockRoot_rank
  exact (evp_le_rank u hok hr).trans hβ

theorem evp_T15_le_gain_two : (evp T15 []).val 0 ≤ BOCutSeries.gain 2 := evp_desc0_le desc_T15

theorem ptValue_le_gain_two : ptValue ≤ BOCutSeries.gain 2 :=
  ptValue_le_evp.trans evp_T15_le_gain_two

end LogicUnity.CrossRepo.Gain2PtRankWitness

#print axioms LogicUnity.CrossRepo.Gain2PtRankWitness.ptValue_le_evp
#print axioms LogicUnity.CrossRepo.Gain2PtRankWitness.T15_rank_ge
#print axioms LogicUnity.CrossRepo.Gain2PtRankWitness.Wd_lt_gain_two
#print axioms LogicUnity.CrossRepo.Gain2PtRankWitness.evp_desc0_le
#print axioms LogicUnity.CrossRepo.Gain2PtRankWitness.ptValue_le_gain_two
