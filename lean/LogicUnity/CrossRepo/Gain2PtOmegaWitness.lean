import LogicUnity.CrossRepo.Gain2PtOmegaLimit

/-! **`T15` under `evq`: transfinite per-point head counts below gain 2** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-PTOMEGA-draft.md`).

In `T15 = wrap (copy (copy nil L1) L1)` the inner head's list is `L1 = req 0 k' nil`, of
value `k' + ω^s` at the point `s` (A-R1027's remark: "`ω^s` trailing leaves"). `evq` reads
it as `ω^s` trailing per-point chains of heads with list `k'`:

  Ψ g s = pdeep (ω^s) dh Delta 0 g s     (`dh`: the plain `δ`-head, `δ = incr k'`),

a head count that is transfinite and depends on the point. A-R1029's `evp` read the same
head as `ptStem δ = pdeep 1 dh` (one per-point chain).

* `inner_ge`: the inner head's `evq` stem dominates `Ψ`;
* `ptOmegaValue_le_evq`: `ptOmegaValue = deepStem (incr L1 0) Ψ 0 kfop 0 ≤ evq T15`;
* **`ptOmegaValue_le_gain_two`**: `ptOmegaValue ≤ gain 2`;
* `ptValue_le_ptOmegaValue`: A-R1029's `ptValue ≤ ptOmegaValue` (`Xω ≤ Ψ` pointwise);
* `evq_desc0_le`: `evq u ≤ gain 2` for every `Step0`-descendant `u` of `block`. -/
namespace LogicUnity.CrossRepo.Gain2PtOmegaWitness

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (Val Val.act_zero pStem pchain pchain_succ incr look)
open LogicUnity.CrossRepo.DeepRequests (Term Items Body Roots Top)
open LogicUnity.CrossRepo.DeepRequestsBound (TLe TGood kfop kfop_good deepStem_le wrap Delta_good
  Delta_refl)
open LogicUnity.CrossRepo.DeepRequestsLimit (Delta_reg)
open LogicUnity.CrossRepo.Gain2PtOmegaDeep
open LogicUnity.CrossRepo.Gain2PtOmegaValue
open LogicUnity.CrossRepo.Gain2HeadCountOmega (Xω δ_mono)
open LogicUnity.CrossRepo.Gain2HeadCountWitness (T15 L1 ptValue desc_T15)
open LogicUnity.CrossRepo.Gain2ExactClosed1 (δ)
open LogicUnity.CrossRepo.Gain2CalibrationChain (k')
open LogicUnity.CrossRepo.Gain2StrictDesc (desc0_inv)
open LogicUnity.CrossRepo.Gain2PtRankValue (mx)

private abbrev O := Ordinal.{0}

/-- The plain head over `k'` (increment `δ`), as a head map. -/
noncomputable def dh : Map := hd δ (fun _ _ _ _ => 0)

theorem dh_rmap : RMap dh := hd_rmap δ_mono wmap_zero

/-- **The per-point transfinite head count of the inner head of `T15`.** -/
noncomputable def Ψ : Transformer := pv (fun s => ω^s) dh Delta (fun _ => 0)

/-- `T15`'s value with the inner head read by `Ψ`. -/
noncomputable def ptOmegaValue : O := deepStem (incr L1 [] 0) Ψ 0 kfop 0

theorem rs_Delta : RS Delta := ⟨raises_B 0, Delta_good, Delta_refl, Delta_reg⟩

theorem opow_mono : Monotone (fun s : O => ω^s) := fun _ _ h => opow_le_opow_right omega0_pos h

theorem Ψ_raises : Raises Ψ := fun g hg s =>
  ((pdeep_rmap dh_rmap (ω^s)).rs Delta _ rs_Delta monotone_const).1 g hg s

theorem Ψ_good : TGood Ψ := fun g hg =>
  ⟨fun x => (hg.1 x).trans (Ψ_raises g hg.1 x),
    (pv_wmap dh_rmap opow_mono).mono Delta _ rs_Delta monotone_const g hg⟩

theorem incq_k' : incq k' [] = δ := funext fun _ => rfl

theorem incq_L1 : incq L1 [] = incr L1 [] := funext fun _ => rfl

theorem exq_L1 : exq L1 [] = pv (fun s => ω^s) (hq k' []) := by
  change pv (fun s => ω^((evq (.nil : Items) ([]++[s])).val (look ([]++[s]) 0))) (hq k' []) = _
  rfl

theorem dh_le_hq (σ : O) : MLe σ dh (hq k' []) := by
  unfold hq; rw [incq_k']; exact hd_le (fun _ => le_rfl) (mle_zero _)

/-- **The inner head of `T15` is read at least as `Ψ`.** -/
theorem inner_ge (σ : O) : TLe σ Ψ (evq (.copy .nil L1 : Body) []).stem := by
  rw [copy_stem]
  have h := pv_le (c := fun s => ω^s) (c' := fun s => ω^s) dh_rmap (hq_reg k' []) (fun _ => le_rfl) (dh_le_hq σ) Delta Delta
    (fun _ => 0) (fun _ => 0) rs_Delta rs_Delta monotone_const monotone_const (Delta_refl σ)
    (fun _ => le_rfl)
  rw [← exq_L1] at h
  exact hd_ge_right h

theorem evq_wrap (b : Body) : (evq (wrap b) []).val 0 = ω^ω^((evq b []).act kfop 0) := by
  change 0 + ω^(0 + ω^((evq b []).act kfop 0)) = _
  simp only [zero_add]

/-- **`ptOmegaValue ≤ evq T15`.** -/
theorem ptOmegaValue_le_evq : ptOmegaValue ≤ (evq T15 []).val 0 := by
  rw [T15, evq_wrap]
  refine le_trans ?_ ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0))
  rw [copy_act]
  refine le_trans ?_ (le_max_left _ _)
  change deepStem (incr L1 [] 0) Ψ 0 kfop 0 ≤ deepStem (incq L1 [] 0) _ 0 kfop 0
  rw [incq_L1]
  exact deepStem_le le_rfl Ψ_good Ψ_raises (exps (.copy .nil L1 : Body) []) (inner_ge 0) le_rfl
    kfop kfop kfop_good kfop_good.1 (fun _ _ => le_rfl) 0 le_rfl

theorem T15_ok : T15.Ok Top 0 :=
  (desc0_inv desc_T15 DeepRequests.Block.blockRoot_ok Gain2Strict.c0_valid Gain2Strict.c0_stable
    DeepRequests.Block.blockRoot_rank).1

/-- `evq` of every `Step0`-descendant of `block` is at most gain 2. -/
theorem evq_desc0_le {u : Roots}
    (h : Relation.ReflTransGen LogicUnity.CrossRepo.Gain2StrictDesc.Step0
      DeepRequests.Block.blockRoot u) :
    (evq u []).val 0 ≤ BOCutSeries.gain 2 := by
  obtain ⟨hok, _, _, β, hβ, hr⟩ := desc0_inv h DeepRequests.Block.blockRoot_ok
    Gain2Strict.c0_valid Gain2Strict.c0_stable DeepRequests.Block.blockRoot_rank
  exact (evq_le_rank u hok hr).trans hβ

/-- **`ptOmegaValue ≤ gain 2`.** -/
theorem ptOmegaValue_le_gain_two : ptOmegaValue ≤ BOCutSeries.gain 2 :=
  ptOmegaValue_le_evq.trans (evq_desc0_le desc_T15)

/-! ### Comparison with A-R1029's `ptValue` -/

/-- The plain chains over `k'` are below the chains of `dh`-heads. -/
theorem pchain_le_pit (σ : O) : ∀ n,
    TLe σ (pchain δ Delta (fun _ => 0) n) (pit 0 dh Delta (fun _ => 0) n)
  | 0 => by
    rw [pit_zero, pdeep_zero]
    exact hd_ge_left rs_Delta rs_Delta (Delta_refl σ) (fun _ => le_rfl)
  | n+1 => by
    rw [pchain_succ, pit_succ, pdeep_zero]
    have r := iter_rs (V := fun _ => 0) (pdeep_rmap dh_rmap 0) rs_Delta monotone_const n
    have pr := LogicUnity.CrossRepo.DeepRequestsBound.pchain_regular (V := fun _ => 0) Delta_good (raises_B 0)
      Delta_refl δ_mono monotone_const n
    have rr : RS (pchain δ Delta (fun _ => 0) n) :=
      ⟨LogicUnity.CrossRepo.DeepRequestsValue.pchain_raises _ (raises_B 0) _ n, pr.1, pr.2,
        LogicUnity.CrossRepo.Gain2PtRankValue.pchain_reg (V := fun _ => 0) Delta_reg Delta_good
          (raises_B 0) Delta_refl δ_mono monotone_const n⟩
    exact hd_ge_left rr r (pchain_le_pit σ n) (fun _ => le_rfl)

/-- **`Xω ≤ Ψ`**: one per-point chain is below `ω^s` of them. -/
theorem Xω_le_Ψ (σ : O) : TLe σ Xω Ψ := by
  intro g h hg hh gh x hx
  change (⨆ n : ℕ, pchain δ Delta (fun _ => 0) n g x) ≤ pdeep (ω^x) dh Delta (fun _ => 0) h x
  refine Ordinal.iSup_le fun n => ?_
  have h1 := pchain_le_pit σ n g h hg hh gh x hx
  have h2 : pit 0 dh Delta (fun _ => 0) n h x ≤ pdeep (0+1) dh Delta (fun _ => 0) h x := by
    rw [pdeep_succ]; exact Ordinal.le_iSup (fun n => pit 0 dh Delta (fun _ => 0) n h x) n
  refine h1.trans (h2.trans (pdeep_mono dh_rmap rs_Delta monotone_const hh x _ ?_))
  rw [zero_add]; exact Order.one_le_iff_pos.2 (opow_pos x omega0_pos)

/-- **A-R1029's value is below the new one.** -/
theorem ptValue_le_ptOmegaValue : ptValue ≤ ptOmegaValue :=
  deepStem_le le_rfl LogicUnity.CrossRepo.Gain2HeadCountOmega.Xω_good
    LogicUnity.CrossRepo.Gain2HeadCountOmega.Xω_raises Ψ_raises (Xω_le_Ψ 0) le_rfl
    kfop kfop kfop_good kfop_good.1 (fun _ _ => le_rfl) 0 le_rfl

end LogicUnity.CrossRepo.Gain2PtOmegaWitness

#print axioms LogicUnity.CrossRepo.Gain2PtOmegaWitness.inner_ge
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaWitness.ptOmegaValue_le_evq
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaWitness.ptOmegaValue_le_gain_two
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaWitness.evq_desc0_le
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaWitness.ptValue_le_ptOmegaValue
