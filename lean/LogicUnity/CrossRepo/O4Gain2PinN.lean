import LogicUnity.CrossRepo.O3Gain2Bound

/-! Keep the fixed point in the diagonal lemma, not just the type of that point. -/
namespace LogicUnity.CrossRepo.O4Gain2PinN
open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsBound (kfop kfop_good)
open LogicUnity.CrossRepo.Gain2ClosedTypes (ClosedOver nxt nextType mem_range_nextType step_le closedType_of_hier)
open LogicUnity.CrossRepo.TransfiniteClosedTypes (f0 f0_normal)
open LogicUnity.CrossRepo.TransfiniteClosedTypesGain (diag Ty_kfop)
open LogicUnity.CrossRepo.Gain2NestedLevels (good_X0 lifts_X0 it_le_cp)
open LogicUnity.CrossRepo.Gain2ExactClosed1 (X δ)
open LogicUnity.CrossRepo.Gain2CalibPsi (Y1 Y0_eq)
open LogicUnity.CrossRepo.Gain2CalibNest
open LogicUnity.CrossRepo.LevelReachOps (Λ Λ_fine)
open LogicUnity.CrossRepo.O3Gain2Bound
private abbrev O := Ordinal.{0}

/-- A diagonal in the input to an X-head lets us restart the closed-type
argument over the enumerator of its fixed points. -/
theorem rebase {f h g : Op} (cf : Calibrates f (Delta (nxt f)))
    (hh : Exp h) (hg : Exp g) (hr : ∀ s, Hier h 1 s ∈ Set.range f)
    (step : ∀ x, 0 < x → X 0 h x ≤ g x) (s : O) : ClosedOver f (Hier g 1 s) :=
  (closedType_of_hier cf hg (fun x hx =>
    (step_le cf hh (fun t => csInf_le' ⟨TransfiniteClosedTypesGain.lt_hier hh t,hr t⟩) hx).trans
      (step x hx)) s).2

/-- Even the zero trailing index suffices. -/
theorem UK_fixed (K : ℕ) (s : O) : f0 (Hier (UK K 0 kfop) 1 s) = Hier (UK K 0 kfop) 1 s := by
  have dom : ∀ β x : O, β < x → it (X 0) (β+1) kfop x ≤ UK K 0 kfop x := by
    intro β x hx
    calc it (X 0) (β+1) kfop x ≤ deepStem 0 (X 0) 0 kfop x := it_le_cp good_X0.1 kfop_good.1 hx
      _ ≤ deepStem (δ x) (X 0) 0 kfop x := stem_mono good_X0.1 _ kfop_good.1 _ _ zero_le
      _ ≤ Y1 kfop x := by
        rw [Y1, Gain2PtOmegaDeep.pdeep_zero,Y0_eq]; exact le_max_left _ _
      _ ≤ UK K 0 kfop x := by
        rw [UK,Gain2PtOmegaDeep.pdeep_zero]
        exact (Gain2CalibPsi.Y1_good_lifts.1.1 _ (Gain2CalibPsi.Y1_good_lifts.1.exp kfop_good.1) x).le.trans
            ((H_lifts K).2 _ Gain2CalibPsi.Y1_good_lifts.1 _ kfop_good.1 x)
  exact (diag good_X0.1 good_X0.2 Order.IsNormal.id lifts_X0.2 kfop_good.1 (γ0 := 0) Ty_kfop
    ((UK_lifts K 0).1.exp kfop_good.1) dom s).2.2.1

theorem W_closed {K : ℕ} (hk : 1 ≤ K) : ClosedOver (Λ 1) (W K) := by
  refine rebase (Λ_fine 1).cal ((UK_lifts K 0).1.exp kfop_good.1) (ZE K) ?_
    (fun _ hx => UK_le_Z K hk hx) 0
  intro s
  rw [Gain2Level2Upper.Λ1_eq,mem_range_deriv f0_normal]
  exact UK_fixed _ _

theorem W_lt_N (K : ℕ) : W K < N := by
  have h : W K ≤ H (2^(K+2)) Delta (fun _ => 0) kfop 0 :=
    (W_le_Vh K).trans (H_mono (Nat.lt_two_pow_self (n := K+2)).le _ _ _ _)
  exact (h.trans (H_le_nestValue _)).trans_lt (by
    obtain ⟨_,_,a,b⟩ := sandwich (K+2); exact a.trans_le b)

theorem next_le_W {K : ℕ} (hk : 1 ≤ K) : nextType (Λ 1) 0 ≤ W K := by
  obtain ⟨a,e⟩ := (mem_range_nextType (Λ_fine 1).cal _).2 (W_closed hk)
  exact ((Gain2ClosedTypes.nextType_normal (Λ_fine 1).cal).monotone zero_le).trans_eq e

theorem next_lt_N : nextType (Λ 1) 0 < N := (next_le_W (K := 1) le_rfl).trans_lt (W_lt_N _)

theorem Domega_lt_N : DepthHierarchy.D ω f0 0 < N := Gain2CalibPosition.Domega_lt_nextType.trans next_lt_N

theorem escape {b : O} (hb : 0 < b) (h : b < N) : ∃ K x, x < b ∧ b ≤ Z K kfop x := by
  by_contra! hn
  exact h.not_ge (N_least.2 ⟨hb,hn⟩)

theorem not_invariant : ¬ Invariant (DepthHierarchy.D ω f0 0) := fun h => Domega_lt_N.not_ge (N_least.2 h)

theorem next_lt_power : nextType (Λ 1) 0 < N ^ (ω ^ ω) := (cut next_eps).2.mpr next_lt_N.le

#print axioms rebase
#print axioms UK_fixed
#print axioms W_closed
#print axioms W_lt_N
#print axioms next_le_W
#print axioms next_lt_N
#print axioms Domega_lt_N
#print axioms escape
#print axioms not_invariant
#print axioms next_lt_power
end LogicUnity.CrossRepo.O4Gain2PinN
