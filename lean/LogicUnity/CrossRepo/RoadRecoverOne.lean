import LogicUnity.CrossRepo.RoadRecoverRank

/-!
# RECOVER, one point: every two movers show the same patterns on one arbitrary point

* `fixed_iff`: a mover of a limit rank fixes an ordinal below the rank iff the ordinal is below its critical point. (The orbit of the critical point is cofinal in the rank.)
* `one_iff`: a pattern on one point is shown by a mover iff the point is not below itself and for some number m exactly the programs whose critical point has a number ≥ m fix it. The numbers `index H w` are computed from the tables;
  the right side does not mention the mover or the rank.
* **`one_invariant`**: two movers, at any two limit ranks, show the same patterns on one point, for every set of codes, also an infinite one.
* `one_named`: such a pattern is shown on a critical name, or it is "all listed programs fix the point".

Nothing is said about two or more points. There equations a(x) = y with x ≠ y occur; on one point they do not.
-/

namespace LogicUnity.CrossRepo.RoadRecover

open LogicUnity.TrackA ZFSet Ordinal Order
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon AppRibbonCopy RealizeLaverLists
open LaverFBridge AppDyadicCritical RealizeQiSource RealizeAbstractTables

universe u v w w'

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o} {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

/-- **A mover fixes exactly the points below its critical point.** -/
theorem fixed_iff (a : (universeAlgebra ho).A) (x : Set.Iio o) : (universeAlgebra ho).act a x = x ↔ x < (universeAlgebra ho).crit a := by
  refine ⟨fun h => ?_, (universeAlgebra ho).crit_fix a x⟩
  by_contra l
  have k (n : ℕ) : criticalSeq a.val n ≤ x := by
    induction n with
    | zero => exact not_lt.mp l
    | succ n ih => rw [← h]; exact ((universeAlgebra ho).act_strictMono a).monotone ih
  obtain ⟨n, hn⟩ := Strong.cofinal (a := a.val) a.prop x
  exact absurd hn (not_lt.mpr (k n))

variable {ι : Type w} [Unique ι] (H : Leveled) (z : (universeAlgebra ho).A) (z' : (universeAlgebra ho').A) (W : Set Code) (P : Pattern ι)

/-- **The patterns on one point.** -/
theorem one_iff : Observes (universeComp ho) z W P ↔
    ¬ P.lt default default ∧ ∃ m : ℕ, ∀ w ∈ W, P.move w default default ↔ m ≤ RealizeQiComparison.index H w := by
  have crit (w : Code) := RealizeQiUniversality.critical H z (universeLaws ho) w
  have mono := RealizeAbstractTables.strict (universeAlgebra ho) z
  constructor
  · rintro ⟨x, h, k⟩
    refine ⟨fun c => lt_irrefl _ ((h _ _).mpr c), ?_⟩
    have e := chart_cofinal z (x default)
    classical
    refine ⟨Nat.find e, fun w hw => ?_⟩
    rw [← k w hw, fixed_iff, crit, Nat.find_le_iff]
    exact ⟨fun l => ⟨_, le_rfl, l⟩, fun ⟨n, l, i⟩ => i.trans_le (mono.monotone l)⟩
  · rintro ⟨h, m, k⟩
    have s (x : Set.Iio o) (hx : ∀ n, x < RealizeAbstractTables.gamma (universeAlgebra ho) z n ↔ m ≤ n) : Observes (universeComp ho) z W P := by
      refine ⟨fun _ => x, fun i j => ?_, fun w hw i j => ?_⟩
      · rw [Unique.eq_default i, Unique.eq_default j]; exact iff_of_false (lt_irrefl _) h
      · rw [Unique.eq_default i, Unique.eq_default j, k w hw, fixed_iff, crit, hx]
    rcases m with _ | m
    · have c : ω < ((universeAlgebra ho).crit z).val := Strong.above_omega (a := z.val) z.prop
      have b : (0 : Ordinal.{u}) < o := (omega0_pos.trans c).trans (Set.mem_Iio.mp ((universeAlgebra ho).crit z).prop)
      have g : (⟨0, b⟩ : Set.Iio o) < RealizeAbstractTables.gamma (universeAlgebra ho) z 0 := Subtype.coe_lt_coe.mp (omega0_pos.trans c)
      exact s ⟨0, b⟩ fun n => iff_of_true (g.trans_le (mono.monotone (Nat.zero_le n))) (Nat.zero_le n)
    · exact s (RealizeAbstractTables.gamma (universeAlgebra ho) z m) fun n => mono.lt_iff_lt.trans Nat.lt_iff_add_one_le

/-- **Two movers, at any two limit ranks, show the same patterns on one point.** -/
theorem one_invariant : Observes (universeComp ho) z W P ↔ Observes (universeComp ho') z' W P :=
  (one_iff (levelled z) z W P).trans (one_iff (levelled z) z' W P).symm

/-- A pattern on one point is shown on a critical name, or all listed programs fix the point. -/
theorem one_named : Observes (universeComp ho) z W P ↔
    ObservesNamed (universeComp ho) z W P ∨ ¬ P.lt default default ∧ ∀ w ∈ W, P.move w default default := by
  have H := levelled z
  have mono := RealizeAbstractTables.strict (universeAlgebra ho) z
  constructor
  · intro h
    obtain ⟨h, m, k⟩ := (one_iff H z W P).mp h
    rcases m with _ | m
    · exact .inr ⟨h, fun w hw => (k w hw).mpr (Nat.zero_le _)⟩
    · refine .inl ⟨fun _ => m, fun i j => ?_, fun w hw i j => ?_⟩
      · rw [Unique.eq_default i, Unique.eq_default j]; exact iff_of_false (lt_irrefl _) h
      · rw [Unique.eq_default i, Unique.eq_default j, k w hw, fixed_iff, RealizeQiUniversality.critical H z (universeLaws ho) w, mono.lt_iff_lt]
        exact Nat.lt_iff_add_one_le
  · rintro (h | ⟨h, k⟩)
    · exact observesNamed_observes z h
    · exact (one_iff H z W P).mpr ⟨h, 0, fun w hw => iff_of_true (k w hw) (Nat.zero_le _)⟩

/-- On one point no program sends a listed point to another one: the only facts are "fixed" and "not fixed". The pattern "fixed by the generator" and its opposite are both shown. -/
theorem one_both : (∃ P : Pattern Unit, Observes (universeComp ho) z {Code.gen} P ∧ P.move Code.gen () ()) ∧
    ∃ P : Pattern Unit, Observes (universeComp ho) z {Code.gen} P ∧ ¬ P.move Code.gen () () := by
  refine ⟨⟨fixedPoint, rank_fixed z, rfl⟩, ⟨fun _ _ => False, fun _ _ _ => False⟩, ⟨fun _ => (universeAlgebra ho).crit z, fun _ _ => iff_of_false (lt_irrefl _) id, ?_⟩, id⟩
  rintro w rfl _ _
  exact iff_of_false (fun h => ((universeAlgebra ho).crit_lt z).ne' h) id

end LogicUnity.CrossRepo.RoadRecover

#print axioms LogicUnity.CrossRepo.RoadRecover.fixed_iff
#print axioms LogicUnity.CrossRepo.RoadRecover.one_iff
#print axioms LogicUnity.CrossRepo.RoadRecover.one_invariant
#print axioms LogicUnity.CrossRepo.RoadRecover.one_named
#print axioms LogicUnity.CrossRepo.RoadRecover.one_both
