import LogicUnity.CrossRepo.DotWalls3EpsilonRoofLongBase
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source Walls3LocalizedIsoReflection
open RnCarlsonRecurrence (NoRow2Across)
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
local notation "P" => L*ω+L
local notation "Q" => P*ω
theorem no_short_second (B:LongBase R n L H) : ∀ e,0<e → e<L → ¬R 2 Q (Q+e) := by
  intro e
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro e0 eL h
    have N : NoRow2Across R Q e := by
      intro u hu y uy ye r
      rcases hu.lt_or_eq with l | rfl
      · exact cap_omega_cut B.base u l y uy.le r
      · obtain ⟨d, rfl⟩ := exists_add_of_le uy.le
        have de := (add_lt_add_iff_left _).1 ye
        exact ih d de (by simpa using uy) (de.trans eL) r
    obtain ⟨W, ⟨q, D, ⟨w, sat, wW⟩, least⟩, eW, WL⟩ := B.base.lim e eL
    let Test : (ℕ → O) → Prop := fun v => v (q + 1) < v 0 ∧ SatPos R n q D (fun i => v i.val)
    obtain ⟨χ, χs, χP⟩ := definableN (rows := R) (level := n) (N := q + 1 + 1) (by omega) Set.univ Test (by
      intro u _ v _ s
      have lt : ∀ i < q + 1 + 1, ∀ j < q + 1 + 1, (u i < u j ↔ v i < v j) := fun i hi j hj => by
        rw [← not_le, ← not_le, (s j hj i hi).1]
      refine and_congr (lt _ (by omega) _ (by omega)) (and_congr ?_ ?_)
      · exact forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ =>
          lt _ (by omega) _ (by omega)
      · exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun r => imp_congr_right fun _ =>
          (s i (by omega) j (by omega)).2 _ (by omega) (by omega))
    have key := ((B.base.hR.2 2 (by decide) B.base.hn _ _).1 h).2 [1, q + 1] le_rfl 0 (.neg χ)
      (by simpa [OriginalProblems.Patterns.Matrix.inScope, Nat.add_comm, Nat.add_left_comm] using χs)
      (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero i))
    rw [sigma_two, sigma_two] at key
    have ev : ∀ (y : Fin (q + 1) → O) (x : Fin 1 → O),
        (OriginalProblems.Patterns.Matrix.neg χ).eval R (· ≤ n) false (push (q + 1) y (push 1 x fun _ => 0)) ↔
          ¬ (x 0 < y 0 ∧ SatPos R n q D y) := by
      intro y x
      refine not_congr ((χP _ trivial).trans ?_)
      have e1 : push (q + 1) y (push 1 x fun _ => 0) (q + 1) = x 0 := by
        rw [push_ge_N _ _ le_rfl, Nat.sub_self, push_lt_N _ _ Nat.one_pos]; rfl
      have e2 : (fun i : Fin (q + 1) => push (q + 1) y (push 1 x fun _ => 0) i.val) = y := by
        funext i; rw [push_lt_N _ _ i.2]
      have e3 : push (q + 1) y (push 1 x fun _ => 0) 0 = y 0 := by rw [push_lt_N _ _ (Nat.succ_pos q)]; rfl
      show _ ∧ _ ↔ _
      rw [e1, e2, e3]
    obtain ⟨x, xM, hx⟩ := key.2 ⟨fun _ => Q, fun _ => lt_add_of_pos_right _ e0, fun y yM => by
      rw [ev]
      rintro ⟨y0, ysat⟩
      have ge : ∀ i, Q ≤ y i := fun i => y0.le.trans (ysat.1.monotone (Fin.zero_le i))
      have gt : ∀ i, Q < y i := fun i => y0.trans_le (ysat.1.monotone (Fin.zero_le i))
      have ye : ∀ i, Q + (y i - Q) = y i := fun i => Ordinal.add_sub_cancel_of_le (ge i)
      have small : ∀ i, y i - Q < e := fun i => (add_lt_add_iff_left (Q)).1 (by rw [ye]; exact yM i)
      have mono : StrictMono fun i => y i - Q := fun i j ij =>
        (add_lt_add_iff_left (Q)).1 (by simp only [ye]; exact ysat.1 ij)
      refine (least (fun i => y i - Q) ⟨mono, fun i j r d => ?_⟩).not_gt ((small _).trans eW)
      have rel := ysat.2 i j r d
      have le := rowsN_le B.base.hR (by omega) rel
      rw [← ye i, ← ye j] at rel
      exact (mainStructuralLemmaN B.base.hR B.base.hn e N _ _ ((add_lt_add_iff_left (Q)).1 (by simpa [ye] using gt i))
        ((add_le_add_iff_left (Q)).1 (by rwa [ye, ye])) (small j).le _ (by omega) (by omega)).1 rel⟩
    obtain ⟨k,hk⟩:=lt_mul_nat (xM 0)
    have wL:∀ i,w i<L:=fun i=>((sat.1.monotone (Fin.le_last i)).trans_eq wW).trans_lt WL
    refine (ev _ x).1 (hx (fun i=>P*(k:O)+w i) fun i=>?_ ) ⟨?_,?_,?_⟩
    · have wl:w i<P:=(wL i).trans (B.base.L_lt_top.trans_le le_self_add)
      exact ((add_lt_add_iff_left _).2 wl).trans_le (by rw [←mul_succ_right P k];exact (B.period_lt (k+1)).le)
    · exact hk.trans_le le_self_add
    · exact fun i j ij=>(add_lt_add_iff_left _).2 (sat.1 ij)
    · intro i j r d
      have rel:=sat.2 i j r d
      exact (cap_shift_mul B.base k (rowsN_le B.base.hR (by omega) rel) (by omega) (by omega)).2 rel

theorem no_across_second (B:LongBase R n L H):NoRow2Across R Q L:=by
  intro u hu y uy yl r
  rcases hu.lt_or_eq with lt|rfl
  · exact cap_omega_cut B.base u lt y uy.le r
  obtain ⟨d,rfl⟩:=exists_add_of_le uy.le
  exact no_short_second B d (by simpa using uy) ((add_lt_add_iff_left _).1 yl) r

theorem shift_second (B:LongBase R n L H) {a b:O} (ap:0<a) (ab:a≤b) (bL:b≤L)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (Q+a) (Q+b) ↔ R j a b :=
  mainStructuralLemmaN B.base.hR B.base.hn L (no_across_second B) a b ap ab bL j j1 jn

#print axioms no_short_second
#print axioms shift_second
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
