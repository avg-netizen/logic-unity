-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3EpsilonRoofMultiShort; 107 of 124 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofMultiBuilder

/-! # DotWalls3EpsilonRoofMultiShort

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof.MultiBuilder:
`no_short_after_frame`, `tail_shift`.
-/

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa

open RoadWalls3EpsLaw

open RnCarlsonRecurrence (NoRow2Across)

open scoped Ordinal

variable {R:Rows} {n r:ℕ} {L H Q:O}

namespace MultiBuilder

theorem closed_cut (B:MultiBuilder R n L H Q r) {m:ℕ} (F:MultiFrame R n L Q m 0)
    {u y:O} (uq:u≠Q) (uc:u≤Q+L*(m:O)) (cy:Q+L*(m:O)<y):¬R 2 u y := by
  intro T
  rcases lt_trichotomy u Q with l|eq|high
  · exact B.incoming u l y (le_self_add.trans cy.le) T
  · exact uq eq
  rcases uc.lt_or_eq with l|eq
  · exact B.closed_inner_no_reach F high l
      ((rowsN_laws1 B.base.hR B.base.n1).between (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn T) l.le cy.le)
  · have mp:0<m:=by
      by_contra! no
      have z:m=0:=by omega
      exact uq (by simpa [z] using eq)
    have R1:R 1 (Q+L*(m:O)) (Q+L*(m:O)+1):=by
      apply (rowsN_laws1 B.base.hR B.base.n1).between _ le_self_add (Order.add_one_le_of_lt cy)
      rw [←eq];exact rowsN_mono B.base.hR le_rfl (by decide) B.base.hn T
    exact F.stop m mp le_rfl R1

theorem no_short_after_frame (B:MultiBuilder R n L H Q r) {m:ℕ}
    (F:MultiFrame R n L Q m 0) : ∀ e,0<e→e<L→¬R 2 Q (Q+L*(m:O)+e) := by
  intro e
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro e0 eL h
    let cap:=Q+L*(m:O)
    have N:NoRow2Across R cap e:=by
      intro u hu y uy ye rel
      by_cases eq:u=Q
      · subst u
        obtain ⟨a,rfl⟩:=exists_add_of_le uy.le
        have al:a<e:=(add_lt_add_iff_left _).1 ye
        exact ih a al (by simpa using uy) (al.trans eL) rel
      · exact B.closed_cut F eq hu uy rel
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
    obtain ⟨x, xM, hx⟩ := key.2 ⟨fun _ => cap, fun _ => lt_add_of_pos_right _ e0, fun y yM => by
      rw [ev]
      rintro ⟨y0, ysat⟩
      have ge : ∀ i, cap ≤ y i := fun i => y0.le.trans (ysat.1.monotone (Fin.zero_le i))
      have gt : ∀ i, cap < y i := fun i => y0.trans_le (ysat.1.monotone (Fin.zero_le i))
      have ye : ∀ i, cap + (y i - cap) = y i := fun i => Ordinal.add_sub_cancel_of_le (ge i)
      have small : ∀ i, y i - cap < e := fun i => (add_lt_add_iff_left (cap)).1 (by rw [ye]; exact yM i)
      have mono : StrictMono fun i => y i - cap := fun i j ij =>
        (add_lt_add_iff_left (cap)).1 (by simp only [ye]; exact ysat.1 ij)
      refine (least (fun i => y i - cap) ⟨mono, fun i j r d => ?_⟩).not_gt ((small _).trans eW)
      have rel := ysat.2 i j r d
      have le := rowsN_le B.base.hR (by omega) rel
      rw [← ye i, ← ye j] at rel
      exact (mainStructuralLemmaN B.base.hR B.base.hn e N _ _ ((add_lt_add_iff_left (cap)).1 (by simpa [ye] using gt i))
        ((add_le_add_iff_left (cap)).1 (by rwa [ye, ye])) (small j).le _ (by omega) (by omega)).1 rel⟩
    obtain ⟨A,xA,profile,T,fit⟩:=B.templates 0 (by omega) _ (xM 0)
    have wL:∀ i,w i<L:=fun i=>((sat.1.monotone (Fin.le_last _)).trans_eq wW).trans_lt WL
    have wQ:∀ i,1+w i<Q:=fun i=>(B.base.one_add_lt (wL i)).trans_le B.LQ
    refine (ev _ x).1 (hx (fun i=>A+(1+w i)) (fun i=>fit _ (by simpa using wQ i))) ⟨?_,?_,?_⟩
    · exact xA.trans_le le_self_add
    · exact fun i j ij=>(add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (sat.1 ij))
    · intro i j r d
      have rel:=sat.2 i j r d
      have le:=rowsN_le B.base.hR (by omega) rel
      have tr:=T.tail (1+w i) (1+w j) ((add_le_add_iff_left _).2 le) (wQ j) (Or.inr (zero_lt_one.trans_le le_self_add)) (r.val+1) (by omega) (by omega)
      have R':R (r.val+1) (1+w i) (1+w j):=(hardWall_shiftN B.base.hR B.base.hn B.base.wall_one le (by omega) (by omega)).2 rel
      simpa only [Nat.cast_zero,mul_zero,add_zero] using tr.2 R'

theorem no_across_frame (B:MultiBuilder R n L H Q r) {m:ℕ} (F:MultiFrame R n L Q m 0):
    NoRow2Across R (Q+L*(m:O)) L:=by
  intro u hu y uy ye rel
  by_cases eq:u=Q
  · subst u
    obtain ⟨a,rfl⟩:=exists_add_of_le uy.le
    exact B.no_short_after_frame F a (by simpa using uy) ((add_lt_add_iff_left _).1 ye) rel
  · exact B.closed_cut F eq hu uy rel

theorem tail_shift (B:MultiBuilder R n L H Q r) {m:ℕ} (F:MultiFrame R n L Q m 0)
    {a b:O} (ab:a≤b) (bL:b≤L) (guard:0<m∨0<a) {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (Q+L*(m:O)+a) (Q+L*(m:O)+b)↔R j a b:=by
  rcases eq_zero_or_pos a with rfl|ap
  · rcases eq_zero_or_pos b with rfl|bp
    · exact iff_of_true (rowsN_refl B.base.hR jn _) (rowsN_refl B.base.hR jn _)
    have mp:0<m:=guard.resolve_right (lt_irrefl _)
    have no:¬R j (Q+L*(m:O)+0) (Q+L*(m:O)+b):=fun T=>F.stop m mp le_rfl
      ((rowsN_laws1 B.base.hR B.base.n1).between (rowsN_mono B.base.hR le_rfl j1 jn (by simpa using T))
        le_self_add (Order.add_one_le_of_lt (lt_add_of_pos_right _ bp)))
    have no0:¬R j 0 b:=fun T=>(strict_row_source_isLimit B.base.hR (j:=j) (by omega) jn bp T).bot_lt.false
    exact iff_of_false no no0
  exact mainStructuralLemmaN B.base.hR B.base.hn L (B.no_across_frame F) a b ap ab bL j j1 jn

end MultiBuilder

end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
