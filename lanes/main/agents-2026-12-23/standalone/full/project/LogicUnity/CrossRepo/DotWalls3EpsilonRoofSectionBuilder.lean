-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3EpsilonRoofSectionBuilder; 112 of 131 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSection

/-! # DotWalls3EpsilonRoofSectionBuilder

7 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof.SectionBuilder:
`LogicUnity.CrossRepo.DotWalls3EpsilonRoof.SectionBuilder`, `pos`, `Qbound`, `open_section`.
-/

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa

open RoadWalls3EpsLaw

open RnCarlsonRecurrence (NoRow2Across)

open scoped Ordinal

variable {R:Rows} {n:ℕ} {L H Q W:O}

structure SectionBuilder (R:Rows) (n:ℕ) (L H Q W:O):Prop where
  base:Base R n L
  one:R 1 L H
  greatest:∀ z,R 1 L z→z≤H
  LQ:L≤Q
  QH:Q≤H
  stem:Section R n Q W H
  templates:∀ b<Q,∃ A,b<A∧FullSection R n A W H∧SectionEq R n Q A W∧∀ a<W+Q,A+a<Q

namespace SectionBuilder

theorem pos (B:SectionBuilder R n L H Q W):0<Q:=B.base.pos.trans_le B.LQ

theorem Qbound (B:SectionBuilder R n L H Q W) {t:O} (T:R 1 Q t):t≤H:=
  B.greatest t (rowsN_trans B.base.hR le_rfl B.base.n1
    ((rowsN_laws1 B.base.hR B.base.n1).between B.one B.LQ B.QH) T)

theorem no_short (B:SectionBuilder R n L H Q W) : ∀ e,0<e→e<L→¬R 2 Q (Q+W+e) := by
  intro e
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro e0 eL h
    let cap:=Q+W
    have N:NoRow2Across R cap e:=by
      intro u hu y uy ye rel
      by_cases eq:u=Q
      · subst u
        obtain ⟨a,rfl⟩:=exists_add_of_le uy.le
        have al:a<e:=(add_lt_add_iff_left _).1 ye
        exact ih a al (by simpa using uy) (al.trans eL) rel
      · exact B.stem.closed_cut B.base.hR B.base.hn eq hu uy rel
    obtain ⟨V, ⟨q, D, ⟨w, sat, wW⟩, least⟩, eW, WL⟩ := B.base.lim e eL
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
    obtain ⟨A,xA,T,same,fit⟩:=B.templates _ (xM 0)
    have wL:∀ i,w i<L:=fun i=>((sat.1.monotone (Fin.le_last _)).trans_eq wW).trans_lt WL
    have wQ:∀ i,1+w i<Q:=fun i=>(B.base.one_add_lt (wL i)).trans_le B.LQ
    refine (ev _ x).1 (hx (fun i=>A+W+(1+w i)) (fun i=>by rw [add_assoc];exact fit _ ((add_lt_add_iff_left _).2 (wQ i)))) ⟨?_,?_,?_⟩
    · exact xA.trans_le (le_self_add.trans le_self_add)
    · exact fun i j ij=>(add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (sat.1 ij))
    · intro i j r d
      have rel:=sat.2 i j r d
      have le:=rowsN_le B.base.hR (by omega) rel
      have tr:=T.shift (1+w i) (1+w j) ((add_le_add_iff_left _).2 le) (r.val+1) (by omega) (by omega)
      have R':R (r.val+1) (1+w i) (1+w j):=(hardWall_shiftN B.base.hR B.base.hn B.base.wall_one le (by omega) (by omega)).2 rel
      exact tr.2 R'

theorem no_across_frame (B:SectionBuilder R n L H Q W):
    NoRow2Across R (Q+W) L:=by
  intro u hu y uy ye rel
  by_cases eq:u=Q
  · subst u
    obtain ⟨a,rfl⟩:=exists_add_of_le uy.le
    exact B.no_short a (by simpa using uy) ((add_lt_add_iff_left _).1 ye) rel
  · exact B.stem.closed_cut B.base.hR B.base.hn eq hu uy rel

theorem tail_shift (B:SectionBuilder R n L H Q W)
    {a b:O} (ab:a≤b) (bL:b≤L) {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (Q+W+a) (Q+W+b)↔R j a b:=by
  rcases eq_zero_or_pos a with rfl|ap
  · rcases eq_zero_or_pos b with rfl|bp
    · exact iff_of_true (rowsN_refl B.base.hR jn _) (rowsN_refl B.base.hR jn _)
    have no:¬R j (Q+W+0) (Q+W+b):=fun T=>B.stem.outside _ (lt_add_of_pos_right _ B.stem.Wpos) le_rfl _ (lt_add_one _)
      ((rowsN_laws1 B.base.hR B.base.n1).between (rowsN_mono B.base.hR le_rfl j1 jn (by simpa using T))
        le_self_add (Order.add_one_le_of_lt (lt_add_of_pos_right _ bp)))
    have no0:¬R j 0 b:=fun T=>(strict_row_source_isLimit B.base.hR (j:=j) (by omega) jn bp T).bot_lt.false
    exact iff_of_false no no0
  exact mainStructuralLemmaN B.base.hR B.base.hn L (B.no_across_frame) a b ap ab bL j j1 jn

theorem open_section (B:SectionBuilder R n L H Q W) {d:O} (dL:d≤L)
    (reach:∀ b<d,R 1 Q (Q+W+b)):OpenSection R n Q W H d:=by
  refine ⟨B.stem,?_,?_,fun a b ab bd j j1 jn=>B.tail_shift ab (bd.le.trans dL) j1 jn⟩
  · intro b hb
    rcases lt_or_ge b W with low|high
    · exact (rowsN_laws1 B.base.hR B.base.n1).between B.stem.capReach le_self_add ((add_le_add_iff_left _).2 low.le)
    · obtain ⟨a,rfl⟩:=exists_add_of_le high
      rw [←add_assoc];exact reach a ((add_lt_add_iff_left _).1 hb)
  · intro b bp bl T
    obtain ⟨a,rfl⟩:=exists_add_of_le bp.le
    have ap:0<a:=by simpa using bp
    exact B.no_short a ap (((add_lt_add_iff_left _).1 bl).trans_le dL) (by rwa [add_assoc])

end SectionBuilder

end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
