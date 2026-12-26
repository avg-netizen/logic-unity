-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeResidueRigidity; 128 of 147 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.RelativeKappaWallRecurrence
import LogicUnity.CrossRepo.RelativeRowTwoReach

/-! # DotRelativeResidueRigidity

5 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeResidueRigidity:
`RootWitness`, `rootWitness_of_wall`, `shifted_witness_closed`, `anchored_residue_rigid`.
-/

namespace LogicUnity.CrossRepo.DotRelativeResidueRigidity

open Classical Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_refl rel1_le rel2_le rel2_le_rel1)

open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight RelativeMinShift

open RelativeKappaWallRecurrence RelativeRowTwoLaws RelativeRowTwoSkeleton RelativeRowTwoReach

/-- A finite witness anchored at a component's root can use points up
to its wall. It need not have maximum equal to the root. -/
structure RootWitness (ρ c w : O) (S : Finset O) : Prop where
  closed : IsRhoClosed ρ (↑S:Set O)
  root_mem : c∈S
  high : ∀ x∈S,x≤w
  rigid : ∀ f : O→O, IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S:Set O) f → c≤f c

theorem rootWitness_of_wall {ρ c w : O} (p : 0<ρ) (M : Min1 (rel1 ρ) c)
    (R : IsLh (rel1 ρ) c w) (W : RelWitnessed ρ w) :
    ∃ S : Finset O, RootWitness ρ c w S := by
  classical
  rcases (rel1_le R.1).lt_or_eq with cw|eq
  · obtain ⟨T,Tc,wt,TB,TR⟩ := W
    let S := insert c T
    have cd := DotAnswerCoreWall.proper_rel1_dvd p cw R.1
    have cC := single_closed p cd
    have sc : IsRhoClosed ρ (↑S:Set O) := by
      simpa [S,Set.union_comm] using lemma_2_2_4_union cC Tc
    have cm : c∈S := by simp [S]
    have wm : w∈S := Finset.mem_insert_of_mem wt
    refine ⟨S,⟨sc,cm,?_,?_⟩⟩
    · intro x xm
      rcases Finset.mem_insert.1 xm with rfl|xm
      · exact cw.le
      · exact TB x xm
    · intro f F
      have keep := TR f (restrict_cover F (fun _ h=>Finset.mem_insert_of_mem h) Tc)
      exact le_of_not_gt fun lt=>no_rel1_across_min1 M lt
        (cw.le.trans keep) ((F.2.2 c cm w wm).1 R.1)
  · subst w
    obtain ⟨T,Tc,ct,TB,TR⟩ := W
    exact ⟨T,⟨Tc,ct,TB,TR⟩⟩

theorem shifted_witness_closed {ρ u : O} (p : 0<ρ) (D : ρ∣u)
    {S : Finset O} (T : IsRhoClosed ρ (↑S:Set O)) :
    IsRhoClosed ρ (↑(insert u (S.image (u+·))):Set O) := by
  classical
  apply (lemma_2_2_3_f0 p).2
  intro z zm
  change z∈insert u (S.image (u+·)) at zm
  rcases Finset.mem_insert.1 zm with rfl|zm
  · rw [(fOp_zero_eq_self_iff_dvd p).2 D]
    exact Finset.mem_insert_self _ _
  · obtain ⟨x,xm,rfl⟩ := Finset.mem_image.1 zm
    rw [relative_fOp_shift_grid p D]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((lemma_2_2_3_f0 p).1 T x xm))

/-- Unshifting a covering with the anchor present preserves the
geometry even for offset zero; both rows at zero are reflexive only. -/
theorem unshift_anchored_cover {ρ k u : O} (p : 0<ρ) (rk : ρ∣k)
    (T : RelSmallIntervals ρ k) (ud : k∣u) {S : Finset O}
    (C : IsRhoClosed ρ (↑S:Set O)) (B : ∀ x∈S,x≤k)
    {f : O→O} (F : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑(insert u (S.image (u+·))):Set O) f)
    (fd : k∣f u) (hi : ∀ x∈S, f (u+x)≤f u+k) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S:Set O) (fun t=>f (u+t)-f u) := by
  classical
  have mu : u∈insert u (S.image (u+·)) := Finset.mem_insert_self _ _
  have mem (x : O) (xm : x∈S) : u+x∈insert u (S.image (u+·)) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ xm)
  let g (x : O) := f (u+x)-f u
  have low (x : O) (xm : x∈S) : f u≤f (u+x) :=
    F.2.1.1.monotoneOn mu (mem x xm) le_self_add
  have eq (x : O) (xm : x∈S) : f u+g x=f (u+x) := Ordinal.add_sub_cancel_of_le (low x xm)
  have gp (x : O) (xm : x∈S) (xp : 0<x) : 0<g x := (add_lt_add_iff_left (f u)).1 (by
    rw [add_zero,eq x xm]
    exact F.2.1.1 mu (mem x xm) (lt_add_of_pos_right _ xp))
  refine ⟨C,⟨?_,?_⟩,?_⟩
  · intro x xm y ym xy
    apply (add_lt_add_iff_left (f u)).1
    rw [eq x xm,eq y ym]
    exact F.2.1.1 (mem x xm) (mem y ym) ((add_lt_add_iff_left u).2 xy)
  · intro x xm y ym i ip
    have fm := F.2.1.2 _ (mem x xm) _ (mem y ym) i ip
    rw [relative_fOp_shift_grid p (rk.trans ud),add_right_inj] at fm
    conv at fm => rhs; lhs; rw [←eq x xm,relative_fOp_shift_grid p (rk.trans fd)]
    rw [←eq y ym,add_right_inj] at fm
    exact fm
  · intro x xm y ym
    rcases eq_zero_or_pos x with rfl|xp
    · exact ⟨fun r=>by rw [rel1_zero_eq p r]; exact rel1_refl _ _,
        fun r=>by rw [rel1_zero_eq p (rel2_le_rel1 r)]; exact rel2_refl _ _⟩
    · rcases le_or_gt x y with xy|yx
      · have src := T.shift u ud x y xp xy (B y ym)
        have gxgy : g x≤g y := (add_le_add_iff_left (f u)).1 (by
          rw [eq x xm,eq y ym]
          exact F.2.1.1.monotoneOn (mem x xm) (mem y ym) ((add_le_add_iff_left u).2 xy))
        have gyk : g y≤k := (add_le_add_iff_left (f u)).1 ((eq y ym).trans_le (hi y ym))
        have dst := T.shift (f u) fd (g x) (g y) (gp x xm xp) gxgy gyk
        rw [eq x xm,eq y ym] at dst
        exact ⟨fun r=>dst.1.1 ((F.2.2 _ (mem x xm) _ (mem y ym)).1 (src.1.2 r)),
          fun r=>dst.2.1 ((F.2.2 _ (mem x xm) _ (mem y ym)).2 (src.2.2 r))⟩
      · exact ⟨fun r=>(yx.not_ge (rel1_le r)).elim,fun r=>(yx.not_ge (rel2_le r)).elim⟩

/-- Wall-anchored witnesses give precisely the rigidity the reverse
chart needs. If an image escapes its cell the pin bound is automatic;
otherwise, a row-one edge out of the anchor keeps all relevant support
inside that cell. -/
theorem anchored_residue_rigid {ρ k u c w : O} (p : 0<ρ) (kp : 0<k)
    (rk : ρ∣k) (T : RelSmallIntervals ρ k)
    (dvd1 : ∀ {δ δ' : O}, k∣δ → rel1 ρ δ' δ → k∣δ')
    (ud : k∣u) (ck : c<k) (wk : w<k) (R : IsLh (rel1 ρ) c w)
    {S : Finset O} (W : RootWitness ρ c w S) {f : O→O}
    (F : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑(insert u (S.image (u+·))):Set O) f)
    (fd : k∣f u) : f u+c≤f (u+c) := by
  classical
  have mu : u∈insert u (S.image (u+·)) := Finset.mem_insert_self _ _
  have mem (x : O) (xm : x∈S) : u+x∈insert u (S.image (u+·)) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ xm)
  have cm := mem c W.root_mem
  rcases eq_zero_or_pos c with rfl|cp
  · simp
  by_contra! fail
  have lo : f u<f (u+c) := F.2.1.1 mu cm (lt_add_of_pos_right _ cp)
  have hi : f (u+c)<f u+k := fail.trans ((add_lt_add_iff_left _).2 ck)
  have nd : ¬k∣f (u+c) := by
    intro d
    obtain ⟨q,eq⟩ := fd
    have hz : k*q<f (u+c) := eq ▸ lo
    exact hi.not_ge (eq.symm ▸ next_multiple_le d hz)
  have all (x : O) (xm : x∈S) : f (u+x)≤f u+k := by
    rcases lt_or_ge x c with xc|cx
    · exact ((F.2.1.1 (mem x xm) cm ((add_lt_add_iff_left u).2 xc)).trans hi).le
    · by_contra! esc
      have r1 := relative_first_between cx (W.high x xm) R.1
      have q := (T.shift u ud c x cp cx ((W.high x xm).trans wk.le)).1.2 r1
      have fq := (F.2.2 _ cm _ (mem x xm)).1 q
      exact nd (dvd1 (dvd_add fd (dvd_refl k)) (relative_first_between hi.le esc.le fq))
  have G := unshift_anchored_cover p rk T ud W.closed (fun x xm=>(W.high x xm).trans wk.le) F fd all
  have bc := (add_le_add_iff_left (f u)).2 (W.rigid _ G)
  rw [Ordinal.add_sub_cancel_of_le lo.le] at bc
  exact fail.not_ge bc

end LogicUnity.CrossRepo.DotRelativeResidueRigidity
