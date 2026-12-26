-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeProjectCover; 145 of 166 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativeLocalCompletion

/-! # DotRelativeProjectCover

6 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeProjectCover:
`relativeProject`, `rchart_zero'`, `rchart_pin`, `project_chart_image`, `relative_project_fixed`,
`project_relative_cover`.
-/

namespace LogicUnity.CrossRepo.DotRelativeProjectCover

open Ordinal Classical

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_refl rel1_le rel2_le rel2_le_rel1 proper_rel1_dvd on_grid grid_mono)

open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight RelativeMinShift

open RelativeKappaWallRecurrence RelativeRowTwoLaws RelativeRowTwoSkeleton RelativeRowTwoReach

open RelativeOrderReductionChart RelativeOrderReductionExpand DotRelativeLocalCompletion

noncomputable def relativeProject (ρ α ν : O) (f : O→O) (x : O) : O :=
  α*slot ν (relKappa ρ α) (f (rchart ρ α ν (rhoPin α x)))+x%α

theorem rchart_zero' {ρ α ν : O} (p : 0<α) : rchart ρ α ν 0=ν := by
  have e := rchart_mul_add (ρ:=ρ) (ν:=ν) 0 p
  simpa [relKappa_zero] using e

theorem rchart_pin {ρ α ν : O} (C : ChartHyp ρ α) (x : O) :
    rchart ρ α ν (rhoPin α x)=pin ν (relKappa ρ α) (rchart ρ α ν x) := by
  have E := rchart_mul_add (ρ:=ρ) (ν:=ν) (x/α) C.ap
  have coords := cell_coords (v:=ν) (q:=x/α) (small_kappa C.hk (mod_lt' C.ap x))
  change (rchart ρ α ν (α*(x/α)))=_
  rw [show rchart ρ α ν (α*(x/α))=ν+relKappa ρ α*(x/α) by simpa [relKappa_zero] using E]
  unfold pin slot
  rw [show (rchart ρ α ν x-ν)/relKappa ρ α=x/α from coords.1]

theorem project_chart_image {ρ α ν x : O} (C : ChartHyp ρ α) (S : relKappa ρ α∣ν)
    {f : O→O} (lo : ν≤f (rchart ρ α ν (rhoPin α x)))
    (D : relKappa ρ α∣f (rchart ρ α ν (rhoPin α x))) :
    rchart ρ α ν (relativeProject ρ α ν f x)=
      f (rchart ρ α ν (rhoPin α x))+relKappa ρ (x%α) := by
  let k := relKappa ρ α
  let t := f (rchart ρ α ν (rhoPin α x))
  have kp := kappa_pos C.hk C.ap
  obtain ⟨q,eq⟩ := on_grid kp S D lo
  have s : slot ν k t=q := by
    change slot ν k (f (rchart ρ α ν (rhoPin α x)))=q
    rw [eq]
    exact by simpa only [slot,add_zero] using (cell_coords (v:=ν) (q:=q) kp).1
  change rchart ρ α ν (α*slot ν k t+x%α)=_
  rw [s,rchart_mul_add _ (mod_lt' C.ap x),←eq]

theorem relative_project_fixed {ρ α ν x : O} (C : ChartHyp ρ α)
    {f : O→O} (fix : f (rchart ρ α ν (rhoPin α x))=rchart ρ α ν (rhoPin α x)) :
    relativeProject ρ α ν f x=x := by
  have kp := kappa_pos C.hk C.ap
  have E := rchart_mul_add (ρ:=ρ) (ν:=ν) (x/α) C.ap
  have S : rchart ρ α ν (rhoPin α x)=ν+relKappa ρ α*(x/α) := by
    simpa [rhoPin,relKappa_zero] using E
  rw [relativeProject,fix,S]
  have slotEq : slot ν (relKappa ρ α) (ν+relKappa ρ α*(x/α))=x/α := by
    simpa only [slot,add_zero] using (cell_coords (v:=ν) (q:=x/α) kp).1
  rw [slotEq,Ordinal.div_add_mod]

/-- A target covering of the locally completed chart projects to a
covering of the original source diagram, without changing its residues. -/
theorem project_relative_cover {ρ α ν b L M : O} (C : ChartHyp ρ α)
    (S : BlockStart ρ (relKappa ρ α) L ν M)
    {X Z : Finset O} (cl : IsRhoClosed α (↑X:Set O)) (xb : ∀ x∈X,x<b)
    (H : RelBelowAgreement ρ α ν b)
    (F : RelLocalRigid ρ ν (relKappa ρ α) Z (X.image (rchart ρ α ν)))
    (ZZ : ∀ z∈Z,ν≤z ∧ z≤M)
    {f : O→O} (G : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Z:Set O) f)
    (fv : f ν=ν) (under : ∀ z∈Z,f z<rchart ρ α ν b) :
    IsRhoCovering α (rel1 α) (rel2 α) (↑X:Set O) (relativeProject ρ α ν f) ∧
    ∀ x∈X,rchart ρ α ν (relativeProject ρ α ν f x)≤f (rchart ρ α ν x) := by
  let v := ν
  let k := relKappa ρ α
  let l := rchart ρ α ν
  let g := relativeProject ρ α ν f
  let s : O→O := fun x=>slot ν k (f (l (rhoPin α x)))
  have ap := C.ap
  have kp := kappa_pos C.hk ap
  have lm : StrictMono l := rchart_strictMono C.hk ap
  have put (x : O) (xm : x∈X) : l x∈Z := F.contain (Finset.mem_image_of_mem _ xm)
  have pp (x : O) (xm : x∈X) : l (rhoPin α x)∈Z := put _ (rhoPin_mem ap cl xm)
  have dZ (z : O) (zm : z∈Z) (dz : k∣z) : k∣f z := by
    have R := S.second z (ZZ z zm).1 (ZZ z zm).2 dz
    have out := (G.2.2 _ F.base _ zm).2 R
    rw [fv] at out
    exact dvd2_of_noAcross kp C.T S.dvd out
  have dv (x : O) (xm : x∈X) : k∣f (l (rhoPin α x)) := by
    apply dZ _ (pp x xm)
    change k ∣ rchart ρ α ν (rhoPin α x)
    rw [rchart_pin C]
    exact pin_dvd S.dvd
  have low (z : O) (zm : z∈Z) : ν≤f z := by
    rw [←fv]
    exact G.2.1.1.monotoneOn F.base zm (ZZ z zm).1
  have recov (x : O) (xm : x∈X) : ν+k*s x=f (l (rhoPin α x)) := by
    obtain ⟨j,eq⟩ := on_grid kp S.dvd (dv x xm) (low _ (pp x xm))
    have e : s x=j := by simpa only [s,eq,slot,add_zero] using (cell_coords (v:=ν) (q:=j) kp).1
    rw [e,←eq]
  have chart (x : O) (xm : x∈X) : l (g x)=f (l (rhoPin α x))+relKappa ρ (x%α) :=
    project_chart_image C S.dvd (low _ (pp x xm)) (dv x xm)
  have bound (x : O) (xm : x∈X) : l (g x)≤f (l x) := by
    have D : ∀ z∈X.image l,k∣f (pin ν k z) :=
      fun z zm=>dZ _ (F.pin_in _ zm) (pin_dvd S.dvd)
    have e := F.fixedIndex f G D _ (Finset.mem_image_of_mem l xm)
    have m := (cell_coords (v:=ν) (q:=x/α) (small_kappa C.hk (mod_lt' ap x))).2
    have er : DotWilkenHeight.rem ν k (l x)=relKappa ρ (x%α) := m
    rw [er,ridx_relKappa C.p (hasRelKappa_of_lt C.hk (mod_lt' ap x)),←rchart_pin C] at e
    rw [chart x xm]
    exact e
  have gb (x : O) (xm : x∈X) : g x<b := lm.lt_iff_lt.1 ((bound x xm).trans_lt (under _ (put x xm)))
  have mono : StrictMonoOn g (↑X:Set O) := by
    intro x xm y ym xy
    have E : x/α<y/α ∨ (x/α=y/α ∧ x%α<y%α) :=
      (lex_lt (v:=0) (q:=x/α) (q':=y/α) ap (mod_lt' ap x) (mod_lt' ap y)).1
        (by simpa only [zero_add,Ordinal.div_add_mod] using xy)
    have O : s x<s y ∨ (s x=s y ∧ x%α<y%α) := by
      rcases E with lt|⟨eq,lt⟩
      · have P : rhoPin α x<rhoPin α y := (mul_lt_mul_iff_right₀ ap).2 lt
        have e := G.2.1.1 (pp x xm) (pp y ym) (lm P)
        rw [←recov x xm,←recov y ym] at e
        exact .inl ((grid_mono kp ν).lt_iff_lt.1 e)
      · exact .inr ⟨by simp only [s,rhoPin,eq],lt⟩
    change α*s x+x%α<α*s y+y%α
    simpa only [zero_add] using
      (lex_lt (v:=0) (q:=s x) (q':=s y) ap (mod_lt' ap x) (mod_lt' ap y)).2 O
  have emb : IsRhoEmb α (↑X:Set O) g := by
    apply lemma_2_4_3_imp_1 ap cl mono
    apply lemma_2_4_2_imp_3 ap cl
    intro x r d ra hr
    obtain ⟨q,rfl⟩ := d
    have c := rhoPin_coords (q:=q) ra
    have c0 := rhoPin_coords (q:=q) ap
    simp only [add_zero,Ordinal.mod_zero] at c0
    have z : (α*q)%α=0 := c0.2
    have p : rhoPin α (α*q)=α*q := c0.1
    dsimp only [g,relativeProject]
    simp only [c.1,c.2,z,p,add_zero,dvd_mul_right,and_self]
  have rootAct (x : O) (xm : x∈X) (d : α∣x) : l (g x)=f (l x) := by
    rw [chart _ xm,rhoPin_eq_of_dvd ap d,Ordinal.mod_eq_zero_of_dvd d,relKappa_zero,add_zero]
  have pos (x : O) (xm : x∈X) (xp : 0<x) (d : α∣x) : 0<g x := by
    have nx : ν<l x := (rchart_zero' ap).symm.trans_lt (lm xp)
    have t := G.2.1.1 F.base (put x xm) nx
    rw [fv,←rootAct x xm d,←rchart_zero' (ρ:=ρ) (ν:=ν) ap] at t
    exact lm.lt_iff_lt.1 t
  refine ⟨⟨cl,emb,?_⟩,bound⟩
  intro x xm y ym
  constructor
  · intro r
    rcases (rel1_le r).lt_or_eq with xy|e
    · have xd := proper_rel1_dvd ap xy r
      have xp := strict_rel1_pos ap xy r
      have P := (G.2.2 _ (put _ xm) _ (put _ ym)).1 ((H _ _ xp (xb _ xm) (xb _ ym)).1.1 r)
      rw [←rootAct x xm xd] at P
      exact (H _ _ (pos _ xm xp xd) (gb _ xm) (gb _ ym)).1.2
        (relative_first_between (lm.monotone ((mono xm ym xy).le)) (bound _ ym) P)
    · rw [e]; exact rel1_refl _ _
  · intro r
    rcases (rel2_le r).lt_or_eq with xy|e
    · have xd := proper_rel1_dvd ap xy (rel2_le_rel1 r)
      have yd := strict_rel2_target_dvd ap xy r
      have xp := strict_rel1_pos ap xy (rel2_le_rel1 r)
      have P := (G.2.2 _ (put _ xm) _ (put _ ym)).2 ((H _ _ xp (xb _ xm) (xb _ ym)).2.1 r)
      rw [←rootAct x xm xd,←rootAct y ym yd] at P
      exact (H _ _ (pos _ xm xp xd) (gb _ xm) (gb _ ym)).2.2 P
    · rw [e]; exact rel2_refl _ _

end LogicUnity.CrossRepo.DotRelativeProjectCover
