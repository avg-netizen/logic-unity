-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeUpProject; 173 of 190 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativeFirstProject
import LogicUnity.CrossRepo.DotRelativeRigidPalette

/-! # DotRelativeUpProject

3 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeUpProject:
`grid_rem_shift`, `relative_up_projects`.
-/

namespace LogicUnity.CrossRepo.DotRelativeUpProject

open Classical Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel2_le_rel1 rel2_spec Cover Cof Up)

open RnCarlson2016Part1Sec2

open DotWilkenHeight RelativeKappaWallRecurrence RelativeRowTwoLaws RelativeRowTwoSkeleton RelativeRowTwoReach

open RelativeOrderReductionChart RelativeOrderReductionExpand

open DotRelativeLocalCompletion DotRelativeProjectCover DotRelativeFirstProject DotRelativeRigidPalette

theorem grid_rem_shift {ρ x y : O} (p : 0<ρ) (D : ρ∣x) :
    RnCarlson2016Part1Sec2.rem ρ (x+y)=RnCarlson2016Part1Sec2.rem ρ y := by
  obtain ⟨q,rfl⟩ := D
  have E : ρ*(q+y/ρ)+RnCarlson2016Part1Sec2.rem ρ y=ρ*q+y := by
    rw [mul_add,add_assoc,div_add_rem]
  exact (div_rem_unique (RnCarlson2016Part1Sec2.rem_lt p y) E.symm).2.symm

theorem chart_grid_separator {ρ α ν a b L M : O} (C : ChartHyp ρ α)
    (S : BlockStart ρ (relKappa ρ α) L ν M) (a0 : 0<a) (ab : a<b)
    (bM : rchart ρ α ν b≤M) (r : rel1 ρ (rchart ρ α ν a) (rchart ρ α ν b))
    {x : O} (xa : x<rchart ρ α ν a) :
    ∃ d : O, d<a ∧ α∣d ∧ x<rchart ρ α ν d := by
  obtain ⟨q,lo,hi⟩ := relative_chart_grid_cofinal C S a0 ab bM r x xa
  have e : rchart ρ α ν (α*q)=ν+relKappa ρ α*q := by
    simpa only [add_zero,relKappa_zero] using (rchart_mul_add (ρ:=ρ) (ν:=ν) q C.ap)
  exact ⟨α*q,(rchart_strictMono C.hk C.ap).lt_iff_lt.1 (e.trans_lt hi),
    dvd_mul_right _ _,lo.trans_eq e.symm⟩

/-- Project the cofinal (Up) half of a strict target row-two edge.
The auxiliary residues are chosen once, not afresh along the cofinal
sequence, so finite palette selection applies to the augmented covers. -/
theorem relative_up_projects {ρ α ν a b L M : O} (C : ChartHyp ρ α)
    (Wsup : WallSupply ρ α) (S : BlockStart ρ (relKappa ρ α) L ν M)
    (a0 : 0<a) (ab : a<b) (bM : rchart ρ α ν b≤M) (H : RelBelowAgreement ρ α ν b)
    (r : rel2 ρ (rchart ρ α ν a) (rchart ρ α ν b)) :
    Up α (rel1 α) (rel2 α) a b := by
  classical
  let k := relKappa ρ α
  let l := rchart ρ α ν
  let p := pin ν k
  have ap := C.ap
  have kp := kappa_pos C.hk ap
  have m : StrictMono l := rchart_strictMono C.hk ap
  have va : ν<l a := (rchart_zero' ap).symm.trans_lt (m a0)
  have aa0 : 0<l a := zero_le.trans_lt va
  have r1 := rel2_le_rel1 r
  have ad := strict_relative_chart_source C S.dvd ab r1
  have aCut : l a=ν+k*(a/α) := by
    change ν+k*(a/α)+relKappa ρ (a%α)=_
    rw [Ordinal.mod_eq_zero_of_dvd ad,relKappa_zero,add_zero]
  have NU := (rel2_spec.1 r).2.1
  intro X Y xa ya cx cy xy co u ub
  obtain ⟨D,DX,Db⟩ := relative_finite_local_completion C Wsup S.dvd (X:=X.image l)
    (fun z zm=>by
      obtain ⟨x,xm,rfl⟩ := Finset.mem_image.1 zm
      exact ⟨rchart_base_le _,m (xa x xm)⟩) va
  let R := Y.image fun y=>relKappa ρ (y%α)
  obtain ⟨W,P⟩ := exists_palette C Wsup (R:=R) (by
    intro z hz; obtain ⟨y,_,rfl⟩ := Finset.mem_image.1 hz
    exact small_kappa C.hk (mod_lt' ap y))
  let tail (g : O→O) := rectangle ((Y.image (l ∘ g)).image p) W
  let B : Set (Finset O) := {T | ∃ g : O→O, Cover α (rel1 α) (rel2 α) X Y g ∧
    (∀ y∈Y,g y<a) ∧ T=tail g ∧ (∀ x∈D,∀ t∈T,x<t)}
  have tailsSmall (g : O→O) (ga : ∀ y∈Y,g y<a) : ∀ t∈tail g,t<l a := by
    rw [aCut]
    apply rectangle_lt_grid kp P.small
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hx
    refine ⟨g y/α,?_,?_⟩
    · apply (Ordinal.lt_mul_iff_div_lt ap.ne').1
      exact (ga y hy).trans_eq (rhoPin_eq_of_dvd ap ad).symm
    · change pin ν k (rchart ρ α ν (g y))=ν+k*(g y/α)
      simp only [pin,slot]
      rw [show (rchart ρ α ν (g y)-ν)/k=g y/α from
        (cell_coords (v:=ν) (q:=g y/α) (small_kappa C.hk (mod_lt' ap (g y)))).1]
  have tailBase (g : O→O) (z : O) (hz : z∈tail g) : ν≤z := by
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_rectangle.1 hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hi
    exact le_self_add.trans le_self_add
  have tc (g : O→O) : IsRhoClosed ρ (↑(tail g):Set O) :=
    rectangle_closed C.p (by
      intro z zm; obtain ⟨x,xm,rfl⟩ := Finset.mem_image.1 zm
      exact C.rk.trans (pin_dvd S.dvd)) P.closed
  have cofB (w : O) (wlt : w<l a) : ∃ T∈B,∀ t∈T,w<t := by
    have sup := (Finset.sup_lt_iff aa0).2 (fun d md=>(Db d md).2)
    obtain ⟨s,sa,sd,sb⟩ := chart_grid_separator C S a0 ab bM r1 (max_lt wlt sup)
    obtain ⟨g,G,gC⟩ := co s sa
    have htail (t : O) (ht : t∈tail g) : max w (D.sup id)<t := by
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_rectangle.1 ht
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hz
      have ps : s≤rhoPin α (g y) := by
        obtain ⟨q,eq⟩ := sd
        exact eq ▸ (mul_le_mul_iff_right₀ ap).2 ((Ordinal.mul_le_iff_le_div ap.ne').1
          (eq ▸ (gC y hy).1.le))
      exact sb.trans_le ((m.monotone ps).trans ((rchart_pin C (g y)).le.trans le_self_add))
    exact ⟨tail g,⟨g,G,fun y hy=>(gC y hy).2,rfl,fun d hd t ht=>
      ((Finset.le_sup (f:=id) hd).trans (le_max_right _ _)).trans_lt (htail t ht)⟩,
      fun t ht=>(le_max_left _ _).trans_lt (htail t ht)⟩
  let K := (D∪W).image (RnCarlson2016Part1Sec2.rem ρ)
  have ok (T : Finset O) (hT : T∈B) :
      (D∪T).card≤D.card+Y.card*W.card ∧ (∀ t∈T,t<l a) ∧
        (∀ d∈D,∀ t∈T,d<t) ∧ (∀ z∈D∪T,RnCarlson2016Part1Sec2.rem ρ z∈K) ∧
        IsRhoClosed ρ (↑(D∪T):Set O) := by
    obtain ⟨g,G,ga,rfl,sep⟩ := hT
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((rectangle_card _ _).trans (Nat.mul_le_mul_right _
      (Finset.card_image_le.trans Finset.card_image_le))) _),tailsSmall g ga,sep,?_,?_⟩
    · intro z zm
      rcases Finset.mem_union.1 zm with zm|zm
      · exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ zm)
      · obtain ⟨x,xm,y,ym,rfl⟩ := mem_rectangle.1 zm
        obtain ⟨i,im,rfl⟩ := Finset.mem_image.1 xm
        rw [grid_rem_shift C.p (C.rk.trans (pin_dvd S.dvd))]
        exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ ym)
    · rw [Finset.coe_union]
      exact lemma_2_2_4_union DX.closed (tc g)
  obtain ⟨T,hTB,ct⟩ := cofinal_palette_fibre C.p aa0 cofB ok
  obtain ⟨g,G,ga,eqT,Dsep⟩ := hTB
  have tb := eqT ▸ tailsSmall g ga
  obtain ⟨f,F,fb⟩ := NU D T (fun d hd=>(Db _ hd).2) tb DX.closed (eqT.symm ▸ tc g) Dsep ct (l u) (m ub)
  let Y' := Y.image g
  let h := relativeProject ρ α ν f
  have GG : IsRhoClosed α (↑(X∪Y'):Set O) :=
    (cover_image_fix G).symm ▸ lemma_2_9_3 ap G.1
  have Yra (z : O) (hz : z∈Y') : z<a := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hz
    exact ga y hy
  have tEq : T=rectangle (((Y').image l).image p) W := by
    rw [eqT]
    change rectangle ((Y.image (l ∘ g)).image p) W = rectangle (((Y.image g).image l).image p) W
    simp only [Finset.image_image]
  have Ylv (z : O) (hz : z∈Y'.image l) : ν≤z := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hz
    exact rchart_base_le _
  have Yr (z : O) (hz : z∈Y'.image l) : DotWilkenHeight.rem ν k z∈R := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hx
    have re := (cover_pin_rem ap G (Finset.mem_union_right _ hy)).2
    rw [show DotWilkenHeight.rem ν k (l (g y))=relKappa ρ ((g y)%α) from
      (cell_coords (v:=ν) (q:=g y/α) (small_kappa C.hk (mod_lt' ap (g y)))).2,re]
    exact Finset.mem_image_of_mem _ hy
  have DC0 := relative_rigid_union_rectangle C S.dvd P DX Ylv Yr
  have DC : RelLocalRigid ρ ν k (D∪T) ((X∪Y').image l) := by
    rw [tEq,Finset.image_union]; exact DC0
  have zj (z : O) (hz : z∈D∪T) : ν≤z ∧ z≤M := by
    rcases Finset.mem_union.1 hz with hz|hz
    · exact ⟨(Db z hz).1,((Db z hz).2.trans (m ab)).le.trans bM⟩
    · exact ⟨tailBase _ _ (eqT ▸ hz),((tb z hz).trans (m ab)).le.trans bM⟩
  have under (z : O) (hz : z∈D∪T) : f z<l b := by
    rcases Finset.mem_union.1 hz with hz|hz
    · rw [F.2 z hz]; exact (Db z hz).2.trans (m ab)
    · exact (fb z hz).2
  have fv := F.2 ν DX.base
  obtain ⟨hcov,hbnd⟩ := project_relative_cover C S GG
    (fun z hz=> ((Finset.mem_union.1 hz).elim (xa z) (Yra z)).trans ab) H DC zj F.1 fv under
  have hfix (x : O) (hx : x∈X) : h x=x := by
    apply relative_project_fixed C
    have inD := DX.contain (Finset.mem_image_of_mem l (rhoPin_mem ap cx hx))
    exact F.2 _ inD
  refine ⟨h ∘ g,rel_cover_trans_fixed G ⟨hcov,hfix⟩,?_⟩
  intro y hy
  have yp : l (rhoPin α (g y))∈T := by
    rw [tEq,show l (rhoPin α (g y))=p (l (g y)) from rchart_pin C _]
    exact mem_rectangle.2 ⟨_,Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy)),0,P.zero_mem,add_zero _⟩
  have divP : k∣l (rhoPin α (g y)) := rchart_grid_dvd C S.dvd (dvd_mul_right _ _)
  have zP := Finset.mem_union_right D yp
  have fromBase := S.second _ (zj _ zP).1 (zj _ zP).2 divP
  have fromBase' := (F.1.2.2 _ DC.base _ zP).2 fromBase
  rw [fv] at fromBase'
  have outDvd := dvd2_of_noAcross kp C.T S.dvd fromBase'
  have outV : ν≤f (l (rhoPin α (g y))) := (rchart_base_le u).trans (fb _ yp).1.le
  have eq := project_chart_image C S.dvd (f:=f) (x:=rhoPin α (g y))
  have d : α∣rhoPin α (g y) := dvd_mul_right _ _
  have e := rhoPin_eq_of_dvd ap d
  have er : l (h (rhoPin α (g y)))=f (l (rhoPin α (g y))) := by
    have E := eq (by simpa only [e] using outV) (by simpa only [e] using outDvd)
    simpa only [e,Ordinal.mod_eq_zero_of_dvd d,relKappa_zero,add_zero] using E
  have y' : g y∈X∪Y' := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
  have py' := rhoPin_mem ap GG y'
  have mono := hcov.2.1.1.monotoneOn py' y' (le_self_add.trans_eq (rhoPin_split α (g y)))
  exact ⟨m.lt_iff_lt.1 ((fb _ yp).1.trans_le (er.symm ▸ m.monotone mono)),
    m.lt_iff_lt.1 ((hbnd _ y').trans_lt (under _ (DC.contain (Finset.mem_image_of_mem _ y'))))⟩

end LogicUnity.CrossRepo.DotRelativeUpProject
