import LogicUnity.CrossRepo.DotWilkenHeightRhoGeometry

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel2 rel1_le rel2_le rel1_refl rel2_le_rel1
  proper_rel1_dvd admissible_epsilon native_kappa_gt_one grid_mono on_grid)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnSerialCalibration (rows2_rows1)
open RnCarlsonIncompressible
open RnCarlson2016Part1Sec2 (IsRhoClosed IsRhoCovering IsRhoEmb
  lemma_2_2_3 lemma_2_4_2_imp_3 lemma_2_4_3_imp_1)

noncomputable def rhoPin (α x : O) : O := α*(x/α)

theorem rhoPin_split (α x : O) : rhoPin α x+x%α=x := Ordinal.div_add_mod x α

theorem rhoPin_mem {α x : O} (p : 0<α) {X : Finset O}
    (cl : IsRhoClosed α (↑X : Set O)) (xX : x∈X) : rhoPin α x∈X :=
  (lemma_2_2_3 p).mp cl _ _ (dvd_mul_right _ _) (Ordinal.mod_lt _ p.ne')
    ((rhoPin_split α x).symm ▸ xX)

theorem rhoPin_coords {α q r : O} (rα : r<α) :
    rhoPin α (α*q+r)=α*q ∧ (α*q+r)%α=r := by
  have c := chart_coords (v:=0) (q:=q) rα
  simpa [rhoPin,slot,rem] using And.intro (congrArg (α*·) c.1) c.2

theorem rhoPin_eq_of_dvd {α x : O} (p : 0<α) (d : α∣x) : rhoPin α x=x := by
  obtain ⟨q,rfl⟩ := d
  simpa only [add_zero] using (rhoPin_coords (q:=q) (r:=0) p).1

theorem lift_rhoPin {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x : O} (aa : α<A) (ep : (ω:O)^α=α) :
    liftChart rows α v (rhoPin α x)=pin v (kappaVal rows α) (liftChart rows α v x) := by
  have a0 := zero_lt_one.trans (admissible_epsilon ep).1
  have c := (chart_coords (v:=0) (q:=x/α) (r:=0) a0)
  simp only [zero_add,add_zero,slot,rem,Ordinal.sub_zero] at c
  unfold liftChart at *
  rw [rhoPin,c.1,c.2,kappaVal_zero hR,add_zero,pin,slot]
  have e := chart_coordinates hR (v:=v) (x:=x) aa ep
  exact congrArg (fun t=>v+kappaVal rows α*t) e.1.symm

theorem lift_mul_add {rows : Rows} {α v m t : O} (ta : t<α) :
    liftChart rows α v (α*m+t)=v+kappaVal rows α*m+kappaVal rows t := by
  have e := chart_coords (v:=0) (q:=m) ta
  simp only [zero_add,slot,rem,Ordinal.sub_zero] at e
  simp only [liftChart,e.1,e.2]

structure BelowAgreement (rows : Rows) (α v L : O) : Prop where
  first : ∀ a b, 0<a → a<L → b<L →
    (rel1 α a b ↔ rows 1 (liftChart rows α v a) (liftChart rows α v b))
  second : ∀ a b, 0<a → a<L → b<L →
    (rel2 α a b ↔ rows 2 (liftChart rows α v a) (liftChart rows α v b))

noncomputable def pullRelative (rows : Rows) (α v : O) (f : O→O) (x : O) : O :=
  α*slot v (kappaVal rows α) (f (liftChart rows α v (rhoPin α x)))+x%α

/-- Lean form of the reverse local transfer: a native finite cover of the
locally completed chart projects to a relative covering with all residues
kept exactly, even when the original cover moves them out of their cells. -/
theorem project_native_cover {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ L : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    {X Z : Finset O} (cl : IsRhoClosed α (↑X : Set O))
    (XA : ∀ x∈X,x<L) (H : BelowAgreement rows α (nuVal rows α ξ) L)
    (F : LocallyRigid rows (nuVal rows α ξ) (kappaVal rows α) Z
       (X.image (liftChart rows α (nuVal rows α ξ))))
    (ZJ : ∀ z∈Z,z∈blockJ rows α ξ)
    {f : O→O} (C : IsCovering rows Z f) (fv : f (nuVal rows α ξ)=nuVal rows α ξ)
    (under : ∀ z∈Z,f z<liftChart rows α (nuVal rows α ξ) L) :
    IsRhoCovering α (rel1 α) (rel2 α) (↑X : Set O)
      (pullRelative rows α (nuVal rows α ξ) f) ∧
    ∀ x∈X,liftChart rows α (nuVal rows α ξ)
      (pullRelative rows α (nuVal rows α ξ) f x)≤f (liftChart rows α (nuVal rows α ξ) x) := by
  classical
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let lift := liftChart rows α v
  let g := pullRelative rows α v f
  let s : O→O := fun x => slot v k (f (lift (rhoPin α x)))
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have m := chart_strictMono (v:=v) hR aa ep
  have put (x : O) (hx : x∈X) : lift x∈Z := F.contain (Finset.mem_image_of_mem _ hx)
  have pp (x : O) (hx : x∈X) : lift (rhoPin α x)∈Z := put _ (rhoPin_mem ap cl hx)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have dv (x : O) (hx : x∈X) : k∣f (lift (rhoPin α x)) := by
    have pins := lift_rhoPin hR (v:=v) (x:=x) aa ep
    have p := pp x hx
    have d : k ∣ lift (rhoPin α x) := by
      change kappaVal rows α ∣ liftChart rows α v (rhoPin α x)
      rw [pins]
      exact pin_dvd vd
    have src := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai ξμ).mpr ⟨ZJ _ p,d⟩
    have out := C.2.2 _ F.base _ p src
    rw [fv] at out
    exact dvd_of_rowTwo_dvd hR a1 aa ai vd out
  have lv (z : O) (hz : z∈Z) : v≤f z := by
    rcases (ZJ z hz).1.lt_or_eq with e|e
    · exact (fv ▸ C.1 _ F.base _ hz e).le
    · exact (congrArg f e.symm).trans fv |>.symm.le
  have recov (x : O) (hx : x∈X) : v+k*s x = f (lift (rhoPin α x)) := by
    obtain ⟨n,e⟩ := on_grid kp vd (dv x hx) (lv _ (pp x hx))
    have c := chart_coords (v:=v) (q:=n) (r:=0) kp
    have eq : s x=n := by simpa [s,e,add_zero] using c.1
    rw [eq,←e]
  have ge (x : O) : g x=α*s x+x%α := rfl
  have geLift (x : O) (hx : x∈X) :
      lift (g x) = f (lift (rhoPin α x))+kappaVal rows (x%α) := by
    change liftChart rows α v (g x) = _
    rw [ge,lift_mul_add (Ordinal.mod_lt x ap.ne'),recov _ hx]
  have bound (x : O) (hx : x∈X) : lift (g x)≤f (lift x) := by
    have R := F.fixed_at_nu hR aa ep ξμ ZJ C fv _ (Finset.mem_image_of_mem _ hx)
    have rr := (chart_coordinates hR (v:=v) (x:=x) aa ep).2
    have ha := (Ordinal.mod_lt x ap.ne').trans aa
    rw [rr,kIndex_kappaVal hR ha,←lift_rhoPin hR aa ep] at R
    rwa [geLift _ hx]
  have b (x : O) (hx : x∈X) : g x<L :=
    m.lt_iff_lt.mp ((bound _ hx).trans_lt (under _ (put _ hx)))
  have gm : StrictMonoOn g (↑X : Set O) := by
    intro x hx y hy h
    change x∈X at hx
    change y∈X at hy
    have r : x/α≤y/α := by
      by_contra! gt
      have bad := cell_order (v:=0) (s:=x%α) ap (Ordinal.mod_lt y ap.ne') gt
      simp only [zero_add,Ordinal.div_add_mod] at bad
      exact h.not_gt bad
    rcases r.lt_or_eq with r|r
    · have ab : rhoPin α x<rhoPin α y := (mul_lt_mul_iff_right₀ ap).mpr r
      have r' : s x<s y := (grid_mono kp v).lt_iff_lt.mp
        ((recov _ hx).trans_lt ((C.1 _ (pp _ hx) _ (pp _ hy) (m ab)).trans_le (recov _ hy).symm.le))
      rw [ge,ge]
      simpa only [zero_add] using cell_order (v:=0) (s:=y%α) ap (Ordinal.mod_lt x ap.ne') r'
    · have eq : s x=s y := by simp only [s,rhoPin,r]
      have r' : x%α<y%α := by
        apply (add_lt_add_iff_left (α*(y/α))).mp
        rw [←r,Ordinal.div_add_mod,r,Ordinal.div_add_mod]
        exact h
      rw [ge,ge,eq]
      exact (add_lt_add_iff_left _).mpr r'
  have Hg : IsRhoEmb α (↑X : Set O) g := by
    apply lemma_2_4_3_imp_1 ap cl gm
    apply lemma_2_4_2_imp_3 ap cl
    intro x r d ra hr
    obtain ⟨q,rfl⟩ := d
    have c := rhoPin_coords (q:=q) ra
    have c0 := rhoPin_coords (q:=q) ap
    simp only [add_zero,Ordinal.mod_zero] at c0
    have z : (α*q)%α=0 := c0.2
    have p : rhoPin α (α*q)=α*q := c0.1
    dsimp only [g,pullRelative]
    simp only [c.1,c.2,z,p,add_zero,dvd_mul_right, and_self]
  have rootAct (x : O) (hx : x∈X) (d : α∣x) : lift (g x)=f (lift x) := by
    rw [geLift x hx,rhoPin_eq_of_dvd ap d]
    have r : x%α=0 :=
      (RnCarlson2016Part1Sec2.rem_eq_zero_iff_dvd ap).mpr d
    rw [r,kappaVal_zero hR,add_zero]
  have gp (x : O) (hx : x∈X) (px : 0<x) (d : α∣x) : 0<g x := by
    have m0 : v<lift x := (chart_zero rows hR).symm.trans_lt (m px)
    have bnd := C.1 _ F.base _ (put x hx) m0
    rw [fv,←rootAct x hx d] at bnd
    have ve : lift 0=v := chart_zero rows hR
    exact m.lt_iff_lt.mp (ve.trans_lt bnd)
  refine ⟨⟨cl,Hg,?_⟩,bound⟩
  intro x hx y hy
  change x∈X at hx
  change y∈X at hy
  constructor
  · intro r
    rcases (rel1_le r).lt_or_eq with xy|e
    · have xd := proper_rel1_dvd ap xy r
      have xp := strict_rel1_pos ap xy r
      have p := C.2.1 _ (put _ hx) _ (put _ hy) ((H.first _ _ xp (XA _ hx) (XA _ hy)).mp r)
      rw [←rootAct x hx xd] at p
      exact (H.first _ _ (gp _ hx xp xd) (b _ hx) (b _ hy)).mpr
        ((laws hR).between p (m.monotone (gm hx hy xy).le) (bound _ hy))
    · subst y
      exact rel1_refl _ _
  · intro r
    rcases (rel2_le r).lt_or_eq with xy|e
    · have xd := proper_rel1_dvd ap xy (rel2_le_rel1 r)
      have yd := strict_rel2_target_dvd ap xy r
      have xp := strict_rel1_pos ap xy (rel2_le_rel1 r)
      have p := C.2.2 _ (put _ hx) _ (put _ hy) ((H.second _ _ xp (XA _ hx) (XA _ hy)).mp r)
      rw [←rootAct x hx xd,←rootAct y hy yd] at p
      exact (H.second _ _ (gp _ hx xp xd) (b _ hx) (b _ hy)).mpr p
    · subst y
      exact rel2_refl _ _

#print axioms project_native_cover
end LogicUnity.CrossRepo.DotWilkenHeight
