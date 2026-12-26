-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightRelativeIndex; 167 of 196 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightRelativeLaws
import LogicUnity.CrossRepo.DotWilkenHeightRhoGeometry
import LogicUnity.CrossRepo.RnCarlsonRecurrence

/-! # DotWilkenHeightRelativeIndex

11 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`MinBelow`, `relativeIndex`, `relativeIndex_eq_typein`, `relativeIndex_monotone`, `relativeIndex_strict`,
`relativeIndex_cofinal`, `relativeIndex_initial_cell`, `relativeIndex_after_wall`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns Sum

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel1_le rel1_refl proper_rel1_dvd)

open RnKappaIndex (Min1 IsLh)

open RnCarlsonRecurrence (AddIndecomp)

abbrev MinBelow (ρ b : O) := {a : O // a<b ∧ Min1 (rel1 ρ) a}

noncomputable def relativeIndex (ρ b : O) : Ordinal.{1} := typeLT (MinBelow ρ b)

theorem relativeIndex_eq_typein {ρ b a : O} (h : a<b) (m : Min1 (rel1 ρ) a) :
    relativeIndex ρ a =
      Ordinal.typein (α := MinBelow ρ b) LT.lt ⟨a,h,m⟩ := by
  let p : MinBelow ρ b := ⟨a,h,m⟩
  change relativeIndex ρ a=Ordinal.typein LT.lt p
  rw [←Ordinal.type_subrel]
  let I : MinBelow ρ a ≃o Set.Iio p :=
    { toFun := fun x=>⟨⟨x.1,x.2.1.trans h,x.2.2⟩,x.2.1⟩
      invFun := fun x=>⟨x.1.1,x.2,x.1.2.2⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl
      map_rel_iff' := Iff.rfl }
  exact I.ordinalType_congr

theorem relativeIndex_monotone (ρ : O) : Monotone (relativeIndex ρ) := by
  intro a b ab
  let f : (· < · : MinBelow ρ a → MinBelow ρ a → Prop) ↪r
      (· < · : MinBelow ρ b → MinBelow ρ b → Prop) :=
    { toFun := fun z=>⟨z.1,z.2.1.trans_le ab,z.2.2⟩
      inj' := fun _ _ h=>Subtype.ext (congrArg (fun z : MinBelow ρ b => z.val) h)
      map_rel_iff' := Iff.rfl }
  exact f.ordinal_type_le

theorem relativeIndex_strict {ρ a b : O} (ab : a<b) (m : Min1 (rel1 ρ) a) :
    relativeIndex ρ a<relativeIndex ρ b := by
  rw [relativeIndex_eq_typein ab m]
  exact Ordinal.typein_lt_type _ _

theorem relativeIndex_cofinal {ι : Type 1} {ρ c : O} (f : ι→O)
    (up : ∀ i, f i≤c) (cof : ∀ x<c,∃ i, x<f i) :
    relativeIndex ρ c=⨆ i, relativeIndex ρ (f i) := by
  apply le_antisymm _ (Ordinal.iSup_le fun i=>relativeIndex_monotone ρ (up i))
  apply le_of_forall_lt
  intro b bC
  obtain ⟨x,hx⟩ := Ordinal.typein_surj (α := MinBelow ρ c) LT.lt bC
  obtain ⟨i,xi⟩ := cof x.1 x.2.1
  rw [←hx,←relativeIndex_eq_typein x.2.1 x.2.2]
  exact (relativeIndex_strict xi x.2.2).trans_le (le_ciSup ⟨relativeIndex ρ c, by rintro _ ⟨j,rfl⟩; exact relativeIndex_monotone ρ (up j)⟩ i)

theorem no_old_root_in_component {ρ r e x : O} (R : IsLh (rel1 ρ) r e)
    (rx : r<x) (xe : x≤e) : ¬Min1 (rel1 ρ) x :=
  fun p=>p _ rx (relative_first_between rx.le xe R.1)

theorem relative_min_in_next_cell {ρ e x : O} (a : AddIndecomp ρ)
    (wall : ∀ y≤e, ¬rel1 ρ y (e+1)) (ex : e<x) (xe : x≤e+ρ) :
    Min1 (rel1 ρ) x := by
  intro y yx r
  by_cases ye : y≤e
  · exact wall _ ye (relative_first_between (ye.trans (lt_add_one e).le) (Order.add_one_le_of_lt ex) r)
  · have div := proper_rel1_dvd a.1 yx r
    have eEq := Ordinal.div_add_mod e ρ
    have eNext : e+ρ=ρ*(e/ρ+1) := by
      calc
        e+ρ = (ρ*(e/ρ)+e%ρ)+ρ := congrArg (·+ρ) eEq.symm
        _ = ρ*(e/ρ)+ρ := by
          rw [add_assoc]
          congr 1
          obtain ⟨β,hβ⟩ := RnCarlsonRecurrence.addIndecomp_iff_exists_opow.1 a
          have m := Ordinal.mod_lt e a.1.ne'
          rw [hβ] at m ⊢
          exact (Ordinal.isPrincipal_add_omega0_opow β).add_eq_right m
        _ = _ := (mul_add_one _ _).symm
    obtain ⟨j,rfl⟩ := div
    have jl : j≤e/ρ := Order.le_of_lt_succ ((mul_lt_mul_iff_right₀ a.1).1 (yx.trans_le xe |>.trans_eq eNext))
    exact ye (((mul_le_mul_iff_right₀ a.1).2 jl).trans (Ordinal.mul_div_le _ _))

theorem relativeIndex_initial_cell {ρ : O} (p : 0<ρ) :
    relativeIndex ρ ρ=Ordinal.lift.{1} ρ ∧ Min1 (rel1 ρ) ρ := by
  have all (a : O) (ha : a≤ρ) : Min1 (rel1 ρ) a := by
    intro x xa r
    have gt := strict_rel1_pos p xa r
    obtain ⟨k,rfl⟩ := proper_rel1_dvd p xa r
    have e : k<1 := (mul_lt_mul_iff_right₀ p).1 ((xa.trans_le ha).trans_eq (mul_one ρ).symm)
    have kz := Order.lt_one_iff.mp e
    rw [kz,mul_zero] at gt
    exact gt.false
  let J : MinBelow ρ ρ ≃o Set.Iio ρ :=
    { toFun := fun z=>⟨z.1,z.2.1⟩
      invFun := fun z=>⟨z.1,z.2,all _ z.2.le⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨(J.ordinalType_congr).trans (Ordinal.type_lt_Iio ρ),all _ le_rfl⟩

theorem sum_roots_rank {ρ r e δ : O} (δp : 0<δ) (re : r≤e)
    (rm : Min1 (rel1 ρ) r) (absence : ∀ x, r<x → x≤e → ¬Min1 (rel1 ρ) x)
    (new : ∀ x,e<x → x<e+δ → Min1 (rel1 ρ) x) :
    relativeIndex ρ (e+δ)=relativeIndex ρ r+Ordinal.lift.{1} δ := by
  classical
  let RR := MinBelow ρ r
  let DD := Set.Iio δ
  let ZZ := MinBelow ρ (e+δ)
  let f : RR ⊕ DD → ZZ := fun z=>
    match z with
    | .inl x => ⟨x.1,x.2.1.trans_le (re.trans le_self_add),x.2.2⟩
    | .inr y => if h:y.1=0 then
        ⟨r,re.trans_lt (lt_add_of_pos_right e δp),rm⟩ else
        ⟨e+y.1,(add_lt_add_iff_left _).2 y.2,
          new _ (lt_add_of_pos_right _ (pos_iff_ne_zero.2 h)) ((add_lt_add_iff_left _).2 y.2)⟩
  have fL (x : RR) : (f (.inl x)).1=x.1 := rfl
  have fR (x : DD) : (f (.inr x)).1=if x.1=0 then r else e+x.1 := by
    by_cases h:x.1=0 <;> simp [f,h]
  have mR (x y : DD) (h : x.1<y.1) : (f (.inr x)).1<(f (.inr y)).1 := by
    rw [fR,fR,if_neg (zero_le.trans_lt h).ne']
    by_cases z:x.1=0
    · rw [if_pos z]
      exact re.trans_lt (lt_add_of_pos_right _ (zero_le.trans_lt h))
    · rw [if_neg z]
      exact (add_lt_add_iff_left _).2 h
  have mLR (x : RR) (y : DD) : (f (.inl x)).1<(f (.inr y)).1 := by
    rw [fL,fR]
    split_ifs
    · exact x.2.1
    · exact x.2.1.trans_le (re.trans le_self_add)
  have mf (x y : RR ⊕ DD) : f x<f y ↔ Sum.Lex (· < ·) (· < ·) x y := by
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        exact ⟨fun h=>Sum.Lex.inl h,fun h=>by cases h; exact ‹x<y›⟩
      | inr y =>
        exact iff_of_true (mLR _ _) (Sum.Lex.sep _ _)
    | inr x =>
      cases y with
      | inl y =>
        exact iff_of_false (mLR y x).not_gt (by intro h; cases h)
      | inr y =>
        constructor
        · intro h
          apply Sum.Lex.inr
          rcases lt_trichotomy x y with xy|eq|yx
          · exact xy
          · subst y
            exact False.elim h.false
          · exact False.elim ((mR _ _ yx).not_gt h)
        · intro h
          cases h with
          | inr h => exact mR _ _ h
  have fs : Function.Surjective f := by
    intro z
    rcases lt_trichotomy z.1 r with zr|ze|rz
    · exact ⟨.inl ⟨z.1,zr,z.2.2⟩,Subtype.ext rfl⟩
    · exact ⟨.inr ⟨0,δp⟩,Subtype.ext ((fR _).trans ((if_pos rfl).trans ze.symm))⟩
    · have ez : e<z.1 := lt_of_not_ge fun he=>absence _ rz he z.2.2
      have eq := Ordinal.add_sub_cancel_of_le ez.le
      have lt : z.1-e<δ := (add_lt_add_iff_left _).1 (eq.trans_lt z.2.1)
      have p : z.1-e≠0 := fun h=>by rw [h,add_zero] at eq; exact ez.ne eq
      exact ⟨.inr ⟨z.1-e,lt⟩,Subtype.ext ((fR _).trans ((if_neg p).trans eq))⟩
  have fi : Function.Injective f := by
    intro x y h
    have hv := congrArg (fun z : ZZ => z.val) h
    cases x <;> cases y
    · exact congrArg Sum.inl (Subtype.ext hv)
    · exact False.elim ((mLR _ _).ne hv)
    · exact False.elim ((mLR _ _).ne hv.symm)
    · congr 1
      apply le_antisymm
      · exact not_lt.mp fun yy=>(mR _ _ yy).ne hv.symm
      · exact not_lt.mp fun xx=>(mR _ _ xx).ne hv
  let E : Sum.Lex (· < · : RR→RR→Prop) (· < · : DD→DD→Prop) ≃r (· < · : ZZ→ZZ→Prop) :=
    { toEquiv := Equiv.ofBijective _ ⟨fi,fs⟩
      map_rel_iff' := fun {a b}=>mf a b }
  have h := E.ordinalType_congr
  rw [Ordinal.type_sum_lex,Ordinal.type_lt_Iio] at h
  exact h.symm

theorem relativeIndex_after_wall {ρ r e δ : O} (a : AddIndecomp ρ)
    (rm : Min1 (rel1 ρ) r) (R : IsLh (rel1 ρ) r e)
    (wall : ∀ y≤e, ¬rel1 ρ y (e+1)) (d0 : 0<δ) (dρ : δ≤ρ) :
    relativeIndex ρ (e+δ)=relativeIndex ρ r+Ordinal.lift.{1} δ ∧ Min1 (rel1 ρ) (e+δ) :=
  ⟨sum_roots_rank d0 (rel1_le R.1) rm (fun _ xr xe=>no_old_root_in_component R xr xe)
    (fun _ ex xlt=>relative_min_in_next_cell a wall ex (xlt.le.trans ((add_le_add_iff_left _).2 dρ))),
    relative_min_in_next_cell a wall (lt_add_of_pos_right _ d0) ((add_le_add_iff_left _).2 dρ)⟩

end LogicUnity.CrossRepo.DotWilkenHeight
