import LogicUnity.CrossRepo.RealizeLaverEnvelope

/-!
# Universal property of the extension by compositions

An application homomorphism into a model with the four Laver laws
extends uniquely. Compatibility with critical points and actions along
a strictly increasing map of the underlying orders is inherited.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLists
open LogicUnity.TrackA AppRibbonCopy

variable {α β : Type*} [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
  {E : EmbeddingAlgebra α} {F : EmbeddingAlgebra β} {C : ComposeLaws F}

theorem induction {P : Extension E → Prop} (base : ∀ a, P (single E a))
    (step : ∀ a b, P a → P b → P (comp E a b)) (x : Extension E) : P x := by
  refine Quotient.inductionOn x ?_
  rintro ⟨xs,h⟩
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases e : xs = []
    · subst xs; exact base a
    exact step _ _ (base a) (ih e)

variable (C) in
private def combine : Option F.A → Option F.A → Option F.A
  | none, y => y
  | x, none => x
  | some x, some y => some (C.comp x y)

variable (L : Laver F C)

include L in
private theorem combine_assoc (x y z : Option F.A) :
    combine C (combine C x y) z = combine C x (combine C y z) := by
  cases x <;> cases y <;> cases z <;> simp only [combine,L.assoc]

variable (f : E.A → F.A) (h : ∀ a b, f (E.app a b) = F.app (f a) (f b))

variable (C) in
private def collect : List E.A → Option F.A
  | [] => none
  | x :: xs => combine C (some (f x)) (collect xs)

include L in
private theorem collect_append (xs ys : List E.A) :
    collect C f (xs ++ ys) = combine C (collect C f xs) (collect C f ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,collect,collect,ih,combine_assoc L]

include L h in
private theorem collect_eq {xs ys : List E.A} (e : Eqv E xs ys) :
    collect C f xs = collect C f ys := by
  induction e with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | cons _ _ ih => rw [collect,collect,ih]
  | swap a b xs =>
    simp only [collect,h]
    rw [← combine_assoc L,← combine_assoc L]
    change combine C (some (C.comp (f a) (f b))) _ = _
    rw [L.braid (f a) (f b)]
    rfl

variable (C) in
private theorem collected (xs : Seq E) : ∃ b, collect C f xs.val = some b := by
  obtain ⟨_ | ⟨a,as⟩,n⟩ := xs
  · contradiction
  · change ∃ b, combine C (some (f a)) (collect C f as) = some b
    cases collect C f as <;> exact ⟨_,rfl⟩

variable (C) in
private noncomputable def result (xs : Seq E) := (collected C f xs).choose

include L h in
private theorem result_eq {xs ys : Seq E} (e : Eqv E xs.val ys.val) :
    result C f xs = result C f ys := by
  apply Option.some.inj
  exact (collected C f xs).choose_spec.symm.trans
    ((collect_eq L f h e).trans (collected C f ys).choose_spec)

noncomputable def extend : Extension E → F.A :=
  @Quotient.lift _ _ (link E) (result C f) (fun _ _ e => result_eq L f h e)

theorem extend_single (a : E.A) : extend L f h (single E a) = f a := by
  apply Option.some.inj
  exact (collected C f ⟨[a],by simp⟩).choose_spec.symm

theorem extend_comp (a b : Extension E) :
    extend L f h (comp E a b) = C.comp (extend L f h a) (extend L f h b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro xs ys
  apply Option.some.inj
  apply (collected C f (concat E xs ys)).choose_spec.symm.trans
  change collect C f (xs.val ++ ys.val) = _
  rw [collect_append L,(collected C f xs).choose_spec,(collected C f ys).choose_spec]
  rfl

theorem extend_dot (a b : Extension E) :
    extend L f h (dot E a b) = F.app (extend L f h a) (extend L f h b) := by
  have left (x y z : Extension E) : dot E (comp E x y) z = dot E x (dot E y z) :=
    (laver E).left x y z
  have right (x y z : Extension E) : dot E x (comp E y z) = comp E (dot E x y) (dot E x z) :=
    (laver E).right x y z
  induction a using induction generalizing b with
  | base a =>
    induction b using induction with
    | base b =>
      change extend L f h (single E (E.app a b)) = _
      rw [extend_single,extend_single,extend_single,h]
    | step x y ix iy => rw [right,extend_comp,ix,iy,extend_comp,L.right]
  | step x y ix iy => rw [left,ix,iy,extend_comp,L.left]

theorem unique (g : Extension E → F.A) (onGen : ∀ a, g (single E a) = f a)
    (onComp : ∀ a b, g (comp E a b) = C.comp (g a) (g b)) : g = extend L f h := by
  funext a
  induction a using induction with
  | base x => rw [onGen,extend_single]
  | step x y ix iy => rw [onComp,ix,iy,extend_comp]

include L h in
theorem universal :
    ∃! g : Extension E → F.A, (∀ a, g (single E a) = f a) ∧
      (∀ a b, g (comp E a b) = C.comp (g a) (g b)) ∧
      (∀ a b, g (dot E a b) = F.app (g a) (g b)) := by
  exact ⟨extend L f h,⟨extend_single L f h,extend_comp L f h,extend_dot L f h⟩,
    fun g p => unique L f h g p.1 p.2.1⟩

theorem extend_crit {d : α → β} (m : Monotone d) (k : ∀ a, F.crit (f a) = d (E.crit a))
    (a : Extension E) : F.crit (extend L f h a) = d (crit E a) := by
  induction a using induction with
  | base x => rw [extend_single,k]; exact congrArg d (single_crit E x).symm
  | step x y ix iy => rw [extend_comp,C.crit_comp,ix,iy,crit_comp,m.map_min]

theorem extend_act {d : α → β} (k : ∀ a δ, F.act (f a) (d δ) = d (E.act a δ))
    (a : Extension E) (δ : α) : F.act (extend L f h a) (d δ) = d (act E a δ) := by
  induction a using induction generalizing δ with
  | base x => rw [extend_single,k]; rfl
  | step x y ix iy => rw [extend_comp,C.act_comp,iy,ix,act_comp]

end LogicUnity.CrossRepo.RealizeLaverLists

#print axioms LogicUnity.CrossRepo.RealizeLaverLists.extend_dot
#print axioms LogicUnity.CrossRepo.RealizeLaverLists.universal
#print axioms LogicUnity.CrossRepo.RealizeLaverLists.extend_crit
#print axioms LogicUnity.CrossRepo.RealizeLaverLists.extend_act
