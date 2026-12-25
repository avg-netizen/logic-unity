import LogicUnity.CrossRepo.RoadWeakBaseMaxTyDef

/-!
# WEAK BASE, use of the maximal order types, part 1: heights and sets of values

r: a reflexive and transitive relation with names below μ (`MaxTy.Names`), so with maximal order type at most μ.
* **`Names.rank_lt`**: if ◁ is well-founded and transitive, and r a b excludes b ◁ a, then each x has a rank below μ in ◁. So the height of ◁ is at most μ. ◁ need not be linear, and need not extend r.
* **`Names.values`**: if f is monotone from r to the ordinals, then the values of f are ordered like ordinals below μ.
* **`Names.all_le`**: if, moreover, each ordinal below θ is a value of f, then θ ≤ μ. `MaxType.all_le`: the same from the maximal type alone, if r has no bad sequence.
-/

namespace LogicUnity.CrossRepo.WeakBase.MaxTy
open Ordinal

set_option autoImplicit false

universe u
variable {X : Type u} {r : X → X → Prop} {μ : Ordinal.{u}}

/-- **Heights.** Below x in ◁ there is nothing above x in r. -/
theorem Names.rank_lt (S : Names r μ) (p : 0 < μ) {b : X → X → Prop} [IsWellFounded X b] (tr : ∀ x y z, b x y → b y z → b x z)
    (h : ∀ x y, r x y → ¬ b y x) (x : X) : IsWellFounded.rank b x < μ := by
  have none {x : X} (k : ∀ y, r x y) : IsWellFounded.rank b x = 0 := by
    rw [IsWellFounded.rank_eq]
    refine le_antisymm (Ordinal.iSup_le fun y => absurd y.2 (h _ _ (k _))) bot_le
  have key : ∀ v W, S.val W = v → ∀ x, (∀ y, b y x → S.In W y) → IsWellFounded.rank b x ≤ v := fun v => by
    induction v using WellFoundedLT.induction with
    | _ v ih =>
      rintro W rfl x k
      rw [IsWellFounded.rank_eq]
      refine Ordinal.iSup_le fun ⟨y, l⟩ => Order.succ_le_of_lt ?_
      rcases S.step W y (k y l) with c | ⟨W', l', c⟩
      · rw [none c]; exact S.pos W
      · exact (ih _ l' W' rfl y fun z m => c z (k z (tr _ _ _ m l)) fun q => h _ _ q m).trans_lt l'
  rcases S.top x with c | ⟨W, c⟩
  · rw [none c]; exact p
  · exact (key _ W rfl x fun y l => c y fun q => h _ _ q l).trans_lt (S.lt W)

/-- **Sets of values.** The values of a monotone f are ordered like ordinals below μ. -/
theorem Names.values (S : Names r μ) (p : 0 < μ) (f : X → Ordinal.{u}) (h : ∀ x y, r x y → f x ≤ f y) :
    ∃ e : X → Ordinal.{u}, (∀ x, e x < μ) ∧ ∀ x y, f x < f y ↔ e x < e y := by
  let b (x y : X) : Prop := f x < f y
  haveI : IsWellFounded X b := ⟨InvImage.wf f wellFounded_lt⟩
  have up {x y : X} (l : f x ≤ f y) : IsWellFounded.rank b x ≤ IsWellFounded.rank b y := by
    rw [IsWellFounded.rank_eq]
    exact Ordinal.iSup_le fun ⟨z, k⟩ => Order.succ_le_of_lt (IsWellFounded.rank_lt_of_rel (r := b) (lt_of_lt_of_le k l))
  exact ⟨IsWellFounded.rank b, S.rank_lt p (fun _ _ _ a b => lt_trans a b) fun x y k => not_lt.mpr (h x y k), fun x y =>
    ⟨fun l => IsWellFounded.rank_lt_of_rel (r := b) l, fun l => by by_contra c; exact (up (not_lt.mp c)).not_gt l⟩⟩

/-- **If all ordinals below θ are values, then θ ≤ μ.** -/
theorem Names.all_le (S : Names r μ) (p : 0 < μ) (f : X → Ordinal.{u}) (h : ∀ x y, r x y → f x ≤ f y) {θ : Ordinal.{u}} (a : ∀ v < θ, ∃ x, f x = v) : θ ≤ μ := by
  obtain ⟨e, l, k⟩ := S.values p f h
  choose g hg using a
  refine le_of_forall_lt fun v lv => ?_
  suffices q : ∀ v (l : v < θ), v ≤ e (g v l) from (q v lv).trans_lt (l _)
  intro v
  induction v using WellFoundedLT.induction with
  | _ v ih => exact fun l => le_of_forall_lt fun w m => (ih w m (m.trans l)).trans_lt ((k _ _).mp (by rw [hg, hg]; exact m))

/-- The same from the maximal order type. -/
theorem MaxType.all_le [IsPreorder X r] (m : MaxType r μ) (w : ∀ f : ℕ → X, ∃ i j, i < j ∧ r (f i) (f j)) (f : X → Ordinal.{u}) (h : ∀ x y, r x y → f x ≤ f y)
    {θ : Ordinal.{u}} (a : ∀ v < θ, ∃ x, f x = v) : θ ≤ μ := by
  choose g hg using fun v : Set.Iio θ => a v.1 v.2
  obtain ⟨o, k, l⟩ := ext_of_map w g fun a b q => by
    have := h _ _ q; rwa [hg, hg] at this
  exact l.trans (m.2 k)

end LogicUnity.CrossRepo.WeakBase.MaxTy
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.Names.rank_lt
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.Names.all_le
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.MaxType.all_le
