import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartExamples

/-!
# Limits in structures with definable choice, and common large sets

For `lanes/main/stage-3/EXPOSITION.md`. The proofs are those of the check of audit 19.

* `limits_large`: with definable choice almost all points are limits (or least). `no_choice_on_nat`: so no structure on the natural
  numbers has definable choice; `linear_no_choice`: in particular not the example whose iterates are not well-ordered.
* `common_occurs`: for the order structures on two regular uncountable cardinals the set of limits is a common set of the two
  iterates and large in both. So the comparison theorem is not empty for different structures.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Page
open Cardinal Ordinal Set FirstOrder Language
open MainCoit (Stage)
set_option autoImplicit false
universe u v
variable {Ω : Type u} [LinearOrder Ω] (M : Measured Ω)

def ltR : M.lang.Relations 2 := ⟨{s : Fin 2 → Ω | s 0 < s 1}, M.lt (M.coord 0) (M.coord 1)⟩

/-- &0 is a limit or the least element. -/
def limF : M.lang.BoundedFormula Empty 1 :=
  ∀' (((ltR M).boundedFormula₂ (&1) (&0)) ⟹
    ∃' (((ltR M).boundedFormula₂ (&1) (&2)) ⊓ ((ltR M).boundedFormula₂ (&2) (&0))))
/-- &1 is the predecessor of &0. -/
def adjF : M.lang.BoundedFormula Empty 2 :=
  ((ltR M).boundedFormula₂ (&1) (&0)) ⊓
    ∼(∃' (((ltR M).boundedFormula₂ (&1) (&2)) ⊓ ((ltR M).boundedFormula₂ (&2) (&0))))

def IsLim {X : Type*} [LT X] (x : X) : Prop := ∀ y, y < x → ∃ z, y < z ∧ z < x

theorem ltR_real (x y : Ω) : Structure.RelMap (ltR M) ![x, y] ↔ x < y := Iff.rfl

theorem ltR_iter {I : Type v} [LinearOrder I] (p q : M.Iter I) :
    Structure.RelMap (ltR M) ![p, q] ↔ p < q := by
  conv_rhs => rw [← M.el_nm p, ← M.el_nm q, M.el_lt]
  rfl

theorem limF_real (v : Fin 1 → Ω) : (limF M).Realize default v ↔ IsLim (v 0) := by
  simp [limF, IsLim, BoundedFormula.realize_rel₂, ltR_real, Fin.snoc]

theorem adjF_real (v : Fin 2 → Ω) : (adjF M).Realize default v ↔ v 1 < v 0 ∧ ¬ ∃ z, v 1 < z ∧ z < v 0 := by
  simp [adjF, BoundedFormula.realize_rel₂, ltR_real, Fin.snoc]

theorem limF_iter {I : Type v} [LinearOrder I] (w : Fin 1 → M.Iter I) :
    (limF M).Realize default w ↔ IsLim (w 0) := by
  simp [limF, IsLim, BoundedFormula.realize_rel₂, ltR_iter, Fin.snoc]

/-- **With definable choice almost all points are limits.** -/
theorem limits_large (ch : M.Choice) : {x : Ω | IsLim x} ∈ M.D := by
  have := M.neBot
  have hR : {t : Fin (0+1) → Ω | IsLim (t 0)} ∈ M.rel (0+1) := by
    have := Measured.formula_mem ch (limF M)
    simpa only [limF_real] using this
  have hA : {t : Fin (1+1) → Ω | t 1 < t 0 ∧ ¬ ∃ z, t 1 < z ∧ z < t 0} ∈ M.rel (1+1) := by
    have := Measured.formula_mem ch (adjF M)
    simpa only [adjF_real] using this
  have e (s : Fin 0 → Ω) (x : Ω) : sn s x 0 = x := by simp [sn, Fin.snoc]
  have d := M.decide hR Fin.elim0
  simp only [mem_setOf_eq, e] at d
  refine d.resolve_right fun no => ?_
  obtain ⟨f, hf, c⟩ := ch hA
  have a0 (s : Fin 1 → Ω) (y : Ω) : sn s y 0 = s 0 := by simp [sn, Fin.snoc]
  have a1 (s : Fin 1 → Ω) (y : Ω) : sn s y 1 = y := by simp [sn, Fin.snoc]
  have adj (x : Ω) (n : ¬ IsLim x) : f (sn Fin.elim0 x) < x ∧ ¬ ∃ z, f (sn Fin.elim0 x) < z ∧ z < x := by
    unfold IsLim at n
    push Not at n
    obtain ⟨y, l, h⟩ := n
    have := c (sn Fin.elim0 x) y (by
      simp only [mem_setOf_eq, a0, a1, e]
      exact ⟨l, fun ⟨z, p, q⟩ => absurd q (not_lt.mpr (h z p))⟩)
    simpa only [mem_setOf_eq, a0, a1, e] using this
  obtain ⟨h, -, p⟩ := M.press (n := 0) hf
  have q := p Fin.elim0 (Filter.mem_of_superset no fun x hx => (adj x hx).1)
  obtain ⟨x, hx, ex⟩ := Filter.nonempty_of_mem (Filter.inter_mem no q)
  obtain ⟨y, ⟨hy, ey⟩, l⟩ := Filter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem no q) (M.tail x))
  have ex : f (sn Fin.elim0 x) = h Fin.elim0 := ex
  have ey : f (sn Fin.elim0 y) = h Fin.elim0 := ey
  exact (adj y hy).2 ⟨x, by rw [ey, ← ex]; exact (adj x hx).1, l⟩

/-- **No structure on the natural numbers has definable choice.** -/
theorem no_choice_on_nat (M : Measured ℕ) : ¬ M.Choice := fun ch => by
  have := M.neBot
  obtain ⟨x, h, l⟩ := Filter.nonempty_of_mem (Filter.inter_mem (limits_large M ch) (M.tail 0))
  have l : 0 < x := l
  obtain ⟨z, p, q⟩ := h (x-1) (by omega)
  omega

/-- The structure `linear` has no definable choice. -/
theorem linear_no_choice : ¬ linear.Choice := no_choice_on_nat linear

/-- The name of the set of limits. -/
def Limits (Ω : Type u) [LinearOrder Ω] : Set (Fin (0+1) → Ω) := {t | IsLim (t 0)}

theorem shadow_lim (ch : M.Choice) {I : Type u} [LinearOrder I] [WellFoundedLT (M.Iter I)] (a : Fin 0 → I) :
    M.shadow (Limits Ω) a = {o : Ordinal.{u} | o < M.height I ∧ ∀ b < o, ∃ c, b < c ∧ c < o} := by
  have key (p : M.Iter I) : p ∈ M.Sect (Limits Ω) a ↔ IsLim p := by
    refine Iff.trans ?_ (limF_iter M fun _ => p)
    rw [Measured.los ch]
    simp only [limF_real]
    refine iff_of_eq (congrArg M.ae ?_)
    ext s
    simp [Limits, sn, Fin.snoc]
  have lt (p : M.Iter I) : M.pos p < M.height I := typein_lt_type (α := M.Iter I) (· < ·) p
  ext o
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨lt p, fun b hb => ?_⟩
    obtain ⟨q, rfl⟩ := M.pos_onto (hb.trans (lt p))
    obtain ⟨z, h1, h2⟩ := (key p).mp hp q (M.pos_lt.mp hb)
    exact ⟨_, M.pos_lt.mpr h1, M.pos_lt.mpr h2⟩
  · rintro ⟨h, l⟩
    obtain ⟨p, rfl⟩ := M.pos_onto h
    refine ⟨p, (key p).mpr fun q hq => ?_, rfl⟩
    obtain ⟨c, h1, h2⟩ := l _ (M.pos_lt.mpr hq)
    obtain ⟨z, rfl⟩ := M.pos_onto (h2.trans h)
    exact ⟨z, M.pos_lt.mp h1, M.pos_lt.mp h2⟩

theorem lim_large (ch : M.Choice) {I : Type u} [LinearOrder I] (a : Fin 0 → I) : M.Large (Limits Ω) a := by
  refine ae_of_forall _ fun s => ?_
  refine Filter.mem_of_superset (limits_large M ch) fun x hx => ?_
  simpa [Limits, sn, Fin.snoc] using hx

/-- **`compare` is not vacuous for different structures**: take the order structures on θ and θ' and their iterates along a third cardinal κ,
larger than both numbers of functions. The set of limits (with the least element) is a common set of the two iterates and large in both. -/
theorem common_occurs {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ')
    {κ : Cardinal.{u+1}} (hκ : ℵ₀ < κ) (f : (order r h).size < κ) (g : (order r' h').size < κ)
    (a b : Fin 0 → Stage κ) :
    (order r h).shadow (Limits _) a = (order r' h').shadow (Limits _) b ∧
      (order r h).Large (Limits _) a ∧ (order r' h').Large (Limits _) b := by
  refine ⟨?_, lim_large _ (order_choice r h) a, lim_large _ (order_choice r' h') b⟩
  rw [shadow_lim _ (order_choice r h), shadow_lim _ (order_choice r' h'),
    Measured.height_eq _ hκ f, Measured.height_eq _ hκ g]

end LogicUnity.CrossRepo.MainCoitPart.Page
