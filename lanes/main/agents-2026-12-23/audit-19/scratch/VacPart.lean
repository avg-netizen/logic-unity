import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartExamples

/-! Audit 19, `partial-measure`. (1) With definable choice almost all points are limits, so no structure on ℕ has
definable choice. (2) The set of limit ordinals has a name in the iterates of any two order structures, and both
measures call it large: the hypothesis `shadow R a = shadow T b` of `compare` holds for different structures.
(3) Completeness for families given by one relation follows with definable choice. -/
namespace LogicUnity.CrossRepo.MainCoitPart.Audit19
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

/-- **No structure on the natural numbers has definable choice.** So `linear` has none. -/
theorem no_choice_on_nat (M : Measured ℕ) : ¬ M.Choice := fun ch => by
  have := M.neBot
  obtain ⟨x, h, l⟩ := Filter.nonempty_of_mem (Filter.inter_mem (limits_large M ch) (M.tail 0))
  have l : 0 < x := l
  obtain ⟨z, p, q⟩ := h (x-1) (by omega)
  omega

/-- **Completeness inside the structure** follows from normality, if there is definable choice: fewer than β sets of the
measure, given by one relation, have a large intersection. -/
theorem complete (ch : M.Choice) {R : Set (Fin 2 → Ω)} (hR : R ∈ M.rel 2) (β : Ω)
    (all : ∀ α < β, {x | ![α, x] ∈ R} ∈ M.D) : {x | ∀ α < β, ![α, x] ∈ R} ∈ M.D := by
  have := M.neBot
  -- places: β, x, α
  have hB : {t : Fin (2+1) → Ω | t 2 < t 0 ∧ ![t 2, t 1] ∉ R} ∈ M.rel (2+1) := by
    have := M.inter (M.lt (M.coord (n := 3) 2) (M.coord 0)) (M.compl (M.pull (n := 3) (g := ![fun t => t 2, fun t => t 1]) hR
      (by intro k; fin_cases k; exacts [M.coord 2, M.coord 1])))
    convert this using 1
    ext t
    have e : (fun k => (![fun t : Fin 3 → Ω => t 2, fun t => t 1] : Fin 2 → (Fin 3 → Ω) → Ω) k t) = ![t 2, t 1] := by
      funext k; fin_cases k <;> rfl
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, e]
  obtain ⟨f, hf, c⟩ := ch hB
  have b0 (s : Fin 2 → Ω) (y : Ω) : sn s y 0 = s 0 := by simp [sn, Fin.snoc]
  have b1 (s : Fin 2 → Ω) (y : Ω) : sn s y 1 = s 1 := by simp [sn, Fin.snoc]
  have b2 (s : Fin 2 → Ω) (y : Ω) : sn s y 2 = y := by simp [sn, Fin.snoc]
  have hQ : {s : Fin (1+1) → Ω | f s < s 0 ∧ ![f s, s 1] ∉ R} ∈ M.rel (1+1) := by
    have := M.inter (M.lt hf (M.coord (n := 2) 0)) (M.compl (M.pull (n := 2) (g := ![f, fun t => t 1]) hR
      (by intro k; fin_cases k; exacts [hf, M.coord 1])))
    convert this using 1
    ext t
    have e : (fun k => (![f, fun t => t 1] : Fin 2 → (Fin 2 → Ω) → Ω) k t) = ![f t, t 1] := by
      funext k; fin_cases k <;> rfl
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, e]
  let s : Fin 1 → Ω := fun _ => β
  have a0 (x : Ω) : sn s x 0 = β := by simp [sn, Fin.snoc, s]
  have a1 (x : Ω) : sn s x 1 = x := by simp [sn, Fin.snoc]
  have d := M.decide hQ s
  simp only [mem_setOf_eq, a0, a1] at d
  rcases d with no | ok
  · obtain ⟨h, -, p⟩ := M.press (n := 1) hf
    have q := p s (Filter.mem_of_superset (Filter.inter_mem no (M.tail β)) fun x hx => lt_trans hx.1.1 hx.2)
    obtain ⟨x, hx, ex⟩ := Filter.nonempty_of_mem (Filter.inter_mem no q)
    have ex : f (sn s x) = h s := ex
    obtain ⟨y, ⟨hy, ey⟩, m⟩ := Filter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem no q) (all (h s) (ex ▸ hx.1)))
    have ey : f (sn s y) = h s := ey
    exact absurd m (ey ▸ hy.2)
  · refine Filter.mem_of_superset ok fun x hx α l => ?_
    by_contra m
    have := c (sn s x) α (by simp only [mem_setOf_eq, b0, b1, b2, a0, a1]; exact ⟨l, m⟩)
    simp only [mem_setOf_eq, b0, b1, b2, a0, a1] at this
    exact hx this

/-- The name of the set of limits. -/
def Lim (Ω : Type u) [LinearOrder Ω] : Set (Fin (0+1) → Ω) := {t | IsLim (t 0)}

theorem shadow_lim (ch : M.Choice) {I : Type u} [LinearOrder I] [WellFoundedLT (M.Iter I)] (a : Fin 0 → I) :
    M.shadow (Lim Ω) a = {o : Ordinal.{u} | o < M.height I ∧ ∀ b < o, ∃ c, b < c ∧ c < o} := by
  have key (p : M.Iter I) : p ∈ M.Sect (Lim Ω) a ↔ IsLim p := by
    refine Iff.trans ?_ (limF_iter M fun _ => p)
    rw [Measured.los ch]
    simp only [limF_real]
    refine iff_of_eq (congrArg M.ae ?_)
    ext s
    simp [Lim, sn, Fin.snoc]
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

theorem lim_large (ch : M.Choice) {I : Type u} [LinearOrder I] (a : Fin 0 → I) : M.Large (Lim Ω) a := by
  refine ae_of_forall _ fun s => ?_
  refine Filter.mem_of_superset (limits_large M ch) fun x hx => ?_
  simpa [Lim, sn, Fin.snoc] using hx

/-- **`compare` is not vacuous for different structures**: at θ and θ' the set of limits is common, and large in both. -/
theorem common_occurs {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ')
    {κ : Cardinal.{u+1}} (hκ : ℵ₀ < κ) (f : (order r h).size < κ) (g : (order r' h').size < κ)
    (a b : Fin 0 → Stage κ) :
    (order r h).shadow (Lim _) a = (order r' h').shadow (Lim _) b ∧
      (order r h).Large (Lim _) a ∧ (order r' h').Large (Lim _) b := by
  refine ⟨?_, lim_large _ (order_choice r h) a, lim_large _ (order_choice r' h') b⟩
  rw [shadow_lim _ (order_choice r h), shadow_lim _ (order_choice r' h'),
    Measured.height_eq _ hκ f, Measured.height_eq _ hκ g]

end LogicUnity.CrossRepo.MainCoitPart.Audit19
#print axioms LogicUnity.CrossRepo.MainCoitPart.Audit19.no_choice_on_nat
#print axioms LogicUnity.CrossRepo.MainCoitPart.Audit19.common_occurs
#print axioms LogicUnity.CrossRepo.MainCoitPart.Audit19.complete
