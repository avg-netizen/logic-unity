import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoSum
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartExamples

/-!
# Examples for the iterate as a structure

* `bare`: the natural numbers with the coordinates and the constants as only functions. The image measure of its iterate along one
  index is not a proper filter (`bare_not_rich`). So the hypothesis `Rich` cannot be dropped.
* `iterate_not_common`: along ω the image measure never has the property that countably many of its sets have a
  common point, whatever M is.
* `order_iterates`: for the order structure on a regular uncountable cardinal each iterate is a structure with
  choice, constants and well-ordered iterates. Along ω it has no common points, so that its iterates are
  well-ordered does not come from `Common`, but from the sum of index orders.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Set Filter
open RnKunenCoiterationFodor (Pt)

set_option autoImplicit false

universe u v

/-- The constants and the coordinates. -/
def bareFn (n : ℕ) : Set ((Fin n → ℕ) → ℕ) := {f | (∃ c, f = fun _ => c) ∨ ∃ i, f = fun s => s i}

theorem bare_cases {n : ℕ} {f : (Fin (n+1) → ℕ) → ℕ} (h : f ∈ bareFn (n+1)) :
    (∃ g ∈ bareFn n, ∀ s x, f (sn s x) = g s) ∨ ∀ (s : Fin n → ℕ) x, f (sn s x) = x := by
  rcases h with ⟨c, rfl⟩ | ⟨i, rfl⟩
  · exact .inl ⟨fun _ => c, .inl ⟨c, rfl⟩, fun _ _ => rfl⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · exact .inr fun s x => by simp [sn]
    · exact .inl ⟨fun s => s i, .inr ⟨i, rfl⟩, fun s x => by simp [sn]⟩

theorem bare_const (n : ℕ) (P : Prop) : Gen bareFn n {_s | P} := by
  have z : ∀ c, (fun _ => c) ∈ bareFn n := fun c => .inl ⟨c, rfl⟩
  by_cases h : P
  · simpa [h] using Gen.lt (z 0) (z 1)
  · simpa [h] using Gen.lt (z 0) (z 0)

/-- **The natural numbers with constants and coordinates only.** -/
def bare : Measured ℕ := by
  refine generated bareFn atTop inferInstance (fun i => .inr ⟨i, rfl⟩) ?_ (fun a => Ioi_mem_atTop a) ?_ ?_
  · rintro n m _ g (⟨c, rfl⟩ | ⟨i, rfl⟩) hg
    · exact .inl ⟨c, rfl⟩
    · exact hg i
  · intro n f g hf hg
    rcases bare_cases hf with ⟨f', mf, ef⟩ | ef <;> rcases bare_cases hg with ⟨g', mg, eg⟩ | eg
    · simp only [ef, eg]
      have key (s : Fin n → ℕ) : ({_x : ℕ | f' s < g' s} ∈ (atTop : Filter ℕ) ↔ f' s < g' s) := eventually_const
      refine ⟨fun s => ?_, ?_⟩
      · by_cases h : f' s < g' s
        · exact .inl ((key s).mpr h)
        · exact .inr (univ_mem' fun _ => h)
      · simp only [key]; exact .lt mf mg
    · simp only [ef, eg]
      have all (s : Fin n → ℕ) : {x : ℕ | f' s < x} ∈ (atTop : Filter ℕ) := Ioi_mem_atTop _
      refine ⟨fun s => .inl (all s), ?_⟩
      simp only [all]; exact bare_const n True
    · simp only [ef, eg]
      have none (s : Fin n → ℕ) : {x : ℕ | x < g' s}ᶜ ∈ (atTop : Filter ℕ) :=
        mem_of_superset (Ici_mem_atTop (g' s)) fun x (hx : g' s ≤ x) => not_lt.mpr hx
      have no (s : Fin n → ℕ) : ¬ {x : ℕ | x < g' s} ∈ (atTop : Filter ℕ) := fun h => by
        obtain ⟨x, m, m'⟩ := Filter.nonempty_of_mem (inter_mem h (none s))
        exact m' m
      refine ⟨fun s => .inr (none s), ?_⟩
      simp only [no]; exact bare_const n False
    · simp only [ef, eg, lt_irrefl]
      have no : ¬ {_x : ℕ | False} ∈ (atTop : Filter ℕ) := fun h => by
        obtain ⟨x, m⟩ := Filter.nonempty_of_mem h
        exact m
      refine ⟨fun s => .inr (univ_mem' fun _ => id), ?_⟩
      simp only [no]; exact bare_const n False
  · intro n f hf
    rcases bare_cases hf with ⟨g, hg, e⟩ | e
    · exact ⟨g, hg, fun s _ => univ_mem' fun x => e s x⟩
    · refine ⟨fun _ => 0, .inl ⟨0, rfl⟩, fun s l => ?_⟩
      obtain ⟨x, m⟩ := Filter.nonempty_of_mem l
      exact absurd (show f (sn s x) < x from m) (by rw [e]; exact lt_irrefl _)

/-- **The image measure need not be a proper filter.** The points above the only seed form a large set
without members. -/
theorem bare_not_rich : ¬ bare.Rich (Fin 1) := by
  intro r
  have h : bare.Tame {t : Fin 1 ⊕ₗ Fin 1 → ℕ | t (Sum.inlₗ 0) < t (Sum.inrₗ 0)} :=
    bare.tame_lt (bare.coord_names _) (bare.coord_names _)
  obtain ⟨x, hx⟩ := r _ h (ae_of_forall _ fun s => Ioi_mem_atTop (s 0))
  obtain ⟨n, f, a, hf, e⟩ := bare.nm_mem x
  have hx : bare.ae {s : Fin 1 → ℕ | s 0 < bare.nm x s} := hx
  rw [e] at hx
  rcases hf with ⟨c, rfl⟩ | ⟨i, rfl⟩
  · have l : bare.ae {s : Fin 1 → ℕ | s 0 ∈ Ioi c} :=
      bare.ae_snoc (a := Fin.elim0) (i := (0 : Fin 1)) (fun k => k.elim0) (fun _ => Ioi c)
        (ae_of_forall _ fun _ => Ioi_mem_atTop c)
    obtain ⟨s, h1, h2⟩ := bare.ae_ne (AE.inter hx l)
    exact lt_asymm (show s 0 < c from h1) h2
  · obtain ⟨s, h1⟩ := bare.ae_ne hx
    have h1 : s 0 < s (a i) := h1
    rw [Subsingleton.elim (a i) 0] at h1
    exact lt_irrefl _ h1

section NotCommon
variable {Ω : Type u} [LinearOrder Ω] (M : Measured Ω)

/-- **Along ω countably many large sets have no common point**, for every M. -/
theorem iterate_not_common (r : M.Rich ℕ) : ¬ Common (M.iterate ℕ r).D := by
  intro h
  obtain ⟨p, hp⟩ := h (fun n => Ioi (M.seed n)) fun n => (M.iterate ℕ r).tail _
  obtain ⟨n, f, a, hf, -, rfl⟩ := M.name_increasing p
  obtain ⟨j, hj⟩ := (Finset.univ.image a).exists_le
  have l := M.lt_seed hf (i := j + 1) fun k =>
    Nat.lt_succ_of_le (hj _ (Finset.mem_image_of_mem a (Finset.mem_univ k)))
  exact lt_asymm l (mem_iInter.mp hp (j + 1))

end NotCommon

section Order
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

theorem order_iterable : Measured.Iterable.{u+1, v} (order r h) :=
  Measured.iterable_of_common (order_common r h)

/-- **The iterates of the order structure.** -/
theorem order_iterates (I : Type v) [LinearOrder I] [WellFoundedLT I] :
    ∃ rich : (order r h).Rich I, ((order r h).iterate I rich).Choice ∧ ((order r h).iterate I rich).Constants ∧
      Measured.Iterable.{max (u+1) v, v} ((order r h).iterate I rich) :=
  ⟨(order r h).rich_of_choice (order_choice r h), Measured.iterate_choice (order_choice r h) _,
    Measured.iterate_constants _, Measured.iterable_iterate _ (order_iterable r h)⟩

/-- Along ω the iterate is iterable, but its measure has no common points for countably many sets. -/
theorem order_omega : ∃ rich : (order r h).Rich ℕ, Measured.Iterable.{u+1, 0} ((order r h).iterate ℕ rich) ∧
    ¬ Common ((order r h).iterate ℕ rich).D := by
  obtain ⟨rich, -, -, it⟩ := order_iterates r h ℕ
  exact ⟨rich, it, iterate_not_common _ rich⟩

/-- An iterate of an iterate: along ω and then along ω the order structure is iterated along ω + ω. That this is
longer than its parts is not proved. -/
noncomputable def order_twice : (order r h).Iter (ℕ ⊕ₗ ℕ) ≃o
    ((order r h).iterate ℕ ((order r h).rich_of_choice (order_choice r h))).Iter ℕ :=
  Measured.sumIso ℕ _

end Order
end LogicUnity.CrossRepo.MainCoitPart
