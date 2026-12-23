import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpComp

/-!
# Stage 3: what decomposed patterns keep

"Closed" (`Full`) is the property that each point is a sum of points marked as indecomposable, whose order is decided.

* `copies_iff`: the copies of a pattern are exactly the restrictions of copies of closed patterns that contain it. Which closed pattern is needed
  depends on the copy, so this gives no least copy of the pattern itself.
* `names_all`: one tuple of names gives the least copy of a closed pattern along all nonempty well-orders that carry a copy, finite ones included;
  `first_fin`: along a finite order seed k stands for element k.
* `recover_patterns`: a map between iterates is a shift iff it sends copies of finite patterns to copies.
-/

namespace LogicUnity.CrossRepo.MainMeasExp
set_option autoImplicit false
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
universe u v w

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- The copies of P are exactly the restrictions of copies of closed patterns that contain P. -/
theorem copies_iff {n : ℕ} (P : List (Fx n × Bool)) (x : Fin n → (plus r h).Iter I) : Cop r h P x ↔
    ∃ (m : ℕ) (Q : List (Fx m × Bool)) (e : Fin n → Fin m) (X : Fin m → (plus r h).Iter I), Full Q ∧ Cop r h Q X ∧ X ∘ e = x ∧
      ∀ f ∈ P, (f.1.map e, f.2) ∈ Q := by
  constructor
  · intro hx
    obtain ⟨N, hN⟩ := exists_bound P
    obtain ⟨m, Q, e, X, -, F, -, c, ex, sub⟩ := in_closed r h hN x hx
    exact ⟨m, Q, e, X, F, c, ex, sub⟩
  · rintro ⟨m, Q, e, X, -, c, rfl, sub⟩ f hf
    have := c _ (sub f hf)
    rcases f with ⟨(⟨a, b⟩ | ⟨a, b, c⟩ | a | a) | a | ⟨j, a, b⟩, s⟩ <;> exact this
end

section
variable {θ' : Cardinal.{u}} (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {n : ℕ}

/-- **The same names along all nonempty well-orders**, finite ones included. It is enough that some order J₀ carries a copy. -/
theorem names_all {P : List (Fx n × Bool)} (F : Full P) {J₀ : Type w} [LinearOrder J₀]
    (ex : ∃ y : Fin n → (plus r' h').Iter J₀, Cop r' h' P y) : ∃ L : Fin n → Tm ℕ, ∀ (J : Type w) [LinearOrder J] [WellFoundedLT J]
      [Nonempty J], (∃ y : Fin n → (plus r' h').Iter J, Cop r' h' P y) →
      ∃ en : ℕ → J, First en ∧ IsLeast' r' h' P fun a => pt r' h' ((nrm (L a)).map (ren en)) := by
  obtain ⟨y, hy⟩ := ex
  obtain ⟨x, al⟩ := alk_infinite r' h' r' h' (J := ℕ) y
  obtain ⟨L, -, H⟩ := least_names r' h' F ⟨x, al.copy (by rintro ⟨f | a | ⟨j, a, b⟩, s⟩ - <;> trivial) hy⟩
  refine ⟨L, fun J _ _ _ ex => ?_⟩
  obtain ⟨en, hen⟩ := exists_first (J := J)
  exact ⟨en, hen, H r' h' en hen ex⟩

/-- Along a finite order: the enumeration is the obvious one. -/
theorem first_fin (m : ℕ) (en : ℕ → Fin (m+1)) (hen : First en) (k : ℕ) (hk : k < m+1) :
    en k = ⟨k, hk⟩ := by
  have F := hen Finset.univ
  have e : rk Finset.univ (⟨k, hk⟩ : Fin (m+1)) = k := by
    rw [rk, show (Finset.univ.filter (· < (⟨k, hk⟩ : Fin (m+1)))) = Finset.Iio ⟨k, hk⟩ by ext; simp, Fin.card_Iio]
  have up : ∀ j (hj : j < m+1), j ≤ (en j).1 := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih => exact fun hj => Nat.succ_le_of_lt ((ih (by omega)).trans_lt (F.2 (j+1) (by simpa using hj) j (by omega)))
  have := F.1 ⟨k, hk⟩ (Finset.mem_univ _)
  rw [e] at this
  exact le_antisymm this (up k hk)
end

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I J : Type v} [LinearOrder I] [LinearOrder J]

/-- **Patterns recover the shifts**: g is a shift iff g sends copies of finite patterns to copies, signs included. -/
theorem recover_patterns (g : (plus r h).Iter I → (plus r h).Iter J) :
    (∀ (n : ℕ) (P : List (Fx n × Bool)) (x : Fin n → (plus r h).Iter I), Cop r h P x → Cop r h P (g ∘ x)) ↔
      ∃ (σ : I → J) (hσ : StrictMono σ), g = (plus r h).ext hσ := by
  refine Iff.trans ⟨fun H n x f hf => ?_, fun H n P x hx => ?_⟩ (recover_facts r h g)
  · exact (H n [(f, true)] x (fun k hk => by rw [List.mem_singleton.mp hk]; exact iff_of_true hf rfl) _ List.mem_cons_self).mpr rfl
  · obtain ⟨σ, hσ, rfl⟩ := (recover_facts r h g).mp H
    intro f hf
    exact ((ext_alk r h hσ x) f.1 (by rcases f with ⟨f | a | ⟨j, a, b⟩, s⟩ <;> trivial)).symm.trans (hx f hf)
end

end LogicUnity.CrossRepo.MainMeasExp
