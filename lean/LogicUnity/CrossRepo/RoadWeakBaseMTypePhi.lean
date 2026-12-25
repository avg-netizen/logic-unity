import LogicUnity.CrossRepo.RoadWeakBaseMTypeRank

/-!
# WEAK BASE: the function φ with several places that names the order types is the usual one

`IsPhi Φ`: the usual clauses for φ with any finite number of places, for a function Φ of the list of all places but the last, and the last place:
* φ(0,…,0,x) = ω^x;
* for a > 0, with k zeros after a, x ↦ φ(P,a,0,…,0,x) enumerates in increasing order the common fixed points of the functions y ↦ φ(P,b,y,0,…,0) for all b < a (for k = 0 of y ↦ φ(P,b,y)).

* **`phi_V`**: `FiniteArityVeblen.V (ω ^ ·)` satisfies them. **`phi_unique`**: no other function does.
* `mo_type_phi`, `xi_phi`: so for each function with these clauses the order type of M is φ(1,1,1,0), and that of the canonical codes, `xi`, is φ(1,0,1,0).
-/

namespace LogicUnity.CrossRepo.WeakBase.Std.Mt
open LogicUnity.CrossRepo Ordinal
open LogicUnity.CrossRepo.FiniteArityVeblen
open scoped Ordinal

set_option autoImplicit false

/-- z is a fixed point of y ↦ φ(P,b,y,0,…,0), where k places follow b; for k = 0 of y ↦ φ(P,b,y). -/
def Fx (Φ : List K → K → K) (P : List K) (b z : K) : ℕ → Prop
  | 0 => Φ (P ++ [b]) z = z
  | j + 1 => Φ (P ++ b :: z :: List.replicate j 0) 0 = z
/-- **The usual clauses for φ.** -/
structure IsPhi (Φ : List K → K → K) : Prop where
  zero : ∀ k x, Φ (List.replicate k 0) x = ω ^ x
  mono : ∀ P a k, 0 < a → StrictMono (Φ (P ++ a :: List.replicate k 0))
  range : ∀ P a k, 0 < a → ∀ z, z ∈ Set.range (Φ (P ++ a :: List.replicate k 0)) ↔ ∀ b < a, Fx Φ P b z k

/-- The places before are a new base. -/
theorem base_ex (n : ℕ) : ∀ (P : List K) {f : K → K}, Order.IsNormal f → 0 < f 0 → ∃ g : K → K, Order.IsNormal g ∧ 0 < g 0 ∧ ∀ l : List K, l.length = n → V f (P ++ l) = V g l
  | [], f, h, p => ⟨f, h, p, fun _ _ => rfl⟩
  | a :: P, f, h, p => by
    have s := sec_props (P.length + n) h p a
    obtain ⟨g, g1, g2, g3⟩ := base_ex n P s.1 s.2.1
    refine ⟨g, g1, g2, fun l e => ?_⟩
    rw [List.cons_append, V_cons, List.length_append, e, g3 l e]
/-- **The φ of the project satisfies the usual clauses.** -/
theorem phi_V : IsPhi (V F) where
  zero k x := congrFun (V_zeros Fn' Fp k) x
  mono P a k _ := (V_normal Fn' Fp _).strictMono
  range P a k h z := by
    obtain ⟨g, g1, g2, g3⟩ := base_ex (k + 1) P Fn' Fp
    rw [g3 _ (by simp), FiniteArityVeblenSurj.lead_eq g1 g2, FiniteArityVeblenSurj.range_sec_iff k g1 g2 h.ne']
    refine forall₂_congr fun b _ => ?_
    cases k with
    | zero => rw [Fx, g3 _ (by simp)]; exact Iff.rfl
    | succ j => rw [Fx, g3 _ (by simp), V_cons, List.length_cons, List.length_replicate]; exact Iff.rfl

theorem agree {Φ Ψ : List K → K → K} (h : IsPhi Φ) (k : IsPhi Ψ) : ∀ (n : ℕ) (P : List K), Φ (P ++ List.replicate n 0) = Ψ (P ++ List.replicate n 0) → ∀ l : List K, l.length = n → Φ (P ++ l) = Ψ (P ++ l)
  | 0, P, e, l, hl => by rw [List.length_eq_zero_iff.mp hl]; exact e
  | n + 1, P, e, l, hl => by
    obtain ⟨a, t, rfl⟩ : ∃ a t, l = a :: t := by cases l with | nil => simp at hl | cons a t => exact ⟨a, t, rfl⟩
    have ht : t.length = n := by simpa using hl
    clear hl
    induction a using WellFoundedLT.induction generalizing t with
    | _ a ih =>
      have lead : Φ (P ++ a :: List.replicate n 0) = Ψ (P ++ a :: List.replicate n 0) := by
        rcases eq_or_ne a 0 with rfl | a0
        · exact e
        have a1 := pos_iff_ne_zero.mpr a0
        refine ((h.mono P a n a1).range_inj (k.mono P a n a1)).mp (Set.ext fun z => ?_)
        rw [h.range P a n a1, k.range P a n a1]
        refine forall₂_congr fun b hb => ?_
        cases n with
        | zero => rw [Fx, Fx, ih b hb [] rfl]
        | succ j => rw [Fx, Fx, ih b hb (z :: List.replicate j 0) (by simp)]
      have := agree h k n (P ++ [a]) (by simpa using lead) t ht
      simpa using this
/-- **The clauses determine the function.** -/
theorem phi_unique {Φ : List K → K → K} (h : IsPhi Φ) : Φ = V F := funext fun l =>
  agree h phi_V l.length [] (funext fun x => (h.zero _ x).trans (phi_V.zero _ x).symm) l rfl
/-- **The order type of M is φ(1,1,1,0)**, for the function φ with the usual clauses. -/
theorem mo_type_phi {Φ : List K → K → K} (h : IsPhi Φ) : type ltM = Φ [1, 1, 1] 0 := by rw [phi_unique h]; exact mo_type
/-- **The least ξ with φ(1,0,0,ξ) = ξ is φ(1,0,1,0)**, for the same function. -/
theorem xi_phi {Φ : List K → K → K} (h : IsPhi Φ) : Ordinal.deriv (V (fun x : K => ω ^ x) [1, 0, 0]) 0 = Φ [1, 0, 1] 0 := by rw [phi_unique h]; exact xi_eq
end LogicUnity.CrossRepo.WeakBase.Std.Mt
