import LogicUnity.CrossRepo.JointPinsProductTest

/-!
# A common seed graph for abstract words and the concrete construction

For an r-name, strict increase is needed only on the original seeds.
The first equation then determines the missing position as a gap.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Products
universe u v
variable {X : Type u} [LinearOrder X] {s : ℕ → X} {f : Name → X → X}
  {a b c : Name}


open PairSlots (LawsAt)

theorem axis_of {J R : ℕ → X → X} (h : StrictMono s)
    (j : ∀ n i, J n (s i) = s (if i < n then i else i+1))
    (k : ∀ n x, R n (J (n+1) x) = J (n+1) (J n x))
    (r : ∀ n, StrictMono (R n ∘ s)) : Axis s (family J R) := by
  have old (n i : ℕ) (l : i < n) : R n (s i) = s i := by
    have a := k n (s i)
    rwa [j,if_pos (by omega : i<n+1),j,if_pos l,j,if_pos (by omega : i<n+1)] at a
  have start (n : ℕ) : R n (s n) = s (n+2) := by
    have a := k n (s n)
    rwa [j,if_pos (Nat.lt_succ_self _),j,if_neg (lt_irrefl _),j,if_neg (lt_irrefl _)] at a
  have late (n i : ℕ) (l : n+2 ≤ i) : R n (s i) = s (i+1) := by
    cases i with
    | zero => omega
    | succ i =>
      have a := k n (s i)
      rwa [j,if_neg (by omega : ¬i<n+1),j,if_neg (by omega : ¬i<n),j,
        if_neg (by omega : ¬i+1<n+1)] at a
  refine ⟨h,?_⟩
  rintro (_|n) i m
  · rw [family,j,h.injective.eq_iff,Name.acts]
    split <;> omega
  rw [family,Name.acts]
  rcases lt_trichotomy i n with l|rfl|l
  · rw [old _ _ l,h.injective.eq_iff]
    omega
  · rw [start,h.injective.eq_iff]
    omega
  by_cases t : n+2 ≤ i
  · rw [late _ _ t,h.injective.eq_iff]
    omega
  have u : i = n+1 := by omega
  subst i
  have a := r n (Nat.lt_succ_self n)
  have b := r n (Nat.lt_succ_self (n+1))
  rw [Function.comp_apply,Function.comp_apply,start] at a
  rw [Function.comp_apply,Function.comp_apply,late _ _ le_rfl] at b
  constructor
  · intro q
    rw [q,h.lt_iff_lt] at a b
    omega
  omega

theorem seed_family {J R : ℕ → X → X} (h : StrictMono s)
    (j : ∀ n i, J n (s i) = s (if i < n then i else i+1))
    (r : ∀ n, StrictMono (R n ∘ s))
    (t : ∀ x, LawsAt J R x) (d : ∀ n x, R n (R n x) = J (n+2) (R n x)) :
    Complete s (family J R) :=
  complete (axis_of h j (fun n x => (t x).own n) r) t d


end Products

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.axis_of
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.seed_family
