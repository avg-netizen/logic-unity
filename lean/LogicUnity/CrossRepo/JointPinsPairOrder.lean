import LogicUnity.CrossRepo.JointPinsPairRecursion

/-!
# Induction over whole blocks of slots

The interval below each base is finite. The extension test separates
the preceding interval from the new block before checking the order
inside that block.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


def Before (f : ℕ → ℕ) (n : ℕ) := ∀ ⦃x y⦄, x < y → y < P n → f x < f y

theorem zero (f : ℕ → ℕ) : Before f 0 := by
  intro x y _ h
  rw [blocks.zero] at h
  omega

theorem cases_band (g : P n ≤ i) (l : i < P (n+1)) :
    i = P n ∨ ∃ a b, Pair a b ∧ b < P n ∧ i = tag n a b := by
  rcases decompose i with ⟨m,rfl⟩|⟨m,a,b,h,u,rfl⟩
  · have q := blocks.floor_eq g l
    rw [blocks.at_base] at q
    exact Or.inl (congrArg P q)
  have q : m = n := (level_tag h u).symm.trans (blocks.floor_eq g l)
  subst m
  exact .inr ⟨a,b,h,u,rfl⟩

theorem extend {f : ℕ → ℕ} (s : Before f n)
    (low : ∀ i < P n, f i < f (P n))
    (pos : ∀ a b, Pair a b → b < P n → f (P n) < f (tag n a b))
    (next : ∀ a b c d, Pair a b → b < P n → Pair c d → d < P n →
      (a < c ∨ a = c ∧ b < d) → f (tag n a b) < f (tag n c d)) :
    Before f (n+1) := by
  intro x y e v
  rcases lt_or_ge y (P n) with l|l
  · exact s e l
  rcases cases_band l v with rfl|⟨c,d,u,w,rfl⟩
  · exact low _ e
  rcases lt_or_ge x (P n) with b|b
  · exact (low x b).trans (pos _ _ u w)
  rcases cases_band b (e.trans v) with rfl|⟨a,b,h,k,rfl⟩
  · exact pos _ _ u w
  exact next _ _ _ _ h k u w ((compare h k u w).mp e)

theorem extend_high {f : ℕ → ℕ} {m : ℕ}
    (low : ∀ i < P n, f i < f (P n))
    (base : f (P n) < P m)
    (high : ∀ a b, Pair a b → b < P n → f (tag n a b) < P m) :
    ∀ i < P (n+1), f i < P m := by
  intro x e
  rcases lt_or_ge x (P n) with l|l
  · exact (low x l).trans base
  rcases cases_band l e with rfl|⟨a,b,h,u,rfl⟩
  · exact base
  exact high a b h u

theorem compare_pair {f : ℕ → ℕ} (s : Before f n) (_h : Pair a b) (_l : b < P n)
    (u : Pair c d) (v : d < P n) (g : a < c ∨ a = c ∧ b < d) :
    f a < f c ∨ f a = f c ∧ f b < f d := by
  rcases g with g|⟨rfl,g⟩
  · exact Or.inl (s g (u.lt.trans v))
  exact Or.inr ⟨rfl,s g v⟩

theorem from_before {f : ℕ → ℕ} (h : ∀ n, Before f n) : StrictMono f :=
  fun _ y e => h _ e (limits y).2


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.cases_band
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.extend
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.extend_high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.from_before
