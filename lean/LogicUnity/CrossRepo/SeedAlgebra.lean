import LogicUnity.CrossRepo.SeedSplit

/-! The order-generated part of the binary language from Lineages I-1.
Only composition spends depth. A pair's exact finite observation is
its orientation, initial segment and gap, with different cutoffs. -/
namespace LogicUnity.CrossRepo.Seed

inductive Expr
  | le
  | eq
  | neg (e : Expr)
  | meet (e f : Expr)
  | swap (e : Expr)
  | comp (e f : Expr)
  deriving Repr

def Expr.depth : Expr → ℕ
  | .le | .eq => 0
  | .neg e | .swap e => e.depth
  | .meet e f => max e.depth f.depth
  | .comp e f => max e.depth f.depth + 1

def Expr.holds : Expr → ℕ → ℕ → Prop
  | .le, a,b => a≤b
  | .eq, a,b => a=b
  | .neg e, a,b => ¬e.holds a b
  | .meet e f, a,b => e.holds a b ∧ f.holds a b
  | .swap e, a,b => e.holds b a
  | .comp e f, a,b => ∃ z, e.holds a z ∧ f.holds z b

def Agree (n a b c d : ℕ) : Prop :=
  ∀ e : Expr, e.depth≤n → (e.holds a b ↔ e.holds c d)

variable {n a b c d : ℕ}

theorem Same.agree (H : Same (2^n) a b c d) : Agree n a b c d := by
  intro e
  induction e generalizing n a b c d with
  | le => exact fun _ => H.1
  | eq =>
    intro _
    simp only [Expr.holds,le_antisymm_iff]
    exact and_congr H.1 H.2.1
  | neg e ih => exact fun h => not_congr (ih H h)
  | swap e ih => exact fun h => ih H.flip h
  | meet e f ih jh =>
    intro h
    obtain ⟨h₁,h₂⟩ := Nat.max_le.mp (show max e.depth f.depth ≤ n from h)
    exact and_congr (ih H h₁) (jh H h₂)
  | comp e f ih jh =>
    cases n with
    | zero => simp [Expr.depth]
    | succ n =>
      intro h
      rw [Nat.pow_succ,Nat.mul_comm] at H
      obtain ⟨h₁,h₂⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ (show max e.depth f.depth + 1 ≤ n+1 from h))
      have pos : 0 < 2^n := Nat.two_pow_pos _
      constructor
      · rintro ⟨z,l,r⟩
        obtain ⟨t,P,Q⟩ := same_split pos H z
        exact ⟨t,(ih P h₁).mp l,(jh Q h₂).mp r⟩
      · rintro ⟨t,l,r⟩
        obtain ⟨z,P,Q⟩ := same_split pos H.symm t
        exact ⟨z,(ih P h₁).mp l,(jh Q h₂).mp r⟩

/-- Balanced compositions of strict order test every gap through 2^n. -/
theorem gap_expr (n r : ℕ) (hr : r≤2^n) :
    ∃ e : Expr, e.depth≤n ∧ ∀ a b, e.holds a b ↔ a+r≤b := by
  induction n generalizing r with
  | zero =>
    rw [Nat.pow_zero] at hr
    rcases Nat.eq_zero_or_pos r with e|h
    · subst r; exact ⟨.le,le_rfl,fun _ _=>Iff.rfl⟩
    have E : r=1 := by omega
    exact ⟨.neg (.swap .le),le_rfl,fun a b=>by simp only [Expr.holds]; omega⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hr
    let s := min r (2^n)
    obtain ⟨e,he,E⟩ := ih s (min_le_right _ _)
    obtain ⟨f,hf,F⟩ := ih (r-s) (by unfold s; omega)
    refine ⟨.comp e f,Nat.succ_le_succ (max_le he hf),?_⟩
    intro a b
    simp only [Expr.holds,E,F]
    have le : s≤r := min_le_left _ _
    constructor
    · rintro ⟨z,az,zb⟩; omega
    · intro h; exact ⟨a+s,by omega,by omega⟩

/-- One unconstrained end lets a composition probe the distance to 0.
The first layer costs one unit of the available gap threshold. -/
theorem start_expr (n r : ℕ) (hr : r<2^n) :
    ∃ e : Expr, e.depth≤n ∧ ∀ a b, e.holds a b ↔ r≤a := by
  induction n generalizing r with
  | zero =>
    rw [Nat.pow_zero] at hr
    refine ⟨.neg (.meet .le (.neg .le)),le_rfl,?_⟩
    intro a b
    simp only [Expr.holds]
    omega
  | succ n ih =>
    rw [Nat.pow_succ] at hr
    let s := min r (2^n)
    have pos := Nat.two_pow_pos n
    obtain ⟨e,he,E⟩ := gap_expr n s (min_le_right _ _)
    obtain ⟨f,hf,F⟩ := ih (r-s) (by unfold s; omega)
    refine ⟨.comp (.swap e) f,Nat.succ_le_succ (max_le he hf),?_⟩
    intro a b
    simp only [Expr.holds,E,F]
    have le : s≤r := min_le_left _ _
    constructor
    · rintro ⟨z,az,zb⟩; omega
    · intro h; exact ⟨r-s,by omega,le_rfl⟩

private theorem initial_eq (H : Agree n a b c d) :
    min (2^n-1) a = min (2^n-1) c := by
  have thresholds (r : ℕ) (hr : r<2^n) : r≤a ↔ r≤c := by
    obtain ⟨e,h,E⟩ := start_expr n r hr
    exact (E a b).symm.trans ((H e h).trans (E c d))
  have p := Nat.two_pow_pos n
  have := thresholds (min (2^n-1) a) (by omega)
  have := thresholds (min (2^n-1) c) (by omega)
  omega

private theorem gap_eq (H : Agree n a b c d) (ab : a≤b) (cd : c≤d) :
    min (2^n) (b-a) = min (2^n) (d-c) := by
  have thresholds (r : ℕ) (hr : r≤2^n) : a+r≤b ↔ c+r≤d := by
    obtain ⟨e,h,E⟩ := gap_expr n r hr
    exact (E a b).symm.trans ((H e h).trans (E c d))
  have := thresholds (min (2^n) (b-a)) (by omega)
  have := thresholds (min (2^n) (d-c)) (by omega)
  omega

theorem agree_iff_same : Agree n a b c d ↔ Same (2^n) a b c d := by
  refine ⟨fun H=>?_,Same.agree⟩
  have flip : Agree n b a d c := fun e he=>H (.swap e) he
  have left : a≤b ↔ c≤d := H .le (Nat.zero_le _)
  have right : b≤a ↔ d≤c := flip .le (Nat.zero_le _)
  refine ⟨left,right,?_,?_⟩
  · have := initial_eq H
    have := initial_eq flip
    omega
  · rcases le_total a b with ab|ba
    · have := gap_eq H ab (left.mp ab)
      omega
    · have := gap_eq flip ba (right.mp ba)
      omega

end LogicUnity.CrossRepo.Seed
