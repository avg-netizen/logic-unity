import LogicUnity.CrossRepo.RealizeTapePointwiseAligned
import LogicUnity.CrossRepo.RealizeTapePointwiseBetween

/-!
# Translating exponents on dyadic positions

Scaling the addresses 1, 2, 4, … by 2^p is possible through 2^q
whenever q is a power of two dividing p. Transporting return chains
gives the square bound in every such block of exponents.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppFiniteSourceSupply
open AppDyadicCritical RealizeFiniteOrbits

variable {p q n k i j N : ℕ} {f : LTerm}

theorem growth (a : actN N f 0 = 0) (v : actN N f (2^(p+n)) < N) :
    2^n * actN N f (2^p) ≤ actN N f (2^(p+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have d := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_succ (p+n))
    have t := ih ((actN_mono N _ d).trans_lt v)
    change actN N f (2^(p+n+1)) < N at v
    change 2^(n+1)*actN N f (2^p) ≤ actN N f (2^(p+n+1))
    have e := stretch_step v
    rw [pow_succ _ n,Nat.mul_right_comm]
    omega

theorem full_growth (a : actN N f 0 = 0) (b : actN N f 1 = 2^p)
    (v : actN N f (2^n) < N) (e : actN N f (2^n) = 2^(p+n)) (l : i ≤ n) :
    actN N f (2^i) = 2^(p+i) := by
  have d := (actN_mono N _ (Nat.pow_le_pow_right (by decide) l)).trans_lt v
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have s := stretch (show actN N f 0 + 2^p ≤ actN N f 1 by rw [a,b,Nat.zero_add]) d
  have u := growth a v
  rw [e,←Nat.add_assoc,pow_add _ (p+i),Nat.mul_comm] at u
  rw [a,Nat.zero_add,Nat.mul_comm,←pow_add] at s
  exact le_antisymm (Nat.le_of_mul_le_mul_right u (Nat.two_pow_pos _)) s

def Scale (p n : ℕ) : Prop :=
  ∀ N, 2^(p+n) < N → ∃ f, ∀ i ≤ n, actN N f (2^i) = 2^(p+i)

theorem Scale.zero (n : ℕ) : Scale 0 n := by
  intro N b
  obtain ⟨f,h⟩ := Slide.zero (2^n) N (by simpa using b)
  exact ⟨f,fun i l => by rw [h _ (Nat.pow_le_pow_right (by decide) l),Nat.zero_add,Nat.zero_add]⟩

theorem Scale.restrict (s : Scale p n) (l : q ≤ n) : Scale p q := by
  intro N b
  obtain ⟨f,h⟩ := s (N+2^(p+n)+1) (by omega)
  refine ⟨f,fun i u => ?_⟩
  have d := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.add_le_add_left u p)
  rw [actN_project ((Nat.le_add_right _ _).trans (Nat.le_succ _) : N ≤ N+2^(p+n)+1),h _ (u.trans l),min_eq_right (by omega)]

theorem Scale.add (s : Scale p (q+n)) (t : Scale q n) : Scale (p+q) n := by
  intro N b
  rw [Nat.add_assoc] at b
  obtain ⟨f,d⟩ := s N b
  have g := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_add_left (q+n) p)
  obtain ⟨w,e⟩ := t N (g.trans_lt b)
  obtain ⟨u,h⟩ := exact_composite N f w
  refine ⟨u,fun i l => ?_⟩
  have m := Nat.pow_le_pow_right (n:=2) (by decide) (show i ≤ q+n by omega)
  rw [h (2^i) (by omega),e i l,d (q+i) (by omega),Nat.add_assoc]

theorem Scale.pow (n : ℕ) : Scale (2^n) (2^n) := by
  intro N b
  let x := tower n
  have p : x*x < N := by unfold x tower;rw [←pow_add];exact b
  have t : tower (n+1) < N := (tower_succ n).trans_lt p
  have l := (tower_lt n).trans t
  obtain ⟨w,c,h,e⟩ := (triple_iff ((returns_tower n).lt.trans l) l t).mp (jump_tower n)
  have z : actN N w 0 = 0 := actN_fix (by omega)
  have u : actN N w (2^(2^n)) = 2^(2^n+2^n) := by
    rw [pow_add];exact e.trans (tower_succ n)
  exact ⟨w,fun _ l => full_growth z h (u.trans_lt b) u l⟩

theorem Scale.mul (k n : ℕ) : Scale (k * 2^n) (2^n) := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|p
    · rw [Nat.zero_mul];exact .zero _
    have u := ih (k/2) (by omega) (n+1)
    have e : 2^n + 2^n = 2^(n+1) := by rw [pow_succ,Nat.mul_two]
    rcases show k = k/2*2 ∨ k = k/2*2+1 by omega with l|l
    · rw [show k * 2^n = k/2*2^(n+1) by
        conv_lhs => lhs;rw [l]
        ring]
      exact u.restrict (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · rw [show k * 2^n = k/2*2^(n+1)+2^n by
        conv_lhs => lhs;rw [l]
        ring]
      exact (u.restrict e.le).add (.pow n)

theorem Scale.divides (h : 2^n ∣ p) : Scale p (2^n) := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.mul_comm]
  exact .mul k n

theorem Scale.returns (s : Scale p (2^n)) : Returns (2^(p+2^n)) (2^p) := by
  obtain ⟨i,e,h⟩ := half_route n
  have a : 2^n = i+1 := by
    rw [tower,Nat.mul_comm,←pow_succ] at e
    exact Nat.pow_right_injective (by decide : 1 < 2) e
  rw [a] at s ⊢
  obtain ⟨f,d⟩ := s _ (Nat.lt_succ_self _)
  have v : actN (2^(p+(i+1))+1) f (2*2^i) < 2^(p+(i+1))+1 := by
    rw [Nat.mul_comm,←pow_succ,d _ le_rfl]
    exact Nat.lt_succ_self _
  have w := h.transport v
  have d₀ := d 0 (Nat.zero_le _)
  rw [pow_zero,Nat.add_zero] at d₀
  rw [Nat.mul_comm,←pow_succ,d _ le_rfl,d₀,
    d _ (Nat.le_succ _),Nat.add_succ,pow_succ,Nat.mul_comm] at w
  rw [Nat.add_succ,pow_succ,Nat.mul_comm]
  exact w.finish (returns_pow (p+i)).upper

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Scale.divides
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Scale.returns
