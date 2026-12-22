import Scale
import Congruences

/-! Retain the same leading trits throughout the endpoint comparison. -/
namespace TernaryReturn.Visibility

private theorem same_range {K p A B C e n y : ℕ}
    (hk : 3*p+3 ≤ K) (hb : 0 < B) (he : 0 < e) (hc : C ≤ A)
    (hu : K*A < (K+1)*B) (hl : K*B < (K+1)*A)
    (hn : (3*p+1)*e ≤ n) (hn' : n < (3*p+2)*e)
    (eq : B*y + C = A*(n+1)) : p*(3*e) ≤ y ∧ y < (p+1)*(3*e) := by
  have hK : 0 < K := by omega
  have h1 : A*n ≤ B*y := by rw [mul_add, mul_one] at eq; omega
  have h2 : B*y ≤ A*((3*p+2)*e) := le_trans
    (by omega : B*y ≤ A*(n+1)) (Nat.mul_le_mul_left A hn')
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < (K+1)*B by positivity)
    calc
      _ = (K*B)*(3*p*e) + (3*p)*B*e := by ring
      _ ≤ (K*B)*(3*p*e) + K*B*e := by gcongr; omega
      _ = (K*B)*((3*p+1)*e) := by ring
      _ ≤ ((K+1)*A)*n := Nat.mul_le_mul hl.le hn
      _ = (K+1)*(A*n) := by ring
      _ ≤ (K+1)*(B*y) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  · apply Nat.lt_of_mul_lt_mul_left (a := K*B)
    calc
      _ = K*(B*y) := by ring
      _ ≤ K*(A*((3*p+2)*e)) := Nat.mul_le_mul_left _ h2
      _ = (K*A)*((3*p+2)*e) := by ring
      _ ≤ ((K+1)*B)*((3*p+2)*e) := Nat.mul_le_mul_right _ hu.le
      _ = (K*B)*((3*p+2)*e)+(3*p+2)*B*e := by ring
      _ < (K*B)*((3*p+2)*e)+K*B*e := by gcongr; omega
      _ = _ := by ring

/-- One pair of run lengths works over all suffix lengths and all prefixes
    of a prescribed size. The visible part consists of a prefix p, b low
    ternary trits, and c low binary bits. -/
theorem arithmetic_collision (h c : ℕ) :
    ∃ r t : ℕ, c < r ∧ r ≤ (c+1)*(6*3^h) ∧ r ≤ t ∧
    ∀ p : ℕ, 3^h ≤ p → p < 2*3^h → ∀ b : ℕ,
    let D := 3^(r+c+2+b)
    ∃ n : ℕ, let y := T^[t] n
             p*D ≤ n ∧ n < (p+1)*D ∧ p*D ≤ y ∧ y < (p+1)*D ∧
             n ≠ y ∧ n ≡ y [MOD 3^b] ∧ 2^c ∣ n+1 ∧ 2^c ∣ y+1 ∧
             2^t * (2*3^b) ≤ y := by
  let K := 6*3^h
  have kpos : 0 < K := by unfold K; positivity
  obtain ⟨r,t,hr,hr',ht,hu,hl⟩ := scales K c kpos
  refine ⟨r,t,hr,hr',ht, ?_⟩
  intro p hp hp' b
  have hk : 3*p+3 ≤ K := by unfold K; omega
  have close : 2^t ≤ 2*3^r := by
    apply Nat.le_of_mul_le_mul_left _ kpos
    calc
      _ ≤ (K+1)*3^r := hl.le
      _ ≤ (2*K)*3^r := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  let e := 3^(r+c+1+b)
  have he : 0 < e := by unfold e; positivity
  have de : 3^(r+c+2+b) = 3*e := by
    unfold e
    rw [show r+c+2+b = (r+c+1+b)+1 by omega, pow_succ']
  have space : 2^(t+c)*3^b ≤ e := by
    unfold e
    rw [pow_add 2, pow_add 3 _ b, pow_succ', pow_add 3 r c]
    apply Nat.mul_le_mul_right
    calc
      _ ≤ (3*3^r)*3^c := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by ring
  obtain ⟨n,hn,hn',eq,hm,hm',hb⟩ := congruences r t c b ((3*p+1)*e) hr ht
  have h2 : n < (3*p+2)*e := calc
    _ < _ := hn'
    _ ≤ (3*p+1)*e + e := Nat.add_le_add_left space _
    _ = _ := by ring
  have h3 : 2^r < 3^r := Nat.pow_lt_pow_left (by decide) (by omega : r ≠ 0)
  obtain ⟨hy,hy'⟩ := same_range hk (by positivity) he h3.le hu hl hn h2 eq
  have pn : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hne : n ≠ T^[t] n := by
    intro hh
    rw [← hh, mul_add, mul_one] at eq
    by_cases hlt : 3^r < 2^t
    · have lower : 3^r ≤ n := le_trans (Nat.pow_le_pow_right (by decide)
        (show r ≤ r+c+1+b by omega)) (le_trans (Nat.le_mul_of_pos_left e (by omega)) hn)
      have hi := Nat.mul_le_mul_right n hlt
      rw [Nat.succ_mul] at hi
      have : 0 < 2^r := by positivity
      omega
    · have hi := Nat.mul_le_mul_right n (le_of_not_gt hlt)
      omega
  refine ⟨n, ?_⟩
  dsimp only
  rw [de]
  refine ⟨le_trans (by nlinarith) hn, lt_of_lt_of_le h2 (by nlinarith),
    hy, hy', hne, hb, hm, hm', ?_⟩
  have hw : 2^t*3^b ≤ e := le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right t c))) space
  calc
    _ = 2*(2^t*3^b) := by ring
    _ ≤ 2*e := Nat.mul_le_mul_left _ hw
    _ ≤ p*(3*e) := by nlinarith
    _ ≤ _ := hy

#print axioms arithmetic_collision
end TernaryReturn.Visibility
