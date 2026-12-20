import LogicUnity.CrossRepo.RealizeTapePointwiseCarry

/-!
# The jump from 1 through q to q²

Let q be a power of two with a return chain starting at 1. Then in
height q²+1 the entry in row 2^q−2 at column 2^q−1 is 2^(q²)−1.
Induct on the number of digits. A full traversal of r+1 digits is
a traversal of the lower r digits, one carry, and a second traversal
of the lower r digits with the next block set to ones.

This implements the endpoint of the bit expansion in Dougherty,
*Critical points in an algebra of elementary embeddings, II*,
Theorem 7.2(c), https://arxiv.org/pdf/math/9503204#page=21.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical

variable {p q b i r n : ℕ}

namespace Width

def advance (q x : ℕ) := if x = 0 then 2^q-1 else cell (level q) x (2^q-1)

theorem Block.advance (s : Block q p b) :
    Width.advance q (b+2^p-1) = b+2^p*(2^q-1) := by
  have d := Nat.two_pow_pos p
  have t : 1 < 2^q := Nat.one_lt_two_pow (ne_of_gt ((show 0 < 1 by decide).trans s.ret.lt))
  unfold Width.advance
  split
  · have v : b = 0 := by omega
    have w : 2^p = 1 := by omega
    rw [v,w,Nat.zero_add,one_mul]
  exact s.carry (by omega) (by omega) le_rfl

theorem sweep (pow : ∃ n : ℕ, q = 2^n) (h : Returns q 1)
    (mark : 2^(q*r) ∣ b) (size : b+2^(q*r) ≤ 2^(q*q)) :
    (advance q)^[2^r-1] b = b+2^(q*r)-1 := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    let p := q*r
    rw [Nat.mul_succ] at mark size ⊢
    have s : Block q p b := ⟨pow,h,dvd_mul_right ..,mark,size⟩
    have d : 2^p ∣ b := (pow_dvd_pow 2 (Nat.le_add_right ..)).trans s.mark
    have l : b+2^p ≤ 2^(q*q) :=
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (Nat.le_add_right p q)) b).trans size
    have z : b+2^p*(2^q-1)+2^p = b+2^(p+q) := by
      rw [Nat.add_assoc,←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.two_pow_pos _),pow_add]
    have z' : b+2^p*(2^q-1)+2^p ≤ 2^(q*q) := z.trans_le size
    have e : 2^(r+1)-1 = 2^r-1 + (2^r-1+1) := by
      rw [pow_succ]
      have := Nat.two_pow_pos r
      omega
    rw [e,Function.iterate_add_apply,Function.iterate_succ_apply',ih d l,s.advance]
    exact (ih (dvd_add d (dvd_mul_right ..)) z').trans (congrArg (· - 1) z)

theorem advance_eq (h : Returns q 1) (t : 0 < i) (u : i ≤ 2^q-1) :
    (advance q)^[i] 0 = cell (level q) (2^q-2) i := by
  have p := h.lt
  have a : 2 < 2^q := Nat.pow_lt_pow_right (a:=2) (by decide) p
  have l : 2^q ≤ 2^(level q) := Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_succ _))
  induction i with
  | zero => omega
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    by_cases e : i = 0
    · subst i
      rw [Function.iterate_zero_apply,advance,if_pos rfl,cell,
        (value_source _).first (by omega) (by omega)]
      omega
    have v : In (level q) (2^q-2) := ⟨by omega,by omega⟩
    have k := (v.mul (b:=i) ⟨by omega,by omega⟩).1
    rw [ih (by omega) (by omega),advance,if_neg k.ne']
    change _ = value _ _ _
    rw [(value_source _).next (by omega) (by omega) (by omega) (by omega),
      show 2^q-2+1 = 2^q-1 by omega]

theorem expand (pow : ∃ n : ℕ, q = 2^n) (h : Returns q 1) :
    cell (level q) (2^q-2) (2^q-1) = 2^(q*q)-1 := by
  have a : 2 < 2^q := Nat.pow_lt_pow_right (a:=2) (by decide) h.lt
  rw [←advance_eq h (by omega) le_rfl,sweep pow h (dvd_zero _) (by rw [Nat.zero_add]),
    Nat.zero_add]

theorem pair_square (pow : ∃ n : ℕ, q = 2^n) (h : Returns q 1) :
    let f := pairWord 1 q
    sigN (level q) f = 1 ∧ actN (level q) f 1 = q ∧ actN (level q) f q = q*q := by
  let f := pairWord 1 q
  let g := jumpWord q
  let N := level q
  have d := h.lt
  have pos : 0 < q := by omega
  have t : q < q*q := by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left d pos
  have u : q*q < N := Nat.lt_succ_self _
  have l : q < N := t.trans u
  have a : 2 < 2^q := Nat.pow_lt_pow_right (a:=2) (by decide) d
  have b : 2^q < 2^(q*q) := Nat.pow_lt_pow_right (by decide) t
  have e : 2^(q*q) < 2^N := Nat.pow_lt_pow_right (by decide) u
  have fe : evalL N f = 2^q-2 := numeral_at (by omega) (by omega)
  have ge : evalL N g = 2^q-1 := numeral_at (by omega) (by omega)
  have c := pair_actions d l
  have fx : actN N f 0 = 0 := actN_fix (by unfold f;rw [c.1];decide)
  have gx : actN N g 0 = q := (pair_actions pos l).2
  have r : evalL N (.dot f g) = 2^(q*q)-1 := by
    change value (2^N) (evalL N f) (evalL N g) = _
    rw [fe,ge]
    exact expand pow h
  have y : actN N (.dot f g) 0 = q*q := by
    apply power_image (by omega) u
    rw [r,pow_zero,(value_source _).first (by omega) (by omega),Nat.sub_add_cancel (by omega)]
  have z := actN_app N f g 0
  rw [fx,gx,y] at z
  exact ⟨c.1,c.2,z.symm⟩

end Width

theorem square_jump (pow : ∃ n : ℕ, q = 2^n) (h : Returns q 1) : Triple 1 q (q*q) := by
  have a := h.lt
  have t : q < q*q := by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left a (show 0 < q by omega)
  exact (triple_iff (N:=Width.level q) (Nat.lt_succ_of_le (a.trans t).le)
    (Nat.lt_succ_of_le t.le) (Nat.lt_succ_self _)).mpr ⟨_,Width.pair_square pow h⟩

theorem jump16 : Triple 1 16 256 :=
  square_jump ⟨4,rfl⟩ (returns_sixteen (square_jump ⟨2,rfl⟩ returns_four))

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Width.expand
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.square_jump
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.jump16
