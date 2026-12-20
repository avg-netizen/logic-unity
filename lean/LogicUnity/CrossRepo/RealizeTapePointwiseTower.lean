import LogicUnity.CrossRepo.RealizeTapePointwiseExpand

/-!
# Classifying finite return chains starting at 1

The possible endpoints are exactly 2^(2^n). A jump through q to q²
must send q/2 to q²/2, by the dyadic gap bounds in both directions.
Transport a chain up to its midpoint by that jump and fill in the
upper half by a translated chain starting at zero. Conversely the
first edge of any chain crossing an endpoint q forces the next
endpoint to be at least q².

This is the second family of critical jumps from Dougherty,
*Critical points in an algebra of elementary embeddings, II*,
Theorem 7.2, https://arxiv.org/pdf/math/9503204#page=21.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical

variable {c x y z i j n k N : ℕ} {f : LTerm}

/-- A piece of a return chain, ending at x. -/
inductive Reaches : ℕ → ℕ → ℕ → Prop
  | done {y c : ℕ} : c < y → Reaches y c c
  | step {y c i x : ℕ} : c < i → Triple c i y → Reaches y i x → Reaches y c x

theorem Reaches.lt (a : Reaches y c x) : c < y := by
  induction a with
  | done l => exact l
  | step l _ _ ih => exact l.trans ih

theorem Reaches.finish (a : Reaches y c x) (b : Returns y x) : Returns y c := by
  induction a with
  | done => exact b
  | step l t _ ih => exact .step l t (ih b)

theorem Reaches.transport (a : Reaches y c x) (v : actN N f y < N) :
    Reaches (actN N f y) (actN N f c) (actN N f x) := by
  induction a with
  | done l => exact .done (actN_strict_active l ((actN_mono N _ l.le).trans_lt v))
  | step l t h ih =>
    have b : _ < N := lt_of_not_ge fun u => v.ne (actN_sat u _)
    exact .step (actN_strict_active l ((actN_mono N _ (l.trans h.lt).le).trans_lt v))
      (t.transport l h.lt b v) ih

theorem half_square (pow : ∃ n : ℕ, x = 2^n)
    (a : actN N f 0 = 0) (b : actN N f 1 = 2*x)
    (e : actN N f (2*x) = 2*x*(2*x)) (u : 2*x*(2*x) < N) :
    actN N f x = x*(2*x) := by
  obtain ⟨n,rfl⟩ := pow
  have p : 2^n ≤ 2*2^n := Nat.le_mul_of_pos_left _ (by decide)
  have d := stretch (show actN N f 0 + 2*2^n ≤ actN N f 1 by omega)
    ((actN_mono N _ p).trans_lt (e.trans_lt u))
  have v := e.trans_lt u
  rw [Nat.mul_comm 2,←pow_succ] at v
  have k := stretch_step v
  rw [pow_succ,Nat.mul_comm _ 2,e,Nat.mul_assoc] at k
  omega

theorem Reaches.square (pow : ∃ n : ℕ, x = 2^n) (a : Reaches (2*x) 1 x) :
    Reaches (2*x*(2*x)) 1 (x*(2*x)) := by
  have h : Returns (2*x) 1 := by
    obtain ⟨n,rfl⟩ := pow
    exact a.finish (returns_pow n).upper
  have w : ∃ n : ℕ, 2*x = 2^n := by
    obtain ⟨n,rfl⟩ := pow
    exact ⟨n+1,by rw [pow_succ,Nat.mul_comm]⟩
  let N := Width.level (2*x)
  let f := pairWord 1 (2*x)
  obtain ⟨c,p,q⟩ := Width.pair_square w h
  have y : 2*x*(2*x) < N := Nat.lt_succ_self _
  have e := half_square pow (actN_fix (by rw [c];decide)) p q y
  have t := a.transport (q.trans_lt y)
  rw [q,p,e] at t
  exact .step a.lt (square_jump w h) t

def tower (n : ℕ) := 2^(2^n)

theorem tower_succ (n : ℕ) : tower (n+1) = tower n * tower n := by
  rw [tower,tower,pow_succ,Nat.mul_two,pow_add]

theorem half_route (n : ℕ) :
    ∃ k : ℕ, tower n = 2*2^k ∧ Reaches (2*2^k) 1 (2^k) := by
  induction n with
  | zero => exact ⟨0,rfl,.done (by decide)⟩
  | succ n ih =>
    obtain ⟨k,e,h⟩ := ih
    refine ⟨k+(k+1),?_⟩
    rw [tower_succ,e,pow_add,pow_succ,Nat.mul_comm _ 2]
    exact ⟨Nat.mul_assoc ..,by rw [←Nat.mul_assoc];exact h.square ⟨_,rfl⟩⟩

theorem returns_tower (n : ℕ) : Returns (tower n) 1 := by
  obtain ⟨k,e,h⟩ := half_route n
  rw [e]
  exact h.finish (returns_pow k).upper

theorem jump_tower (n : ℕ) : Triple 1 (tower n) (tower (n+1)) := by
  rw [tower_succ]
  exact square_jump ⟨_,rfl⟩ (returns_tower n)

theorem Returns.no_square_cross (h : Returns y c) (d : Returns (2^n) 1)
    (a : 0 < c) (l : c < 2^n) (u : 2^n < y) : 2^n*2^n ≤ y := by
  induction h with
  | last => omega
  | @step c x y e t h ih =>
    rcases lt_or_ge x (2^n) with b|b
    · exact ih (a.trans e) b u
    obtain ⟨f,k,_,m⟩ := (triple_iff (N:=y+1) (by omega) (Nat.lt_succ_of_lt h.lt) (by omega)).mp t
    have v := (actN_mono _ _ b).trans_eq m
    have p := (Slide.zero (2^n)).square d f (by simpa using k.trans_lt l)
      (by simpa using (actN_fix (a.trans_eq k.symm)).trans_lt (Nat.two_pow_pos n))
      (by simpa using Nat.lt_succ_of_le v)
    simp only [Nat.zero_add] at p
    exact p.trans v

theorem tower_interval (a : 1 < y) : ∃ n, tower n ≤ y ∧ y < tower (n+1) := by
  have u : y < 2^(y.log2+1) := Nat.lt_log2_self
  have v : 0 < y.log2 := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at u
    omega
  exact ⟨y.log2.log2,(Nat.pow_le_pow_right (by decide) (Nat.log2_self_le v.ne')).trans
    (Nat.log2_self_le (by omega)),u.trans_le
      (Nat.pow_le_pow_right (by decide) (show y.log2 < 2^(y.log2.log2+1) from Nat.lt_log2_self))⟩

theorem returns_one_iff : Returns y 1 ↔ ∃ n, y = tower n := by
  constructor
  · intro h
    obtain ⟨n,l,u⟩ := tower_interval h.lt
    refine ⟨n,l.eq_or_lt.elim Eq.symm (fun e => ?_)⟩
    rw [tower_succ] at u
    exact (u.not_ge (h.no_square_cross (returns_tower n) Nat.one_pos (returns_tower n).lt e)).elim
  rintro ⟨n,rfl⟩
  exact returns_tower n

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.jump_tower
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.returns_one_iff
