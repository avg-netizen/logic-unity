import LogicUnity.CrossRepo.RealizeTapePointwiseStep

/-!
# Exact positive families on both sides of the first choice of anchor

Append a triple from zero to double the current gap bound or from
one to square it. If the corresponding jump is realized, the bound
is sharp, the whole chart is least, and it is unique at minimum top.

Start from the base and choose either one of the two anchors once,
then zero arbitrarily many times. Both families are exact without
any assumption. In contrast, choosing zero and then one gives the
counterexample, and further triples cannot restore leastness under
totality.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open AppDyadicCritical (Leveled)

variable {P : Pat} {xs ys : List ℕ} {a b n q y : ℕ}

structure Sharp (P : Pat) (xs : List ℕ) : Prop where
  least : Least P xs
  zero : read xs 0 = 0
  one : read xs 1 = 1
  gain : Gain P 1 (last xs)
  unique : ∀ ys, Admitted P ys → last ys ≤ last xs → ys = xs

theorem Gain.absolute (g : Gain P 1 q) (h : Admitted P xs) :
    q + read xs 0 ≤ last xs := by
  have d := first_lt h
  have e := Nat.mul_le_mul_left q (show 1 ≤ read xs 1 - read xs 0 by omega)
  rw [Nat.mul_one] at e
  have l := e.trans (g _ h)
  have u := earlier h (Nat.zero_le _)
  omega

theorem Sharp.selected (p : Sharp P xs) (e : pool P n ≠ []) :
    select P n e = xs :=
  p.unique _ (RealizeTapeMinimum.selected e).1
    (last_le (RealizeTapeMinimum.selected e).1 p.least.1 (global e p.least.1))

private theorem snoc_rel (p : List.Forall₂ (· ≤ ·) xs ys) {x y : ℕ} (l : x ≤ y) :
    List.Forall₂ (· ≤ ·) (xs ++ [x]) (ys ++ [y]) := by
  induction p with
  | nil => exact .cons l .nil
  | cons d _ ih => exact .cons d ih

theorem Sharp.extend (p : Sharp P xs) (l : a ≤ P.length) (m : Multiplier P a b)
    (d : last xs < b * last xs) (t : Triple (read xs a) (last xs) (b * last xs)) :
    Sharp (attach P a) (xs ++ [b * last xs]) := by
  have h := p.least.1
  have v := h.valid
  have u := h.length
  have g := m.gain v l p.gain (by omega)
  refine ⟨⟨(attach_iff v l).mpr ⟨h,d,t⟩,?_⟩,?_,?_,by rw [last_attach];exact g,?_⟩
  · intro ys k
    have r := g.absolute k
    obtain ⟨zs,y,rfl,s,_,_⟩ := attach_cases v l k
    rw [last_attach] at r
    exact snoc_rel (p.least.2 _ s) (by omega)
  · rw [read_attach (by omega : 0 < xs.length),p.zero]
  · rw [read_attach (by omega : 1 < xs.length),p.one]
  · intro ys k w
    have r := g.absolute k
    obtain ⟨zs,y,rfl,s,e,f⟩ := attach_cases v l k
    rw [last_attach,read_attach (by rw [s.length];omega : 0 < zs.length)] at r
    rw [last_attach,last_attach] at w
    have z : read zs 0 = 0 := by omega
    have j := m zs y s e f
    rw [z,Nat.sub_zero,Nat.sub_zero] at j
    have o : last zs ≤ last xs := Nat.le_of_mul_le_mul_left (j.trans w)
      (Nat.pos_of_ne_zero fun h => by rw [h,Nat.zero_mul] at d;omega)
    rw [p.unique zs s o,show y = b * last xs by omega]

theorem Sharp.double (p : Sharp P xs) (e : last xs = 2^n) :
    Sharp (attach P 0) (xs ++ [2^(n+1)]) := by
  have h : 2 * last xs = 2^(n+1) := by rw [e,pow_succ,Nat.mul_comm]
  rw [←h]
  refine p.extend (Nat.zero_le _) (first_multiplier _) ?_ ?_
  · rw [h,e];exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  · rw [h,e,p.zero];exact jump_pow n

theorem Sharp.square (p : Sharp P xs) (t : Triple 1 (last xs) (last xs * last xs)) :
    Sharp (attach P 1) (xs ++ [last xs * last xs]) := by
  have v := p.least.1.valid
  have l : 1 ≤ P.length := le_trans (by decide : 1 ≤ 2) v.base_len
  have a := earlier p.least.1 l
  rw [p.one] at a
  exact p.extend l (p.gain.multiplier (by decide) l)
    (by nlinarith) (p.one.symm ▸ t)

theorem base_sharp : Sharp base [0,1,2,4] := by
  have a : Admitted base [0,1,2,4] :=
    take_admitted RealizeOrbitSeparation.admitted base_valid
      (show base <+: RealizeOrbitSeparation.tape from List.prefix_append ..)
  refine ⟨⟨a,?_⟩,rfl,rfl,base_gain,?_⟩ <;> intro xs h
  all_goals
    have l : xs.length = 4 := h.length
    rcases xs with _|⟨c,_|⟨x,_|⟨y,_|⟨z,_|⟨q,qs⟩⟩⟩⟩⟩ <;> simp at l
    have o := h.sorted
    simp at o
    have t : (RealizeRowSolver.witness [c,x,y,z] 1).isSome = true :=
      h.rows _ (show ([0,1,2,3],1) ∈ base by decide)
    obtain ⟨m,b⟩ := RealizeTapeGaps.four (by omega) (by omega) t
  · exact .cons (Nat.zero_le _) (.cons (by omega) (.cons (by omega) (.cons (by omega) .nil)))
  · change z ≤ 4 → _
    intro k
    simp
    omega

theorem second_anchor : Sharp (attach base 1) [0,1,2,4,16] :=
  base_sharp.square Four.jump

def doubled (P : Pat) : ℕ → Pat
  | 0 => P
  | n+1 => attach (doubled P n) 0

def powers (xs : List ℕ) (q : ℕ) : ℕ → List ℕ
  | 0 => xs
  | n+1 => powers xs q n ++ [2^(q+n+1)]

@[simp] theorem doubled_length (P : Pat) (n : ℕ) : (doubled P n).length = P.length+n := by
  induction n <;> simp [doubled, *,Nat.add_assoc]

theorem doubled_valid (v : Valid P) (n : ℕ) : Valid (doubled P n) := by
  induction n with
  | zero => exact v
  | succ n ih => exact attach_valid ih (Nat.zero_le _)

theorem powers_last (e : last xs = 2^q) (n : ℕ) : last (powers xs q n) = 2^(q+n) := by
  cases n with
  | zero => exact e
  | succ n => simp [powers,Nat.add_assoc]

theorem Sharp.doubled (p : Sharp P xs) (e : last xs = 2^q) (n : ℕ) :
    Sharp (RealizeTapePointwise.doubled P n) (powers xs q n) := by
  induction n with
  | zero => exact p
  | succ n ih => exact ih.double (powers_last e n)

theorem pure_doubling (n : ℕ) :
    Sharp (doubled base n) (powers [0,1,2,4] 2 n) :=
  base_sharp.doubled rfl n

theorem square_then_double (n : ℕ) :
    Sharp (doubled (attach base 1) n) (powers [0,1,2,4,16] 4 n) :=
  second_anchor.doubled rfl n

theorem Counter.doubled_rejected (n : ℕ) (e : pool (doubled Counter.tape n) q ≠ []) :
    simultaneous (doubled Counter.tape n) q = false := by
  induction n with
  | zero => exact Counter.local_rejected e
  | succ n ih =>
    have v := doubled_valid Counter.valid n
    have w := doubled_valid Counter.valid (n+1)
    have s : Sparse (doubled Counter.tape n) [expansionTag 0 (doubled Counter.tape n).length] :=
      sparse_triples w (by simp [expansionTag])
    exact s.reject v w (ih (pool_prefix e v (List.prefix_append ..)))

theorem Counter.doubled_no_least (H : Leveled) (n : ℕ) :
    ¬ ∃ xs, Least (doubled Counter.tape n) xs := by
  have e := exists_pool H (doubled_valid Counter.valid n)
  exact mt (simultaneous_iff H e).mpr (Bool.eq_false_iff.mp (Counter.doubled_rejected n e))

/-- The length alone cannot determine which outcome occurs. -/
theorem both_at_length (H : Leveled) (n : ℕ) :
    ∃ P Q : Pat, Valid P ∧ Valid Q ∧ P.length = n+4 ∧ Q.length = n+4 ∧
      (∃ xs, Least P xs) ∧ ¬ ∃ ys, Least Q ys := by
  refine ⟨doubled base (n+2),doubled Counter.tape n,doubled_valid base_valid _,
    doubled_valid Counter.valid _,?_,?_,⟨_,(pure_doubling _).least⟩,Counter.doubled_no_least H n⟩
  · rw [doubled_length,show base.length = 2 from rfl];omega
  · rw [doubled_length,show Counter.tape.length = 4 from rfl];omega

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Sharp.extend
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Sharp.square
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.pure_doubling
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.square_then_double
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Counter.doubled_rejected
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.both_at_length
