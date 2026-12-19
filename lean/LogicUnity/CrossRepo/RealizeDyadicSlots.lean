import LogicUnity.CrossRepo.AppMovingObserver

/-!
# Faithful shifts from all the moving finite tables

Slot `2^n-1 + (2^n-x)` represents entry `x` in table `n`, in reverse
order. Each word transports the whole block to the block at the image
of n. The first point records the critical action. The last point
recovers the word's finite value by undoing the first column.
-/

namespace LogicUnity.CrossRepo.RealizeDyadicSlots

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical AppMovingObserver

def start (n : ℕ) := 2^n - 1
def level (i : ℕ) := Nat.log2 (i+1)
def mark (n : ℕ) (w : LTerm) := start n + (2^n - evalL n w)
def column (i : ℕ) := 2^(level i) - (i - start (level i))
def label (i : ℕ) := shiftWord (column i - 1)

theorem start_mono : StrictMono start := by
  intro i j h
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  have := Nat.two_pow_pos i
  unfold start
  omega

theorem mark_bounds (n : ℕ) (a : LTerm) :
    start n ≤ mark n a ∧ mark n a < start (n+1) := by
  have := evalL_range n a
  unfold mark start
  rw [pow_succ]
  omega

theorem level_iff (i n : ℕ) : level i = n ↔ start n ≤ i ∧ i < start (n+1) := by
  unfold level start
  rw [Nat.log2_eq_iff (by omega)]
  omega

@[simp] theorem level_mark (n : ℕ) (a : LTerm) : level (mark n a) = n :=
  (level_iff _ _).mpr (mark_bounds n a)

theorem mark_top (n : ℕ) : mark n (dyadic n) = start n := by
  simp only [mark,dyadic_eval,positiveResidue_identity (Nat.two_pow_pos n) le_rfl,
    Nat.sub_self, Nat.add_zero]

theorem label_eval (i : ℕ) : evalL (level i) (label i) = column i := by
  obtain ⟨lo,hi⟩ := (level_iff i (level i)).mp rfl
  have pos : 0 < column i := by
    unfold column start
    unfold start at lo hi
    rw [pow_succ] at hi
    omega
  rw [label,shiftWord_eval,Nat.sub_add_cancel pos,positiveResidue_identity pos (Nat.sub_le ..)]

theorem encode (i : ℕ) : mark (level i) (label i) = i := by
  obtain ⟨lo,hi⟩ := (level_iff i (level i)).mp rfl
  rw [mark,label_eval,column]
  unfold start at *
  rw [pow_succ] at hi
  omega

theorem decode (n : ℕ) (a : LTerm) : evalL n (label (mark n a)) = evalL n a := by
  have e := label_eval (mark n a)
  rw [level_mark,column,level_mark] at e
  rw [e,mark]
  have := evalL_range n a
  omega

theorem mark_eq {n m : ℕ} {a b : LTerm} :
    mark n a = mark m b ↔ n = m ∧ evalL n a = evalL m b := by
  constructor
  · intro h
    have e := congrArg level h
    simp only [level_mark] at e
    subst m
    have := evalL_range n a
    have := evalL_range n b
    unfold mark at h
    omega
  · rintro ⟨rfl,e⟩
    rw [mark,mark,e]

theorem mark_lt {n m : ℕ} {a b : LTerm} :
    mark n a < mark m b ↔ n < m ∨ n = m ∧ evalL m b < evalL n a := by
  rcases lt_trichotomy n m with h|h|h
  · have h' := (mark_bounds n a).2.trans_le
      ((start_mono.monotone h).trans (mark_bounds m b).1)
    exact iff_of_true h' (.inl h)
  · subst m
    have := evalL_range n a
    have := evalL_range n b
    unfold mark
    omega
  · have h' := (mark_bounds m b).2.trans_le
      ((start_mono.monotone h).trans (mark_bounds n a).1)
    omega

variable (H : Leveled)

noncomputable def move (t : LTerm) (i : ℕ) : ℕ :=
  mark (action H t (level i)) (.dot t (label i))

theorem move_mark (t a : LTerm) (n : ℕ) :
    move H t (mark n a) = mark (action H t n) (.dot t a) := by
  rw [move,level_mark,mark_eq,observe_app,observe_app,decode]
  exact ⟨rfl,rfl⟩

theorem move_start (t : LTerm) (n : ℕ) :
    move H t (start n) = start (action H t n) := by
  rw [←mark_top n,move_mark,mark,observe_app,dyadic_eval,
    positiveResidue_identity (Nat.two_pow_pos _) le_rfl,observer_top,Nat.sub_self,Nat.add_zero]

theorem move_mono (t : LTerm) : StrictMono (move H t) := by
  intro i j h
  rw [←encode i,←encode j,move_mark,move_mark,mark_lt]
  rw [←encode i,←encode j,mark_lt] at h
  rcases h with h|⟨e,h⟩
  · exact .inl (action_mono H t h)
  · rw [e] at h ⊢
    exact .inr ⟨rfl,(observe_app_lt_iff H t _ _ _).mpr h⟩

theorem move_fix (t : LTerm) (i : ℕ) (h : i < start (sig H t)) : move H t i = i := by
  have lo := ((level_iff i (level i)).mp rfl).1
  have l := start_mono.lt_iff_lt.mp (lo.trans_lt h)
  rw [move,action_fix H t l]
  conv_rhs => rw [←encode i]
  apply mark_eq.mpr
  refine ⟨rfl,?_⟩
  change value _ (evalL (level i) t) _ = _
  rw [(sig_zero H t _).mpr l.le]
  exact (value_source _).top (evalL_range _ _).1 (evalL_range _ _).2

theorem move_app (t w : LTerm) (i : ℕ) :
    move H (.dot t w) (move H t i) = move H t (move H w i) := by
  rw [←encode i,move_mark,move_mark,move_mark,move_mark,action_app,mark_eq]
  exact ⟨rfl,(dyadicLD _ _ _ _).symm⟩

theorem move_congr {t w : LTerm} (e : Observes t w) : move H t = move H w := by
  funext i
  have a : action H t (level i) = action H w (level i) :=
    sig_congr H (dot_congr e (fun _ => rfl))
  rw [move,move,a,mark_eq]
  exact ⟨rfl,dot_congr e (fun _ => rfl) _⟩

/-- Column one is a permutation, including the top to bottom wrap. -/
theorem first_injective {k : ℕ} {t w : LTerm}
    (h : evalL k (.dot t .gen) = evalL k (.dot w .gen)) : evalL k t = evalL k w := by
  obtain ⟨tp,tk⟩ := evalL_range k t
  obtain ⟨wp,wk⟩ := evalL_range k w
  change value (2^k) (evalL k t) 1 = value (2^k) (evalL k w) 1 at h
  rcases tk.eq_or_lt with et|lt
  · rw [et,(value_source _).top Nat.one_pos Nat.one_le_two_pow] at h
    rcases wk.eq_or_lt with ew|lw
    · exact et.trans ew.symm
    · rw [(value_source _).first wp lw] at h
      omega
  · rw [(value_source _).first tp lt] at h
    rcases wk.eq_or_lt with ew|lw
    · rw [ew,(value_source _).top Nat.one_pos Nat.one_le_two_pow] at h
      omega
    · rw [(value_source _).first wp lw] at h
      omega

/-- A *single* slot test at the last point of block n recovers table n,
and in fact every table up to the image of n. -/
theorem read_last {n : ℕ} {t w : LTerm}
    (e : move H t (mark n .gen) = move H w (mark n .gen)) :
    action H t n = action H w n ∧ ∀ k ≤ action H t n, evalL k t = evalL k w := by
  rw [move_mark,move_mark,mark_eq] at e
  refine ⟨e.1,?_⟩
  intro k hk
  obtain ⟨eq,v⟩ := e
  rw [←eq] at v
  rw [←evalL_residue hk t,←evalL_residue hk w,first_injective v]

theorem faithful {t w : LTerm} : move H t = move H w ↔ Observes t w := by
  refine ⟨fun e n => ?_,move_congr H⟩
  have le : n ≤ action H t n :=
    AppSourceSupply.le_act (canonicalAlgebra H) (Quotient.mk termSetoid t) n
  exact (read_last H (n:=n) (congrFun e _)).2 n le

noncomputable def slots (t : Canonical) : ℕ → ℕ :=
  Quotient.lift (move H) (fun _ _ eq => move_congr H eq) t

theorem slots_injective : Function.Injective (slots H) := by
  intro t w
  refine Quotient.inductionOn₂ t w ?_
  exact fun _ _ e => Quotient.sound ((faithful H).mp e)

theorem slots_start (t : Canonical) (n : ℕ) :
    slots H t (start n) = start ((canonicalAlgebra H).act t n) :=
  Quotient.inductionOn t (fun t => move_start H t n)

noncomputable def algebra : EmbeddingAlgebra ℕ where
  A := Canonical
  app := canonDot
  act := slots H
  crit := start ∘ canonSig H
  ld := canonDot_ld
  act_strictMono := fun t => Quotient.inductionOn t (move_mono H)
  crit_lt := fun t => by
    change start _ < slots H t (start _)
    rw [slots_start]
    exact start_mono ((canonicalAlgebra H).crit_lt t)
  crit_fix := fun t => Quotient.inductionOn t (move_fix H)
  crit_app := fun t w => by
    change start ((canonicalAlgebra H).crit ((canonicalAlgebra H).app t w)) =
      slots H t (start ((canonicalAlgebra H).crit w))
    rw [slots_start,(canonicalAlgebra H).crit_app]
  act_app := fun t w => Quotient.inductionOn₂ t w (move_app H)

end LogicUnity.CrossRepo.RealizeDyadicSlots

#print axioms LogicUnity.CrossRepo.RealizeDyadicSlots.move_mono
#print axioms LogicUnity.CrossRepo.RealizeDyadicSlots.move_app
#print axioms LogicUnity.CrossRepo.RealizeDyadicSlots.read_last
#print axioms LogicUnity.CrossRepo.RealizeDyadicSlots.faithful
#print axioms LogicUnity.CrossRepo.RealizeDyadicSlots.slots_injective
#print axioms LogicUnity.CrossRepo.RealizeDyadicSlots.algebra
