import LogicUnity.CrossRepo.RoadFootAutoRank
import Mathlib.Data.Nat.Log
/-!
# Exact ranks of small loops from papers on program termination

The rank of a state is the exact length of its longest run; with arbitrary choices it is an ordinal. The formulas were found by `foothills/Q/proveorder.py`
(tables, then an exact check by automata). Once a formula is known, two conditions prove it (`rank_of_values`): every step goes down, and below every smaller value there is a step
that stays at or above it. For values ω²·a + ω·b + c with natural a, b, c both are statements about integers (`rank_of_abc`), which `omega` proves.

`Rel y x` means: one pass through the loop leads from x to y. The names are those of the files in the public collection sv-benchmarks (termination-crafted-lit).
-/
set_option linter.unusedSimpArgs false
namespace LogicUnity.CrossRepo.RoadFootLoops
open Ordinal RoadFootAutoRank

theorem rank_of_values {α : Type} {Rel : α → α → Prop} (r : α → Ordinal.{0}) (down : ∀ x y, Rel y x → r y < r x) (up : ∀ x, ∀ a < r x, ∃ y, Rel y x ∧ a ≤ r y) :
    ∃ _ : IsWellFounded α Rel, ∀ x, IsWellFounded.rank Rel x = r x := by
  have w : IsWellFounded α Rel := ⟨Subrelation.wf (fun {y x} h => down x y h) (InvImage.wf r Ordinal.lt_wf)⟩
  refine ⟨w, fun x => ?_⟩
  induction x using IsWellFounded.induction Rel with
  | _ x ih =>
    apply le_antisymm
    · rw [RoadFootOrder.rank_le_iff]; intro y hy; rw [ih y hy]; exact down x y hy
    · refine le_of_forall_lt fun a ha => ?_
      obtain ⟨y, hy, h⟩ := up x a ha
      rw [← ih y hy] at h; exact h.trans_lt (IsWellFounded.rank_lt_of_rel hy)

/-- the ordinal ω²·a + ω·b + c -/
noncomputable def val (a b c : ℕ) : Ordinal.{0} := ω * (ω * a + b) + c
theorem val_eq (a b c : ℕ) : val a b c = ω ^ 2 * a + ω * b + c := by rw [val, mul_add, ← mul_assoc, ← pow_two]
theorem val_nat (c : ℕ) : val 0 0 c = c := by simp [val]
/-- lexicographic comparison of the coefficients -/
def Lt (a b c a' b' c' : ℕ) : Prop := a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ c < c')))
theorem val_lt (a b c a' b' c' : ℕ) : val a b c < val a' b' c' ↔ Lt a b c a' b' c' := by
  have e : ω * (a : Ordinal.{0}) + (b : Ordinal) = ω * (a' : Ordinal) + (b' : Ordinal) ↔ a = a' ∧ b = b' := by
    rw [le_antisymm_iff, lex_le, lex_le]; simp only [Nat.cast_lt, Nat.cast_inj]; omega
  rw [val, val, lex_lt, lex_lt, e]; simp only [Nat.cast_lt, Nat.cast_inj, Lt]; omega
theorem rank_of_abc {α : Type} {Rel : α → α → Prop} (A B C : α → ℕ) (down : ∀ x y, Rel y x → Lt (A y) (B y) (C y) (A x) (B x) (C x))
    (up : ∀ x a b c, Lt a b c (A x) (B x) (C x) → ∃ y, Rel y x ∧ ¬ Lt (A y) (B y) (C y) a b c) :
    ∃ _ : IsWellFounded α Rel, ∀ x, IsWellFounded.rank Rel x = val (A x) (B x) (C x) := by
  refine rank_of_values _ (fun x y h => (val_lt _ _ _ _ _ _).2 (down x y h)) fun x o ho => ?_
  obtain ⟨⟨a, b⟩, c, rfl⟩ := lex_init (r := fun p : ℕ × ℕ => ω * (p.1 : Ordinal.{0}) + (p.2 : Ordinal))
    (fun p a ha => by obtain ⟨w, m, h⟩ := lex_init nat_init p.1 p.2 a ha; exact ⟨(w, m), h⟩) (A x, B x) (C x) o ho
  obtain ⟨y, hy, h⟩ := up x a b c ((val_lt _ _ _ _ _ _).1 ho)
  exact ⟨y, hy, not_lt.1 fun h' => h ((val_lt _ _ _ _ _ _).1 h')⟩
/-- finite ranks: every step goes down, and some step goes down by one -/
theorem rank_of_nat {α : Type} {Rel : α → α → Prop} (r : α → ℕ) (down : ∀ x y, Rel y x → r y < r x) (up : ∀ x, 0 < r x → ∃ y, Rel y x ∧ r x ≤ r y + 1) :
    ∃ _ : IsWellFounded α Rel, ∀ x, IsWellFounded.rank Rel x = r x := by
  obtain ⟨w, h⟩ := rank_of_abc (Rel := Rel) (fun _ => 0) (fun _ => 0) r (fun x y h => by have := down x y h; unfold Lt; omega) (fun x a b c h => by
    unfold Lt at h; obtain ⟨y, hy, h'⟩ := up x (by omega); exact ⟨y, hy, by unfold Lt; omega⟩)
  exact ⟨w, fun x => by rw [h, val_nat]⟩

/-! ## Finite ranks -/
/-- PodelskiRybalchenko-LICS2004-Fig2 ("CHOICE"): while x > 0 and y > 0: (x,y) := (x-1, x) or (y-2, x+1) -/
def Choice (q p : ℤ × ℤ) : Prop := 0 < p.1 ∧ 0 < p.2 ∧ (q = (p.1 - 1, p.1) ∨ q = (p.2 - 2, p.1 + 1))
def choice (p : ℤ × ℤ) : ℕ := if p.1 ≤ 0 ∨ p.2 ≤ 0 then 0 else if p.1 = 1 ∧ p.2 = 1 then 1 else (max (2 * p.1 - 2) (max (p.1 + p.2 - 2) (2 * p.2 - 5))).toNat
theorem rank_choice : ∃ _ : IsWellFounded _ Choice, ∀ p, IsWellFounded.rank Choice p = choice p := by
  refine rank_of_nat _ ?_ ?_
  · rintro ⟨x, y⟩ q ⟨h1, h2, rfl | rfl⟩ <;> simp only [choice] at * <;> split_ifs <;> omega
  · rintro ⟨x, y⟩ h
    by_cases c : y ≤ x
    · refine ⟨(x - 1, x), ⟨?_, ?_, .inl rfl⟩, ?_⟩ <;> simp only [choice] at * <;> split_ifs at * <;> omega
    · refine ⟨(y - 2, x + 1), ⟨?_, ?_, .inr rfl⟩, ?_⟩ <;> simp only [choice] at * <;> split_ifs at * <;> omega

/-- LeeJonesBen-Amram-POPL2001-Ex4 (permuted parameters): p(m,n,r) calls p(m,r-1,n) if r > 0, otherwise p(r,n-1,m) if n > 0 -/
def Permuted (q p : ℕ × ℕ × ℕ) : Prop := (0 < p.2.2 ∧ q = (p.1, p.2.2 - 1, p.2.1)) ∨ (p.2.2 = 0 ∧ 0 < p.2.1 ∧ q = (p.2.2, p.2.1 - 1, p.1))
def permuted (p : ℕ × ℕ × ℕ) : ℕ := if p.2.2 = p.2.1 ∨ p.2.2 = p.2.1 + 1 then p.2.1 + p.2.2 else p.1 + p.2.1 + p.2.2
theorem rank_permuted : ∃ _ : IsWellFounded _ Permuted, ∀ p, IsWellFounded.rank Permuted p = permuted p := by
  refine rank_of_nat _ ?_ ?_
  · rintro ⟨m, n, r⟩ q (⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩) <;> simp only [permuted] at * <;> split_ifs <;> omega
  · rintro ⟨m, n, r⟩ h
    by_cases c : 0 < r
    · refine ⟨_, .inl ⟨c, rfl⟩, ?_⟩; simp only [permuted] at *; split_ifs at * <;> omega
    · by_cases d : 0 < n
      · refine ⟨_, .inr ⟨Nat.eq_zero_of_not_pos c, d, rfl⟩, ?_⟩; simp only [permuted] at *; split_ifs at * <;> omega
      · simp only [permuted] at h; split_ifs at h <;> omega

/-- LeeJonesBen-Amram-POPL2001-Ex5: f(x,y) calls f(y,y-1) if x = 0 < y, and f(y,x-1) if x, y > 0 -/
def Discarded (q p : ℕ × ℕ) : Prop := 0 < p.2 ∧ ((p.1 = 0 ∧ q = (p.2, p.2 - 1)) ∨ (0 < p.1 ∧ q = (p.2, p.1 - 1)))
def discarded (p : ℕ × ℕ) : ℕ := if p.2 = 0 then 0 else if p.1 = 0 then 2 * p.2 - 1 else min (2 * p.2) (2 * p.1 - 1)
theorem rank_discarded : ∃ _ : IsWellFounded _ Discarded, ∀ p, IsWellFounded.rank Discarded p = discarded p := by
  refine rank_of_nat _ ?_ ?_
  · rintro ⟨x, y⟩ q ⟨h0, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ <;> simp only [discarded] at * <;> split_ifs <;> omega
  · rintro ⟨x, y⟩ h
    have hy : 0 < y := by simp only [discarded] at h; split_ifs at h <;> omega
    by_cases c : x = 0
    · refine ⟨_, ⟨hy, .inl ⟨c, rfl⟩⟩, ?_⟩; simp only [discarded] at *; split_ifs at * <;> omega
    · refine ⟨_, ⟨hy, .inr ⟨Nat.pos_of_ne_zero c, rfl⟩⟩, ?_⟩; simp only [discarded] at *; split_ifs at * <;> omega

/-- LeikeHeizmann-TACAS2014-Ex9: while q > 0, p > 0, p ≠ q: the smaller one goes down by one -/
def Smaller (b a : ℤ × ℤ) : Prop := 0 < a.1 ∧ 0 < a.2 ∧ ((a.2 < a.1 ∧ b = (a.1, a.2 - 1)) ∨ (a.1 < a.2 ∧ b = (a.1 - 1, a.2)))
def smaller (a : ℤ × ℤ) : ℕ := if a.1 = a.2 then 0 else (min a.1 a.2).toNat
theorem rank_smaller : ∃ _ : IsWellFounded _ Smaller, ∀ a, IsWellFounded.rank Smaller a = smaller a := by
  refine rank_of_nat _ ?_ ?_
  · rintro ⟨x, y⟩ q ⟨h1, h2, ⟨h3, rfl⟩ | ⟨h3, rfl⟩⟩ <;> simp only [smaller] at * <;> split_ifs <;> omega
  · rintro ⟨x, y⟩ h
    by_cases c : y < x
    · refine ⟨_, ⟨?_, ?_, .inl ⟨c, rfl⟩⟩, ?_⟩ <;> simp only [smaller] at * <;> split_ifs at * <;> omega
    · refine ⟨_, ⟨?_, ?_, .inr ⟨?_, rfl⟩⟩, ?_⟩ <;> simp only [smaller] at * <;> split_ifs at * <;> omega

/-- LeikeHeizmann-TACAS2014-Ex7: while q > 0: q := q + z - 1, z := -z -/
def Swing (b a : ℤ × ℤ) : Prop := 0 < a.1 ∧ b = (a.1 + a.2 - 1, -a.2)
def swing (a : ℤ × ℤ) : ℕ := if a.1 ≤ 0 then 0 else if 0 < a.2 then (2 * ((a.1 + 1) / 2)).toNat else if a.2 = 0 then a.1.toNat else
  if a.1 + a.2 ≤ 1 then 1 else (2 * ((a.1 + a.2) / 2) + 1).toNat
theorem rank_swing : ∃ _ : IsWellFounded _ Swing, ∀ a, IsWellFounded.rank Swing a = swing a := by
  refine rank_of_nat _ ?_ ?_
  · rintro ⟨q, z⟩ b ⟨h1, rfl⟩; simp only [swing] at *; split_ifs <;> omega
  · rintro ⟨q, z⟩ h
    refine ⟨_, ⟨?_, rfl⟩, ?_⟩ <;> simp only [swing] at * <;> split_ifs at * <;> omega

/-- LeikeHeizmann-WST2014-Ex9: while x > 0: x := x / 2. The rank is the number of binary digits. -/
def Half (y x : ℕ) : Prop := 0 < x ∧ y = x / 2
theorem rank_half : ∃ _ : IsWellFounded _ Half, ∀ x, IsWellFounded.rank Half x = (if x = 0 then 0 else Nat.log 2 x + 1 : ℕ) := by
  have key : ∀ x : ℕ, 0 < x → (if x / 2 = 0 then 0 else Nat.log 2 (x / 2) + 1) + 1 = (if x = 0 then 0 else Nat.log 2 x + 1) := by
    intro x hx
    rcases Nat.lt_or_ge x 2 with h | h
    · have : x = 1 := by omega
      subst this; simp
    · rw [if_neg (by omega), if_neg (by omega), Nat.log_of_one_lt_of_le (by norm_num) h]
  refine rank_of_nat (fun x => if x = 0 then 0 else Nat.log 2 x + 1) ?_ ?_
  · rintro x y ⟨h, rfl⟩; have := key x h; omega
  · intro x h
    have hx : 0 < x := by rcases Nat.eq_zero_or_pos x with rfl | h' <;> [simp at h; exact h']
    refine ⟨_, ⟨hx, rfl⟩, ?_⟩; have := key x hx; omega

/-! ## Infinite ranks: a variable gets an arbitrary value -/
/-- CookSeeZuleger-TACAS2013-Fig7a: while x, y, d > 0: (x := x-1, d := any) or (x := any, y := y-1, d := d-1) -/
def Fig7a (q p : ℤ × ℤ × ℤ) : Prop := 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ ((q.1 = p.1 - 1 ∧ q.2.1 = p.2.1) ∨ (q.2.1 = p.2.1 - 1 ∧ q.2.2 = p.2.2 - 1))
def fig7aB (p : ℤ × ℤ × ℤ) : ℕ := if p.1 ≤ 0 ∨ p.2.1 ≤ 0 ∨ p.2.2 ≤ 0 ∨ (p.1 = 1 ∧ p.2.2 = 1) then 0 else (p.2.1 - 1).toNat
def fig7aC (p : ℤ × ℤ × ℤ) : ℕ := if p.1 ≤ 0 ∨ p.2.1 ≤ 0 ∨ p.2.2 ≤ 0 then 0 else if p.2.1 = 1 ∨ (p.1 = 1 ∧ p.2.2 = 1) then p.1.toNat else (p.1 - 1).toNat
theorem rank_fig7a : ∃ _ : IsWellFounded _ Fig7a, ∀ p, IsWellFounded.rank Fig7a p = val 0 (fig7aB p) (fig7aC p) := by
  refine rank_of_abc _ _ _ ?_ ?_
  · rintro ⟨x, y, d⟩ ⟨x', y', d'⟩ ⟨h1, h2, h3, ⟨h4, h5⟩ | ⟨h4, h5⟩⟩ <;> simp only [fig7aB, fig7aC, Lt, true_and, false_or, lt_self_iff_false] at * <;> split_ifs <;> omega
  · rintro ⟨x, y, d⟩ a b c h
    by_cases e : 1 < x
    · refine ⟨(x - 1, y, 2), ⟨?_, ?_, ?_, .inl ⟨rfl, rfl⟩⟩, ?_⟩ <;> simp only [fig7aB, fig7aC, Lt, true_and, false_or, lt_self_iff_false] at * <;> split_ifs at * <;> omega
    · refine ⟨(c + 2, y - 1, d - 1), ⟨?_, ?_, ?_, .inr ⟨rfl, rfl⟩⟩, ?_⟩ <;> simp only [fig7aB, fig7aC, Lt, true_and, false_or, lt_self_iff_false] at * <;> split_ifs at * <;> omega

/-- Ben-Amram-LMCS2010-Ex2.3: while x, y, z > 0: if y > x then (y := z; x := any; z := x-1) else (z := z-1; x := any; y := x-1) -/
def Turn (q p : ℤ × ℤ × ℤ) : Prop := 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
  ((p.1 < p.2.1 ∧ q.2.1 = p.2.2 ∧ q.2.2 = q.1 - 1) ∨ (p.2.1 ≤ p.1 ∧ q.2.2 = p.2.2 - 1 ∧ q.2.1 = q.1 - 1))
def turnB (p : ℤ × ℤ × ℤ) : ℕ := if 0 < p.1 ∧ p.1 < p.2.1 ∧ 0 < p.2.2 then 1 else 0
def turnC (p : ℤ × ℤ × ℤ) : ℕ := if p.1 ≤ 0 ∨ p.2.1 ≤ 0 ∨ p.2.2 ≤ 0 then 0 else if p.1 < p.2.1 then ((p.2.2 - 1) / 2).toNat else p.2.2.toNat
theorem rank_turn : ∃ _ : IsWellFounded _ Turn, ∀ p, IsWellFounded.rank Turn p = val 0 (turnB p) (turnC p) := by
  refine rank_of_abc _ _ _ ?_ ?_
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨h1, h2, h3, ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩⟩ <;> simp only [turnB, turnC, Lt, true_and, false_or, lt_self_iff_false] at * <;> split_ifs <;> omega
  · rintro ⟨x, y, z⟩ a b c h
    by_cases e : x < y
    · by_cases f : b = 1
      · refine ⟨(z - 1, z, z - 2), ⟨?_, ?_, ?_, .inl ⟨e, rfl, by ring⟩⟩, ?_⟩ <;> simp only [turnB, turnC, Lt, true_and, false_or, lt_self_iff_false] at * <;> split_ifs at * <;> omega
      · refine ⟨(z + c + 1, z, z + c), ⟨?_, ?_, ?_, .inl ⟨e, rfl, by ring⟩⟩, ?_⟩ <;> simp only [turnB, turnC, Lt, true_and, false_or, lt_self_iff_false] at * <;> split_ifs at * <;> omega
    · refine ⟨(2, 1, z - 1), ⟨?_, ?_, ?_, .inr ⟨not_lt.1 e, rfl, by ring⟩⟩, ?_⟩ <;> simp only [turnB, turnC, Lt, true_and, false_or, lt_self_iff_false] at * <;> split_ifs at * <;> omega

/-- UrbanMine-ESOP2014-Fig3: while x ≠ 0, y > 0: for x > 0 (x-1, any) or (x, y-1), for x < 0 (x+1, y) or (any, y-1) -/
def Fig3 (q p : ℤ × ℤ) : Prop := 0 < p.2 ∧ ((0 < p.1 ∧ (q.1 = p.1 - 1 ∨ q = (p.1, p.2 - 1))) ∨ (p.1 < 0 ∧ (q = (p.1 + 1, p.2) ∨ q.2 = p.2 - 1)))
def fig3A (p : ℤ × ℤ) : ℕ := if p.1 < 0 ∧ 1 < p.2 then 1 else 0
def fig3B (p : ℤ × ℤ) : ℕ := if p.2 ≤ 0 ∨ p.1 = 0 then 0 else if 0 < p.1 then (p.1 - 1).toNat else (p.2 - 2).toNat
def fig3C (p : ℤ × ℤ) : ℕ := if p.2 ≤ 0 ∨ p.1 = 0 then 0 else if p.1 = 1 then p.2.toNat else if 0 < p.1 then (p.2 - 1).toNat else if p.2 = 1 then (-p.1).toNat else (-p.1 - 1).toNat
set_option maxHeartbeats 2000000 in
theorem rank_fig3 : ∃ _ : IsWellFounded _ Fig3, ∀ p, IsWellFounded.rank Fig3 p = val (fig3A p) (fig3B p) (fig3C p) := by
  refine rank_of_abc _ _ _ ?_ ?_
  · rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨h1, ⟨h2, h3 | h3⟩ | ⟨h2, h3 | h3⟩⟩ <;> simp only [fig3A, fig3B, fig3C, Lt, true_and, false_or, lt_self_iff_false, Prod.mk.injEq] at * <;> split_ifs <;> omega
  · rintro ⟨x, y⟩ a b c h
    by_cases p : 0 < x
    · by_cases e : 1 < y ∧ (x = 1 ∨ (b : ℤ) = x - 1)
      · refine ⟨(x, y - 1), ⟨by simp only; omega, .inl ⟨p, .inr rfl⟩⟩, ?_⟩; simp only [fig3A, fig3B, fig3C, Lt, true_and, false_or, lt_self_iff_false] at *; split_ifs at * <;> omega
      · refine ⟨(x - 1, c + 1), ⟨?_, .inl ⟨p, .inl rfl⟩⟩, ?_⟩ <;> simp only [fig3A, fig3B, fig3C, Lt, true_and, false_or, lt_self_iff_false] at * <;> split_ifs at * <;> omega
    · by_cases e : y = 1 ∨ (a = 1 ∧ (b : ℤ) = y - 2)
      · refine ⟨(x + 1, y), ⟨?_, .inr ⟨?_, .inl rfl⟩⟩, ?_⟩ <;> simp only [fig3A, fig3B, fig3C, Lt, true_and, false_or, lt_self_iff_false] at * <;> split_ifs at * <;> omega
      · by_cases g : a = 1
        · refine ⟨(-(c : ℤ) - 1, y - 1), ⟨?_, .inr ⟨?_, .inr rfl⟩⟩, ?_⟩ <;> simp only [fig3A, fig3B, fig3C, Lt, true_and, false_or, lt_self_iff_false] at * <;> split_ifs at * <;> omega
        · refine ⟨((b : ℤ) + c + 3, y - 1), ⟨?_, .inr ⟨?_, .inr rfl⟩⟩, ?_⟩ <;> simp only [fig3A, fig3B, fig3C, Lt, true_and, false_or, lt_self_iff_false] at * <;> split_ifs at * <;> omega

/-- What only the exact rank can say: no function into pairs of natural numbers, linear or not, goes down lexicographically along the steps of Fig3. -/
theorem fig3_no_pair : ¬ ∃ f g : ℤ × ℤ → ℕ, ∀ x y, Fig3 y x → f y < f x ∨ (f y = f x ∧ g y < g x) := by
  rintro ⟨f, g, h⟩
  obtain ⟨w, hw⟩ := rank_fig3
  have le : ∀ x, IsWellFounded.rank Fig3 x ≤ val 0 (f x) (g x) := fun x => by
    induction x using IsWellFounded.induction Fig3 with
    | _ x ih => rw [RoadFootOrder.rank_le_iff]; exact fun y hy => (ih y hy).trans_lt ((val_lt _ _ _ _ _ _).2 (by have := h x y hy; unfold Lt; omega))
  have h1 := le (-1, 2)
  rw [hw] at h1
  exact absurd h1 (not_le.2 ((val_lt _ _ _ _ _ _).2 (by left; simp [fig3A])))

#print axioms rank_choice
#print axioms rank_permuted
#print axioms rank_discarded
#print axioms rank_smaller
#print axioms rank_swing
#print axioms rank_half
#print axioms rank_fig7a
#print axioms rank_turn
#print axioms rank_fig3
#print axioms fig3_no_pair
end LogicUnity.CrossRepo.RoadFootLoops
