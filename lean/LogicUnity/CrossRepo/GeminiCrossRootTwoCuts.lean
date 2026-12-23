import LogicUnity.CrossRepo.RoadCrossRootSameRank

/-!
# CROSS-ROOT: two different cuts in one word and alternating rows between them

We consider a word `S = fr (n+2) L b.1.1` with two cuts `0` (inner cut `c₂`, word `b`) and
`1` (outer cut `c₁`, word `(L (n+1)).1`, unclosed inside `S`: `none ∉ (L (n+1)).2`) nested
inside `n+1` closed enclosing starts `2, ..., n+2` (`∀ i < n+1, none ∈ (L i).2`).

For any sequence of closing rows `r : List ℕ` with targets in `{0, 1, ..., n+2}` containing at
least one of `0` or `1`, we compute the exact exponent `twoCutE n r : NONote` below `ε₀` and
prove:
- `Moves.twoCuts`: the exact semantic action is `powF h (twoCutE n r).repr`, where `h` is the
  action of `S` itself.
  - If `0` occurs after the first `1` (`r = pre₁ ++ [1] ++ pre₂ ++ [0] ++ tail`), the first `1`
    closes `c₁` so `c₂` jumps from depth `n+1` to depth `n+2`, absorbing everything before that
    post-`1` `0`: `twoCutE n r = rowOrd (n+1) 0 tail`.
  - If `1` occurs but no `0` occurs after the first `1` (`r = pre₁ ++ [1] ++ post`), the action
    stays at depth `n+1` with all pre-`1` rows to `0` counted into the initial exponent:
    `twoCutE n r = rowOrd n (pre₁.count 0) (post.map (· - 1))`.
  - If `1` never occurs (`r = pre₀ ++ [0] ++ tail`), the action stays at depth `n+1`:
    `twoCutE n r = rowOrd n 0 (tail.map shift0)`.
- `twoCutE_depth_jump`: every sequence with a post-`1` `0` has strictly larger exponent than
  every sequence without one.
- `twoCuts_rank` and `twoCuts_lt_iff`: exact `Block` rank lift and exact order comparison.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootTwoCuts

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

private theorem opow_mul_omega (x : O) : (ω : O) ^ x * ω = (ω : O) ^ (x + 1) := by
  rw [opow_add, opow_one]

private theorem nat_add_one_add (c : ℕ) : (1 : O) + ((c + 1 : ℕ) : O) = ((c + 2 : ℕ) : O) := by
  exact_mod_cast (show 1 + (c + 1) = c + 2 by omega)

/-! ## 1. Computable exponent `twoCutE` for two cuts -/

/-- Drop target `1` (used when `1` does not occur in a row list): `0 ↦ 0`, `t+2 ↦ t+1`. -/
def shift0 : ℕ → ℕ
  | 0 => 0
  | t + 1 => t

/-- Split a list at the first occurrence of `a`, returning `some (pre, post)` if `a ∈ l`
(with `a ∉ pre` and `l = pre ++ [a] ++ post`), or `none` if `a ∉ l`. -/
def splitFirst (a : ℕ) : List ℕ → Option (List ℕ × List ℕ)
  | [] => none
  | x :: xs =>
    if x = a then some ([], xs)
    else match splitFirst a xs with
      | none => none
      | some (pre, post) => some (x :: pre, post)

theorem splitFirst_none_iff (a : ℕ) : ∀ l : List ℕ, splitFirst a l = none ↔ a ∉ l
  | [] => by simp [splitFirst]
  | x :: xs => by
    simp only [splitFirst, List.mem_cons, not_or]
    by_cases h : x = a
    · subst h; simp
    · simp only [h, ↓reduceIte]
      cases hs : splitFirst a xs with
      | none =>
        have ih := (splitFirst_none_iff a xs).mp hs
        simp [Ne.symm h, ih]
      | some p =>
        have ih : a ∈ xs := by
          by_contra hc
          rw [(splitFirst_none_iff a xs).mpr hc] at hs
          cases hs
        simp [ih]

theorem splitFirst_some {a : ℕ} : ∀ {l pre post : List ℕ},
    splitFirst a l = some (pre, post) → l = pre ++ a :: post ∧ a ∉ pre
  | [], _, _, h => by simp [splitFirst] at h
  | x :: xs, pre, post, h => by
    simp only [splitFirst] at h
    by_cases hx : x = a
    · subst hx
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, List.not_mem_nil⟩
    · simp only [hx, ↓reduceIte] at h
      cases hs : splitFirst a xs with
      | none => rw [hs] at h; cases h
      | some p =>
        rw [hs] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨heq, hmem⟩ := splitFirst_some hs
        refine ⟨by rw [heq]; rfl, ?_⟩
        simp [Ne.symm hx, hmem]

/-- Exact exponent notation below `ε₀` for a list of rows `r` after a word with two cuts
(`0` = inner cut `c₂`, `1` = outer cut `c₁` unclosed in the word) inside `n+1` closed starts. -/
def twoCutE (n : ℕ) (r : List ℕ) : NONote :=
  match splitFirst 1 r with
  | some (pre₁, post) =>
    match splitFirst 0 post with
    | some (_, tail) => rowOrd (n + 1) 0 tail
    | none => rowOrd n (pre₁.count 0) (post.map (· - 1))
  | none =>
    match splitFirst 0 r with
    | some (_, tail) => rowOrd n 0 (tail.map shift0)
    | none => rowOrd n 0 []

theorem twoCutE_ne (n : ℕ) (r : List ℕ) : (twoCutE n r).repr ≠ 0 := by
  unfold twoCutE
  cases splitFirst 1 r with
  | none =>
    cases splitFirst 0 r with
    | none => exact rowOrd_ne n 0 []
    | some p => exact rowOrd_ne n 0 (p.2.map shift0)
  | some p =>
    dsimp only
    cases splitFirst 0 p.2 with
    | none => exact rowOrd_ne n (p.1.count 0) (p.2.map (· - 1))
    | some q => exact rowOrd_ne (n + 1) 0 q.2

/-! ## 2. Additive upper (`RA`) and lower (`LA`) bounds for an unclosed inner cut -/

section AdditiveBounds

variable {h : O → O} {a : ℕ → O → O}

/-- Additive upper bound at level `n` for `F : Sem (n+3)`: `F` adds at most `y` to the `RU`
parameter of its argument `T : Sem (n+2)`. -/
def RA (h : O → O) (n : ℕ) (F : Sem (n + 3)) (y : O) : Prop :=
  ∀ (T : Sem (n + 2)) (x : O), 1 ≤ x → RU h n T x → RU h n (F T) (x + y)

/-- Additive lower bound at level `n` for `F : Sem (n+3)`: `F` adds at least `y` to any
positive `RL` argument `T`, and sends any `RW` argument `T` to `RL h a n (F T) y`. -/
def LA (h : O → O) (a : ℕ → O → O) (n : ℕ) (F : Sem (n + 3)) (y : O) : Prop :=
  (∀ (T : Sem (n + 2)) (x : O), 0 < x → RL h a n T x → RL h a n (F T) (x + y)) ∧
  (∀ (T : Sem (n + 2)), RW h a n T → RL h a n (F T) y)

variable (m : Monotone h) (i : ∀ r, r ≤ h r)
include m i

theorem RA.mono {n : ℕ} {F : Sem (n + 3)} {y y' : O} (hy : y ≤ y') (q : RA h n F y) :
    RA h n F y' := fun T x hx hT =>
  (q T x hx hT).mono m i ((add_le_add_iff_left x).mpr hy)

theorem RA.star {n : ℕ} {F : Sem (n + 3)} {y : O} (q : RA h n F y) :
    RA h n (limS F) (y * ω) := fun T x hx hT => by
  have it : ∀ k : ℕ, RU h n (F^[k] T) (x + y * (k : O)) := fun k => by
    induction k with
    | zero => rw [Nat.cast_zero, mul_zero, add_zero]; exact hT
    | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
      exact q _ _ (hx.trans le_self_add) ih
  refine RU.sup (F := fun k => F^[2 ^ (k + 1)] T) fun k => ?_
  exact (it (2 ^ (k + 1))).mono m i
    ((add_le_add_iff_left x).mpr (mul_le_mul_right (natCast_lt_omega0 _).le y))

theorem RA.rowTo {t n : ℕ} {F : Sem (n + 3)} {y : O} (ht : t ≤ n) (q : RA h n F y) :
    RA h n (rt (n + 2) (t + 2) F) (y + 1) := fun T x hx hT => by
  change RU h n (rt (n + 1) (t + 1) (F T)) (x + (y + 1))
  rw [← add_assoc]
  exact (q T x hx hT).rowTo m i ht (hx.trans le_self_add)

theorem RU.items_no_none : ∀ (l : List Itm) {n : ℕ} {T : Sem (n + 2)} {x : O},
    none ∉ l → (∀ c : Mw, some c ∈ l → ∀ r, c.1.2 r ≤ h r) →
    RU h n T x → RU h n (tmF (n + 1) l T) (x + ((l.length : ℕ) : O))
  | [], _, _, _, _, _, hT => by rw [List.length_nil, Nat.cast_zero, add_zero]; exact hT
  | none :: _, _, _, _, hne, _, _ => absurd List.mem_cons_self hne
  | some c :: l, n, T, x, hne, hc, hT => by
    have heq : x + (((some c :: l).length : ℕ) : O) = (x + 1) + ((l.length : ℕ) : O) := by
      rw [List.length_cons, Nat.add_comm, Nat.cast_add, Nat.cast_one, add_assoc]
    rw [heq]
    exact RU.items_no_none l (fun hm => hne (List.mem_cons_of_mem _ hm))
      (fun w hw => hc w (List.mem_cons_of_mem _ hw))
      (RU.word m i c.2.mono (hc c List.mem_cons_self) hT)

theorem RA.base (I : ℕ → List Itm) (b : Mw) (n : ℕ)
    (hno : none ∉ I (n + 1))
    (hb : ∀ r, b.1.2 r ≤ h r)
    (hi : ∀ t, t ≤ n + 1 → ∀ c : Mw, some c ∈ I t → ∀ r, c.1.2 r ≤ h r) :
    RA h n (zq I (n + 2) (upw (n + 2) b.1.2)) (((1 + (I (n + 1)).length + cq I (n + 1) : ℕ) : O)) := by
  intro T x hx hT
  have h1 : RU h n (upw (n + 2) b.1.2 T) (x + 1) := RU.word m i b.2.mono hb hT
  have h2 : RU h n (tmF (n + 1) (I (n + 1)) (upw (n + 2) b.1.2 T)) (x + 1 + ((I (n + 1)).length : O)) :=
    RU.items_no_none m i (I (n + 1)) hno (hi (n + 1) le_rfl) h1
  have h3 := RU.few m i I (fun t ht => hi t (ht.trans (Nat.le_succ n))) h2
  change RU h n (zq I (n + 1) (tmF (n + 1) (I (n + 1)) (upw (n + 2) b.1.2 T))) _
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h3

theorem RA.posts_no1 : ∀ (l : List ℕ) {n k c : ℕ} {F : Sem (n + 3)},
    (∀ t ∈ l, t ≤ n + 2 ∧ t ≠ 1) →
    RA h n F ((ω : O) ^ ((k : ℕ) : O) * ((c + 1 : ℕ) : O)) →
    ∃ c' : ℕ, RA h n (poF (n + 2) (l.map .inl) F)
      ((ω : O) ^ ((k + l.count 0 : ℕ) : O) * ((c' + 1 : ℕ) : O))
  | [], _, _, c, _, _, q => ⟨c, by rw [List.map_nil, poF, List.count_nil, Nat.add_zero]; exact q⟩
  | 0 :: l, n, k, c, F, hl, q => by
    have qs := q.star m i
    rw [mul_assoc, natCast_mul_omega0 (Nat.succ_pos c), opow_mul_omega,
      ← Nat.cast_one, ← Nat.cast_add] at qs
    have ih := RA.posts_no1 l (n := n) (k := k + 1) (c := 0) (F := limS F)
      (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      (by simpa only [Nat.zero_add, Nat.cast_one, mul_one] using qs)
    rw [List.map_cons, poF, List.count_cons_self, show k + (l.count 0 + 1) = k + 1 + l.count 0 by omega]
    exact ih
  | 1 :: _, _, _, _, _, hl, _ => absurd rfl (hl 1 List.mem_cons_self).2
  | (t + 2) :: l, n, k, c, F, hl, q => by
    have ht : t ≤ n := by have := (hl (t + 2) List.mem_cons_self).1; omega
    have qr := (q.rowTo m i ht).mono m i (nat_up k c)
    have ih := RA.posts_no1 l (n := n) (k := k) (c := c + 1)
      (F := rt (n + 2) (t + 2) F) (fun s hs => hl s (List.mem_cons_of_mem _ hs)) qr
    rw [List.map_cons, poF, List.count_cons, if_neg (by simp)]
    simpa only [Nat.add_zero] using ih

theorem RA.to_RU_one_eval {n k c : ℕ} {F : Sem (n + 3)} {T : Sem (n + 2)}
    (q : RA h n F ((ω : O) ^ ((k : ℕ) : O) * ((c + 1 : ℕ) : O)))
    (hT : RU h n T 1) :
    RU h n (rt (n + 2) 1 F T) ((ω : O) ^ ((k + 1 : ℕ) : O)) := by
  have h1 : RU h n (F T) (1 + (ω : O) ^ ((k : ℕ) : O) * ((c + 1 : ℕ) : O)) := q T 1 le_rfl hT
  have hle : 1 + (ω : O) ^ ((k : ℕ) : O) * ((c + 1 : ℕ) : O) ≤
      (ω : O) ^ ((k : ℕ) : O) * ((c + 2 : ℕ) : O) := by
    have h1w : (1 : O) ≤ (ω : O) ^ ((k : ℕ) : O) :=
      Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos)
    calc 1 + (ω : O) ^ ((k : ℕ) : O) * ((c + 1 : ℕ) : O)
        ≤ (ω : O) ^ ((k : ℕ) : O) * 1 + (ω : O) ^ ((k : ℕ) : O) * ((c + 1 : ℕ) : O) := by
          rw [mul_one]; exact add_le_add_left h1w _
      _ = (ω : O) ^ ((k : ℕ) : O) * ((c + 2 : ℕ) : O) := by
          rw [← mul_add, nat_add_one_add]
  have hs := (h1.mono m i hle).star m i
  rw [mul_assoc, natCast_mul_omega0 (Nat.succ_pos (c + 1)), opow_mul_omega] at hs
  rw [Nat.cast_succ]
  exact hs

theorem RA.to_RU_one_lift {n k c : ℕ} {F : Sem (n + 3)}
    (q : RA h n F ((ω : O) ^ ((k : ℕ) : O) * ((c + 1 : ℕ) : O))) :
    RU h (n + 1) (rt (n + 2) 1 F) ((k + 1 : ℕ) : O) := fun T x hx hT => by
  have h1 : RU h n (F T) (x + (ω : O) ^ ((k : ℕ) : O) * ((c + 1 : ℕ) : O)) := q T x hx hT
  have hle : x + (ω : O) ^ ((k : ℕ) : O) * ((c + 1 : ℕ) : O) ≤
      x * ((ω : O) ^ ((k : ℕ) : O) * ((c + 2 : ℕ) : O)) := by
    have h1w : (1 : O) ≤ (ω : O) ^ ((k : ℕ) : O) :=
      Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos)
    calc x + (ω : O) ^ ((k : ℕ) : O) * ((c + 1 : ℕ) : O)
        ≤ x * (ω : O) ^ ((k : ℕ) : O) + x * ((ω : O) ^ ((k : ℕ) : O) * ((c + 1 : ℕ) : O)) :=
          add_le_add (le_mul_of_one_le_right zero_le h1w) (le_mul_of_one_le_left zero_le hx)
      _ = x * ((ω : O) ^ ((k : ℕ) : O) * 1 + (ω : O) ^ ((k : ℕ) : O) * ((c + 1 : ℕ) : O)) := by
          rw [mul_one, mul_add]
      _ = x * ((ω : O) ^ ((k : ℕ) : O) * ((c + 2 : ℕ) : O)) := by
          rw [← mul_add, nat_add_one_add]
  have hs := (h1.mono m i hle).star m i
  rw [mul_assoc, mul_assoc, natCast_mul_omega0 (Nat.succ_pos (c + 1)), opow_mul_omega] at hs
  rw [Nat.cast_succ]
  exact hs

/-! ### Additive lower bound `LA` -/

theorem RL.zq_add (I : ℕ → List Itm) : ∀ {n : ℕ} {T : Sem (n + 2)} {x : O},
    (∀ t, t ≤ n → none ∈ I t) → 0 < x → RL h a n T x → RL h a n (zq I (n + 1) T) (x + 1)
  | 0, T, x, cl, _, q => by
    refine ⟨fun u e hu r => ?_, fun r => ?_⟩
    · rw [← add_assoc]
      exact low_close m i (cl 0 le_rfl) (q.1 u e hu) r
    · exact low_close m i (cl 0 le_rfl) q.2 r
  | n + 1, T, x, cl, _, ⟨p, x', lx, b⟩ => by
    refine ⟨fun U z hz hU => ?_, x' + 1, by rw [← add_assoc]; exact add_le_add_left lx 1, ?_⟩
    · have h1 := RL.close m i (cl (n + 1) le_rfl) (pow_pos hz) (p U z hz hU)
      rw [mul_assoc, opow_mul_omega] at h1
      exact RL.zq m i I (pow_pos hz) h1
    · have h1 := RL.close m i (cl (n + 1) le_rfl) (opow_pos x' omega0_pos) b
      rw [opow_mul_omega] at h1
      exact RL.zq m i I (opow_pos _ omega0_pos) h1

theorem LA.base (I : ℕ → List Itm) (b : Mw) (n : ℕ)
    (cl : ∀ t, t ≤ n → none ∈ I t) :
    LA h a n (zq I (n + 2) (upw (n + 2) b.1.2)) 1 := by
  refine ⟨fun T x hx hT => ?_, fun T hT => ?_⟩
  · have h1 : RL h a n (tmF (n + 1) (I (n + 1)) (upw (n + 2) b.1.2 T)) x :=
      RL.items m i (I (n + 1)) hx (RL.word b.2.le hT)
    exact RL.zq_add m i I cl hx h1
  · have h1 : RW h a n (tmF (n + 1) (I (n + 1)) (upw (n + 2) b.1.2 T)) :=
      RW.items m i (I (n + 1)) (RW.word b.2.le hT)
    exact RW.zq_one m i I cl h1

theorem LA.star {n : ℕ} {F : Sem (n + 3)} {y : O} (hy : 0 < y) (q : LA h a n F y) :
    LA h a n (limS F) (y * ω) := by
  have it : ∀ (T : Sem (n + 2)) (x : O), 0 < x → RL h a n T x →
      ∀ k : ℕ, RL h a n (F^[k] T) (x + y * (k : O)) := fun T x hx hT k => by
    induction k with
    | zero => rw [Nat.cast_zero, mul_zero, add_zero]; exact hT
    | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
      exact q.1 _ _ (add_pos_of_pos_of_nonneg hx zero_le) ih
  refine ⟨fun T x hx hT => ?_, fun T hT => ?_⟩
  · have hs := RL.sup m i (F := fun k => F^[2 ^ (k + 1)] T)
      (x := fun k => x + y * ((2 ^ (k + 1) : ℕ) : O)) fun k => it T x hx hT _
    refine hs.mono m i ?_
    rw [← sup_mul, sup_add]
  · have hs := RL.sup m i (F := fun k => F^[2 ^ (k + 1)] T)
      (x := fun k => y + y * ((2 ^ (k + 1) - 1 : ℕ) : O)) fun k => by
        have p := it (F T) y hy (q.2 T hT) (2 ^ (k + 1) - 1)
        rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
          Nat.sub_add_cancel Nat.one_le_two_pow] at p
    refine hs.mono m i ?_
    exact (sup_tail y).trans (Ordinal.iSup_le fun k =>
      le_add_self.trans (Ordinal.le_iSup (fun j : ℕ => y + y * ((2 ^ (j + 1) - 1 : ℕ) : O)) k))

theorem LA.rowTo {t n : ℕ} {F : Sem (n + 3)} {y : O} (ht : t ≤ n) (hy : 0 < y) (q : LA h a n F y) :
    LA h a n (rt (n + 2) (t + 2) F) y :=
  ⟨fun T x hx hT => (q.1 T x hx hT).rowTo m i (Nat.succ_le_succ ht) (add_pos_of_pos_of_nonneg hx zero_le),
   fun T hT => (q.2 T hT).rowTo m i (Nat.succ_le_succ ht) hy⟩

theorem LA.posts_no1 : ∀ (l : List ℕ) {n k : ℕ} {F : Sem (n + 3)},
    (∀ t ∈ l, t ≤ n + 2 ∧ t ≠ 1) →
    LA h a n F ((ω : O) ^ ((k : ℕ) : O)) →
    LA h a n (poF (n + 2) (l.map .inl) F) ((ω : O) ^ ((k + l.count 0 : ℕ) : O))
  | [], _, _, _, _, q => by rw [List.map_nil, poF, List.count_nil, Nat.add_zero]; exact q
  | 0 :: l, n, k, F, hl, q => by
    have qs := q.star m i (opow_pos _ omega0_pos)
    rw [opow_mul_omega, ← Nat.cast_one, ← Nat.cast_add] at qs
    have ih := LA.posts_no1 l (n := n) (k := k + 1) (F := limS F)
      (fun t ht => hl t (List.mem_cons_of_mem _ ht)) qs
    rw [List.map_cons, poF, List.count_cons_self, show k + (l.count 0 + 1) = k + 1 + l.count 0 by omega]
    exact ih
  | 1 :: _, _, _, _, hl, _ => absurd rfl (hl 1 List.mem_cons_self).2
  | (t + 2) :: l, n, k, F, hl, q => by
    have ht : t ≤ n := by have := (hl (t + 2) List.mem_cons_self).1; omega
    have qr := q.rowTo m i ht (opow_pos _ omega0_pos)
    have ih := LA.posts_no1 l (n := n) (k := k) (F := rt (n + 2) (t + 2) F)
      (fun s hs => hl s (List.mem_cons_of_mem _ hs)) qr
    rw [List.map_cons, poF, List.count_cons, if_neg (by simp)]
    simpa only [Nat.add_zero] using ih

theorem LA.to_RL_one_eval {n k : ℕ} {F : Sem (n + 3)} {T : Sem (n + 2)}
    (q : LA h a n F ((ω : O) ^ ((k : ℕ) : O))) (hT : RW h a n T) :
    RL h a n (rt (n + 2) 1 F T) ((ω : O) ^ ((k + 1 : ℕ) : O)) := by
  have hs := (q.2 T hT).star m i
  rw [opow_mul_omega] at hs
  rw [Nat.cast_succ]
  exact hs

theorem LA.to_RP_one {n : ℕ} {F : Sem (n + 3)} {y : O} (hy : 0 < y) (q : LA h a n F y) :
    RP h a (n + 1) (rt (n + 2) 1 F) := by
  refine ⟨fun T x hx hT => ?_, fun T hT => ?_⟩
  · exact ((q.1 T x hx hT).mono m i le_self_add).star m i
  · exact ((q.2 T hT).star m i).mono m i
      (Order.one_le_iff_pos.mpr (mul_pos hy omega0_pos))

/-- Tracking a specific argument `T₀` through a `0`-step when `F T₀` already satisfies `RW` or `RL`. -/
theorem LA.eval_star_of_RW {n : ℕ} {F : Sem (n + 3)} {T₀ : Sem (n + 2)} {y : O}
    (hy : 0 < y) (q : LA h a n F y) (hRW : RW h a n (F T₀)) :
    RL h a n (limS F T₀) (y * ω) := by
  have it : ∀ k : ℕ, RL h a n (F^[k] (F (F T₀))) (y + y * (k : O)) := fun k => by
    induction k with
    | zero => rw [Nat.cast_zero, mul_zero, add_zero]; exact q.2 _ hRW
    | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
      exact q.1 _ _ (add_pos_of_pos_of_nonneg hy zero_le) ih
  have hs := RL.sup m i (F := fun k => F^[2 ^ (k + 1)] T₀)
    (x := fun k => y + y * ((2 ^ (k + 1) - 2 : ℕ) : O)) fun k => by
      obtain ⟨t, ht, _⟩ := pick k
      have p := it t
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at p
      rw [ht, Nat.add_sub_cancel]
      exact p
  exact hs.mono m i ((sup_tail2 y).trans (Ordinal.iSup_le fun k =>
    le_add_self.trans (Ordinal.le_iSup (fun j : ℕ => y + y * ((2 ^ (j + 1) - 2 : ℕ) : O)) k)))

theorem LA.eval_star_of_RL {n : ℕ} {F : Sem (n + 3)} {T₀ : Sem (n + 2)} {y z : O}
    (hz : 0 < z) (q : LA h a n F y) (hRL : RL h a n (F T₀) z) :
    RL h a n (limS F T₀) (y * ω) := by
  have it : ∀ k : ℕ, RL h a n (F^[k] (F T₀)) (z + y * (k : O)) := fun k => by
    induction k with
    | zero => rw [Nat.cast_zero, mul_zero, add_zero]; exact hRL
    | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
      exact q.1 _ _ (add_pos_of_pos_of_nonneg hz zero_le) ih
  have hs := RL.sup m i (F := fun k => F^[2 ^ (k + 1)] T₀)
    (x := fun k => z + y * ((2 ^ (k + 1) - 1 : ℕ) : O)) fun k => by
      have p := it (2 ^ (k + 1) - 1)
      rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
        Nat.sub_add_cancel Nat.one_le_two_pow] at p
  exact hs.mono m i ((sup_tail y).trans (Ordinal.iSup_le fun k =>
    le_add_self.trans (Ordinal.le_iSup (fun j : ℕ => z + y * ((2 ^ (j + 1) - 1 : ℕ) : O)) k)))

/-- Track `F T₀` through a list `l` without `1`: before any `0` it keeps `RW` and `RQ _ 1`;
after `k ≥ 1` zeros it satisfies `RL _ (ω^k)`. -/
theorem LA.eval_posts_no1 : ∀ (l : List ℕ) {n k : ℕ} {F : Sem (n + 3)} {T₀ : Sem (n + 2)},
    (∀ t ∈ l, t ≤ n + 2 ∧ t ≠ 1) →
    LA h a n F ((ω : O) ^ ((k : ℕ) : O)) →
    ((k = 0 ∧ RW h a n (F T₀) ∧ RQ h a n (F T₀) 1) ∨ (0 < k ∧ RL h a n (F T₀) ((ω : O) ^ ((k : ℕ) : O)))) →
    RL h a n (rt (n + 2) 1 (poF (n + 2) (l.map .inl) F) T₀) ((ω : O) ^ ((k + l.count 0 + 1 : ℕ) : O))
  | [], n, k, F, T₀, _, _, hst => by
    simp only [List.map_nil, poF, List.count_nil, Nat.add_zero]
    rcases hst with ⟨rfl, hRW, hRQ⟩ | ⟨_, hRL⟩
    · have hc := RQ.close m i hRW hRQ
      rw [one_mul] at hc
      rw [Nat.zero_add, Nat.cast_one, opow_one]
      exact hc
    · have hs := hRL.star m i
      rw [opow_mul_omega] at hs
      rw [Nat.cast_succ]
      exact hs
  | 0 :: l, n, k, F, T₀, hl, q, hst => by
    have qs := q.star m i (opow_pos _ omega0_pos)
    rw [opow_mul_omega] at qs
    have qs' : LA h a n (limS F) ((ω : O) ^ ((k + 1 : ℕ) : O)) := by
      rw [Nat.cast_succ]; exact qs
    have hRL' : RL h a n (limS F T₀) ((ω : O) ^ ((k + 1 : ℕ) : O)) := by
      rw [Nat.cast_succ, ← opow_mul_omega]
      rcases hst with ⟨rfl, hRW, _⟩ | ⟨_, hRL⟩
      · exact LA.eval_star_of_RW m i (opow_pos _ omega0_pos) q hRW
      · exact LA.eval_star_of_RL m i (opow_pos _ omega0_pos) q hRL
    have ih := LA.eval_posts_no1 l (n := n) (k := k + 1) (F := limS F) (T₀ := T₀)
      (fun t ht => hl t (List.mem_cons_of_mem _ ht)) qs' (.inr ⟨Nat.succ_pos k, hRL'⟩)
    rw [List.map_cons, poF, List.count_cons_self,
      show k + (l.count 0 + 1) + 1 = k + 1 + l.count 0 + 1 by omega]
    exact ih
  | 1 :: _, _, _, _, _, hl, _, _ => absurd rfl (hl 1 List.mem_cons_self).2
  | (t + 2) :: l, n, k, F, T₀, hl, q, hst => by
    have ht : t ≤ n := by have := (hl (t + 2) List.mem_cons_self).1; omega
    have qr := q.rowTo m i ht (opow_pos _ omega0_pos)
    have hst' : (k = 0 ∧ RW h a n (rt (n + 2) (t + 2) F T₀) ∧ RQ h a n (rt (n + 2) (t + 2) F T₀) 1) ∨
        (0 < k ∧ RL h a n (rt (n + 2) (t + 2) F T₀) ((ω : O) ^ ((k : ℕ) : O))) := by
      rcases hst with ⟨rfl, hRW, hRQ⟩ | ⟨hk, hRL⟩
      · exact .inl ⟨rfl, hRW.rowTo m i (Nat.succ_le_succ ht), hRQ.rowTo m i ht⟩
      · exact .inr ⟨hk, hRL.rowTo m i (Nat.succ_le_succ ht) (opow_pos _ omega0_pos)⟩
    have ih := LA.eval_posts_no1 l (n := n) (k := k) (F := rt (n + 2) (t + 2) F) (T₀ := T₀)
      (fun s hs => hl s (List.mem_cons_of_mem _ hs)) qr hst'
    rw [List.map_cons, poF, List.count_cons, if_neg (by simp)]
    simpa only [Nat.add_zero] using ih

end AdditiveBounds

/-! ## 3. Exact semantic action `Moves.twoCuts` for all alternating / mixed row lists -/

private theorem RW.posts_inl {h : O → O} {a : ℕ → O → O} (m : Monotone h) (i : ∀ r, r ≤ h r) :
    ∀ (l : List ℕ) {j : ℕ} {F : Sem (j + 2)}, (∀ t ∈ l, t ≤ j + 1) → RW h a j F →
      RW h a j (poF (j + 1) (l.map .inl) F)
  | [], _, _, _, q => q
  | t :: l, _, _, hl, q =>
    RW.posts_inl m i l (fun s hs => hl s (List.mem_cons_of_mem _ hs))
      (q.rowTo m i (hl t List.mem_cons_self))

private theorem zp_map_inl_zero : ∀ l : List ℕ, 0 ∉ l → zp (l.map .inl) = 0
  | [], _ => rfl
  | 0 :: _, h => absurd List.mem_cons_self h
  | (_ + 1) :: l, h => zp_map_inl_zero l fun hm => h (List.mem_cons_of_mem _ hm)

private theorem poF_up_map (k : ℕ) (l : List ℕ) (h0 : 0 ∉ l) (F : Sem (k + 2)) (T : Sem (k + 1)) :
    poF (k + 1) (l.map .inl) F T = poF k ((l.map (· - 1)).map .inl) (F T) := by
  have heq : l.map Sum.inl = ((l.map (· - 1)).map Sum.inl).map posU := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx : x ≠ 0 := fun h => h0 (h ▸ List.mem_cons_self)
      have hxs : 0 ∉ xs := fun h => h0 (List.mem_cons_of_mem _ h)
      obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx
      simp [posU, ih hxs]
  rw [heq, poF_up]

private theorem tail_plan_eq {h : O → O} {a : ℕ → O → O} (m : Monotone h) (i : ∀ r, r ≤ h r)
    (ma : ∀ j, Monotone (a j)) {N z : ℕ} {F : Sem (N + 2)}
    (ah : ∀ j, j ≤ N → ∀ r, a j r ≤ h r)
    (hL : RL h a N F ((ω : O) ^ ((z + 1 : ℕ) : O)))
    (hU : RU h N F ((ω : O) ^ ((z + 1 : ℕ) : O)))
    {r0 : List ℕ} (hr0 : ∀ t ∈ r0, t ≤ N + 1)
    (hform : r0 = [] ∨ ∃ k t, t ≤ N ∧ r0 = k ++ [t]) :
    dnF a (N + 1) (poF (N + 1) (r0.map .inl) F) =
      powF h (exN N r0 (powN (natN (z + 1)))).repr := by
  have pl : ∃ P : Plan, plP P = r0.map .inl ∧ P.length ≤ N + 1 := by
    rcases hform with rfl | ⟨k, t, ht, rfl⟩
    · exact ⟨[], rfl, Nat.zero_le _⟩
    · obtain ⟨P, hP, len⟩ := plan_exists t (k.map .inl)
      exact ⟨P, by rw [hP, List.map_append]; rfl, by omega⟩
  obtain ⟨P, hP, len⟩ := pl
  have big : ω ≤ (ω : O) ^ ((z + 1 : ℕ) : O) := by
    have p := opow_le_opow_right omega0_pos (show (1 : O) ≤ ((z + 1 : ℕ) : O) by
      exact_mod_cast Nat.le_add_left 1 z)
    rwa [opow_one] at p
  have pv := plan_value m i ma P len
    (fun t ht => by
      rw [hP] at ht
      obtain ⟨t', ht', heq⟩ := List.mem_map.mp ht
      obtain rfl := Sum.inl.inj heq
      exact hr0 t' ht')
    (fun w hw => by
      rw [hP] at hw
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hw
      cases heq)
    ah big hL hU
  have ev := exN_plan P N (powN (natN (z + 1))) len
  rw [hP, skR_inl, powN_repr, natN_repr] at ev
  rw [ev, ← hP]
  exact pv

private theorem dnF_closes {h : O → O} {a : ℕ → O → O} (m : Monotone h) (i : ∀ r, r ≤ h r)
    {N : ℕ} {F : Sem (N + 2)} {e : O}
    (hF : dnF a (N + 1) F = powF h e) :
    ∀ u : ℕ, dnF a (N + 1) (poF (N + 1) ((List.replicate u (N + 1)).map .inl) F) =
      powF h (e + (u : O))
  | 0 => by rw [List.replicate_zero, List.map_nil, poF, Nat.cast_zero, add_zero]; exact hF
  | u + 1 => by
    have hstep : ∀ (k : ℕ) (G : Sem (k + 1)), dnF a k (rt k k G) = limF (dnF a k G) := by
      intro k
      induction k with
      | zero => intro G; rfl
      | succ k ih => intro G; exact ih (G (upw k (a k)))
    rw [List.replicate_succ', List.map_append, poF_append, List.map_singleton, poF, poF,
      hstep (N + 1), dnF_closes m i hF u]
    funext r
    rw [Nat.cast_succ, ← add_assoc, powF_succ m i]

private theorem tail_all_eq {h : O → O} {a : ℕ → O → O} (m : Monotone h) (i : ∀ r, r ≤ h r)
    (ma : ∀ j, Monotone (a j)) {N z : ℕ} {F : Sem (N + 2)}
    (ah : ∀ j, j ≤ N → ∀ r, a j r ≤ h r)
    (hL : RL h a N F ((ω : O) ^ ((z + 1 : ℕ) : O)))
    (hU : RU h N F ((ω : O) ^ ((z + 1 : ℕ) : O)))
    (r : List ℕ) (hr : ∀ t ∈ r, t ≤ N + 1) :
    dnF a (N + 1) (poF (N + 1) (r.map .inl) F) = powF h (rowOrd N z r).repr := by
  obtain ⟨r0, u, he, hform⟩ := outer_split N r hr
  have h1 := tail_plan_eq m i ma ah hL hU
    (fun t ht => hr t (by rw [he]; exact List.mem_append_left _ ht)) hform
  have h2 := dnF_closes m i h1 u
  rw [← poF_append, ← List.map_append, ← he] at h2
  have heq : (exN N r0 (powN (natN (z + 1)))).repr + (u : O) = (rowOrd N z r).repr := by
    rw [rowOrd, he, outS_eq hform u, addN_repr, natN_repr]
  rw [heq] at h2
  exact h2

/-! ### Helper for Case C (`1 ∉ r`): merging the unclosed inner cut -/

private def compMw (x y : Mw) : Mw :=
  ⟨(LogicUnity.CrossRepo.RoadCrossRoot.Calc.two x.1.1 y.1.1, y.1.2 ∘ x.1.2),
    Moves.two (S := x.1.1) (f := x.1.2) (S' := y.1.1) (g := y.1.2) x.2 y.2⟩

private def foldItmNoNone : Mw → List Itm → Mw
  | b, [] => b
  | b, none :: l => foldItmNoNone b l
  | b, some c :: l => foldItmNoNone (compMw b c) l

private theorem foldItmNoNone_pat (b : Mw) : ∀ (l : List Itm), none ∉ l → ∀ j,
    (foldItmNoNone b l).1.1 j = b.1.1 j ++ itR l (j) (j + (b.1.1 j).length)
  | [], _, j => by simp [foldItmNoNone, itR]
  | none :: _, h, _ => absurd List.mem_cons_self h
  | some c :: l, h, j => by
    rw [foldItmNoNone, foldItmNoNone_pat (compMw b c) l (fun hm => h (List.mem_cons_of_mem _ hm))]
    simp only [compMw, LogicUnity.CrossRepo.RoadCrossRoot.Calc.two, itR, List.length_append, List.append_assoc, Nat.add_assoc]

private theorem foldItmNoNone_itR_indep : ∀ (l : List Itm), none ∉ l → ∀ r₁ r₂ j,
    itR l r₁ j = itR l r₂ j
  | [], _, _, _, _ => rfl
  | none :: _, h, _, _, _ => absurd List.mem_cons_self h
  | some c :: l, h, r₁, r₂, j => by
    rw [itR, itR, foldItmNoNone_itR_indep l (fun hm => h (List.mem_cons_of_mem _ hm))]

private theorem foldItmNoNone_sem (b : Mw) : ∀ (l : List Itm) (k : ℕ), none ∉ l →
    upw k (foldItmNoNone b l).1.2 = tmF k l (upw k b.1.2)
  | [], _, _ => rfl
  | none :: _, _, h => absurd List.mem_cons_self h
  | some c :: l, k, h => by
    rw [foldItmNoNone, tmF, foldItmNoNone_sem (compMw b c) l k (fun hm => h (List.mem_cons_of_mem _ hm))]
    congr 1
    exact (upw_comp c.1.2 b.1.2 k).symm

private def mergeL (n : ℕ) (L : ℕ → Lvl) : ℕ → Lvl := fun i =>
  if i = n then (compMw (L n).1 (L (n + 1)).1, (L n).2) else L i

private theorem fr_mergeL : ∀ (n : ℕ) (L : ℕ → Lvl) (b : Mw), none ∉ (L (n + 1)).2 →
    ∀ j, fr (n + 1) (mergeL n L) (foldItmNoNone b (L (n + 1)).2).1.1 j = fr (n + 2) L b.1.1 j
  | 0, L, b, hno, j => by
    set j₁ := j + ((L 0).1.1.1 j).length
    set j₂ := j₁ + ((L 1).1.1.1 j₁).length
    have hpat := foldItmNoNone_pat b (L 1).2 hno j₂
    have hind := foldItmNoNone_itR_indep (L 1).2 hno j₂ j₁ (j₂ + (b.1.1 j₂).length)
    simp only [fr, mergeL, ↓reduceIte, compMw, LogicUnity.CrossRepo.RoadCrossRoot.Calc.two, List.length_append, List.append_assoc, ← Nat.add_assoc]
    change (L 0).1.1.1 j ++ ((L 1).1.1.1 j₁ ++
      ((foldItmNoNone b (L 1).2).1.1 j₂ ++ itR (L 0).2 j (j₂ + ((foldItmNoNone b (L 1).2).1.1 j₂).length))) =
      (L 0).1.1.1 j ++ ((L 1).1.1.1 j₁ ++
      (b.1.1 j₂ ++ (itR (L 1).2 j₁ (j₂ + (b.1.1 j₂).length) ++
        itR (L 0).2 j (j₂ + (b.1.1 j₂).length + (itR (L 1).2 j₁ (j₂ + (b.1.1 j₂).length)).length))))
    rw [hpat, hind]
    simp only [List.length_append, List.append_assoc, Nat.add_assoc]
  | n + 1, L, b, hno, j => by
    have h0 : mergeL (n + 1) L 0 = L 0 := by simp [mergeL]
    have hs : (fun i => mergeL (n + 1) L (i + 1)) = mergeL n (fun i => L (i + 1)) := by
      funext i; simp [mergeL]
    conv_lhs => rw [fr]
    conv_rhs => rw [fr]
    rw [h0, hs, fr_mergeL n (fun i => L (i + 1)) b hno]

private theorem ct_mergeL : ∀ (n : ℕ) (L : ℕ → Lvl) (j : ℕ),
    ct (n + 1) (mergeL n L) j = ct (n + 2) L j
  | 0, L, j => by simp [ct, mergeL, compMw, LogicUnity.CrossRepo.RoadCrossRoot.Calc.two, List.length_append, Nat.add_assoc]
  | n + 1, L, j => by
    have h0 : mergeL (n + 1) L 0 = L 0 := by simp [mergeL]
    have hs : (fun i => mergeL (n + 1) L (i + 1)) = mergeL n (fun i => L (i + 1)) := by
      funext i; simp [mergeL]
    conv_lhs => rw [ct]
    conv_rhs => rw [ct]
    rw [h0, hs, ct_mergeL n (fun i => L (i + 1))]

private theorem flA_mergeL : ∀ (n : ℕ) (L : ℕ → Lvl) (j : ℕ),
    (flA (fun i => (mergeL n L i).1.1.1) n j).reverse =
      ((flA (fun i => (L i).1.1.1) (n + 1) j).reverse).tail
  | 0, L, j => by simp [flA]
  | n + 1, L, j => by
    have h0 : mergeL (n + 1) L 0 = L 0 := by simp [mergeL]
    have hs : (fun i => (mergeL (n + 1) L (i + 1)).1.1.1) =
        (fun i => (mergeL n (fun k => L (k + 1)) i).1.1.1) := by
      funext i; simp [mergeL]
    have ih := flA_mergeL n (fun i => L (i + 1)) (j + ((L 0).1.1.1 j).length)
    have hne : (flA (fun i => (L (i + 1)).1.1.1) (n + 1) (j + ((L 0).1.1.1 j).length)).reverse ≠ [] := by
      intro hc
      have := congrArg List.length hc
      rw [List.length_reverse, flA_length, List.length_nil] at this
      omega
    conv_lhs => rw [flA]
    conv_rhs => rw [flA]
    rw [h0, hs, List.reverse_cons, List.reverse_cons, ih, List.tail_append_of_ne_nil hne]

private theorem poR_mergeL (n : ℕ) (L : ℕ → Lvl) (j : ℕ) : ∀ (r : List ℕ), (1 ∉ r) → ∀ p,
    poR (opens (n + 1) L j) (r.map .inl) p = poR (opens n (mergeL n L) j) ((r.map shift0).map .inl) p
  | [], _, _ => rfl
  | 0 :: r, h1, p => by
    simp only [List.map_cons, shift0, poR]
    have hget : (opens (n + 1) L j).getD 0 0 = (opens n (mergeL n L) j).getD 0 0 := by
      simp [opens, ct_mergeL]
    rw [hget, poR_mergeL n L j r (fun hm => h1 (List.mem_cons_of_mem _ hm))]
  | 1 :: _, h1, _ => absurd List.mem_cons_self h1
  | (t + 2) :: r, h1, p => by
    simp only [List.map_cons, shift0, poR]
    have hget : (opens (n + 1) L j).getD (t + 2) 0 = (opens n (mergeL n L) j).getD (t + 1) 0 := by
      simp only [opens, List.getD_cons_succ, flA_mergeL]
      cases hrev : (flA (fun i => (L i).1.1.1) (n + 1) j).reverse with
      | nil =>
        have := congrArg List.length hrev
        rw [List.length_reverse, flA_length, List.length_nil] at this
        omega
      | cons x xs => simp
    rw [hget, poR_mergeL n L j r (fun hm => h1 (List.mem_cons_of_mem _ hm))]

private theorem dnF_mergeL (n : ℕ) (L : ℕ → Lvl) (b : Mw) (hno : none ∉ (L (n + 1)).2) :
    dnF (fun i => (mergeL n L i).1.1.2) (n + 1)
      (zq (fun i => (mergeL n L i).2) (n + 1) (upw (n + 1) (foldItmNoNone b (L (n + 1)).2).1.2)) =
    dnF (fun i => (L i).1.1.2) (n + 2) (zq (fun i => (L i).2) (n + 2) (upw (n + 2) b.1.2)) := by
  have hI : ∀ i ≤ n, (mergeL n L i).2 = (L i).2 := fun i hi => by
    by_cases h : i = n <;> simp [mergeL, h]
  have ha : ∀ i < n, (mergeL n L i).1.1.2 = (L i).1.1.2 := fun i hi => by
    simp [mergeL, Nat.ne_of_lt hi]
  have hdn_congr : ∀ (k : ℕ) (a₁ a₂ : ℕ → O → O) (I₁ I₂ : ℕ → List Itm) (G : Sem (k + 1)),
      (∀ i < k, a₁ i = a₂ i) → (∀ i < k, I₁ i = I₂ i) →
      dnF a₁ k (zq I₁ k G) = dnF a₂ k (zq I₂ k G) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _; rfl
    | succ k ih =>
      intro a₁ a₂ I₁ I₂ G ha' hI'
      simp only [dnF, zq]
      rw [ha' k (Nat.lt_succ_self k), hI' k (Nat.lt_succ_self k)]
      exact ih a₁ a₂ I₁ I₂ _ (fun i hi => ha' i (Nat.lt_succ_of_lt hi))
        (fun i hi => hI' i (Nat.lt_succ_of_lt hi))
  simp only [dnF, zq]
  have han : (mergeL n L n).1.1.2 = (L (n + 1)).1.1.2 ∘ (L n).1.1.2 := by simp [mergeL, compMw]
  have hIn : (mergeL n L n).2 = (L n).2 := by simp [mergeL]
  rw [han, hIn, hdn_congr n _ _ _ _ _ ha (fun i hi => hI i (Nat.le_of_lt hi))]
  congr 2
  have h1 : upw (n + 1) (foldItmNoNone b (L (n + 1)).2).1.2 (upw n ((L (n + 1)).1.1.2 ∘ (L n).1.1.2)) =
      upw n ((foldItmNoNone b (L (n + 1)).2).1.2 ∘ ((L (n + 1)).1.1.2 ∘ (L n).1.1.2)) := by
    exact upw_comp _ _ n
  have h2 : tmF (n + 1) (L (n + 1)).2 (upw (n + 2) b.1.2 (upw (n + 1) (L (n + 1)).1.1.2)) (upw n (L n).1.1.2) =
      upw n ((foldItmNoNone b (L (n + 1)).2).1.2 ∘ ((L (n + 1)).1.1.2 ∘ (L n).1.1.2)) := by
    have hu : upw (n + 2) b.1.2 (upw (n + 1) (L (n + 1)).1.1.2) =
        upw (n + 1) (compMw (L (n + 1)).1 b).1.2 := upw_comp _ _ (n + 1)
    rw [hu, ← foldItmNoNone_sem (compMw (L (n + 1)).1 b) (L (n + 1)).2 (n + 1) hno]
    have hcomp : ∀ (x y : Mw) (l : List Itm), none ∉ l →
        (foldItmNoNone (compMw x y) l).1.2 = (foldItmNoNone y l).1.2 ∘ x.1.2 := by
      intro x y l hl
      induction l generalizing x y with
      | nil => rfl
      | cons itm ls ih =>
        cases itm with
        | none => exact absurd List.mem_cons_self hl
        | some c =>
          have hls : none ∉ ls := fun hm => hl (List.mem_cons_of_mem _ hm)
          have hassoc : compMw (compMw x y) c = compMw x (compMw y c) := by
            ext1; simp only [compMw, Prod.mk.injEq]; exact ⟨two_assoc _ _ _, rfl⟩
          rw [foldItmNoNone, foldItmNoNone, hassoc]
          exact ih x (compMw y c) hls
    rw [hcomp (L (n + 1)).1 b (L (n + 1)).2 hno]
    exact upw_comp _ _ n
  rw [h1, h2]

/-- **Master semantic theorem for two cuts in one word.**
`S = fr (n+2) L b.1.1` has inner cut `0` (word `b`), unclosed outer cut `1` (`none ∉ (L (n+1)).2`),
and `n+1` closed outer starts `2, ..., n+2` (`∀ i < n+1, none ∈ (L i).2`).
For EVERY row list `r` targeting `{0, ..., n+2}` with `0 ∈ r ∨ 1 ∈ r`, the exact semantic action
is `powF h (twoCutE n r).repr`, where `h` is the action of `S` itself. -/
theorem Moves.twoCuts (n : ℕ) (L : ℕ → Lvl) (b : Mw)
    (cl : ∀ i, i < n + 1 → none ∈ (L i).2)
    (hno : none ∉ (L (n + 1)).2) :
    ∃ h : O → O, Moves (fr (n + 2) L b.1.1) h ∧
      ∀ r : List ℕ, (∀ t ∈ r, t ≤ n + 2) → (0 ∈ r ∨ 1 ∈ r) →
        Moves (fun j => fr (n + 2) L b.1.1 j ++
          poR (opens (n + 1) L j) (r.map .inl) (j + (fr (n + 2) L b.1.1 j).length))
          (powF h (twoCutE n r).repr) := by
  let a : ℕ → O → O := fun i => (L i).1.1.2
  let I : ℕ → List Itm := fun i => (L i).2
  have na : ∀ i, Nice (a i) := fun i => (L i).1.nice
  have mw : ∀ i, Moves (L i).1.1.1 (a i) := fun i => (L i).1.2
  let F : Sem (n + 3) := zq I (n + 2) (upw (n + 2) b.1.2)
  let h : O → O := dnF a (n + 2) F
  have B := Mv.outer I (Mv.word b.2 (n + 2))
  have s0 : ∀ c, (SD c (n + 2) F).1 := fun c => (keep_zq I _ _ (sd_upw b.nice _)).1
  have nh : Nice h := (dn_above na (s0 id)).1
  have m : Monotone h := nh.mono
  have i : ∀ r, r ≤ h r := nh.le
  have bh : ∀ r, b.1.2 r ≤ h r := (dn_above na (s0 b.1.2)).2.1
    ((keep_zq I _ _ (sd_upw b.nice _)).2 (above_upw b.nice _))
  have ah : ∀ i, i < n + 2 → ∀ r, a i r ≤ h r := fun i q => (dn_above na (s0 (a i))).2.2 i q rfl
  have ih : ∀ i, i < n + 2 → ∀ c : Mw, some c ∈ I i → ∀ r, c.1.2 r ≤ h r := fun i q c e =>
    (dn_above na (s0 c.1.2)).2.1 (above_zq c q e (sd_upw b.nice _))
  have hS_mv : Moves (fr (n + 2) L b.1.1) h := by
    refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) (dnP_mv mw B)
    rw [dnP_flat, ← ct_st, fr_flat]
    rfl
  refine ⟨h, hS_mv, fun r hr h01 => ?_⟩
  have hmv_r : Moves (fun j => fr (n + 2) L b.1.1 j ++
      poR (opens (n + 1) L j) (r.map .inl) (j + (fr (n + 2) L b.1.1 j).length))
      (dnF a (n + 2) (poF (n + 2) (r.map .inl) F)) := by
    have B' := Mv.posts (l := r.map .inl) (fun t ht => by
      obtain ⟨t', ht', heq⟩ := List.mem_map.mp ht
      obtain rfl := Sum.inl.inj heq
      exact hr t' ht') B
    refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) (dnP_mv mw B')
    rw [dnP_flat, poP_rows, ← ct_st, fr_flat, opens, List.append_assoc, List.length_append]
    congr 3
    rw [ct_st, stA, addQ, wordP]; exact Nat.add_assoc _ _ _
  unfold twoCutE
  cases hsp1 : splitFirst 1 r with
  | some p =>
    rcases p with ⟨pre₁, post⟩
    obtain ⟨hr_eq, h1_pre₁⟩ := splitFirst_some hsp1
    have hpre₁_b : ∀ t ∈ pre₁, t ≤ n + 2 ∧ t ≠ 1 := fun t ht =>
      ⟨hr t (by rw [hr_eq]; exact List.mem_append_left _ ht), fun he => h1_pre₁ (he ▸ ht)⟩
    have hpost_b : ∀ t ∈ post, t ≤ n + 2 := fun t ht =>
      hr t (by rw [hr_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht))
    have hRA0 : RA h n F ((ω : O) ^ ((0 : ℕ) : O) *
        ((((I (n + 1)).length + cq I (n + 1)) + 1 : ℕ) : O)) := by
      have hrb := RA.base m i I b n hno bh (fun t ht => ih t (Nat.lt_succ_of_le ht))
      rw [Nat.cast_zero, opow_zero, one_mul,
        show (I (n + 1)).length + cq I (n + 1) + 1 = 1 + (I (n + 1)).length + cq I (n + 1) by omega]
      exact hrb
    obtain ⟨c₁, hRA₁⟩ := RA.posts_no1 m i pre₁ hpre₁_b hRA0
    rw [Nat.zero_add] at hRA₁
    have hLA0 : LA h a n F ((ω : O) ^ ((0 : ℕ) : O)) := by
      rw [Nat.cast_zero, opow_zero]
      exact LA.base m i I b n (fun t ht => cl t (Nat.lt_succ_of_le ht))
    have hLA₁ := LA.posts_no1 m i pre₁ hpre₁_b hLA0
    rw [Nat.zero_add] at hLA₁
    dsimp only
    cases hsp0 : splitFirst 0 post with
    | some q =>
      -- CASE A: `0` occurs after the first `1` → depth jump to `n + 2`, complete absorption!
      rcases q with ⟨pre₂, tail⟩
      obtain ⟨hpost_eq, h0_pre₂⟩ := splitFirst_some hsp0
      have hpre₂_b : ∀ t, Sum.inl t ∈ pre₂.map (Sum.inl : ℕ → Post) → t ≤ n + 2 := fun t ht => by
        obtain ⟨t', ht', heq⟩ := List.mem_map.mp ht
        obtain rfl := Sum.inl.inj heq
        exact hpost_b t' (by rw [hpost_eq]; exact List.mem_append_left _ ht')
      have htail_b : ∀ t ∈ tail, t ≤ n + 2 := fun t ht =>
        hpost_b t (by rw [hpost_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht))
      let F₁ := poF (n + 2) (pre₁.map .inl) F
      let G₁ := rt (n + 2) 1 F₁
      let G₂ := poF (n + 2) (pre₂.map .inl) G₁
      have hU_G₁ : RU h (n + 1) G₁ ((ω : O) ^ ((0 : ℕ) : O) * ((pre₁.count 0 + 1 : ℕ) : O)) := by
        rw [Nat.cast_zero, opow_zero, one_mul]
        exact RA.to_RU_one_lift m i hRA₁
      obtain ⟨c₂, hU_G₂⟩ := RU.posts m i (l := pre₂.map .inl) (n := 0) (c := pre₁.count 0)
        hpre₂_b (fun w hw => by obtain ⟨_, _, heq⟩ := List.mem_map.mp hw; cases heq) hU_G₁
      have hU_G₂' : RU h (n + 1) G₂ ((c₂ + 1 : ℕ) : O) := by
        have hzp : zp (pre₂.map .inl) = 0 := zp_map_inl_zero pre₂ h0_pre₂
        have heq : (ω : O) ^ ((0 + zp (pre₂.map .inl) : ℕ) : O) * ((c₂ + 1 : ℕ) : O) =
            ((c₂ + 1 : ℕ) : O) := by rw [hzp, Nat.add_zero, Nat.cast_zero, opow_zero, one_mul]
        rwa [heq] at hU_G₂
      have hU_H : RU h (n + 1) (limS G₂) ((ω : O) ^ ((0 + 1 : ℕ) : O)) := by
        have hs := hU_G₂'.star m i
        rw [natCast_mul_omega0 (Nat.succ_pos c₂)] at hs
        simpa only [Nat.zero_add, Nat.cast_one, opow_one] using hs
      have hQ_G₁ : RQ h a (n + 1) G₁ ((ω : O) ^ ((0 : ℕ) : O)) := by
        rw [Nat.cast_zero, opow_zero]
        exact (LA.to_RP_one m i (opow_pos _ omega0_pos) hLA₁).toQ
      have hQ_G₂ := RQ.posts m i (l := pre₂.map .inl) (n := 0) hpre₂_b hQ_G₁
      have hQ_G₂' : RQ h a (n + 1) G₂ 1 := by
        have hzp : zp (pre₂.map .inl) = 0 := zp_map_inl_zero pre₂ h0_pre₂
        have heq : (ω : O) ^ ((0 + zp (pre₂.map .inl) : ℕ) : O) = 1 := by
          rw [hzp, Nat.add_zero, Nat.cast_zero, opow_zero]
        rwa [heq] at hQ_G₂
      have hRW_F : RW h a (n + 1) F :=
        RW.of (fun j => (na j).le) (PW.zq m i I (PW.alone b.2.le)) (fun _ => le_rfl)
      have hRW_G₂ : RW h a (n + 1) G₂ :=
        RW.posts_inl m i pre₂ (fun t ht => hpre₂_b t (List.mem_map.mpr ⟨t, ht, rfl⟩))
          ((RW.posts_inl m i pre₁ (fun t ht => (hpre₁_b t ht).1) hRW_F).rowTo m i (by omega))
      have hL_H : RL h a (n + 1) (limS G₂) ((ω : O) ^ ((0 + 1 : ℕ) : O)) := by
        have hc := RQ.close m i hRW_G₂ hQ_G₂'
        rw [one_mul] at hc
        simpa only [Nat.zero_add, Nat.cast_one, opow_one] using hc
      have hval := tail_all_eq m i (fun j => (na j).mono) (fun j hj => ah j (Nat.lt_succ_of_le hj))
        hL_H hU_H tail htail_b
      have hpo : poF (n + 2) (r.map .inl) F = poF (n + 2) (tail.map .inl) (limS G₂) := by
        rw [hr_eq, hpost_eq]
        simp only [List.map_append, List.map_cons, poF_append, poF]
        rfl
      rw [hpo, hval] at hmv_r
      exact hmv_r
    | none =>
      -- CASE B: `1 ∈ r`, no `0` after the first `1` → stays at depth `n + 1`!
      have h0_post : 0 ∉ post := (splitFirst_none_iff 0 post).mp hsp0
      let F₁ := poF (n + 2) (pre₁.map .inl) F
      let G₁ := rt (n + 2) 1 F₁
      let T₀ : Sem (n + 2) := upw (n + 1) (a (n + 1))
      have hU_T₀ : RU h n T₀ 1 := RU.alone m i (na (n + 1)).mono (ah (n + 1) (Nat.lt_succ_self _))
      have hU_G₁ : RU h n (G₁ T₀) ((ω : O) ^ ((pre₁.count 0 + 1 : ℕ) : O)) :=
        RA.to_RU_one_eval m i hRA₁ hU_T₀
      have hFT₀_eq : F T₀ = zq I (n + 1) (tmF (n + 1) (I (n + 1)) (upw (n + 1) (b.1.2 ∘ a (n + 1)))) := by
        have hu : upw (n + 2) b.1.2 (upw (n + 1) (a (n + 1))) = upw (n + 1) (b.1.2 ∘ a (n + 1)) :=
          upw_comp b.1.2 (a (n + 1)) (n + 1)
        simp only [F, T₀, zq, hu]
      have hRW_FT₀ : RW h a n (F T₀) := by
        have hPW : PW h a n (F T₀) := by
          rw [hFT₀_eq]
          exact PW.zq m i I (PW.items m i (I (n + 1)) (PW.alone (fun r => (na (n + 1)).le r |>.trans (b.2.le _))))
        exact RW.of (fun j => (na j).le) hPW (fun _ => le_rfl)
      have hRQ_FT₀ : RQ h a n (F T₀) 1 := by
        have hRP : RP h a n (F T₀) := by
          rw [hFT₀_eq]
          change RP h a n (zq I (n + 1) (tmF (n + 1) (I (n + 1)) (upw (n + 1) (compMw (L (n + 1)).1 b).1.2)))
          rw [← foldItmNoNone_sem (compMw (L (n + 1)).1 b) (I (n + 1)) (n + 1) hno]
          exact RP.start m i I (foldItmNoNone (compMw (L (n + 1)).1 b) (I (n + 1))).2.le
            (fun t ht => cl t (Nat.lt_succ_of_le ht))
        exact hRP.toQ
      have hL_G₁ : RL h a n (G₁ T₀) ((ω : O) ^ ((pre₁.count 0 + 1 : ℕ) : O)) := by
        have hev := LA.eval_posts_no1 m i pre₁ (n := n) (k := 0) (F := F) (T₀ := T₀)
          hpre₁_b hLA0 (.inl ⟨rfl, hRW_FT₀, hRQ_FT₀⟩)
        simpa only [Nat.zero_add] using hev
      have hval := tail_all_eq m i (fun j => (na j).mono)
        (fun j hj => ah j (Nat.lt_succ_of_lt (Nat.lt_succ_of_le hj)))
        hL_G₁ hU_G₁ (post.map (· - 1)) (fun t ht => by
          obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
          have := hpost_b t' ht'
          omega)
      have hdn : dnF a (n + 2) (poF (n + 2) (r.map .inl) F) =
          dnF a (n + 1) (poF (n + 1) ((post.map (· - 1)).map .inl) (G₁ T₀)) := by
        rw [hr_eq, List.map_append, List.map_cons, poF_append, poF]
        change dnF a (n + 1) (poF (n + 2) (post.map .inl) G₁ T₀) = _
        rw [poF_up_map (n + 1) post h0_post G₁ T₀]
      rw [hdn, hval] at hmv_r
      exact hmv_r
  | none =>
    -- CASE C: `1 ∉ r` → merge unclosed inner cut `c₁` into `(L n).1` and apply level `n + 1`!
    have h1_r : 1 ∉ r := (splitFirst_none_iff 1 r).mp hsp1
    have h0_r : 0 ∈ r := h01.resolve_right h1_r
    cases hsp0 : splitFirst 0 r with
    | none => exact absurd h0_r ((splitFirst_none_iff 0 r).mp hsp0)
    | some q =>
      rcases q with ⟨pre₀, tail⟩
      obtain ⟨hr_eq, h0_pre₀⟩ := splitFirst_some hsp0
      let Lm := mergeL n L
      let bm := foldItmNoNone b (L (n + 1)).2
      let am : ℕ → O → O := fun i => (Lm i).1.1.2
      let Im : ℕ → List Itm := fun i => (Lm i).2
      have nam : ∀ i, Nice (am i) := fun i => (Lm i).1.nice
      have mwm : ∀ i, Moves (Lm i).1.1.1 (am i) := fun i => (Lm i).1.2
      let Fm : Sem (n + 2) := zq Im (n + 1) (upw (n + 1) bm.1.2)
      have hhm : dnF am (n + 1) Fm = h := dnF_mergeL n L b hno
      have s0m : ∀ c, (SD c (n + 1) Fm).1 := fun c => (keep_zq Im _ _ (sd_upw bm.nice _)).1
      have bhm : ∀ r, bm.1.2 r ≤ h r := by
        rw [← hhm]
        exact (dn_above nam (s0m bm.1.2)).2.1
          ((keep_zq Im _ _ (sd_upw bm.nice _)).2 (above_upw bm.nice _))
      have ahm : ∀ i, i < n + 1 → ∀ r, am i r ≤ h r := fun i qi => by
        rw [← hhm]
        exact (dn_above nam (s0m (am i))).2.2 i qi rfl
      have ihm : ∀ i, i < n + 1 → ∀ c : Mw, some c ∈ Im i → ∀ r, c.1.2 r ≤ h r := fun i qi c e => by
        rw [← hhm]
        exact (dn_above nam (s0m c.1.2)).2.1 (above_zq c qi e (sd_upw bm.nice _))
      have clm : ∀ t, t ≤ n → none ∈ Im t := fun t ht => by
        have : Im t = I t := by by_cases he : t = n <;> simp [Im, Lm, mergeL, I, he]
        rw [this]; exact cl t (Nat.lt_succ_of_le ht)
      let pre₀' := pre₀.map shift0
      let tail' := tail.map shift0
      have hpre₀'_b : ∀ t, Sum.inl t ∈ pre₀'.map (Sum.inl : ℕ → Post) → t ≤ n + 1 := fun t ht => by
        obtain ⟨t', ht', heq⟩ := List.mem_map.mp ht
        obtain rfl := Sum.inl.inj heq
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht'
        have := hr s (by rw [hr_eq]; exact List.mem_append_left _ hs)
        cases s with
        | zero => exact absurd hs h0_pre₀
        | succ s => simp [shift0]; omega
      have h0_pre₀' : 0 ∉ pre₀' := fun hm => by
        obtain ⟨s, hs, heq⟩ := List.mem_map.mp hm
        cases s with
        | zero => exact h0_pre₀ hs
        | succ s =>
          cases s with
          | zero => exact h1_r (by rw [hr_eq]; exact List.mem_append_left _ hs)
          | succ s => simp [shift0] at heq
      have htail'_b : ∀ t ∈ tail', t ≤ n + 1 := fun t ht => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
        have := hr s (by rw [hr_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hs))
        cases s with
        | zero => exact Nat.zero_le _
        | succ s => simp [shift0]; omega
      have hU0 := RU.few m i Im (fun t ht => ihm t (Nat.lt_succ_of_le ht))
        (RU.alone m i bm.2.mono bhm (j := n))
      obtain ⟨c', hU1⟩ := RU.posts m i (l := pre₀'.map .inl) (n := 0) (c := cq Im (n + 1))
        hpre₀'_b (fun w hw => by obtain ⟨_, _, heq⟩ := List.mem_map.mp hw; cases heq)
        (by rw [Nat.cast_zero, opow_zero, one_mul, Nat.add_comm, Nat.cast_add, Nat.cast_one]; exact hU0)
      have hU1' : RU h n (poF (n + 1) (pre₀'.map .inl) Fm) ((c' + 1 : ℕ) : O) := by
        have hzp : zp (pre₀'.map .inl) = 0 := zp_map_inl_zero pre₀' h0_pre₀'
        have heq : (ω : O) ^ ((0 + zp (pre₀'.map .inl) : ℕ) : O) * ((c' + 1 : ℕ) : O) =
            ((c' + 1 : ℕ) : O) := by rw [hzp, Nat.add_zero, Nat.cast_zero, opow_zero, one_mul]
        rwa [heq] at hU1
      have hU_H : RU h n (limS (poF (n + 1) (pre₀'.map .inl) Fm)) ((ω : O) ^ ((0 + 1 : ℕ) : O)) := by
        have hs := hU1'.star m i
        rw [natCast_mul_omega0 (Nat.succ_pos c')] at hs
        simpa only [Nat.zero_add, Nat.cast_one, opow_one] using hs
      have hQ0 : RQ h am n Fm ((ω : O) ^ ((0 : ℕ) : O)) := by
        rw [Nat.cast_zero, opow_zero]
        exact (RP.start m i Im bm.2.le clm).toQ
      have hQ1 := RQ.posts m i (l := pre₀'.map .inl) (n := 0) hpre₀'_b hQ0
      have hQ1' : RQ h am n (poF (n + 1) (pre₀'.map .inl) Fm) 1 := by
        have hzp : zp (pre₀'.map .inl) = 0 := zp_map_inl_zero pre₀' h0_pre₀'
        have heq : (ω : O) ^ ((0 + zp (pre₀'.map .inl) : ℕ) : O) = 1 := by
          rw [hzp, Nat.add_zero, Nat.cast_zero, opow_zero]
        rwa [heq] at hQ1
      have hRW0 : RW h am n Fm :=
        RW.of (fun j => (nam j).le) (PW.zq m i Im (PW.alone bm.2.le)) (fun _ => by rw [hhm])
      have hRW1 : RW h am n (poF (n + 1) (pre₀'.map .inl) Fm) :=
        RW.posts_inl m i pre₀' (fun t ht => hpre₀'_b t (List.mem_map.mpr ⟨t, ht, rfl⟩)) hRW0
      have hL_H : RL h am n (limS (poF (n + 1) (pre₀'.map .inl) Fm)) ((ω : O) ^ ((0 + 1 : ℕ) : O)) := by
        have hc := RQ.close m i hRW1 hQ1'
        rw [one_mul] at hc
        simpa only [Nat.zero_add, Nat.cast_one, opow_one] using hc
      have hval := tail_all_eq m i (fun j => (nam j).mono) (fun j hj => ahm j (Nat.lt_succ_of_le hj))
        hL_H hU_H tail' htail'_b
      have hrm : (r.map shift0) = pre₀' ++ 0 :: tail' := by
        rw [hr_eq, List.map_append, List.map_cons, shift0]
      have Bm := Mv.posts (l := (r.map shift0).map .inl) (fun t ht => by
        obtain ⟨t', ht', heq⟩ := List.mem_map.mp ht
        obtain rfl := Sum.inl.inj heq
        rw [hrm] at ht'
        rcases List.mem_append.mp ht' with ht' | ht'
        · exact hpre₀'_b t' (List.mem_map.mpr ⟨t', ht', rfl⟩)
        · rcases List.mem_cons.mp ht' with rfl | ht'
          · exact Nat.zero_le _
          · exact htail'_b t' ht') (Mv.outer Im (Mv.word bm.2 (n + 1)))
      have hmv_m := dnP_mv mwm Bm
      have hpo_m : poF (n + 1) ((r.map shift0).map .inl) Fm =
          poF (n + 1) (tail'.map .inl) (limS (poF (n + 1) (pre₀'.map .inl) Fm)) := by
        rw [hrm, List.map_append, List.map_cons, poF_append, poF]; rfl
      rw [hpo_m, hval] at hmv_m
      refine Eq.mp (congrArg (fun f => Moves f _) (funext fun j => ?_)) hmv_m
      have hlhs : dnP (fun j => (Lm j).1.1.1) (n + 1)
          (poP ((r.map shift0).map .inl) (addQ Im (n + 1) (wordP bm.1.1))) [] j =
          fr (n + 1) Lm bm.1.1 j ++
            poR (opens n Lm j) ((r.map shift0).map .inl) (j + (fr (n + 1) Lm bm.1.1 j).length) := by
        rw [dnP_flat, poP_rows, ← ct_st, fr_flat, opens, List.append_assoc, List.length_append]
        congr 3
        rw [ct_st, stA, addQ, wordP]; exact Nat.add_assoc _ _ _
      rw [hlhs, fr_mergeL n L b hno j, ← poR_mergeL n L j r h1_r]

/-! ## 4. General depth-jump separation and kernel-checked examples -/

private theorem twr_mono {n : ℕ} {x y : O} (h : x ≤ y) : twr n x ≤ twr n y := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact ih (opow_le_opow_right omega0_pos h)

private theorem twr_succ_right (n : ℕ) (x : O) : twr (n + 1) x = (ω : O) ^ twr n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih ((ω : O) ^ x)

private theorem twr_omega_pos : ∀ n : ℕ, 0 < twr n ω
  | 0 => omega0_pos
  | n + 1 => by rw [twr_succ_right]; exact opow_pos _ omega0_pos

private theorem omega0_le_twr : ∀ n : ℕ, (ω : O) ≤ twr n ω
  | 0 => le_rfl
  | n + 1 => by
    rw [twr_succ_right]
    have h1 : (1 : O) ≤ twr n ω := Order.one_le_iff_pos.mpr (twr_omega_pos n)
    calc (ω : O) = (ω : O) ^ (1 : O) := (opow_one _).symm
      _ ≤ (ω : O) ^ twr n ω := opow_le_opow_right omega0_pos h1

private theorem twr_omega_isPrincipal_add : ∀ n : ℕ, Ordinal.IsPrincipal (· + ·) (twr n ω)
  | 0 => by
    rw [twr, show (ω : O) = (ω : O) ^ (1 : O) from (opow_one _).symm]
    exact isPrincipal_add_omega0_opow 1
  | n + 1 => by
    rw [twr_succ_right]
    exact isPrincipal_add_omega0_opow (twr n ω)

private theorem lt_twr_mul_opow_nat (n : ℕ) (x : O) (m : ℕ) (hlt : x < twr (n + 1) ω) :
    x * (ω : O) ^ ((m : ℕ) : O) < twr (n + 1) ω := by
  by_cases hx : x = 0
  · subst hx; rw [zero_mul]; exact twr_omega_pos (n + 1)
  · rw [twr_succ_right] at hlt ⊢
    have hlog : Ordinal.log ω x < twr n ω :=
      (opow_lt_opow_iff_right one_lt_omega0).mp ((Ordinal.opow_log_le_self ω hx).trans_lt hlt)
    have hhi : x < (ω : O) ^ (Ordinal.log ω x + 1) := lt_opow_succ_log_self one_lt_omega0 x
    have h1 : (1 : O) < twr n ω := by rw [← Nat.cast_one]; exact (natCast_lt_omega0 1).trans_le (omega0_le_twr n)
    have hm : ((m : ℕ) : O) < twr n ω := (natCast_lt_omega0 m).trans_le (omega0_le_twr n)
    have hexp : Ordinal.log ω x + 1 + ((m : ℕ) : O) < twr n ω :=
      twr_omega_isPrincipal_add n (twr_omega_isPrincipal_add n hlog h1) hm
    calc x * (ω : O) ^ ((m : ℕ) : O)
        ≤ (ω : O) ^ (Ordinal.log ω x + 1) * (ω : O) ^ ((m : ℕ) : O) := mul_le_mul_left hhi.le _
      _ = (ω : O) ^ (Ordinal.log ω x + 1 + ((m : ℕ) : O)) := (opow_add _ _ _).symm
      _ < (ω : O) ^ twr n ω := (opow_lt_opow_iff_right one_lt_omega0).mpr hexp

private theorem exN_lt_twr : ∀ (n k : ℕ) (l : List ℕ) (y : NONote),
    y.repr < twr (k + 1) ω → (exN n l y).repr < twr (n + k + 1) ω
  | 0, k, l, y, hy => by
    rw [exN, mulN_repr, powN_repr, natN_repr, Nat.zero_add]
    exact lt_twr_mul_opow_nat k y.repr _ hy
  | n + 1, k, l, y, hy => by
    rw [exN]
    have h1 : (powN (mulN y (powN (natN (splitR l).1)))).repr < twr (k + 2) ω := by
      rw [powN_repr, mulN_repr, powN_repr, natN_repr, twr_succ_right]
      exact (opow_lt_opow_iff_right one_lt_omega0).mpr (lt_twr_mul_opow_nat k y.repr _ hy)
    have ih := exN_lt_twr n (k + 1) (splitR l).2 _ h1
    rwa [show n + (k + 1) + 1 = n + 1 + k + 1 by omega] at ih

theorem rowE_lt_twr (n z : ℕ) (r : List ℕ) : (rowOrd n z r).repr < twr (n + 1) ω := by
  rw [rowOrd, addN_repr, natN_repr]
  have hy : (powN (natN (z + 1))).repr < twr 1 ω := by
    rw [powN_repr, natN_repr, twr_succ_right, twr]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 (z + 1))
  have hex := exN_lt_twr n 0 (outS n r).1 _ hy
  rw [Nat.add_zero] at hex
  exact twr_omega_isPrincipal_add (n + 1) hex ((natCast_lt_omega0 _).trans_le (omega0_le_twr (n + 1)))

private theorem twr_le_exN : ∀ (n : ℕ) (l : List ℕ) (y : NONote),
    twr n y.repr ≤ (exN n l y).repr
  | 0, l, y => by
    rw [twr, exN, mulN_repr, powN_repr, natN_repr]
    exact le_mul_of_one_le_right zero_le (Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos))
  | n + 1, l, y => by
    rw [twr, exN]
    refine (twr_mono ?_).trans (twr_le_exN n (splitR l).2 _)
    rw [powN_repr, mulN_repr, powN_repr, natN_repr]
    exact opow_le_opow_right omega0_pos
      (le_mul_of_one_le_right zero_le (Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos)))

theorem twr_le_rowE (n : ℕ) (r : List ℕ) : twr n ω ≤ (rowOrd n 0 r).repr := by
  rw [rowOrd, addN_repr]
  have h1 : (powN (natN (0 + 1))).repr = ω := by
    rw [powN_repr, natN_repr, Nat.zero_add, Nat.cast_one, opow_one]
  calc twr n ω = twr n (powN (natN (0 + 1))).repr := by rw [h1]
    _ ≤ (exN n (outS n r).1 (powN (natN (0 + 1)))).repr := twr_le_exN n _ _
    _ ≤ _ := le_self_add

/-- **Depth-jump separation (all `n : ℕ`)**: every row sequence `r₂` that has a `0` after its first `1`
produces a strictly larger exponent `twoCutE n r₂` than every row sequence `r₁` without a post-`1` `0`
(whether `1 ∈ r₁` or `1 ∉ r₁`). -/
theorem twoCutE_depth_jump (n : ℕ) (r₁ r₂ : List ℕ)
    (h₁ : ∀ pre₁ post, splitFirst 1 r₁ = some (pre₁, post) → 0 ∉ post)
    (h₂ : ∃ pre₁ post, splitFirst 1 r₂ = some (pre₁, post) ∧ 0 ∈ post) :
    (twoCutE n r₁).repr < (twoCutE n r₂).repr := by
  have hlo : (twoCutE n r₁).repr < twr (n + 1) ω := by
    unfold twoCutE
    cases hsp1 : splitFirst 1 r₁ with
    | some p =>
      rcases p with ⟨pre₁, post⟩
      dsimp only
      have h0 : 0 ∉ post := h₁ pre₁ post hsp1
      rw [(splitFirst_none_iff 0 post).mpr h0]
      exact rowE_lt_twr n (pre₁.count 0) (post.map (· - 1))
    | none =>
      dsimp only
      cases hsp0 : splitFirst 0 r₁ with
      | some q => exact rowE_lt_twr n 0 (q.2.map shift0)
      | none => exact rowE_lt_twr n 0 []
  have hhi : twr (n + 1) ω ≤ (twoCutE n r₂).repr := by
    obtain ⟨pre₁, post, hsp1, h0⟩ := h₂
    unfold twoCutE
    rw [hsp1]
    dsimp only
    cases hsp0 : splitFirst 0 post with
    | none => exact absurd h0 ((splitFirst_none_iff 0 post).mp hsp0)
    | some q => exact twr_le_rowE (n + 1) q.2
  exact hlo.trans_le hhi

/-- Concrete kernel-checked phenomena below `ε₀`: non-commutativity, pre-`1` absorption,
degeneracy (`[0] = [1]`, `[0,0] = [0,1]`), and strictly increasing alternating chains. -/
theorem twoCutE_eq_0_1 : twoCutE 0 [0] = twoCutE 0 [1] := by decide +kernel
theorem twoCutE_eq_00_01 : twoCutE 0 [0, 0] = twoCutE 0 [0, 1] := by decide +kernel
theorem twoCutE_noncomm_n0 : NONote.cmp (twoCutE 0 [0, 1]) (twoCutE 0 [1, 0]) = .lt := by decide +kernel
theorem twoCutE_noncomm_n1 : NONote.cmp (twoCutE 1 [0, 1]) (twoCutE 1 [1, 0]) = .lt := by decide +kernel
theorem twoCutE_absorb_010 : twoCutE 0 [0, 1, 0] = twoCutE 0 [1, 0] := by decide +kernel
theorem twoCutE_absorb_0010 : twoCutE 0 [0, 0, 1, 0] = twoCutE 0 [1, 0] := by decide +kernel
theorem twoCutE_alt_strict : NONote.cmp (twoCutE 0 [0, 1, 0]) (twoCutE 0 [1, 0, 1, 0]) = .lt := by decide +kernel

theorem twoCutE_chain_n0 :
    (([[0], [0, 2], [0, 1], [0, 1, 2], [0, 0, 1], [1, 0], [1, 0, 2],
       [1, 0, 1], [1, 0, 1, 0], [1, 0, 0, 1], [1, 0, 0, 0]] : List (List ℕ)).map
      (twoCutE 0)).Pairwise (fun x y => NONote.cmp x y = .lt) := by decide +kernel

theorem twoCutE_chain_n1 :
    (([[0], [0, 3], [0, 2], [0, 1], [0, 0, 1], [1, 0], [1, 0, 3],
       [1, 0, 2], [1, 0, 1], [1, 0, 1, 0]] : List (List ℕ)).map
      (twoCutE 1)).Pairwise (fun x y => NONote.cmp x y = .lt) := by decide +kernel

/-! ## 5. Block rank lift and exact order comparison -/

/-- **Block rank lift**: given a described base `B`, step `s`, and a two-cut word `fr (n+2) L b.1.1`
passing `β > 0` at `(fnS k, D.rank)`, every mixed/alternating row list `r` (`0 ∈ r ∨ 1 ∈ r`,
targets `≤ n+2`) yields exact `Block` rank `fnS k (offset (fnS k) D.rank + β * ω^(twoCutE n r).repr)`. -/
theorem twoCuts_rank {B : Tr} {s : Sp} {D : Desc} {k : SKey} {β : O}
    (hB : B.desc = some D) (hk : s.key = some k)
    (n : ℕ) (L : ℕ → Lvl) (b : Mw)
    (cl : ∀ i, i < n + 1 → none ∈ (L i).2)
    (hno : none ∉ (L (n + 1)).2)
    (hpass : Pass (fnS k) D.rank (fr (n + 2) L b.1.1) β) (hβ : 0 < β)
    (r : List ℕ) (hr : ∀ t ∈ r, t ≤ n + 2) (h01 : 0 ∈ r ∨ 1 ∈ r) :
    Block (B.rows ++ (fr (n + 2) L b.1.1 (slot B.rows) ++
      poR (opens (n + 1) L (slot B.rows)) (r.map .inl)
        (slot B.rows + (fr (n + 2) L b.1.1 (slot B.rows)).length)))
      (fnS k (offset (fnS k) D.rank + β * (ω : O) ^ (twoCutE n r).repr)) := by
  have R := Tr.reads B hB
  obtain ⟨_, jl⟩ := s.jumps hk
  obtain ⟨h, mS, all⟩ := Moves.twoCuts n L b cl hno
  have mV := all r hr h01
  have E0 := twoCutE_ne n r
  have x := pow_exact jl D.rank_eps mV mS hpass hβ E0 (LogicUnity.CrossRepo.RoadCrossRoot.Calc.cutOf_spec (twoCutE n r)).1
  have y := x R.block R.len (.start jl D.rank_eps)
  rw [zero_add] at y
  have om : ω ≤ β * (ω : O) ^ (twoCutE n r).repr := by
    have a : (ω : O) ≤ (ω : O) ^ (twoCutE n r).repr := by
      have t := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr E0))
      rwa [opow_one] at t
    exact a.trans (le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.mpr hβ))
  have q : tailF (fnS k) D.rank (β * (ω : O) ^ (twoCutE n r).repr) =
      fnS k (offset (fnS k) D.rank + β * (ω : O) ^ (twoCutE n r).repr) :=
    LogicUnity.CrossRepo.RoadCrossRoot.Calc.pre_absorb _ _ (Ordinal.one_add_of_omega0_le om)
  rw [← q]
  exact y

/-- **Exact order comparison**: over the same base, step, and positive word amount `β`, the ranks of
`twoCuts_rank` are ordered exactly as `NONote.cmp (twoCutE n r₁) (twoCutE n r₂) = .lt`. -/
theorem twoCuts_lt_iff {s : Sp} {D : Desc} {k : SKey} {β : O}
    (hk : s.key = some k) (hβ : 0 < β) (n : ℕ) (r₁ r₂ : List ℕ) :
    fnS k (offset (fnS k) D.rank + β * (ω : O) ^ (twoCutE n r₁).repr) <
      fnS k (offset (fnS k) D.rank + β * (ω : O) ^ (twoCutE n r₂).repr) ↔
      NONote.cmp (twoCutE n r₁) (twoCutE n r₂) = .lt := by
  rw [(s.jumps hk).2.normal.strictMono.lt_iff_lt, add_lt_add_iff_left,
    mul_lt_mul_iff_right₀ hβ, opow_lt_opow_iff_right one_lt_omega0]
  have q := NONote.cmp_compares (twoCutE n r₁) (twoCutE n r₂)
  cases e : NONote.cmp (twoCutE n r₁) (twoCutE n r₂) with
  | lt => rw [e] at q; exact ⟨fun _ => rfl, fun _ => q⟩
  | eq =>
    rw [e] at q
    have q : twoCutE n r₁ = twoCutE n r₂ := q
    exact ⟨fun h => absurd h (by rw [q]; exact lt_irrefl _), fun h => by cases h⟩
  | gt =>
    rw [e] at q
    have q : twoCutE n r₂ < twoCutE n r₁ := q
    exact ⟨fun h => absurd (h.trans (show (twoCutE n r₂).repr < (twoCutE n r₁).repr from q)) (lt_irrefl _),
      fun h => by cases h⟩

#print axioms Moves.twoCuts
#print axioms twoCutE_depth_jump
#print axioms twoCuts_rank
#print axioms twoCuts_lt_iff
#print axioms twoCutE_chain_n0
#print axioms twoCutE_chain_n1

end LogicUnity.CrossRepo.GeminiCrossRootTwoCuts
