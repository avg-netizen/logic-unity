import LogicUnity.CrossRepo.RoadFootTwoAll

/-!
# Two points of reach are enough: the statement for words

A general system on words of natural numbers, changed at the end only. **Everything needed to read the statement is in the first section**;
no other module has to be read for it.

A word `w` is a list of numbers. The *parent* of a letter is the last smaller letter before it, the *jump* of a letter is its distance
to the parent. `call m k w`, for a word that begins with 0:

* A last letter 0 is taken away.
* Otherwise let `a` be the last letter and `j` its jump. Go from `a` to its parent. From there go on to the next parent as long as the
  letter where one stands has a jump of at least `j`; this at most `m j` times (`none`: no limit; for `j = 1` one stays at the parent
  of `a`). Let `c` be the letter reached and `t` the part of the word from `c` on, without `a`. Then `t a` is replaced by the `k + 1`
  copies `t, t + d, t + 2d, …`, where `d = a - 1 - c`. So the copy after `t` begins with `a - 1` in the place of `a`.

**Theorem** (`same_rank`): if all limits `m j`, `m' j` are 0, or at least 2, or none, and 0 for the same jumps, then the word 0 N has
the same rank for `m` and `m'`. In particular (`two_is_enough`) every system of limits from 2 on gives the rank that 0 N has without
any limit.
-/

namespace LogicUnity.CrossRepo.RoadFootWords
/-! ## The system -/
/-- `r` is a beginning of a word, read backwards. What is left of it from the last letter smaller than `a` on. -/
def below (a : ℕ) (r : List ℕ) : List ℕ := r.dropWhile fun x => a ≤ x
/-- From the last letter of a beginning (read backwards) at most `n` times on to the parent, over letters with a jump of at least `j`. -/
def climb (j : ℕ) : ℕ → List ℕ → List ℕ
  | n + 1, c :: r => match below c r with
    | p :: r' => if j ≤ c - p then climb j n (p :: r') else c :: r
    | [] => c :: r
  | _, r => r
/-- `t, t + d, t + 2d, …`, `n` times. -/
def copies (t : List ℕ) (d : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => t ++ (copies t d n).map (· + d)
def call (m : ℕ → Option ℕ) (k : ℕ) (w : List ℕ) : List ℕ :=
  match w.reverse with
  | [] => []
  | a :: r => match below a r with
    | [] => r.reverse
    | p :: r' =>
      let j := a - p
      let s := climb j (if j = 1 then 0 else (m j).getD w.length) (p :: r')
      s.tail.reverse ++ copies (r.take (r.length + 1 - s.length)).reverse (a - 1 - s.headD 0) (k + 1)
/-- `v` is a call of `w`. -/
def Called (m : ℕ → Option ℕ) (v w : List ℕ) : Prop := w ≠ [] ∧ ∃ k, v = call m k w

example : call (fun _ => none) 2 [0, 2, 0] = [0, 2] := by decide
example : call (fun _ => none) 2 [0, 2, 3] = [0, 2, 2, 2] := by decide
example : call (fun _ => none) 1 [0, 2, 4, 6] = [0, 2, 4, 5, 7, 9] := by decide
example : call (fun _ => some 1) 1 [0, 2, 4, 6] = [0, 2, 4, 5, 7] := by decide
example : call (fun _ => some 0) 1 [0, 2, 4, 6] = [0, 2, 4, 5] := by decide
example : call (fun _ => some 0) 2 [0, 3] = [0, 2, 4] := by decide

/-! ## Translation to forests -/
open Relation RoadFootReachMono RoadFootReachMono.F RoadFootTwoAll
/-- The word of a forest whose points stand on a point with the letter `b - 1`. -/
def wd (b : ℕ) : F → List ℕ | nil => [] | pt S k X => wd b S ++ (b + k) :: wd (b + k + 1) X
def hi (k : ℕ) : F → Prop | nil => True | pt _ l _ => k ≤ l
/-- In each row the kinds do not rise: these are the forests that come from words. -/
def NI : F → Prop | nil => True | pt S k X => NI S ∧ hi k S ∧ NI X
/-- The points of the lowest row have kind 0: the word begins with 0. -/
def Z : F → Prop | nil => True | pt S k _ => k = 0 ∧ Z S
def NC (C : Ctx) : Prop := ∀ f ∈ C, NI f.1 ∧ hi f.2 f.1
theorem ni_plug {C X} : NI (plug C X) ↔ NC C ∧ NI X := by
  induction C generalizing X with
  | nil => simp [NC, plug]
  | cons f C ih =>
    obtain ⟨P, k⟩ := f
    simp only [plug, ih, NI, NC, List.mem_cons, forall_eq_or_imp]
    tauto
theorem z_plug (C P k X) : Z (plug (C ++ [(P, k)]) X) ↔ k = 0 ∧ Z P := by rw [plug_app]; rfl
theorem z_swap {C X Y} (h : C ≠ []) (z : Z (plug C X)) : Z (plug C Y) := by
  rcases List.eq_nil_or_concat C with rfl | ⟨C, ⟨P, k⟩, rfl⟩
  · exact absurd rfl h
  · rw [List.concat_eq_append, z_plug] at z ⊢; exact z
theorem wd_ge (X b k) (h : NI X) (h' : hi k X) : ∀ x ∈ wd b X, b + k ≤ x := by
  induction X generalizing b k with
  | nil => intro x hx; simp [wd] at hx
  | pt S l X i j =>
    intro x hx
    simp only [wd, List.mem_append, List.mem_cons] at hx
    change k ≤ l at h'
    rcases hx with hx | rfl | hx
    · have := i b l h.1 h.2.1 x hx; omega
    · omega
    · have := j (b + l + 1) 0 h.2.2 (by cases X <;> simp [hi]) x hx; omega
theorem wd_shift (X b d) : wd (b + d) X = (wd b X).map (· + d) := by
  induction X generalizing b with
  | nil => rfl
  | pt S k X i j =>
    simp only [wd, List.map_append, List.map_cons, i, ← j]
    congr 2
    · omega
    · congr 1; omega
def bs (b : ℕ) : Ctx → ℕ | [] => b | (_, k) :: C => bs b C + k + 1
def pre (b : ℕ) : Ctx → List ℕ | [] => [] | (P, k) :: C => pre b C ++ (wd (bs b C) P ++ [bs b C + k])
theorem wd_plug (b C X) : wd b (plug C X) = pre b C ++ wd (bs b C) X := by
  induction C generalizing X with
  | nil => rfl
  | cons f C ih => obtain ⟨P, k⟩ := f; simp [plug, ih, wd, pre, bs]
theorem bs_app (b A B) : bs b (A ++ B) = bs (bs b B) A := by
  induction A with
  | nil => rfl
  | cons f A ih => obtain ⟨P, k⟩ := f; simp [bs, ih]
theorem pre_app (b A B) : pre b (A ++ B) = pre b B ++ pre (bs b B) A := by
  induction A with
  | nil => simp [pre]
  | cons f A ih => obtain ⟨P, k⟩ := f; simp [pre, ih, bs_app]
theorem bs_shift (b d A) : bs (b + d) A = bs b A + d := by
  induction A with
  | nil => rfl
  | cons f A ih => obtain ⟨P, k⟩ := f; simp only [bs, ih]; omega
theorem pre_shift (b d A) : pre (b + d) A = (pre b A).map (· + d) := by
  induction A with
  | nil => rfl
  | cons f A ih =>
    obtain ⟨P, k⟩ := f
    simp only [pre, ih, bs_shift, wd_shift, List.map_append, List.map_cons, List.map_nil]
    congr 3; omega
theorem len_pre (b A) : A.length ≤ (pre b A).length := by
  induction A with
  | nil => simp
  | cons f A ih => obtain ⟨P, k⟩ := f; simp [pre]; omega

theorem below_skip {a : ℕ} {s : List ℕ} (h : ∀ x ∈ s, a ≤ x) (r : List ℕ) : below a (s ++ r) = below a r :=
  List.dropWhile_append_of_pos (by simpa using h)
theorem below_stop {a p : ℕ} (h : p < a) (r : List ℕ) : below a (p :: r) = p :: r :=
  List.dropWhile_cons_of_neg (by simpa using h)
/-- The beginning up to a point, read backwards. -/
theorem rev_pre (b P k C) : (pre b ((P, k) :: C)).reverse = (bs b C + k) :: ((wd (bs b C) P).reverse ++ (pre b C).reverse) := by
  simp [pre]
theorem below_pre {b C S i} (h : NI S) (h' : hi i S) (r : List ℕ) (hr : r = [] ∨ ∃ p r', r = p :: r' ∧ p < bs b C + i) :
    below (bs b C + i) ((wd (bs b C) S).reverse ++ r) = r := by
  rw [below_skip fun x hx => wd_ge S _ _ h h' x (by simpa using hx)]
  rcases hr with rfl | ⟨p, r', rfl, hp⟩
  · rfl
  · exact below_stop hp _
theorem climb_pre {b j : ℕ} (hj : 0 < j) {P0 k0 B} : ∀ (A : Ctx) n, NC (A ++ (P0, k0) :: B) → (∀ f ∈ A, j ≤ f.2 + 1) → A.length ≤ n →
    (n = A.length ∨ k0 + 1 < j) → climb j n (pre b (A ++ (P0, k0) :: B)).reverse = (pre b ((P0, k0) :: B)).reverse := by
  have next : ∀ (P : F) (k : ℕ) (C : Ctx), NI P → hi k P → below (bs b C + k) ((wd (bs b C) P).reverse ++ (pre b C).reverse) = (pre b C).reverse :=
    fun P k C h h' => below_pre h h' _ (by
      cases C with
      | nil => exact .inl rfl
      | cons f C => obtain ⟨Q, l⟩ := f; exact .inr ⟨_, _, rev_pre .., by simp only [bs]; omega⟩)
  intro A
  induction A with
  | nil =>
    intro n h _ _ hs
    rw [List.nil_append, rev_pre]
    cases n with
    | zero => rfl
    | succ n =>
      have hs : k0 + 1 < j := by rcases hs with hs | hs; · simp at hs
                                 · exact hs
      have h0 := h (P0, k0) (by simp)
      rw [climb, next _ _ _ h0.1 h0.2]
      cases B with
      | nil => rfl
      | cons f B =>
        obtain ⟨Q, l⟩ := f
        rw [rev_pre]
        exact if_neg (by simp only [bs]; omega)
  | cons f A ih =>
    obtain ⟨P, k⟩ := f
    intro n h hA hn hs
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    have h0 := h (P, k) (by simp)
    have hk := hA (P, k) (by simp)
    have ih' := ih n (fun f hf => h f (by simp at hf ⊢; tauto)) (fun f hf => hA f (by simp [hf])) (by simpa using hn) (by simpa using hs)
    rw [List.cons_append, rev_pre, climb, next _ _ _ h0.1 h0.2]
    obtain ⟨Q, l, C, hC⟩ : ∃ Q l C, A ++ (P0, k0) :: B = (Q, l) :: C := by
      cases A with
      | nil => exact ⟨_, _, _, rfl⟩
      | cons g A => exact ⟨g.1, g.2, _, rfl⟩
    rw [hC] at ih' ⊢
    rw [rev_pre] at ih' ⊢
    refine (if_pos ?_).trans ih'
    simp only [bs] at hk ⊢; omega

theorem copies_zero (t n) : copies t 0 (n + 1) = copies t 0 n ++ t := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change t ++ (copies t 0 (n + 1)).map (· + 0) = (t ++ (copies t 0 n).map (· + 0)) ++ t
    rw [ih]; simp
theorem rep_wd (b P j S k) : wd b (rep P j S k) = wd b P ++ copies ((b + j) :: wd (b + j + 1) S) 0 (k + 1) := by
  induction k with
  | zero => simp [rep, wd, copies]
  | succ k ih => rw [rep, wd, ih, copies_zero _ (k + 1), List.append_assoc]
theorem it_wd (b S i A c) (hc : b = c + 1) (k) : c :: (pre b A ++ wd (bs b A) (it S i A k)) =
    copies (c :: (pre b A ++ wd (bs b A) S)) (bs b A + i - c) (k + 1) := by
  subst hc
  have h0 : ∀ A : Ctx, c + 1 ≤ bs (c + 1) A := fun A => by
    induction A with
    | nil => exact le_rfl
    | cons f A ih => obtain ⟨P, k⟩ := f; simp only [bs]; omega
  have h := h0 A
  induction k with
  | zero => simp [it, copies]
  | succ k ih =>
    rw [copies, ← ih, it, wd, wd_plug]
    have e : bs (c + 1) A + i + 1 = c + 1 + (bs (c + 1) A + i - c) := by omega
    generalize hd : bs (c + 1) A + i - c = d at e
    rw [e, pre_shift (c + 1) d, bs_shift (c + 1) d, wd_shift _ _ d]
    simp only [List.map_cons, List.map_append, List.cons_append, List.append_assoc]
    congr 4; omega

/-! ## Calls of words and of forests -/
def bound (m : ℕ → Option ℕ) : ℕ → ℕ∞ | 0 => 0 | i + 1 => (m (i + 2)).elim ⊤ (fun n => n)
variable {m : ℕ → Option ℕ}
theorem call_word {b : ℕ} {C : Ctx} {S i} {P0 k0 B} {A : Ctx} (hC : C = A ++ (P0, k0) :: B) (h : NC C) (hS : NI S) (hi' : hi i S) (k)
    (hA : climb (i + 1) (if i + 1 = 1 then 0 else (m (i + 1)).getD (wd b (plug C (pt S i nil))).length) (pre b C).reverse =
      (pre b ((P0, k0) :: B)).reverse) :
    call m k (wd b (plug C (pt S i nil))) = pre b B ++ (wd (bs b B) P0 ++
      copies ((bs b B + k0) :: (pre (bs b B + k0 + 1) A ++ wd (bs b C) S)) (bs b C + i - 1 - (bs b B + k0)) (k + 1)) := by
  have hw : (wd b (plug C (pt S i nil))).reverse = (bs b C + i) :: ((wd (bs b C) S).reverse ++ (pre b C).reverse) := by
    simp [wd_plug, wd]
  obtain ⟨Q, l, D, hD⟩ : ∃ Q l D, C = (Q, l) :: D := by
    subst hC
    cases A with
    | nil => exact ⟨_, _, _, rfl⟩
    | cons g A => exact ⟨g.1, g.2, _, rfl⟩
  have hb : below (bs b C + i) ((wd (bs b C) S).reverse ++ (pre b C).reverse) = (pre b C).reverse :=
    below_pre hS hi' _ (.inr ⟨bs b D + l, _, by rw [hD, rev_pre], by simp only [hD, bs]; omega⟩)
  have hj : bs b C + i - (bs b D + l) = i + 1 := by simp only [hD, bs]; omega
  have hp : (pre b C).reverse = (bs b D + l) :: ((wd (bs b D) Q).reverse ++ (pre b D).reverse) := by rw [hD, rev_pre]
  unfold call
  rw [hw]
  simp only
  rw [hb, hp]
  simp only
  rw [hj, ← hp, hA, rev_pre]
  simp only [List.tail_cons, List.reverse_append, List.reverse_reverse, List.headD_cons, List.append_assoc]
  congr 3
  have e : pre b C ++ wd (bs b C) S = (pre b B ++ wd (bs b B) P0) ++ ((bs b B + k0) :: (pre (bs b B + k0 + 1) A ++ wd (bs b C) S)) := by
    rw [hC, pre_app]; simp [pre, bs]
  have e' : (wd (bs b C) S).reverse ++ (pre b C).reverse =
      ((bs b B + k0) :: (pre (bs b B + k0 + 1) A ++ wd (bs b C) S)).reverse ++ (pre b B ++ wd (bs b B) P0).reverse := by
    rw [← List.reverse_append, e, List.reverse_append]
  rw [e', List.take_left' (by simp; omega), List.reverse_reverse]

theorem call_top (S k) : call m k (wd 0 (pt S 0 nil)) = wd 0 S := by
  have : (wd 0 (pt S 0 nil)).reverse = 0 :: (wd 0 S).reverse := by simp [wd]
  unfold call
  rw [this]
  have h : below 0 (wd 0 S).reverse = [] := by
    have := below_skip (a := 0) (s := (wd 0 S).reverse) (by simp) []
    simpa [below] using this
  simp only [h, List.reverse_reverse]
theorem call_zero {P j B S} (h : NC ((P, j) :: B)) (hS : NI S) (k) :
    call m k (wd 0 (plug ((P, j) :: B) (pt S 0 nil))) = wd 0 (plug B (rep P j S k)) := by
  rw [call_word (m := m) (C := (P, j) :: B) (A := []) rfl h hS (by cases S <;> simp [hi]) k (by simp [climb]), wd_plug, rep_wd]
  simp only [bs, pre, List.nil_append]
  congr 4; omega
theorem call_go {A B S i} (h : NC (A ++ B)) (hS : NI S) (hi' : hi (i + 1) S) (hz : Z (plug (A ++ B) (pt S (i + 1) nil)))
    (hb : Bd (bound m) (i + 1) A B) (k) :
    call m k (wd 0 (plug (A ++ B) (pt S (i + 1) nil))) = wd 0 (plug (A ++ B) (it S i A k)) := by
  obtain ⟨P0, k0, B, rfl⟩ : ∃ P0 k0 B', B = (P0, k0) :: B' := by
    cases B with
    | cons f B => exact ⟨f.1, f.2, B, rfl⟩
    | nil =>
      exfalso
      rw [List.append_nil] at hz
      rcases List.eq_nil_or_concat A with rfl | ⟨A, ⟨P, l⟩, rfl⟩
      · exact absurd hz.1 (by simp)
      · rw [List.concat_eq_append, z_plug] at hz
        have := hb.1 (P, l) (by simp)
        simp only at this; omega
  have hl : A.length ≤ (wd 0 (plug (A ++ (P0, k0) :: B) (pt S (i + 1) nil))).length := by
    rw [wd_plug, List.length_append]
    have := len_pre 0 (A ++ (P0, k0) :: B)
    rw [List.length_append] at this; omega
  rw [call_word (A := A) (hC := rfl) h hS hi' k ?_, wd_plug, pre_app, bs_app]
  · have := it_wd (bs 0 B + k0 + 1) S i A (bs 0 B + k0) rfl k
    simp only [bs, pre, List.append_assoc]
    congr 2
    rw [List.cons_append, List.nil_append, this]; rfl
  · rw [if_neg (by omega)]
    refine climb_pre (by omega) A _ h (fun f hf => by have := hb.1 f hf; omega) ?_ ?_
    · have h2 := hb.2.1
      change _ ≤ (m (i + 2)).elim ⊤ _ at h2
      change _ ≤ (m (i + 2)).getD _
      cases hm : m (i + 2) with
      | none => exact hl
      | some n => rw [hm] at h2; exact Nat.cast_le.1 (show ((A.length : ℕ) : ℕ∞) ≤ (n : ℕ∞) from h2)
    · by_cases q : i + 1 ≤ k0
      · left
        have h3 := hb.2.2 _ _ rfl q
        change _ = (m (i + 2)).elim ⊤ _ at h3
        change (m (i + 2)).getD _ = _
        cases hm : m (i + 2) with
        | none => rw [hm] at h3; exact absurd h3 (ENat.coe_ne_top _)
        | some n => rw [hm] at h3; exact (Nat.cast_injective (R := ℕ∞) h3).symm
      · right; omega

theorem last (X : F) : X = nil ∨ ∃ C S i, X = plug C (pt S i nil) := by
  induction X with
  | nil => exact .inl rfl
  | pt S k X _ ih =>
    rcases ih with rfl | ⟨C, S', i, rfl⟩
    · exact .inr ⟨[], S, k, rfl⟩
    · exact .inr ⟨C ++ [(S, k)], S', i, by rw [plug_app]; rfl⟩
theorem wd_nil {b X} : wd b X = [] ↔ X = nil := by cases X <;> simp [wd]
theorem step_good {X Y} (hn : NI X) (hz : Z X) (h : Step (Bd (bound m)) X Y) : NI Y ∧ Z Y ∧ ∃ k, wd 0 Y = call m k (wd 0 X) := by
  cases h with
  | top => exact ⟨hn.1, hz.2, 0, (call_top _ _).symm⟩
  | zero P j B S k =>
    obtain ⟨c, h⟩ := ni_plug.1 hn
    have cP := c (P, j) (by simp)
    refine ⟨ni_plug.2 ⟨fun f hf => c f (by simp [hf]), ?_⟩, ?_, k, (call_zero c h.1 k).symm⟩
    · induction k with
      | zero => exact ⟨cP.1, cP.2, h.1⟩
      | succ k ih => exact ⟨ih, by cases k <;> exact le_rfl, h.1⟩
    · cases B with
      | nil =>
        have : j = 0 ∧ Z P := hz
        change Z (rep P j S k)
        induction k with
        | zero => exact this
        | succ k ih => exact ⟨this.1, ih⟩
      | cons f B => exact z_swap (C := f :: B) (by simp) hz
  | go A B S i k hb =>
    obtain ⟨c, h⟩ := ni_plug.1 hn
    have hs : hi i S := by
      have := h.2.1
      cases S with
      | nil => trivial
      | pt S l X => exact (Nat.le_succ i).trans this
    refine ⟨ni_plug.2 ⟨c, ?_⟩, ?_, k, (call_go c h.1 h.2.1 hz hb k).symm⟩
    · induction k with
      | zero => exact h.1
      | succ k ih => exact ⟨h.1, hs, ni_plug.2 ⟨fun f hf => c f (by simp [hf]), ih⟩⟩
    · refine z_swap ?_ hz
      intro e; rw [e] at hz; exact absurd hz.1 (by simp)
theorem call_good {X} (hn : NI X) (hz : Z X) (hX : X ≠ nil) (k) : ∃ Y, Step (Bd (bound m)) X Y ∧ call m k (wd 0 X) = wd 0 Y := by
  obtain rfl | ⟨C, S, i, rfl⟩ := last X
  · exact absurd rfl hX
  obtain ⟨c, h⟩ := ni_plug.1 hn
  cases i with
  | zero =>
    cases C with
    | nil => exact ⟨S, .top S, call_top _ _⟩
    | cons f B => exact ⟨_, .zero f.1 f.2 B S k, call_zero c h.1 k⟩
  | succ i =>
    obtain ⟨A, B, rfl, hb⟩ := RoadFootReachCount.ex_bd (bound m) (i + 1) C
    exact ⟨_, .go A B S i k hb, call_go c h.1 h.2.1 hz hb k⟩

theorem le_of_sim {α β : Type} {r : α → α → Prop} {r' : β → β → Prop} (E : α → β → Prop)
    (H : ∀ w v w', r v w → E w w' → ∃ v', TransGen (fun a b => r' b a) w' v' ∧ E v v') {w w'} (e : E w w') (h' : Acc r' w') :
    ∃ h : Acc r w, h.rank ≤ h'.rank := by
  have down : ∀ {x y} (h : Acc r' x), TransGen (fun a b => r' b a) x y → ∃ h' : Acc r' y, h'.rank < h.rank := by
    intro x y h t
    induction t with
    | single t => exact ⟨h.inv t, Acc.rank_lt_of_rel h t⟩
    | tail _ t ih => obtain ⟨h', l⟩ := ih; exact ⟨h'.inv t, (Acc.rank_lt_of_rel h' t).trans l⟩
  induction o : h'.rank using WellFoundedLT.induction generalizing w w' with
  | _ o ih =>
    subst o
    have st : ∀ v, r v w → ∃ h : Acc r v, h.rank < h'.rank := fun v s => by
      obtain ⟨v', t, e'⟩ := H _ _ _ s e
      obtain ⟨a, l⟩ := down h' t
      obtain ⟨b, l'⟩ := ih _ l e' a rfl
      exact ⟨b, l'.trans_lt l⟩
    refine ⟨⟨_, fun v s => (st v s).1⟩, ?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (st v s).2
/-- The word `w` is that of the forest `X`. -/
def Same (w : List ℕ) (X : F) : Prop := w = wd 0 X ∧ NI X ∧ Z X
theorem to_forest {w X} (e : Same w X) (h : Acc (Dn (Bd (bound m))) X) : ∃ a : Acc (Called m) w, a.rank ≤ h.rank := by
  refine le_of_sim Same (fun w v X s e => ?_) e h
  obtain ⟨rfl, hn, hz⟩ := e
  obtain ⟨h0, k, rfl⟩ := s
  obtain ⟨Y, s, e⟩ := call_good (m := m) hn hz (fun q => h0 (wd_nil.2 q)) k
  obtain ⟨n, z, _⟩ := step_good hn hz s
  exact ⟨Y, .single s, e, n, z⟩
theorem step_ne {X Y} (s : Step (Bd (bound m)) X Y) : X ≠ nil := by
  intro e
  cases s with
  | top => cases e
  | zero => have := congrArg RoadFootTwoEnough.dl e; rw [RoadFootTwoEnough.dl_plug] at this; simp [RoadFootTwoEnough.dl] at this
  | go => have := congrArg RoadFootTwoEnough.dl e; rw [RoadFootTwoEnough.dl_plug] at this; simp [RoadFootTwoEnough.dl] at this
theorem to_word {w X} (e : Same w X) (h : Acc (Called m) w) : ∃ a : Acc (Dn (Bd (bound m))) X, a.rank ≤ h.rank := by
  refine le_of_sim (fun X w => Same w X) (fun X Y w s e => ?_) e h
  obtain ⟨rfl, hn, hz⟩ := e
  obtain ⟨n, z, k, e⟩ := step_good hn hz s
  exact ⟨_, .single ⟨fun q => step_ne s (wd_nil.1 q), k, rfl⟩, e.symm, n, z⟩

/-! ## The theorems -/
theorem same_start (n) : Same [0, n + 2] (start n) := by
  refine ⟨?_, ⟨trivial, trivial, trivial, trivial, trivial⟩, rfl, trivial⟩
  simp [start, wd]; omega
/-- From 0 N, N ≥ 2, all runs end, whatever the limits. -/
theorem ends (m : ℕ → Option ℕ) {N} (hN : 2 ≤ N) : Acc (Called m) [0, N] := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  exact (to_forest (same_start n) (RoadFootReachEnds.ends_bd _ _)).1
theorem rank_start (m : ℕ → Option ℕ) (n) (a : Acc (Called m) [0, n + 2]) :
    a.rank = (RoadFootReachEnds.ends_bd (bound m) (start n)).rank :=
  le_antisymm (to_forest (same_start n) (RoadFootReachEnds.ends_bd _ _)).2 (to_word (same_start n) a).2
/-- **Limits from 2 on do not matter.** Let all limits `m j`, `m' j` be 0, or at least 2, or none, and 0 for the same jumps `j`.
Then 0 N has the same rank in both systems. -/
theorem same_rank {m m' : ℕ → Option ℕ} (h : ∀ j b, m j = some b → b = 0 ∨ 2 ≤ b) (h' : ∀ j b, m' j = some b → b = 0 ∨ 2 ≤ b)
    (e : ∀ j, m j = some 0 ↔ m' j = some 0) {N} (hN : 2 ≤ N) : (ends m hN).rank = (ends m' hN).rank := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have b0 : ∀ m : ℕ → Option ℕ, ∀ i, bound m (i + 1) = 0 ↔ m (i + 2) = some 0 := fun m i => by
    change (m (i + 2)).elim ⊤ _ = 0 ↔ _
    cases m (i + 2) <;> simp
  have b2 : ∀ m : ℕ → Option ℕ, (∀ j b, m j = some b → b = 0 ∨ 2 ≤ b) → ∀ i, bound m i = 0 ∨ 2 ≤ bound m i := fun m h i => by
    cases i with
    | zero => exact .inl rfl
    | succ i =>
      change (m (i + 2)).elim ⊤ _ = 0 ∨ 2 ≤ (m (i + 2)).elim ⊤ _
      cases hm : m (i + 2) with
      | none => exact .inr le_top
      | some b => rcases h _ _ hm with rfl | h; exacts [.inl rfl, .inr (show ((2 : ℕ) : ℕ∞) ≤ (b : ℕ∞) from Nat.cast_le.2 h)]
  rw [rank_start, rank_start]
  refine start_same (b2 m h) (b2 m' h') (fun i => ?_) n
  cases i with
  | zero => exact Iff.rfl
  | succ i => rw [b0, b0]; exact e _
/-- **Two points of reach are enough.** If every limit is at least 2, then 0 N has the rank that it has without any limit. -/
theorem two_is_enough {m : ℕ → Option ℕ} (h : ∀ j b, m j = some b → 2 ≤ b) {N} (hN : 2 ≤ N) :
    (ends m hN).rank = (ends (fun _ => none) hN).rank :=
  same_rank (fun j b e => .inr (h j b e)) (fun j b e => by cases e) (fun j => by
    constructor <;> intro e
    · exact absurd (h j 0 e) (by omega)
    · cases e) hN
end LogicUnity.CrossRepo.RoadFootWords
