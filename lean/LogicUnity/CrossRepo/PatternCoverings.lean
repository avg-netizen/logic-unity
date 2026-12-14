import LogicUnity.CrossRepo.RawBLPWellFormed

/-!
# LogicUnity.CrossRepo.PatternCoverings

Coverings between Qi's basic Laver patterns and Qi's rank (I-1 component 5; draft note
`tracks/A-reflection-algebra/notes/drafts/I1-WQO-COVERINGS-draft.md`, script
`tracks/A-reflection-algebra/code/i1_wqo_coverings.py`).

A pattern of length `n` has names `0 … n+1`; row `(s, l)` stands for an embedding with
critical name `s[0]` and arrows `s[k] ↦ s[k+l]` (Qi's basic Laver systems, clause 2).

* `Covers P Q` — the **realization covering**: a strictly increasing map of names fixing
  `0, 1, 2`, under which every row of `P` lands inside some row of `Q` (same critical name,
  every arrow kept).  It is the analogue of Wilken's coverings (`≤₀`-increasing injections
  that maintain `≤ᵢ` forward): composing with a realization of `Q` realizes `P`.
  `covers_refl`, `covers_trans`.
* `covers_antichain` — the valid patterns `A n` (forest patterns of `n` bare roots followed
  by a root with one child; `valid_A`, all of rank `ω`: `rank_A`) are pairwise
  incomparable.  So `Covers` is **not a well-quasi-order** on valid patterns.
* `covers_not_rank_monotone` — valid `P₁` of rank `1` covers into valid `Q₁` of rank `0`:
  Qi's rank is **not monotone** under realization coverings.
* `Emb`, `rank_mono_emb` — on forest patterns, the ordered homeomorphic (Kruskal-type)
  embedding of the underlying forests is rank-monotone: `x ⊴ y → rank (pat x) ≤ rank (pat y)`.
-/

namespace LogicUnity.CrossRepo.PatternCoverings

open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.RawOrderedCopy

/-! ### Realization coverings -/

/-- The critical name of a row. -/
def crit (r : Row × ℕ) : ℕ := r.1.headD 0

/-- `x ↦ y` is an arrow of the row: `x = s[k]`, `y = s[k+l]`. -/
def Arrow (r : Row × ℕ) (x y : ℕ) : Prop :=
  ∃ k, k + r.2 < r.1.length ∧ r.1.getD k 0 = x ∧ r.1.getD (k + r.2) 0 = y

/-- **Realization covering** of `P` into `Q`. -/
def Covers (P Q : Pat) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ f (P.length + 1) ≤ Q.length + 1 ∧ f 0 = 0 ∧ f 1 = 1 ∧
    f 2 = 2 ∧ ∀ r ∈ P, ∃ r' ∈ Q, crit r' = f (crit r) ∧ ∀ x y, Arrow r x y → Arrow r' (f x) (f y)

theorem covers_refl (P : Pat) : Covers P P :=
  ⟨id, strictMono_id, le_rfl, rfl, rfl, rfl, fun r hr => ⟨r, hr, rfl, fun _ _ h => h⟩⟩

theorem covers_trans {P Q R : Pat} (h1 : Covers P Q) (h2 : Covers Q R) : Covers P R := by
  obtain ⟨f, fm, fl, f0, f1, f2, fr⟩ := h1
  obtain ⟨g, gm, gl, g0, g1, g2, gr⟩ := h2
  refine ⟨g ∘ f, gm.comp fm, (gm.monotone fl).trans gl, by simp [f0, g0], by simp [f1, g1],
    by simp [f2, g2], ?_⟩
  intro r hr
  obtain ⟨r', hr', c', a'⟩ := fr r hr
  obtain ⟨r'', hr'', c'', a''⟩ := gr r' hr'
  exact ⟨r'', hr'', by simp [c'', c'], fun x y h => a'' _ _ (a' x y h)⟩

/-- Appending an entry to a row keeps its arrows. -/
theorem arrow_append {s : Row} {l z x y : ℕ} (h : Arrow (s, l) x y) : Arrow (s ++ [z], l) x y := by
  obtain ⟨k, hk, hx, hy⟩ := h
  refine ⟨k, by simp at hk ⊢; omega, ?_, ?_⟩
  · rw [List.getD_append _ _ _ _ (by simp at hk; omega)]; exact hx
  · rw [List.getD_append _ _ _ _ hk]; exact hy

/-! ### The rows of the antichain -/

def rootRow (t : ℕ) : Row × ℕ := ([0, 1, 2, t, t + 1], 2)
def childRow (p j : ℕ) : Row × ℕ := ([0, 1, 2, p, j, j + 1], 3)

theorem arrow_base1 {x y : ℕ} (h : Arrow (([0, 1, 2] : Row), 1) x y) :
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := by
  obtain ⟨k, hk, hx, hy⟩ := h
  simp only [List.length_cons, List.length_nil] at hk
  have : k < 6 := by omega
  interval_cases k <;> (try simp at hx hy) <;> omega

theorem arrow_base2 {x y : ℕ} (h : Arrow (([0, 1, 2, 3] : Row), 1) x y) :
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) := by
  obtain ⟨k, hk, hx, hy⟩ := h
  simp only [List.length_cons, List.length_nil] at hk
  have : k < 6 := by omega
  interval_cases k <;> (try simp at hx hy) <;> omega

theorem arrow_root {t x y : ℕ} (h : Arrow (rootRow t) x y) :
    (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = t) ∨ (x = 2 ∧ y = t + 1) := by
  obtain ⟨k, hk, hx, hy⟩ := h
  simp only [rootRow, List.length_cons, List.length_nil] at hk
  have : k < 6 := by omega
  interval_cases k <;> (try simp [rootRow] at hx hy) <;> omega

theorem arrow_child {p j x y : ℕ} (h : Arrow (childRow p j) x y) :
    (x = 0 ∧ y = p) ∨ (x = 1 ∧ y = j) ∨ (x = 2 ∧ y = j + 1) := by
  obtain ⟨k, hk, hx, hy⟩ := h
  simp only [childRow, List.length_cons, List.length_nil] at hk
  have : k < 6 := by omega
  interval_cases k <;> (try simp [childRow] at hx hy) <;> omega

theorem root_arrow0 (t : ℕ) : Arrow (rootRow t) 0 2 := ⟨0, by simp [rootRow], rfl, rfl⟩
theorem root_arrow1 (t : ℕ) : Arrow (rootRow t) 1 t := ⟨1, by simp [rootRow], rfl, rfl⟩
theorem root_arrow2 (t : ℕ) : Arrow (rootRow t) 2 (t + 1) := ⟨2, by simp [rootRow], rfl, rfl⟩
theorem child_arrow0 (p j : ℕ) : Arrow (childRow p j) 0 p := ⟨0, by simp [childRow], rfl, rfl⟩

/-- `n + 1` bare roots (rows `3 … n+3`), then one child of the last root (row `n+4`):
the forest pattern of the pointer sequence `(0, …, 0, n+1)`. -/
def A (n : ℕ) : Pat :=
  base ++ ((List.range (n + 1)).map (fun t => rootRow (t + 3)) ++ [childRow (n + 3) (n + 4)])

theorem mem_A {n : ℕ} {r : Row × ℕ} (h : r ∈ A n) :
    r = (([0, 1, 2] : Row), 1) ∨ r = (([0, 1, 2, 3] : Row), 1) ∨
      (∃ t, t < n + 1 ∧ r = rootRow (t + 3)) ∨ r = childRow (n + 3) (n + 4) := by
  simp only [A, base, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at h
  rcases h with (h | h) | (⟨t, ht, rfl⟩ | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr h))

theorem root_mem_A {n t : ℕ} (ht : t < n + 1) : rootRow (t + 3) ∈ A n := by
  simp only [A, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr (Or.inl ⟨t, ht, rfl⟩)

theorem base2_mem_A (n : ℕ) : (([0, 1, 2, 3] : Row), 1) ∈ A n := by simp [A, base]

theorem child_mem_A (n : ℕ) : childRow (n + 3) (n + 4) ∈ A n := by simp [A]

/-- **The antichain**: `A n` covers into `A m` only if `n = m`. -/
theorem covers_A {n m : ℕ} (h : Covers (A n) (A m)) : n = m := by
  obtain ⟨f, _, _, f0, f1, f2, fr⟩ := h
  -- name 3 is fixed, by the second base row
  have h3 : f 3 = 3 := by
    obtain ⟨r', hr', _, ha⟩ := fr _ (base2_mem_A n)
    have a01 : Arrow r' 0 1 := by
      have := ha 0 1 ⟨0, by simp, rfl, rfl⟩; rwa [f0, f1] at this
    have a23 : Arrow r' 2 (f 3) := by
      have := ha 2 3 ⟨2, by simp, rfl, rfl⟩; rwa [f2] at this
    rcases mem_A hr' with rfl | rfl | ⟨t, _, rfl⟩ | rfl
    · rcases arrow_base1 a23 with h | h <;> omega
    · rcases arrow_base2 a23 with h | h | h <;> omega
    · rcases arrow_root a01 with h | h | h <;> omega
    · rcases arrow_child a01 with h | h | h <;> omega
  -- each root row of `A n` forces `f (t+4) = f (t+3) + 1`
  have hstep : ∀ t, t < n + 1 → f (t + 4) = f (t + 3) + 1 := by
    intro t ht
    obtain ⟨r', hr', _, ha⟩ := fr _ (root_mem_A ht)
    have a0 : Arrow r' 0 2 := by have := ha _ _ (root_arrow0 (t + 3)); rwa [f0, f2] at this
    have a1 : Arrow r' 1 (f (t + 3)) := by have := ha _ _ (root_arrow1 (t + 3)); rwa [f1] at this
    have a2 : Arrow r' 2 (f (t + 4)) := by have := ha _ _ (root_arrow2 (t + 3)); rwa [f2] at this
    rcases mem_A hr' with rfl | rfl | ⟨t', _, rfl⟩ | rfl
    · rcases arrow_base1 a0 with h | h <;> omega
    · rcases arrow_base2 a0 with h | h | h <;> omega
    · rcases arrow_root a1 with h | h | h <;> rcases arrow_root a2 with h' | h' | h' <;> omega
    · rcases arrow_child a0 with h | h | h <;> omega
  have hid : ∀ t, t ≤ n + 1 → f (t + 3) = t + 3 := by
    intro t
    induction t with
    | zero => intro _; simpa using h3
    | succ t ih =>
      intro ht
      have := hstep t (by omega)
      rw [show t + 1 + 3 = t + 4 by omega, this, ih (by omega)]
  -- the child row pins `f (n+3)` to `m+3`
  obtain ⟨r', hr', _, ha⟩ := fr _ (child_mem_A n)
  have a0 : Arrow r' 0 (n + 3) := by
    have := ha _ _ (child_arrow0 (n + 3) (n + 4)); rwa [f0, hid n (by omega)] at this
  rcases mem_A hr' with rfl | rfl | ⟨t', _, rfl⟩ | rfl
  · rcases arrow_base1 a0 with h | h <;> omega
  · rcases arrow_base2 a0 with h | h | h <;> omega
  · rcases arrow_root a0 with h | h | h <;> omega
  · rcases arrow_child a0 with h | h | h <;> omega

/-- `Covers` has an infinite antichain. -/
theorem covers_antichain : ∀ n m : ℕ, n ≠ m → ¬ Covers (A n) (A m) :=
  fun _ _ hnm h => hnm (covers_A h)

/-! ### The antichain consists of valid patterns of rank `ω` -/

theorem enc_rep_roots : ∀ n : ℕ,
    enc (F.rep n .nil .nil) 0 3 = (List.range n).map (fun t => rootRow (t + 3))
  | 0 => rfl
  | n + 1 => by
    have hs : size (F.rep n .nil .nil) = n := by
      have := size_rep .nil .nil n; simp [size] at this
      induction n with
      | zero => rfl
      | succ n ih => simp [F.rep, size, ih]
    show enc (F.snoc (F.rep n .nil .nil) .nil) 0 3 = _
    rw [List.range_succ, List.map_append, ← enc_rep_roots n]
    simp [enc, hs, nodeRow, rootRow, Nat.add_comm]

/-- The forest of `A n`. -/
def forestA (n : ℕ) : F := .snoc (F.rep n .nil .nil) (.snoc .nil .nil)

theorem A_eq_pat (n : ℕ) : A n = pat (forestA n) := by
  have hs : size (F.rep n .nil .nil) = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [F.rep, size, ih]
  simp only [A, pat, forestA, enc, enc_rep_roots, hs, List.range_succ, List.map_append]
  simp [nodeRow, rootRow, childRow, size]
  omega

theorem o_forestA (n : ℕ) : (forestA n).o = ω := by
  simp only [forestA, F.o, F.o_rep]
  simp

theorem rank_A (n : ℕ) : HasRankRaw (A n) ω := by
  rw [A_eq_pat, ← o_forestA n]; exact raw_theorem_O _

theorem rowAt_root {i : ℕ} (hi : 2 ≤ i) : RowAt (i + 1) (rootRow (i + 1)) := by
  refine ⟨?_, by simp [rootRow], by simp [rootRow, fromEnd], by simp [rootRow, fromEnd], ?_⟩
  · simp [Increasing, rootRow]; try omega
  · simp [rootRow, StepAllowed]

theorem rowAt_child (n : ℕ) : RowAt (n + 4) (childRow (n + 3) (n + 4)) := by
  refine ⟨?_, by simp [childRow], by simp [childRow, fromEnd], by simp [childRow, fromEnd], ?_⟩
  · simp [Increasing, childRow]; try omega
  · simp [childRow, StepAllowed]

theorem valid_A (n : ℕ) : Valid (A n) := by
  refine ⟨List.prefix_append _ _, ?_⟩
  intro i hi
  have hlen : (A n).length = n + 4 := by simp [A, base]
  rw [hlen] at hi
  by_cases h0 : i < 2
  · interval_cases i
    · show RowAt 1 (([0, 1, 2] : Row), 1)
      exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩
    · show RowAt 2 (([0, 1, 2, 3] : Row), 1)
      exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩
  · have hb : (base).length = 2 := rfl
    have e : (A n)[i] = ((List.range (n + 1)).map (fun t => rootRow (t + 3)) ++
        [childRow (n + 3) (n + 4)])[i - 2]'(by simp; omega) := by
      simp only [A]
      rw [List.getElem_append_right (by simp [hb]; omega)]
      simp [hb]
    rw [e]
    by_cases hc : i - 2 < n + 1
    · rw [List.getElem_append_left (by simpa using hc)]
      simp only [List.getElem_map, List.getElem_range]
      have : i - 2 + 3 = i + 1 := by omega
      rw [this]; exact rowAt_root (by omega)
    · have hi' : i = n + 3 := by omega
      subst hi'
      rw [List.getElem_append_right (by simp)]
      simpa using rowAt_child n

/-! ### Rank is not monotone under realization coverings -/

/-- One root: rank `1`. -/
def P₁ : Pat := base ++ [(([0, 1, 2, 3, 4] : Row), 2)]

/-- Rank `0`; its last row contains every arrow of the last row of `P₁`. -/
def Q₁ : Pat := base ++ [(([0, 3, 4] : Row), 1), (([0, 1, 2, 3, 4, 5] : Row), 2)]

def Q₂ : Pat := base ++ [(([0, 3, 4] : Row), 1), (([2, 3, 4, 5] : Row), 1)]
def Q₃ : Pat := base ++ [(([0, 3, 4] : Row), 1), (([0, 4, 5] : Row), 1)]
def Q₄ : Pat := base ++ [(([0, 3, 4] : Row), 1)]

theorem rank_P₁ : HasRankRaw P₁ 1 := by
  have := HasRankRaw.succ (p := P₁) (α := 0) (by decide) (HasRankRaw.zero (by decide))
  simpa using this

theorem rank_Q₁ : HasRankRaw Q₁ 0 := by
  have h4 : HasRankRaw Q₄ 0 := HasRankRaw.del (by decide) (HasRankRaw.zero (by decide))
  have h3 : HasRankRaw Q₃ 0 := HasRankRaw.del (by decide) h4
  have h2 : HasRankRaw Q₂ 0 := HasRankRaw.trans (by decide) (by decide) h3
  exact HasRankRaw.trans (by decide) (by decide) h2

theorem covers_P₁_Q₁ : Covers P₁ Q₁ := by
  refine ⟨id, strictMono_id, by decide, rfl, rfl, rfl, ?_⟩
  intro r hr
  simp only [P₁, base, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | rfl
  · exact ⟨_, by simp [Q₁, base], rfl, fun _ _ h => h⟩
  · exact ⟨_, by simp [Q₁, base], rfl, fun _ _ h => h⟩
  · refine ⟨(([0, 1, 2, 3, 4] : Row) ++ [5], 2), by simp [Q₁], rfl, fun x y h => ?_⟩
    exact arrow_append h

theorem valid_P₁ : Valid P₁ := by
  refine ⟨List.prefix_append _ _, ?_⟩
  intro i hi
  have : i < 3 := by simpa [P₁, base] using hi
  interval_cases i
  · show RowAt 1 (([0, 1, 2] : Row), 1)
    exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩
  · show RowAt 2 (([0, 1, 2, 3] : Row), 1)
    exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩
  · show RowAt 3 (([0, 1, 2, 3, 4] : Row), 2)
    exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩

theorem valid_Q₁ : Valid Q₁ := by
  refine ⟨List.prefix_append _ _, ?_⟩
  intro i hi
  have : i < 4 := by simpa [Q₁, base] using hi
  interval_cases i
  · show RowAt 1 (([0, 1, 2] : Row), 1)
    exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩
  · show RowAt 2 (([0, 1, 2, 3] : Row), 1)
    exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩
  · show RowAt 3 (([0, 3, 4] : Row), 1)
    exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩
  · show RowAt 4 (([0, 1, 2, 3, 4, 5] : Row), 2)
    exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩

/-- Same length as `Q₁`, rank `ω ^ ω`: after four `M` steps it is the forest pattern of a
chain of three nodes. -/
def P₂ : Pat := base ++ [(([0, 1, 2, 3, 4] : Row), 2), (([0, 1, 2, 3, 4, 5] : Row), 2)]

def chain3 : F := .snoc .nil (.snoc .nil (.snoc .nil .nil))

theorem rank_P₂ : HasRankRaw P₂ (ω ^ ω) := by
  have hO : HasRankRaw (pat chain3) (ω ^ ω) := by
    have h := raw_theorem_O chain3
    have e : chain3.o = ω ^ ω := by simp [chain3, F.o]
    rwa [e] at h
  have e5 : pat chain3 = base ++ [(([0, 1, 2, 3, 4] : Row), 2), (([0, 1, 2, 3, 4, 5] : Row), 3),
      (([0, 1, 2, 4, 5, 6] : Row), 3)] := by decide
  rw [e5] at hO
  have h4 : HasRankRaw (base ++ [(([0, 1, 2, 3, 4] : Row), 2), (([0, 1, 2, 3, 4, 5] : Row), 3),
      (([3, 4, 5, 6] : Row), 1)]) (ω ^ ω) := HasRankRaw.trans (by decide) (by decide) hO
  have h3 : HasRankRaw (base ++ [(([0, 1, 2, 3, 4] : Row), 2), (([0, 1, 2, 3, 4, 5] : Row), 3),
      (([0, 1, 2, 3, 4, 5, 6] : Row), 3)]) (ω ^ ω) := HasRankRaw.trans (by decide) (by decide) h4
  have h2 : HasRankRaw (base ++ [(([0, 1, 2, 3, 4] : Row), 2), (([2, 3, 4, 5] : Row), 1)])
      (ω ^ ω) := HasRankRaw.trans (by decide) (by decide) h3
  exact HasRankRaw.trans (by decide) (by decide) h2

theorem covers_P₂_Q₁ : Covers P₂ Q₁ := by
  refine ⟨id, strictMono_id, by decide, rfl, rfl, rfl, ?_⟩
  intro r hr
  simp only [P₂, base, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | rfl | rfl
  · exact ⟨_, by simp [Q₁, base], rfl, fun _ _ h => h⟩
  · exact ⟨_, by simp [Q₁, base], rfl, fun _ _ h => h⟩
  · refine ⟨(([0, 1, 2, 3, 4] : Row) ++ [5], 2), by simp [Q₁], rfl, fun x y h => ?_⟩
    exact arrow_append h
  · exact ⟨_, by simp [Q₁], rfl, fun _ _ h => h⟩

theorem valid_P₂ : Valid P₂ := by
  refine ⟨List.prefix_append _ _, ?_⟩
  intro i hi
  have : i < 4 := by simpa [P₂, base] using hi
  interval_cases i
  · show RowAt 1 (([0, 1, 2] : Row), 1)
    exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩
  · show RowAt 2 (([0, 1, 2, 3] : Row), 1)
    exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩
  · show RowAt 3 (([0, 1, 2, 3, 4] : Row), 2)
    exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩
  · show RowAt 4 (([0, 1, 2, 3, 4, 5] : Row), 2)
    exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩

/-- **A same-length counterexample with a large gap**: valid `P₂` of rank `ω ^ ω` covers
(by the identity on names) into valid `Q₁` of rank `0`; both have four rows. -/
theorem covers_rank_gap :
    Valid P₂ ∧ Valid Q₁ ∧ P₂.length = Q₁.length ∧ Covers P₂ Q₁ ∧
      HasRankRaw P₂ (ω ^ ω) ∧ HasRankRaw Q₁ 0 :=
  ⟨valid_P₂, valid_Q₁, rfl, covers_P₂_Q₁, rank_P₂, rank_Q₁⟩

/-- **Qi's rank is not monotone under realization coverings.** -/
theorem covers_not_rank_monotone :
    ∃ P Q : Pat, Valid P ∧ Valid Q ∧ Covers P Q ∧ HasRankRaw P 1 ∧ HasRankRaw Q 0 :=
  ⟨P₁, Q₁, valid_P₁, valid_Q₁, covers_P₁_Q₁, rank_P₁, rank_Q₁⟩

/-! ### Forest patterns: Kruskal-type embeddings are rank-monotone -/

/-- Concatenation of ordered forests. -/
def app (x : F) : F → F
  | .nil => x
  | .snoc i c => .snoc (app x i) c

theorem o_app (x : F) : ∀ y : F, (app x y).o = x.o + y.o
  | .nil => by simp [app, F.o]
  | .snoc i c => by simp only [app, F.o, o_app x i, add_assoc]

/-- Ordered homeomorphic embedding of ordered forests: an increasing injection of nodes in
depth-first order that preserves and reflects the ancestor relation.  `split`: an initial
part of the trees goes into the earlier trees of the target, the rest strictly below the
root of its last tree; `root`: the last root goes to the last root. -/
inductive Emb : F → F → Prop
  | nil (y : F) : Emb .nil y
  | split {x₁ x₂ j d : F} : Emb x₁ j → Emb x₂ d → Emb (app x₁ x₂) (.snoc j d)
  | root {i c j d : F} : Emb i j → Emb c d → Emb (.snoc i c) (.snoc j d)

theorem Emb.skip {x j : F} (d : F) (h : Emb x j) : Emb x (.snoc j d) :=
  Emb.split (x₂ := .nil) h (Emb.nil d)

theorem o_le_of_emb {x y : F} (h : Emb x y) : x.o ≤ y.o := by
  induction h with
  | nil y => exact zero_le
  | @split x₁ x₂ j d _ _ ih1 ih2 =>
    rw [o_app]
    show x₁.o + x₂.o ≤ j.o + ω ^ d.o
    calc x₁.o + x₂.o ≤ j.o + x₂.o := add_le_add ih1 le_rfl
      _ ≤ j.o + ω ^ d.o := add_le_add le_rfl (ih2.trans (right_le_opow _ one_lt_omega0))
  | @root i c j d _ _ ih1 ih2 =>
    show i.o + ω ^ c.o ≤ j.o + ω ^ d.o
    exact add_le_add ih1 (opow_le_opow_right omega0_pos ih2)

/-- **Rank monotonicity on forest patterns** under the Kruskal-type embedding. -/
theorem rank_mono_emb {x y : F} (h : Emb x y) {α β : Ordinal.{0}}
    (hx : HasRankRaw (pat x) α) (hy : HasRankRaw (pat y) β) : α ≤ β := by
  rw [(raw_rank_forest x α).1 hx, (raw_rank_forest y β).1 hy]
  exact o_le_of_emb h

end LogicUnity.CrossRepo.PatternCoverings

#print axioms LogicUnity.CrossRepo.PatternCoverings.covers_trans
#print axioms LogicUnity.CrossRepo.PatternCoverings.covers_antichain
#print axioms LogicUnity.CrossRepo.PatternCoverings.valid_A
#print axioms LogicUnity.CrossRepo.PatternCoverings.rank_A
#print axioms LogicUnity.CrossRepo.PatternCoverings.covers_not_rank_monotone
#print axioms LogicUnity.CrossRepo.PatternCoverings.rank_mono_emb
#print axioms LogicUnity.CrossRepo.PatternCoverings.covers_rank_gap
