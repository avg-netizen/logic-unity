import LogicUnity.CrossRepo.SubtleOmegaCore

/-! Charts homogeneous at every arity, and the copying play.

`ChartFor A X`: the chart `X : ℕ → Ω` is regressively homogeneous for the assignment `A`
in the inclusion form of A-R1233, for index lists of every length at once.
`HomogOmega Ω`: every assignment has such a chart.

Positions of the copying play are computed from a window of chart values (`posV`): the
position at depth `k+1` extends the one at depth `k` by the spoiler's chosen request and,
as answer, the spoiler's chosen request at the window shifted by `l`. -/

namespace LogicUnity.CrossRepo.SubtleOmega

open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.SubtleCompletion (low lowFull)

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

set_option linter.unusedSectionVars false

def ChartFor (A : List Ω → Set (List Ω × ℕ)) (X : ℕ → Ω) : Prop :=
  StrictMono X ∧ ∀ I J : List ℕ, I.Pairwise (· < ·) → J.Pairwise (· < ·) →
    List.Forall₂ (· ≤ ·) I J → ∀ i₀, I.head? = some i₀ → ∀ p n, (∀ x ∈ p, x < X i₀) →
      (p, n) ∈ A (J.map X) → (p, n) ∈ A (I.map X)

/-- One chart, homogeneous at every arity, for every assignment. -/
def HomogOmega (Ω : Type u) [LinearOrder Ω] : Prop :=
  ∀ A : List Ω → Set (List Ω × ℕ), ∃ X : ℕ → Ω, ChartFor A X

/-- The spoiler's chosen request at a position, read at its own top. -/
noncomputable def ch (q : List Ω × ℕ) : List Ω :=
  match q.1.getLast? with
  | some c => choice c q
  | none => []

theorem ch_eq {q : List Ω × ℕ} {c : Ω} (e : q.1.getLast? = some c) : ch q = choice c q := by
  simp [ch, e]

def InS (q : List Ω × ℕ) : Prop := ∃ c, q.1.getLast? = some c ∧ q ∈ S c

def ext (q : List Ω × ℕ) (m n : List Ω) : List Ω × ℕ := (fList q.1 m n q.2, q.2 + m.length)

/-- The position of depth `k` computed from a window of values. -/
noncomputable def posV (l : ℕ) : ℕ → List Ω → List Ω × ℕ
  | 0, v => (v.take (2 * l + 1), l)
  | k + 1, v =>
    ext (posV l k (v.take (v.length - l))) (ch (posV l k (v.take (v.length - l))))
      (ch (posV l k (v.drop l)))

open Classical in
/-- The merged assignment. -/
def assign (v : List Ω) : Set (List Ω × ℕ) :=
  {x | ∃ n, x.2 = Nat.pair 0 n ∧ (x.1, n) ∈ typesR Fact v} ∪
  {x | ∃ l k u, x.1 = [] ∧ x.2 = Nat.pair 1 (Nat.pair l (Nat.pair k u)) ∧
      ¬ (InS (posV l k v) ∧ (ch (posV l k v)).length = u)} ∪
  {x | ∃ l k j n, x.2 = Nat.pair 2 (Nat.pair (Nat.pair l k) (Nat.pair j n)) ∧
      (x.1, n) ∈ typesR Fact (low (posV l k v).1 (ch (posV l k v)) (posV l k v).2 j)} ∪
  {x | ∃ l k n, x.2 = Nat.pair 3 (Nat.pair (Nat.pair l k) n) ∧
      (x.1, n) ∈ typesR Fact (lowFull (posV l k v).1 (ch (posV l k v)) (posV l k v).2)}

theorem mem0 {v p : List Ω} {n : ℕ} : (p, Nat.pair 0 n) ∈ assign v ↔ (p, n) ∈ typesR Fact v := by
  constructor
  · rintro (((⟨n', e, h⟩ | ⟨_, _, _, _, e, _⟩) | ⟨_, _, _, _, e, _⟩) | ⟨_, _, _, e, _⟩)
    · obtain ⟨-, rfl⟩ := Nat.pair_eq_pair.mp e; exact h
    all_goals exact absurd (Nat.pair_eq_pair.mp e).1 (by omega)
  · intro h; exact Or.inl (Or.inl (Or.inl ⟨n, rfl, h⟩))

theorem mem1 {v : List Ω} {l k u : ℕ} :
    (([] : List Ω), Nat.pair 1 (Nat.pair l (Nat.pair k u))) ∈ assign v ↔
      ¬ (InS (posV l k v) ∧ (ch (posV l k v)).length = u) := by
  constructor
  · rintro (((⟨_, e, _⟩ | ⟨l', k', u', _, e, h⟩) | ⟨_, _, _, _, e, _⟩) | ⟨_, _, _, e, _⟩)
    · exact absurd (Nat.pair_eq_pair.mp e).1 (by omega)
    · rw [Nat.pair_eq_pair, Nat.pair_eq_pair, Nat.pair_eq_pair] at e
      obtain ⟨-, hl, hk, hu⟩ := e
      subst_vars
      exact h
    all_goals exact absurd (Nat.pair_eq_pair.mp e).1 (by omega)
  · intro h; exact Or.inl (Or.inl (Or.inr ⟨l, k, u, rfl, rfl, h⟩))

theorem mem2 {v p : List Ω} {l k j n : ℕ} :
    (p, Nat.pair 2 (Nat.pair (Nat.pair l k) (Nat.pair j n))) ∈ assign v ↔
      (p, n) ∈ typesR Fact (low (posV l k v).1 (ch (posV l k v)) (posV l k v).2 j) := by
  constructor
  · rintro (((⟨_, e, _⟩ | ⟨_, _, _, _, e, _⟩) | ⟨l', k', j', n', e, h⟩) | ⟨_, _, _, e, _⟩)
    · exact absurd (Nat.pair_eq_pair.mp e).1 (by omega)
    · exact absurd (Nat.pair_eq_pair.mp e).1 (by omega)
    · obtain ⟨-, e⟩ := Nat.pair_eq_pair.mp e
      obtain ⟨e1, e2⟩ := Nat.pair_eq_pair.mp e
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp e1
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp e2
      exact h
    · exact absurd (Nat.pair_eq_pair.mp e).1 (by omega)
  · intro h; exact Or.inl (Or.inr ⟨l, k, j, n, rfl, h⟩)

theorem mem3 {v p : List Ω} {l k n : ℕ} :
    (p, Nat.pair 3 (Nat.pair (Nat.pair l k) n)) ∈ assign v ↔
      (p, n) ∈ typesR Fact (lowFull (posV l k v).1 (ch (posV l k v)) (posV l k v).2) := by
  constructor
  · rintro (((⟨_, e, _⟩ | ⟨_, _, _, _, e, _⟩) | ⟨_, _, _, _, e, _⟩) | ⟨l', k', n', e, h⟩)
    all_goals try exact absurd (Nat.pair_eq_pair.mp e).1 (by omega)
    obtain ⟨-, e⟩ := Nat.pair_eq_pair.mp e
    obtain ⟨e1, rfl⟩ := Nat.pair_eq_pair.mp e
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp e1
    exact h
  · intro h; exact Or.inr ⟨l, k, n, rfl, h⟩

/-! ### Windows -/

def vals (X : ℕ → Ω) (e : ℕ → ℕ) (o n : ℕ) : List Ω := (List.range n).map (fun i => X (e (o + i)))

@[simp] theorem vals_length (X : ℕ → Ω) (e : ℕ → ℕ) (o n : ℕ) : (vals X e o n).length = n := by
  simp [vals]

theorem vals_get (X : ℕ → Ω) (e : ℕ → ℕ) (o n i : ℕ) (h : i < (vals X e o n).length) :
    (vals X e o n)[i] = X (e (o + i)) := by
  simp [vals]

theorem vals_take (X : ℕ → Ω) (e : ℕ → ℕ) (o n m : ℕ) (h : m ≤ n) :
    (vals X e o n).take m = vals X e o m := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp [vals]

theorem vals_drop (X : ℕ → Ω) (e : ℕ → ℕ) (o n l : ℕ) :
    (vals X e o n).drop l = vals X e (o + l) (n - l) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [vals, Nat.add_assoc, Nat.add_comm l i]

/-- The position of depth `k` at offset `o`. -/
noncomputable def Q (X : ℕ → Ω) (e : ℕ → ℕ) (l k o : ℕ) : List Ω × ℕ :=
  posV l k (vals X e o ((k + 2) * l + 1))

theorem Q_zero (X : ℕ → Ω) (e : ℕ → ℕ) (l o : ℕ) : Q X e l 0 o = (vals X e o (2 * l + 1), l) := by
  simp only [Q, posV]
  rw [vals_take _ _ _ _ _ (by omega)]

theorem Q_succ (X : ℕ → Ω) (e : ℕ → ℕ) (l k o : ℕ) :
    Q X e l (k + 1) o = ext (Q X e l k o) (ch (Q X e l k o)) (ch (Q X e l k (o + l))) := by
  simp only [Q, posV, vals_length]
  rw [vals_take _ _ _ _ _ (by ring_nf; omega), vals_drop]
  have h1 : (k + 1 + 2) * l + 1 - l = (k + 2) * l + 1 := by ring_nf; omega
  rw [h1]

/-- Homogeneity between a window and the window shifted by `l`. -/
theorem win_homog {A : List Ω → Set (List Ω × ℕ)} {X : ℕ → Ω} (H : ChartFor A X)
    {e : ℕ → ℕ} (he : StrictMono e) (o l n : ℕ) (hn : 0 < n) (p : List Ω) (m : ℕ)
    (low : ∀ x ∈ p, x < X (e o)) (mem : (p, m) ∈ A (vals X e (o + l) n)) :
    (p, m) ∈ A (vals X e o n) := by
  have vI : vals X e o n = ((List.range n).map (fun i => e (o + i))).map X := by
    simp [vals, List.map_map, Function.comp_def]
  have vJ : vals X e (o + l) n = ((List.range n).map (fun i => e (o + l + i))).map X := by
    simp [vals, List.map_map, Function.comp_def]
  rw [vI]; rw [vJ] at mem
  refine H.2 _ _ ?_ ?_ ?_ (e o) ?_ p m low mem
  · rw [List.pairwise_map]; exact List.pairwise_lt_range.imp (fun h => he (by omega))
  · rw [List.pairwise_map]; exact List.pairwise_lt_range.imp (fun h => he (by omega))
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    exact he.monotone (by omega)
  · rw [List.head?_map, List.head?_range, if_neg (by omega)]
    rfl

end LogicUnity.CrossRepo.SubtleOmega
