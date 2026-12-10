import LogicUnity.TrackA.MarkerOp

/-!
# LogicUnity.TrackA.RankFour

Marker forests (notes A-R30): unit forests in which a transfer marker carries children.
Terms `U4`, the valuation, the rules, and **Theorem J for marker forests**: every
well-formed term has rank its valuation, uniquely.

* `U4` — `nil | child init kids | unit init lam | tr init kids`; `tr l k` is the limit
  forest `l` followed by a marker with children `k`.
* `val4` — a marker with children of value `κ` is the marker iterated `ω ^ κ` times:
  `op4 (tr l k) = MH (op4 l) (ω ^ t4 k)` (for `k = nil`: one marker, `Delta`).
* `steps4`, `M4`, `E4` — the rules of `RankOp.lean`, and for a marker with children: the
  last row lies among the children; if it is a leaf child, the fundamental sequence
  repeats the marker with its other children (`repTr4`), otherwise it descends.
* `theorem_J4`, `hasRankU4_iff` — `Ok x → (HasRankU4 x α ↔ α = t4 x)`.

Not here: that Qi's operations on patterns are these rules (executed, A-R28), and the
range of the values (below `Γ₀`).
-/

namespace LogicUnity.TrackA

open Ordinal Order

/-- Unit forests with transfer markers that carry children. -/
inductive U4 : Type
  | nil : U4
  | child (init kids : U4) : U4
  | unit (init lam : U4) : U4
  | tr (init kids : U4) : U4

namespace U4

/-- Value of a term read as the items of a node, and operator of a term read as the limit
forest of a unit. -/
noncomputable def val4 : U4 → Ordinal.{0} × (Ordinal.{0} → Ordinal.{0})
  | nil => (0, fun t => t + ω ^ t)
  | child i k => ((val4 i).1 + ω ^ (val4 k).1, Hier (val4 i).2 (ω ^ (val4 k).1))
  | unit i l => ((val4 l).2 (val4 i).1, (val4 i).2)
  | tr i k => ((val4 i).1, MH (val4 i).2 (ω ^ (val4 k).1))

/-- The valuation. -/
noncomputable def t4 (x : U4) : Ordinal.{0} := (val4 x).1

/-- The operator of a limit forest. -/
noncomputable def op4 (x : U4) : Ordinal.{0} → Ordinal.{0} := (val4 x).2

theorem lt_op4 : ∀ (x : U4) (t : Ordinal.{0}), t < op4 x t
  | nil, t => lt_add_of_pos_right t (opow_pos t omega0_pos)
  | child i _, t => lt_Hier (lt_op4 i) _ t
  | unit i _, t => lt_op4 i t
  | tr i _, t => lt_MH (lt_op4 i) _ t

/-- `i` followed by `n` children (or limit rows) with items `c`. -/
def rep4 : ℕ → U4 → U4 → U4
  | 0, i, _ => i
  | n + 1, i, c => child (rep4 n i c) c

/-- `i` followed by `n` units with limit forest `l`. -/
def repUnit4 : ℕ → U4 → U4 → U4
  | 0, i, _ => i
  | n + 1, i, l => unit (repUnit4 n i l) l

/-- `l` followed by `n` markers with children `k`. -/
def repTr4 : ℕ → U4 → U4 → U4
  | 0, l, _ => l
  | n + 1, l, k => tr (repTr4 n l k) k

/-- Number of transient steps. -/
def steps4 : U4 → ℕ
  | nil => 0
  | child _ k => steps4 k
  | unit i l =>
    match l with
    | nil => steps4 i + 1
    | child _ _ => steps4 l
    | unit _ _ => steps4 l
    | tr _ k =>
      match k with
      | nil => steps4 i + 1
      | child _ _ => steps4 l
      | unit _ _ => steps4 l
      | tr _ _ => steps4 l
  | tr _ k => steps4 k

/-- The transient step. -/
def M4 : U4 → U4
  | nil => nil
  | child i k => child i (M4 k)
  | unit i l =>
    match l with
    | nil => child i i
    | child _ _ => unit i (M4 l)
    | unit _ _ => unit i (M4 l)
    | tr l' k =>
      match k with
      | nil => unit i (child l' i)
      | child _ _ => unit i (M4 l)
      | unit _ _ => unit i (M4 l)
      | tr _ _ => unit i (M4 l)
  | tr i k => tr i (M4 k)

/-- The fundamental sequence. -/
def E4 (m : ℕ) : U4 → U4
  | nil => nil
  | child i k =>
    match k with
    | nil => i
    | child c' d =>
      match d with
      | nil => rep4 (2 ^ m) i c'
      | child _ _ => child i (E4 m k)
      | unit _ _ => child i (E4 m k)
      | tr _ _ => child i (E4 m k)
    | unit _ _ => child i (E4 m k)
    | tr _ _ => child i (E4 m k)
  | unit i l =>
    match l with
    | nil => unit i nil
    | child l' d =>
      match d with
      | nil => repUnit4 (2 ^ m) i l'
      | child _ _ => unit i (E4 m l)
      | unit _ _ => unit i (E4 m l)
      | tr _ _ => unit i (E4 m l)
    | unit _ _ => unit i (E4 m l)
    | tr _ k =>
      match k with
      | nil => unit i l
      | child _ _ => unit i (E4 m l)
      | unit _ _ => unit i (E4 m l)
      | tr _ _ => unit i (E4 m l)
  | tr i k =>
    match k with
    | nil => tr i nil
    | child k' d =>
      match d with
      | nil => repTr4 (2 ^ m) i k'
      | child _ _ => tr i (E4 m k)
      | unit _ _ => tr i (E4 m k)
      | tr _ _ => tr i (E4 m k)
    | unit _ _ => tr i (E4 m k)
    | tr _ _ => tr i (E4 m k)

/-- Limit type. -/
def Lim4 : U4 → Prop
  | nil => False
  | child _ k => k ≠ nil ∧ steps4 k = 0
  | unit i l => l ≠ nil ∧ steps4 (unit i l) = 0
  | tr _ k => k ≠ nil ∧ steps4 k = 0

mutual
/-- Well-formed as the items of a node. -/
inductive Ok : U4 → Prop
  | nil : Ok nil
  | child {i k : U4} : Ok i → Ok k → Ok (child i k)
  | unit {i l : U4} : Ok i → OkF l → Ok (unit i l)
/-- Well-formed as a limit forest: limit rows, and markers with their children. -/
inductive OkF : U4 → Prop
  | nil : OkF nil
  | root {l k : U4} : OkF l → Ok k → OkF (child l k)
  | tr {l k : U4} : OkF l → Ok k → OkF (tr l k)
end

theorem Lim4.steps_eq {x : U4} (h : Lim4 x) : steps4 x = 0 := by
  cases x with
  | nil => exact h.elim
  | child _ k => exact h.2
  | unit _ l => exact h.2
  | tr _ k => exact h.2

theorem leaf_or_lim4 {k : U4} (hok : Ok k) (hk : k ≠ nil) (hs : steps4 k = 0) :
    (∃ c', k = child c' nil) ∨ Lim4 k := by
  cases k with
  | nil => exact absurd rfl hk
  | child c' d =>
    by_cases hd : d = nil
    · exact Or.inl ⟨c', by rw [hd]⟩
    · exact Or.inr ⟨hd, hs⟩
  | unit c' l =>
    by_cases hl : l = nil
    · subst hl; simp [steps4] at hs
    · exact Or.inr ⟨hl, hs⟩
  | tr c' _ => cases hok

theorem steps4_unit_tr (i l' : U4) {k : U4} (hk : k ≠ nil) :
    steps4 (unit i (tr l' k)) = steps4 k := by
  cases k with
  | nil => exact absurd rfl hk
  | child _ _ => rfl
  | unit _ _ => rfl
  | tr _ _ => rfl

theorem E4_child_of_lim (m : ℕ) (i : U4) {k : U4} (hk : Lim4 k) :
    E4 m (child i k) = child i (E4 m k) := by
  cases k with
  | nil => exact hk.elim
  | child c' d =>
    cases d with
    | nil => exact absurd rfl hk.1
    | child _ _ => rfl
    | unit _ _ => rfl
    | tr _ _ => rfl
  | unit _ _ => rfl
  | tr _ _ => rfl

theorem E4_tr_of_lim (m : ℕ) (l : U4) {k : U4} (hk : Lim4 k) :
    E4 m (tr l k) = tr l (E4 m k) := by
  cases k with
  | nil => exact hk.elim
  | child c' d =>
    cases d with
    | nil => exact absurd rfl hk.1
    | child _ _ => rfl
    | unit _ _ => rfl
    | tr _ _ => rfl
  | unit _ _ => rfl
  | tr _ _ => rfl

theorem E4_unit_child (m : ℕ) (i l' : U4) {d : U4} (hd : d ≠ nil) :
    E4 m (unit i (child l' d)) = unit i (E4 m (child l' d)) := by
  cases d with
  | nil => exact absurd rfl hd
  | child _ _ => rfl
  | unit _ _ => rfl
  | tr _ _ => rfl

theorem E4_unit_tr (m : ℕ) (i l' : U4) {k : U4} (hk : k ≠ nil) :
    E4 m (unit i (tr l' k)) = unit i (E4 m (tr l' k)) := by
  cases k with
  | nil => exact absurd rfl hk
  | child _ _ => rfl
  | unit _ _ => rfl
  | tr _ _ => rfl

theorem M4_unit_tr (i l' : U4) {k : U4} (hk : k ≠ nil) :
    M4 (unit i (tr l' k)) = unit i (M4 (tr l' k)) := by
  cases k with
  | nil => exact absurd rfl hk
  | child _ _ => rfl
  | unit _ _ => rfl
  | tr _ _ => rfl

theorem M4_ne_nil {k : U4} (hk : k ≠ nil) : M4 k ≠ nil := by
  cases k with
  | nil => exact absurd rfl hk
  | child _ _ => intro h; simp [M4] at h
  | unit i l =>
    cases l with
    | nil => intro h; simp [M4] at h
    | child _ _ => intro h; simp [M4] at h
    | unit _ _ => intro h; simp [M4] at h
    | tr _ k' =>
      cases k' with
      | nil => intro h; simp [M4] at h
      | child _ _ => intro h; simp [M4] at h
      | unit _ _ => intro h; simp [M4] at h
      | tr _ _ => intro h; simp [M4] at h
  | tr _ _ => intro h; simp [M4] at h

theorem t4_rep4 (n : ℕ) (i c : U4) : t4 (rep4 n i c) = t4 i + ω ^ t4 c * n := by
  induction n with
  | zero => simp [rep4]
  | succ n ih =>
    show t4 (rep4 n i c) + ω ^ t4 c = _
    rw [ih, Nat.cast_succ, mul_add_one, add_assoc]

theorem op4_rep4 (n : ℕ) (l c : U4) : op4 (rep4 n l c) = Hier (op4 l) (ω ^ t4 c * n) := by
  induction n with
  | zero =>
    show op4 l = _
    rw [Nat.cast_zero, mul_zero, Hier_zero]
  | succ n ih =>
    show Hier (op4 (rep4 n l c)) (ω ^ t4 c) = _
    rw [ih, Nat.cast_succ, mul_add_one]
    exact funext fun x => Hier_add (lt_op4 l) _ _ x

theorem op4_repTr4 (n : ℕ) (l k : U4) : op4 (repTr4 n l k) = MH (op4 l) (ω ^ t4 k * n) := by
  induction n with
  | zero =>
    show op4 l = _
    rw [Nat.cast_zero, mul_zero, MH_zero]
  | succ n ih =>
    show MH (op4 (repTr4 n l k)) (ω ^ t4 k) = _
    rw [ih, Nat.cast_succ, mul_add_one]
    exact MH_add (lt_op4 l) _ _

theorem t4_repUnit4 (n : ℕ) (i l : U4) : t4 (repUnit4 n i l) = (op4 l)^[n] (t4 i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show op4 l (t4 (repUnit4 n i l)) = _
    rw [ih]

theorem ok_rep4 {i c : U4} (hi : Ok i) (hc : Ok c) : ∀ n, Ok (rep4 n i c)
  | 0 => hi
  | n + 1 => Ok.child (ok_rep4 hi hc n) hc

theorem okF_rep4 {l c : U4} (hl : OkF l) (hc : Ok c) : ∀ n, OkF (rep4 n l c)
  | 0 => hl
  | n + 1 => OkF.root (okF_rep4 hl hc n) hc

theorem okF_repTr4 {l k : U4} (hl : OkF l) (hk : Ok k) : ∀ n, OkF (repTr4 n l k)
  | 0 => hl
  | n + 1 => OkF.tr (okF_repTr4 hl hk n) hk

theorem ok_repUnit4 {i l : U4} (hi : Ok i) (hl : OkF l) : ∀ n, Ok (repUnit4 n i l)
  | 0 => hi
  | n + 1 => Ok.unit (ok_repUnit4 hi hl n) hl

/-- Well-formedness is kept by the transient step (items and limit forests). -/
theorem ok_M4 (x : U4) : (Ok x → Ok (M4 x)) ∧ (OkF x → OkF (M4 x)) := by
  induction x with
  | nil => exact ⟨fun h => h, fun h => h⟩
  | child i k _ ihk =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | child hi hk => exact Ok.child hi (ihk.1 hk)
    · cases h with
      | root hl hk => exact OkF.root hl (ihk.1 hk)
  | unit i l _ ihl =>
    refine ⟨fun h => ?_, fun h => by cases h⟩
    cases h with
    | unit hi hl =>
      cases l with
      | nil => exact Ok.child hi hi
      | child l' k => exact Ok.unit hi (ihl.2 hl)
      | unit a b => cases hl
      | tr l' k =>
        by_cases hk : k = nil
        · subst hk
          cases hl with
          | tr hl' _ => exact Ok.unit hi (OkF.root hl' hi)
        · rw [M4_unit_tr i l' hk]; exact Ok.unit hi (ihl.2 hl)
  | tr i k _ ihk =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    cases h with
    | tr hl hk => exact OkF.tr hl (ihk.1 hk)

/-- Well-formedness is kept by the fundamental sequence. -/
theorem ok_E4 (m : ℕ) (x : U4) : (Ok x → Ok (E4 m x)) ∧ (OkF x → OkF (E4 m x)) := by
  induction x with
  | nil => exact ⟨fun h => h, fun h => h⟩
  | child i k _ ihk =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | child hi hk =>
        cases k with
        | nil => exact hi
        | child c' d =>
          cases d with
          | nil =>
            cases hk with
            | child hc _ => exact ok_rep4 hi hc _
          | child _ _ => exact Ok.child hi (ihk.1 hk)
          | unit _ _ => exact Ok.child hi (ihk.1 hk)
          | tr _ _ => exact Ok.child hi (ihk.1 hk)
        | unit _ _ => exact Ok.child hi (ihk.1 hk)
        | tr _ _ => cases hk
    · cases h with
      | root hl hk =>
        cases k with
        | nil => exact hl
        | child c' d =>
          cases d with
          | nil =>
            cases hk with
            | child hc _ => exact okF_rep4 hl hc _
          | child _ _ => exact OkF.root hl (ihk.1 hk)
          | unit _ _ => exact OkF.root hl (ihk.1 hk)
          | tr _ _ => exact OkF.root hl (ihk.1 hk)
        | unit _ _ => exact OkF.root hl (ihk.1 hk)
        | tr _ _ => cases hk
  | unit i l _ ihl =>
    refine ⟨fun h => ?_, fun h => by cases h⟩
    cases h with
    | unit hi hl =>
      cases l with
      | nil => exact Ok.unit hi hl
      | child l' d =>
        cases d with
        | nil =>
          cases hl with
          | root hl' _ => exact ok_repUnit4 hi hl' _
        | child _ _ => exact Ok.unit hi (ihl.2 hl)
        | unit _ _ => exact Ok.unit hi (ihl.2 hl)
        | tr _ _ => exact Ok.unit hi (ihl.2 hl)
      | unit a b => cases hl
      | tr l' k =>
        by_cases hk : k = nil
        · subst hk; exact Ok.unit hi hl
        · rw [E4_unit_tr m i l' hk]; exact Ok.unit hi (ihl.2 hl)
  | tr i k _ ihk =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    cases h with
    | tr hl hk =>
      cases k with
      | nil => exact OkF.tr hl hk
      | child k' d =>
        cases d with
        | nil =>
          cases hk with
          | child hk' _ => exact okF_repTr4 hl hk' _
        | child _ _ => exact OkF.tr hl (ihk.1 hk)
        | unit _ _ => exact OkF.tr hl (ihk.1 hk)
        | tr _ _ => exact OkF.tr hl (ihk.1 hk)
      | unit _ _ => exact OkF.tr hl (ihk.1 hk)
      | tr _ _ => cases hk

/-- A transient step preserves the valuation (items) and the operator (limit forests). -/
theorem val_M4 (x : U4) :
    (Ok x → steps4 x ≠ 0 → t4 (M4 x) = t4 x) ∧ (OkF x → steps4 x ≠ 0 → op4 (M4 x) = op4 x) := by
  induction x with
  | nil => exact ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | child i k _ ihk =>
    refine ⟨fun h hs => ?_, fun h hs => ?_⟩
    · cases h with
      | child hi hk =>
        show t4 i + ω ^ t4 (M4 k) = t4 i + ω ^ t4 k
        rw [ihk.1 hk hs]
    · cases h with
      | root hl hk =>
        show Hier (op4 i) (ω ^ t4 (M4 k)) = Hier (op4 i) (ω ^ t4 k)
        rw [ihk.1 hk hs]
  | unit i l _ ihl =>
    refine ⟨fun h hs => ?_, fun h => by cases h⟩
    cases h with
    | unit hi hl =>
      cases l with
      | nil => rfl
      | child l' k =>
        show op4 (M4 (child l' k)) (t4 i) = op4 (child l' k) (t4 i)
        rw [ihl.2 hl hs]
      | unit a b => cases hl
      | tr l' k =>
        by_cases hk : k = nil
        · subst hk
          -- a marker as last row: one marker is `Delta`
          show Hier (op4 l') (ω ^ t4 i) (t4 i) = MH (op4 l') (ω ^ (0 : Ordinal.{0})) (t4 i)
          rw [opow_zero, MH_one]; rfl
        · rw [M4_unit_tr i l' hk]
          show op4 (M4 (tr l' k)) (t4 i) = op4 (tr l' k) (t4 i)
          rw [ihl.2 hl (by rwa [steps4_unit_tr i l' hk] at hs)]
  | tr i k _ ihk =>
    refine ⟨fun h => (by cases h), fun h hs => ?_⟩
    cases h with
    | tr hl hk =>
      show MH (op4 i) (ω ^ t4 (M4 k)) = MH (op4 i) (ω ^ t4 k)
      rw [ihk.1 hk hs]

/-- A transient step lowers the count by one. -/
theorem steps4_M4 (x : U4) :
    (Ok x → steps4 x ≠ 0 → steps4 (M4 x) + 1 = steps4 x) ∧
      (OkF x → steps4 x ≠ 0 → steps4 (M4 x) + 1 = steps4 x) := by
  induction x with
  | nil => exact ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | child i k _ ihk =>
    refine ⟨fun h hs => ?_, fun h hs => ?_⟩
    · cases h with
      | child hi hk => exact ihk.1 hk hs
    · cases h with
      | root hl hk => exact ihk.1 hk hs
  | unit i l _ ihl =>
    refine ⟨fun h hs => ?_, fun h => by cases h⟩
    cases h with
    | unit hi hl =>
      cases l with
      | nil => rfl
      | child l' k => exact ihl.2 hl hs
      | unit a b => cases hl
      | tr l' k =>
        by_cases hk : k = nil
        · subst hk; rfl
        · have hs' : steps4 (tr l' k) ≠ 0 := by rwa [steps4_unit_tr i l' hk] at hs
          have h1 := ihl.2 hl hs'
          have hMk : M4 (tr l' k) = tr l' (M4 k) := rfl
          rw [M4_unit_tr i l' hk, steps4_unit_tr i l' hk, hMk,
            steps4_unit_tr i l' (M4_ne_nil hk)]
          exact h1
  | tr i k _ ihk =>
    refine ⟨fun h => (by cases h), fun h hs => ?_⟩
    cases h with
    | tr hl hk => exact ihk.1 hk hs

/-- Along the fundamental sequence: the valuation of items, and the operator of a limit
forest, are smaller and converge. -/
theorem E4_facts (x : U4) :
    (Ok x → Lim4 x → (∀ m, t4 (E4 m x) < t4 x) ∧ ⨆ m : ℕ, t4 (E4 (m + 1) x) = t4 x) ∧
    (OkF x → Lim4 x → (∀ m a, op4 (E4 m x) a < op4 x a) ∧
      ∀ a, ⨆ m : ℕ, op4 (E4 (m + 1) x) a = op4 x a) := by
  induction x with
  | nil => exact ⟨fun _ h => h.elim, fun _ h => h.elim⟩
  | child i k _ ihk =>
    refine ⟨fun h hL => ?_, fun h hL => ?_⟩
    · cases h with
      | child hi hk =>
        rcases leaf_or_lim4 hk hL.1 hL.2 with ⟨c', rfl⟩ | hkL
        · have e : ∀ m, t4 (E4 m (child i (child c' nil))) =
              t4 i + ω ^ t4 c' * ((2 ^ m : ℕ) : Ordinal) := fun m => t4_rep4 _ _ _
          have ho : t4 (child i (child c' nil)) = t4 i + ω ^ (t4 c' + 1) := by
            show t4 i + ω ^ (t4 c' + ω ^ (0 : Ordinal.{0})) = _
            rw [opow_zero]
          obtain ⟨f1, f2⟩ := U.rep_facts (t4 i) (t4 c')
          refine ⟨fun m => by rw [e, ho]; exact f1 _, ?_⟩
          simp only [e]
          rw [ho]; exact f2
        · obtain ⟨h1, h2⟩ := ihk.1 hk hkL
          have e : ∀ m, t4 (E4 m (child i k)) = t4 i + ω ^ t4 (E4 m k) := fun m => by
            rw [E4_child_of_lim m i hkL]; rfl
          refine ⟨fun m => ?_, ?_⟩
          · rw [e]
            exact (add_lt_add_iff_left _).2 ((opow_lt_opow_iff_right one_lt_omega0).2 (h1 m))
          · simp only [e]
            show _ = t4 i + ω ^ t4 k
            rw [← h2, (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
              (isNormal_add_right (t4 i)).map_iSup Ordinal.bddAbove_of_small]
    · cases h with
      | root hl hk =>
        rcases leaf_or_lim4 hk hL.1 hL.2 with ⟨c', rfl⟩ | hkL
        · have e : ∀ m, op4 (E4 m (child i (child c' nil))) =
              Hier (op4 i) (ω ^ t4 c' * ((2 ^ m : ℕ) : Ordinal)) := fun m => op4_rep4 _ _ _
          have ho : op4 (child i (child c' nil)) = Hier (op4 i) (ω ^ (t4 c' + 1)) := by
            show Hier (op4 i) (ω ^ (t4 c' + ω ^ (0 : Ordinal.{0}))) = _
            rw [opow_zero]
          obtain ⟨f1, f2⟩ := U.rep_facts 0 (t4 c')
          simp only [zero_add] at f1 f2
          refine ⟨fun m a => by rw [e, ho]; exact Hier_strict (lt_op4 i) a (f1 _), fun a => ?_⟩
          simp only [e]
          rw [ho]
          exact Hier_iSup (lt_op4 i) a (fun m => ω ^ t4 c' * ((2 ^ (m + 1) : ℕ) : Ordinal))
            (fun m => f1 _) f2
        · obtain ⟨h1, h2⟩ := ihk.1 hk hkL
          have e : ∀ m, op4 (E4 m (child i k)) = Hier (op4 i) (ω ^ t4 (E4 m k)) := fun m => by
            rw [E4_child_of_lim m i hkL]; rfl
          have ho : op4 (child i k) = Hier (op4 i) (ω ^ t4 k) := rfl
          have hlt : ∀ m, ω ^ t4 (E4 m k) < ω ^ t4 k := fun m =>
            (opow_lt_opow_iff_right one_lt_omega0).2 (h1 m)
          have hsup : ⨆ m : ℕ, ω ^ t4 (E4 (m + 1) k) = ω ^ t4 k := by
            rw [← h2]
            exact ((isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small).symm
          refine ⟨fun m a => by rw [e, ho]; exact Hier_strict (lt_op4 i) a (hlt m), fun a => ?_⟩
          simp only [e]
          rw [ho]
          exact Hier_iSup (lt_op4 i) a (fun m => ω ^ t4 (E4 (m + 1) k)) (fun m => hlt _) hsup
  | unit i l _ ihl =>
    refine ⟨fun h hL => ?_, fun h => by cases h⟩
    cases h with
    | unit hi hl =>
      cases l with
      | nil => exact absurd rfl hL.1
      | child l' d =>
        by_cases hd : d = nil
        · subst hd
          have e : ∀ m, t4 (E4 m (unit i (child l' nil))) = (op4 l')^[2 ^ m] (t4 i) :=
            fun m => t4_repUnit4 _ _ _
          have ho : t4 (unit i (child l' nil)) = ⨆ n : ℕ, (op4 l')^[n] (t4 i) := by
            show Hier (op4 l') (ω ^ (0 : Ordinal.{0})) (t4 i) = _
            rw [opow_zero]
            have := Hier_add_one (op4 l') 0 (t4 i)
            rwa [zero_add, Hier_zero] at this
          obtain ⟨f1, f2⟩ := iter_facts (lt_op4 l') (t4 i)
          refine ⟨fun m => by rw [e, ho]; exact f1 _, ?_⟩
          simp only [e]
          rw [ho]; exact f2
        · have hLl : Lim4 (child l' d) := ⟨hd, hL.2⟩
          obtain ⟨h1, h2⟩ := ihl.2 hl hLl
          have e : ∀ m, t4 (E4 m (unit i (child l' d))) = op4 (E4 m (child l' d)) (t4 i) :=
            fun m => by rw [E4_unit_child m i l' hd]; rfl
          refine ⟨fun m => by rw [e]; exact h1 m (t4 i), ?_⟩
          simp only [e]
          exact h2 (t4 i)
      | unit a b => cases hl
      | tr l' k =>
        by_cases hk : k = nil
        · subst hk; exact absurd hL.2 (Nat.succ_ne_zero _)
        · -- the last row lies among the children of the marker
          have hLl : Lim4 (tr l' k) := ⟨hk, by rw [← steps4_unit_tr i l' hk]; exact hL.2⟩
          obtain ⟨h1, h2⟩ := ihl.2 hl hLl
          have e : ∀ m, t4 (E4 m (unit i (tr l' k))) = op4 (E4 m (tr l' k)) (t4 i) :=
            fun m => by rw [E4_unit_tr m i l' hk]; rfl
          refine ⟨fun m => by rw [e]; exact h1 m (t4 i), ?_⟩
          simp only [e]
          exact h2 (t4 i)
  | tr i k _ ihk =>
    refine ⟨fun h => (by cases h), fun h hL => ?_⟩
    cases h with
    | tr hl hk =>
      rcases leaf_or_lim4 hk hL.1 hL.2 with ⟨c', rfl⟩ | hkL
      · -- the last child of the marker is a leaf: the marker is repeated
        have e : ∀ m, op4 (E4 m (tr i (child c' nil))) =
            MH (op4 i) (ω ^ t4 c' * ((2 ^ m : ℕ) : Ordinal)) := fun m => op4_repTr4 _ _ _
        have ho : op4 (tr i (child c' nil)) = MH (op4 i) (ω ^ (t4 c' + 1)) := by
          show MH (op4 i) (ω ^ (t4 c' + ω ^ (0 : Ordinal.{0}))) = _
          rw [opow_zero]
        obtain ⟨f1, f2⟩ := U.rep_facts 0 (t4 c')
        simp only [zero_add] at f1 f2
        refine ⟨fun m a => by rw [e, ho]; exact MH_strict (lt_op4 i) a (f1 _), fun a => ?_⟩
        simp only [e]
        rw [ho]
        exact MH_iSup (lt_op4 i) a (fun m => ω ^ t4 c' * ((2 ^ (m + 1) : ℕ) : Ordinal))
          (fun m => f1 _) f2
      · obtain ⟨h1, h2⟩ := ihk.1 hk hkL
        have e : ∀ m, op4 (E4 m (tr i k)) = MH (op4 i) (ω ^ t4 (E4 m k)) := fun m => by
          rw [E4_tr_of_lim m i hkL]; rfl
        have ho : op4 (tr i k) = MH (op4 i) (ω ^ t4 k) := rfl
        have hlt : ∀ m, ω ^ t4 (E4 m k) < ω ^ t4 k := fun m =>
          (opow_lt_opow_iff_right one_lt_omega0).2 (h1 m)
        have hsup : ⨆ m : ℕ, ω ^ t4 (E4 (m + 1) k) = ω ^ t4 k := by
          rw [← h2]
          exact ((isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small).symm
        refine ⟨fun m a => by rw [e, ho]; exact MH_strict (lt_op4 i) a (hlt m), fun a => ?_⟩
        simp only [e]
        rw [ho]
        exact MH_iSup (lt_op4 i) a (fun m => ω ^ t4 (E4 (m + 1) k)) (fun m => hlt _) hsup

end U4

open U4

/-! ### Rank = valuation -/

/-- Qi's rank (Definition 4.10) over the rules on `U4`. -/
inductive HasRankU4 : U4 → Ordinal.{0} → Prop
  | nil : HasRankU4 U4.nil 0
  | succ {i : U4} {α : Ordinal.{0}} : HasRankU4 i α → HasRankU4 (U4.child i U4.nil) (α + 1)
  | trans {x : U4} {α : Ordinal.{0}} : steps4 x ≠ 0 → HasRankU4 (M4 x) α → HasRankU4 x α
  | lim {x : U4} (hx : Lim4 x) (f : ℕ → Ordinal.{0}) :
      (∀ m, HasRankU4 (E4 (m + 1) x) (f m)) → HasRankU4 x (⨆ m, f m)

theorem hasRankU4_t : ∀ (α : Ordinal.{0}) (n : ℕ) (x : U4),
    Ok x → t4 x = α → steps4 x = n → HasRankU4 x (t4 x) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ihα =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro x hok hx hn
      by_cases hs : steps4 x = 0
      · have limit_case : Lim4 x → HasRankU4 x (t4 x) := by
          intro hL
          obtain ⟨h1, h2⟩ := (E4_facts x).1 hok hL
          have key := HasRankU4.lim hL (fun m => t4 (E4 (m + 1) x))
            (fun m => ihα _ (hx ▸ h1 (m + 1)) _ _ ((ok_E4 (m + 1) x).1 hok) rfl rfl)
          rw [h2] at key
          exact key
        cases x with
        | nil => exact HasRankU4.nil
        | child i k =>
          by_cases hk : k = U4.nil
          · subst hk
            cases hok with
            | child hi _ =>
              have ht : t4 (U4.child i U4.nil) = t4 i + 1 := by
                show t4 i + ω ^ (0 : Ordinal.{0}) = _
                rw [opow_zero]
              have hlt : t4 i < α := by rw [← hx, ht]; exact lt_add_one _
              have := HasRankU4.succ (ihα (t4 i) hlt _ i hi rfl rfl)
              rw [ht]; exact this
          · exact limit_case ⟨hk, hs⟩
        | unit i l =>
          by_cases hl : l = U4.nil
          · subst hl; simp [steps4] at hs
          · exact limit_case ⟨hl, hs⟩
        | tr i k => cases hok
      · have h1 := (val_M4 x).1 hok hs
        have h2 := (steps4_M4 x).1 hok hs
        have := ihn (steps4 (M4 x)) (by omega) (M4 x) ((ok_M4 x).1 hok) (h1.trans hx) rfl
        rw [h1] at this
        exact HasRankU4.trans hs this

/-- **Theorem J for marker forests**: every well-formed term has rank its valuation. -/
theorem theorem_J4 {x : U4} (h : Ok x) : HasRankU4 x (t4 x) := hasRankU4_t _ _ x h rfl rfl

theorem hasRankU4_unique {x : U4} {α β : Ordinal.{0}} (h1 : HasRankU4 x α) (h2 : HasRankU4 x β) :
    α = β := by
  induction h1 generalizing β with
  | nil =>
    cases h2 with
    | nil => rfl
    | trans hs _ => exact absurd rfl hs
    | lim hx _ _ => exact hx.elim
  | succ _ ih =>
    cases h2 with
    | succ h => rw [ih h]
    | trans hs _ => exact absurd rfl hs
    | lim hx _ _ => exact absurd rfl hx.1
  | trans hs _ ih =>
    cases h2 with
    | nil => exact absurd rfl hs
    | succ _ => exact absurd rfl hs
    | trans _ h => exact ih h
    | lim hx _ _ => exact absurd hx.steps_eq hs
  | lim hx f _ ih =>
    cases h2 with
    | nil => exact hx.elim
    | succ _ => exact absurd rfl hx.1
    | trans hs _ => exact absurd hx.steps_eq hs
    | lim _ g hg =>
      have : f = g := funext fun m => ih m (hg m)
      rw [this]

/-- Qi's rank on marker forests is exactly the valuation. -/
theorem hasRankU4_iff {x : U4} (h : Ok x) (α : Ordinal.{0}) : HasRankU4 x α ↔ α = t4 x :=
  ⟨fun h' => hasRankU4_unique h' (theorem_J4 h), fun h' => h' ▸ theorem_J4 h⟩

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.theorem_J4
#print axioms LogicUnity.TrackA.hasRankU4_iff
