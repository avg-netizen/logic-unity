import LogicUnity.TrackA.MarkerOp

/-!
# LogicUnity.TrackA.RankFive

Marker forests with a pending copy (notes A-R32): `U5` is `U4` (`RankFour.lean`) with one
more kind of marker, `trc l k` — the limit forest `l` followed by a marker whose children
are `k` and then one **pending copy**: a child that stands for a copy of the items which
the node of the unit has before the unit (LU-A-D16; Qi's row `K(x, y, c, a)` as the last
child of the marker `a` of its own unit).

* valuation: at a node of value `s` the pending copy has value `ω ^ s`, so
  `op5 (trc l k) s = MH (op5 l) (ω ^ (t5 k + ω ^ s)) s` — the number of markers depends on
  the argument;
* rule: if the pending copy is the last row, the transient step replaces it by the copy:
  `M5 (unit i (trc l k)) = unit i (tr l (child k i))`; otherwise it is inert;
* `theorem_J5`, `hasRankU5_iff` — `Ok x → (HasRankU5 x α ↔ α = t5 x)`.

Generated from `RankFour.lean` by adding the cases of `trc`; the proofs are those of
`RankFour.lean` with one more case each.
-/

namespace LogicUnity.TrackA

open Ordinal Order

/-- Unit forests with transfer markers that carry children. -/
inductive U5 : Type
  | nil : U5
  | child (init kids : U5) : U5
  | unit (init lam : U5) : U5
  | tr (init kids : U5) : U5
  | trc (init kids : U5) : U5

namespace U5

/-- Value of a term read as the items of a node, and operator of a term read as the limit
forest of a unit. -/
noncomputable def val5 : U5 → Ordinal.{0} × (Ordinal.{0} → Ordinal.{0})
  | nil => (0, fun t => t + ω ^ t)
  | child i k => ((val5 i).1 + ω ^ (val5 k).1, Hier (val5 i).2 (ω ^ (val5 k).1))
  | unit i l => ((val5 l).2 (val5 i).1, (val5 i).2)
  | tr i k => ((val5 i).1, MH (val5 i).2 (ω ^ (val5 k).1))
  | trc i k => ((val5 i).1, fun s => MH (val5 i).2 (ω ^ ((val5 k).1 + ω ^ s)) s)

/-- The valuation. -/
noncomputable def t5 (x : U5) : Ordinal.{0} := (val5 x).1

/-- The operator of a limit forest. -/
noncomputable def op5 (x : U5) : Ordinal.{0} → Ordinal.{0} := (val5 x).2

theorem lt_op5 : ∀ (x : U5) (t : Ordinal.{0}), t < op5 x t
  | nil, t => lt_add_of_pos_right t (opow_pos t omega0_pos)
  | child i _, t => lt_Hier (lt_op5 i) _ t
  | unit i _, t => lt_op5 i t
  | tr i _, t => lt_MH (lt_op5 i) _ t
  | trc i _, t => lt_MH (lt_op5 i) _ t

/-- `i` followed by `n` children (or limit rows) with items `c`. -/
def rep5 : ℕ → U5 → U5 → U5
  | 0, i, _ => i
  | n + 1, i, c => child (rep5 n i c) c

/-- `i` followed by `n` units with limit forest `l`. -/
def repUnit5 : ℕ → U5 → U5 → U5
  | 0, i, _ => i
  | n + 1, i, l => unit (repUnit5 n i l) l

/-- `l` followed by `n` markers with children `k`. -/
def repTr5 : ℕ → U5 → U5 → U5
  | 0, l, _ => l
  | n + 1, l, k => tr (repTr5 n l k) k

/-- Number of transient steps. -/
def steps5 : U5 → ℕ
  | nil => 0
  | child _ k => steps5 k
  | unit i l =>
    match l with
    | nil => steps5 i + 1
    | child _ _ => steps5 l
    | unit _ _ => steps5 l
    | tr _ k =>
      match k with
      | nil => steps5 i + 1
      | child _ _ => steps5 l
      | unit _ _ => steps5 l
      | tr _ _ => steps5 l
      | trc _ _ => steps5 l
    | trc _ _ => steps5 i + 1
  | tr _ k => steps5 k
  | trc _ _ => 0

/-- The transient step. -/
def M5 : U5 → U5
  | nil => nil
  | child i k => child i (M5 k)
  | unit i l =>
    match l with
    | nil => child i i
    | child _ _ => unit i (M5 l)
    | unit _ _ => unit i (M5 l)
    | tr l' k =>
      match k with
      | nil => unit i (child l' i)
      | child _ _ => unit i (M5 l)
      | unit _ _ => unit i (M5 l)
      | tr _ _ => unit i (M5 l)
      | trc _ _ => unit i (M5 l)
    | trc l' k' => unit i (tr l' (child k' i))
  | tr i k => tr i (M5 k)
  | trc i k => trc i k

/-- The fundamental sequence. -/
def E5 (m : ℕ) : U5 → U5
  | nil => nil
  | child i k =>
    match k with
    | nil => i
    | child c' d =>
      match d with
      | nil => rep5 (2 ^ m) i c'
      | child _ _ => child i (E5 m k)
      | unit _ _ => child i (E5 m k)
      | tr _ _ => child i (E5 m k)
      | trc _ _ => child i (E5 m k)
    | unit _ _ => child i (E5 m k)
    | tr _ _ => child i (E5 m k)
    | trc _ _ => child i (E5 m k)
  | unit i l =>
    match l with
    | nil => unit i nil
    | child l' d =>
      match d with
      | nil => repUnit5 (2 ^ m) i l'
      | child _ _ => unit i (E5 m l)
      | unit _ _ => unit i (E5 m l)
      | tr _ _ => unit i (E5 m l)
      | trc _ _ => unit i (E5 m l)
    | unit _ _ => unit i (E5 m l)
    | tr _ k =>
      match k with
      | nil => unit i l
      | child _ _ => unit i (E5 m l)
      | unit _ _ => unit i (E5 m l)
      | tr _ _ => unit i (E5 m l)
      | trc _ _ => unit i (E5 m l)
    | trc _ _ => unit i l
  | tr i k =>
    match k with
    | nil => tr i nil
    | child k' d =>
      match d with
      | nil => repTr5 (2 ^ m) i k'
      | child _ _ => tr i (E5 m k)
      | unit _ _ => tr i (E5 m k)
      | tr _ _ => tr i (E5 m k)
      | trc _ _ => tr i (E5 m k)
    | unit _ _ => tr i (E5 m k)
    | tr _ _ => tr i (E5 m k)
    | trc _ _ => tr i (E5 m k)
  | trc i k => trc i k

/-- Limit type. -/
def Lim5 : U5 → Prop
  | nil => False
  | child _ k => k ≠ nil ∧ steps5 k = 0
  | unit i l => l ≠ nil ∧ steps5 (unit i l) = 0
  | tr _ k => k ≠ nil ∧ steps5 k = 0
  | trc _ _ => False

mutual
/-- Well-formed as the items of a node. -/
inductive Ok : U5 → Prop
  | nil : Ok nil
  | child {i k : U5} : Ok i → Ok k → Ok (child i k)
  | unit {i l : U5} : Ok i → OkF l → Ok (unit i l)
/-- Well-formed as a limit forest: limit rows, and markers with their children. -/
inductive OkF : U5 → Prop
  | nil : OkF nil
  | root {l k : U5} : OkF l → Ok k → OkF (child l k)
  | tr {l k : U5} : OkF l → Ok k → OkF (tr l k)
  | trc {l k : U5} : OkF l → Ok k → OkF (trc l k)
end

theorem Lim5.steps_eq {x : U5} (h : Lim5 x) : steps5 x = 0 := by
  cases x with
  | nil => exact h.elim
  | child _ k => exact h.2
  | unit _ l => exact h.2
  | tr _ k => exact h.2
  | trc _ _ => exact h.elim

theorem leaf_or_lim5 {k : U5} (hok : Ok k) (hk : k ≠ nil) (hs : steps5 k = 0) :
    (∃ c', k = child c' nil) ∨ Lim5 k := by
  cases k with
  | nil => exact absurd rfl hk
  | child c' d =>
    by_cases hd : d = nil
    · exact Or.inl ⟨c', by rw [hd]⟩
    · exact Or.inr ⟨hd, hs⟩
  | unit c' l =>
    by_cases hl : l = nil
    · subst hl; simp [steps5] at hs
    · exact Or.inr ⟨hl, hs⟩
  | tr c' _ => cases hok
  | trc _ _ => cases hok

theorem steps5_unit_tr (i l' : U5) {k : U5} (hk : k ≠ nil) :
    steps5 (unit i (tr l' k)) = steps5 k := by
  cases k with
  | nil => exact absurd rfl hk
  | child _ _ => rfl
  | unit _ _ => rfl
  | tr _ _ => rfl
  | trc _ _ => rfl

theorem E5_child_of_lim (m : ℕ) (i : U5) {k : U5} (hk : Lim5 k) :
    E5 m (child i k) = child i (E5 m k) := by
  cases k with
  | nil => exact hk.elim
  | child c' d =>
    cases d with
    | nil => exact absurd rfl hk.1
    | child _ _ => rfl
    | unit _ _ => rfl
    | tr _ _ => rfl
    | trc _ _ => rfl
  | unit _ _ => rfl
  | tr _ _ => rfl
  | trc _ _ => exact hk.elim

theorem E5_tr_of_lim (m : ℕ) (l : U5) {k : U5} (hk : Lim5 k) :
    E5 m (tr l k) = tr l (E5 m k) := by
  cases k with
  | nil => exact hk.elim
  | child c' d =>
    cases d with
    | nil => exact absurd rfl hk.1
    | child _ _ => rfl
    | unit _ _ => rfl
    | tr _ _ => rfl
    | trc _ _ => rfl
  | unit _ _ => rfl
  | tr _ _ => rfl
  | trc _ _ => exact hk.elim

theorem E5_unit_child (m : ℕ) (i l' : U5) {d : U5} (hd : d ≠ nil) :
    E5 m (unit i (child l' d)) = unit i (E5 m (child l' d)) := by
  cases d with
  | nil => exact absurd rfl hd
  | child _ _ => rfl
  | unit _ _ => rfl
  | tr _ _ => rfl
  | trc _ _ => rfl

theorem E5_unit_tr (m : ℕ) (i l' : U5) {k : U5} (hk : k ≠ nil) :
    E5 m (unit i (tr l' k)) = unit i (E5 m (tr l' k)) := by
  cases k with
  | nil => exact absurd rfl hk
  | child _ _ => rfl
  | unit _ _ => rfl
  | tr _ _ => rfl
  | trc _ _ => rfl

theorem M5_unit_tr (i l' : U5) {k : U5} (hk : k ≠ nil) :
    M5 (unit i (tr l' k)) = unit i (M5 (tr l' k)) := by
  cases k with
  | nil => exact absurd rfl hk
  | child _ _ => rfl
  | unit _ _ => rfl
  | tr _ _ => rfl
  | trc _ _ => rfl

theorem M5_ne_nil {k : U5} (hk : k ≠ nil) : M5 k ≠ nil := by
  cases k with
  | nil => exact absurd rfl hk
  | child _ _ => intro h; simp [M5] at h
  | unit i l =>
    cases l with
    | nil => intro h; simp [M5] at h
    | child _ _ => intro h; simp [M5] at h
    | unit _ _ => intro h; simp [M5] at h
    | tr _ k' =>
      cases k' with
      | nil => intro h; simp [M5] at h
      | child _ _ => intro h; simp [M5] at h
      | unit _ _ => intro h; simp [M5] at h
      | tr _ _ => intro h; simp [M5] at h
      | trc _ _ => intro h; simp [M5] at h
    | trc _ _ => intro h; simp [M5] at h
  | tr _ _ => intro h; simp [M5] at h
  | trc _ _ => intro h; simp [M5] at h

theorem t5_rep5 (n : ℕ) (i c : U5) : t5 (rep5 n i c) = t5 i + ω ^ t5 c * n := by
  induction n with
  | zero => simp [rep5]
  | succ n ih =>
    show t5 (rep5 n i c) + ω ^ t5 c = _
    rw [ih, Nat.cast_succ, mul_add_one, add_assoc]

theorem op5_rep5 (n : ℕ) (l c : U5) : op5 (rep5 n l c) = Hier (op5 l) (ω ^ t5 c * n) := by
  induction n with
  | zero =>
    show op5 l = _
    rw [Nat.cast_zero, mul_zero, Hier_zero]
  | succ n ih =>
    show Hier (op5 (rep5 n l c)) (ω ^ t5 c) = _
    rw [ih, Nat.cast_succ, mul_add_one]
    exact funext fun x => Hier_add (lt_op5 l) _ _ x

theorem op5_repTr5 (n : ℕ) (l k : U5) : op5 (repTr5 n l k) = MH (op5 l) (ω ^ t5 k * n) := by
  induction n with
  | zero =>
    show op5 l = _
    rw [Nat.cast_zero, mul_zero, MH_zero]
  | succ n ih =>
    show MH (op5 (repTr5 n l k)) (ω ^ t5 k) = _
    rw [ih, Nat.cast_succ, mul_add_one]
    exact MH_add (lt_op5 l) _ _

theorem t5_repUnit5 (n : ℕ) (i l : U5) : t5 (repUnit5 n i l) = (op5 l)^[n] (t5 i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show op5 l (t5 (repUnit5 n i l)) = _
    rw [ih]

theorem ok_rep5 {i c : U5} (hi : Ok i) (hc : Ok c) : ∀ n, Ok (rep5 n i c)
  | 0 => hi
  | n + 1 => Ok.child (ok_rep5 hi hc n) hc

theorem okF_rep5 {l c : U5} (hl : OkF l) (hc : Ok c) : ∀ n, OkF (rep5 n l c)
  | 0 => hl
  | n + 1 => OkF.root (okF_rep5 hl hc n) hc

theorem okF_repTr5 {l k : U5} (hl : OkF l) (hk : Ok k) : ∀ n, OkF (repTr5 n l k)
  | 0 => hl
  | n + 1 => OkF.tr (okF_repTr5 hl hk n) hk

theorem ok_repUnit5 {i l : U5} (hi : Ok i) (hl : OkF l) : ∀ n, Ok (repUnit5 n i l)
  | 0 => hi
  | n + 1 => Ok.unit (ok_repUnit5 hi hl n) hl

/-- Well-formedness is kept by the transient step (items and limit forests). -/
theorem ok_M5 (x : U5) : (Ok x → Ok (M5 x)) ∧ (OkF x → OkF (M5 x)) := by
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
        · rw [M5_unit_tr i l' hk]; exact Ok.unit hi (ihl.2 hl)
      | trc l' k' =>
        cases hl with
        | trc hl' hk' => exact Ok.unit hi (OkF.tr hl' (Ok.child hk' hi))
  | tr i k _ ihk =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    cases h with
    | tr hl hk => exact OkF.tr hl (ihk.1 hk)
  | trc i k _ _ => exact ⟨fun h => (by cases h), fun h => h⟩

/-- Well-formedness is kept by the fundamental sequence. -/
theorem ok_E5 (m : ℕ) (x : U5) : (Ok x → Ok (E5 m x)) ∧ (OkF x → OkF (E5 m x)) := by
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
            | child hc _ => exact ok_rep5 hi hc _
          | child _ _ => exact Ok.child hi (ihk.1 hk)
          | unit _ _ => exact Ok.child hi (ihk.1 hk)
          | tr _ _ => exact Ok.child hi (ihk.1 hk)
          | trc _ _ => exact Ok.child hi (ihk.1 hk)
        | unit _ _ => exact Ok.child hi (ihk.1 hk)
        | tr _ _ => cases hk
        | trc _ _ => cases hk
    · cases h with
      | root hl hk =>
        cases k with
        | nil => exact hl
        | child c' d =>
          cases d with
          | nil =>
            cases hk with
            | child hc _ => exact okF_rep5 hl hc _
          | child _ _ => exact OkF.root hl (ihk.1 hk)
          | unit _ _ => exact OkF.root hl (ihk.1 hk)
          | tr _ _ => exact OkF.root hl (ihk.1 hk)
          | trc _ _ => exact OkF.root hl (ihk.1 hk)
        | unit _ _ => exact OkF.root hl (ihk.1 hk)
        | tr _ _ => cases hk
        | trc _ _ => cases hk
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
          | root hl' _ => exact ok_repUnit5 hi hl' _
        | child _ _ => exact Ok.unit hi (ihl.2 hl)
        | unit _ _ => exact Ok.unit hi (ihl.2 hl)
        | tr _ _ => exact Ok.unit hi (ihl.2 hl)
        | trc _ _ => exact Ok.unit hi (ihl.2 hl)
      | unit a b => cases hl
      | tr l' k =>
        by_cases hk : k = nil
        · subst hk; exact Ok.unit hi hl
        · rw [E5_unit_tr m i l' hk]; exact Ok.unit hi (ihl.2 hl)
      | trc _ _ => exact Ok.unit hi hl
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
          | child hk' _ => exact okF_repTr5 hl hk' _
        | child _ _ => exact OkF.tr hl (ihk.1 hk)
        | unit _ _ => exact OkF.tr hl (ihk.1 hk)
        | tr _ _ => exact OkF.tr hl (ihk.1 hk)
        | trc _ _ => exact OkF.tr hl (ihk.1 hk)
      | unit _ _ => exact OkF.tr hl (ihk.1 hk)
      | tr _ _ => cases hk
      | trc _ _ => cases hk
  | trc i k _ _ => exact ⟨fun h => (by cases h), fun h => h⟩

/-- A transient step preserves the valuation (items) and the operator (limit forests). -/
theorem val_M5 (x : U5) :
    (Ok x → steps5 x ≠ 0 → t5 (M5 x) = t5 x) ∧ (OkF x → steps5 x ≠ 0 → op5 (M5 x) = op5 x) := by
  induction x with
  | nil => exact ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | child i k _ ihk =>
    refine ⟨fun h hs => ?_, fun h hs => ?_⟩
    · cases h with
      | child hi hk =>
        show t5 i + ω ^ t5 (M5 k) = t5 i + ω ^ t5 k
        rw [ihk.1 hk hs]
    · cases h with
      | root hl hk =>
        show Hier (op5 i) (ω ^ t5 (M5 k)) = Hier (op5 i) (ω ^ t5 k)
        rw [ihk.1 hk hs]
  | unit i l _ ihl =>
    refine ⟨fun h hs => ?_, fun h => by cases h⟩
    cases h with
    | unit hi hl =>
      cases l with
      | nil => rfl
      | child l' k =>
        show op5 (M5 (child l' k)) (t5 i) = op5 (child l' k) (t5 i)
        rw [ihl.2 hl hs]
      | unit a b => cases hl
      | tr l' k =>
        by_cases hk : k = nil
        · subst hk
          -- a marker as last row: one marker is `Delta`
          show Hier (op5 l') (ω ^ t5 i) (t5 i) = MH (op5 l') (ω ^ (0 : Ordinal.{0})) (t5 i)
          rw [opow_zero, MH_one]; rfl
        · rw [M5_unit_tr i l' hk]
          show op5 (M5 (tr l' k)) (t5 i) = op5 (tr l' k) (t5 i)
          rw [ihl.2 hl (by rwa [steps5_unit_tr i l' hk] at hs)]
      | trc l' k' => rfl
  | tr i k _ ihk =>
    refine ⟨fun h => (by cases h), fun h hs => ?_⟩
    cases h with
    | tr hl hk =>
      show MH (op5 i) (ω ^ t5 (M5 k)) = MH (op5 i) (ω ^ t5 k)
      rw [ihk.1 hk hs]
  | trc i k _ _ => exact ⟨fun h => (by cases h), fun _ h => absurd rfl h⟩

/-- A transient step lowers the count by one. -/
theorem steps5_M5 (x : U5) :
    (Ok x → steps5 x ≠ 0 → steps5 (M5 x) + 1 = steps5 x) ∧
      (OkF x → steps5 x ≠ 0 → steps5 (M5 x) + 1 = steps5 x) := by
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
        · have hs' : steps5 (tr l' k) ≠ 0 := by rwa [steps5_unit_tr i l' hk] at hs
          have h1 := ihl.2 hl hs'
          have hMk : M5 (tr l' k) = tr l' (M5 k) := rfl
          rw [M5_unit_tr i l' hk, steps5_unit_tr i l' hk, hMk,
            steps5_unit_tr i l' (M5_ne_nil hk)]
          exact h1
      | trc l' k' => rfl
  | tr i k _ ihk =>
    refine ⟨fun h => (by cases h), fun h hs => ?_⟩
    cases h with
    | tr hl hk => exact ihk.1 hk hs
  | trc i k _ _ => exact ⟨fun h => (by cases h), fun _ h => absurd rfl h⟩

/-- Along the fundamental sequence: the valuation of items, and the operator of a limit
forest, are smaller and converge. -/
theorem E5_facts (x : U5) :
    (Ok x → Lim5 x → (∀ m, t5 (E5 m x) < t5 x) ∧ ⨆ m : ℕ, t5 (E5 (m + 1) x) = t5 x) ∧
    (OkF x → Lim5 x → (∀ m a, op5 (E5 m x) a < op5 x a) ∧
      ∀ a, ⨆ m : ℕ, op5 (E5 (m + 1) x) a = op5 x a) := by
  induction x with
  | nil => exact ⟨fun _ h => h.elim, fun _ h => h.elim⟩
  | child i k _ ihk =>
    refine ⟨fun h hL => ?_, fun h hL => ?_⟩
    · cases h with
      | child hi hk =>
        rcases leaf_or_lim5 hk hL.1 hL.2 with ⟨c', rfl⟩ | hkL
        · have e : ∀ m, t5 (E5 m (child i (child c' nil))) =
              t5 i + ω ^ t5 c' * ((2 ^ m : ℕ) : Ordinal) := fun m => t5_rep5 _ _ _
          have ho : t5 (child i (child c' nil)) = t5 i + ω ^ (t5 c' + 1) := by
            show t5 i + ω ^ (t5 c' + ω ^ (0 : Ordinal.{0})) = _
            rw [opow_zero]
          obtain ⟨f1, f2⟩ := U.rep_facts (t5 i) (t5 c')
          refine ⟨fun m => by rw [e, ho]; exact f1 _, ?_⟩
          simp only [e]
          rw [ho]; exact f2
        · obtain ⟨h1, h2⟩ := ihk.1 hk hkL
          have e : ∀ m, t5 (E5 m (child i k)) = t5 i + ω ^ t5 (E5 m k) := fun m => by
            rw [E5_child_of_lim m i hkL]; rfl
          refine ⟨fun m => ?_, ?_⟩
          · rw [e]
            exact (add_lt_add_iff_left _).2 ((opow_lt_opow_iff_right one_lt_omega0).2 (h1 m))
          · simp only [e]
            show _ = t5 i + ω ^ t5 k
            rw [← h2, (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
              (isNormal_add_right (t5 i)).map_iSup Ordinal.bddAbove_of_small]
    · cases h with
      | root hl hk =>
        rcases leaf_or_lim5 hk hL.1 hL.2 with ⟨c', rfl⟩ | hkL
        · have e : ∀ m, op5 (E5 m (child i (child c' nil))) =
              Hier (op5 i) (ω ^ t5 c' * ((2 ^ m : ℕ) : Ordinal)) := fun m => op5_rep5 _ _ _
          have ho : op5 (child i (child c' nil)) = Hier (op5 i) (ω ^ (t5 c' + 1)) := by
            show Hier (op5 i) (ω ^ (t5 c' + ω ^ (0 : Ordinal.{0}))) = _
            rw [opow_zero]
          obtain ⟨f1, f2⟩ := U.rep_facts 0 (t5 c')
          simp only [zero_add] at f1 f2
          refine ⟨fun m a => by rw [e, ho]; exact Hier_strict (lt_op5 i) a (f1 _), fun a => ?_⟩
          simp only [e]
          rw [ho]
          exact Hier_iSup (lt_op5 i) a (fun m => ω ^ t5 c' * ((2 ^ (m + 1) : ℕ) : Ordinal))
            (fun m => f1 _) f2
        · obtain ⟨h1, h2⟩ := ihk.1 hk hkL
          have e : ∀ m, op5 (E5 m (child i k)) = Hier (op5 i) (ω ^ t5 (E5 m k)) := fun m => by
            rw [E5_child_of_lim m i hkL]; rfl
          have ho : op5 (child i k) = Hier (op5 i) (ω ^ t5 k) := rfl
          have hlt : ∀ m, ω ^ t5 (E5 m k) < ω ^ t5 k := fun m =>
            (opow_lt_opow_iff_right one_lt_omega0).2 (h1 m)
          have hsup : ⨆ m : ℕ, ω ^ t5 (E5 (m + 1) k) = ω ^ t5 k := by
            rw [← h2]
            exact ((isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small).symm
          refine ⟨fun m a => by rw [e, ho]; exact Hier_strict (lt_op5 i) a (hlt m), fun a => ?_⟩
          simp only [e]
          rw [ho]
          exact Hier_iSup (lt_op5 i) a (fun m => ω ^ t5 (E5 (m + 1) k)) (fun m => hlt _) hsup
  | unit i l _ ihl =>
    refine ⟨fun h hL => ?_, fun h => by cases h⟩
    cases h with
    | unit hi hl =>
      cases l with
      | nil => exact absurd rfl hL.1
      | child l' d =>
        by_cases hd : d = nil
        · subst hd
          have e : ∀ m, t5 (E5 m (unit i (child l' nil))) = (op5 l')^[2 ^ m] (t5 i) :=
            fun m => t5_repUnit5 _ _ _
          have ho : t5 (unit i (child l' nil)) = ⨆ n : ℕ, (op5 l')^[n] (t5 i) := by
            show Hier (op5 l') (ω ^ (0 : Ordinal.{0})) (t5 i) = _
            rw [opow_zero]
            have := Hier_add_one (op5 l') 0 (t5 i)
            rwa [zero_add, Hier_zero] at this
          obtain ⟨f1, f2⟩ := iter_facts (lt_op5 l') (t5 i)
          refine ⟨fun m => by rw [e, ho]; exact f1 _, ?_⟩
          simp only [e]
          rw [ho]; exact f2
        · have hLl : Lim5 (child l' d) := ⟨hd, hL.2⟩
          obtain ⟨h1, h2⟩ := ihl.2 hl hLl
          have e : ∀ m, t5 (E5 m (unit i (child l' d))) = op5 (E5 m (child l' d)) (t5 i) :=
            fun m => by rw [E5_unit_child m i l' hd]; rfl
          refine ⟨fun m => by rw [e]; exact h1 m (t5 i), ?_⟩
          simp only [e]
          exact h2 (t5 i)
      | unit a b => cases hl
      | tr l' k =>
        by_cases hk : k = nil
        · subst hk; exact absurd hL.2 (Nat.succ_ne_zero _)
        · -- the last row lies among the children of the marker
          have hLl : Lim5 (tr l' k) := ⟨hk, by rw [← steps5_unit_tr i l' hk]; exact hL.2⟩
          obtain ⟨h1, h2⟩ := ihl.2 hl hLl
          have e : ∀ m, t5 (E5 m (unit i (tr l' k))) = op5 (E5 m (tr l' k)) (t5 i) :=
            fun m => by rw [E5_unit_tr m i l' hk]; rfl
          refine ⟨fun m => by rw [e]; exact h1 m (t5 i), ?_⟩
          simp only [e]
          exact h2 (t5 i)
      | trc _ _ => exact absurd hL.2 (Nat.succ_ne_zero _)
  | tr i k _ ihk =>
    refine ⟨fun h => (by cases h), fun h hL => ?_⟩
    cases h with
    | tr hl hk =>
      rcases leaf_or_lim5 hk hL.1 hL.2 with ⟨c', rfl⟩ | hkL
      · -- the last child of the marker is a leaf: the marker is repeated
        have e : ∀ m, op5 (E5 m (tr i (child c' nil))) =
            MH (op5 i) (ω ^ t5 c' * ((2 ^ m : ℕ) : Ordinal)) := fun m => op5_repTr5 _ _ _
        have ho : op5 (tr i (child c' nil)) = MH (op5 i) (ω ^ (t5 c' + 1)) := by
          show MH (op5 i) (ω ^ (t5 c' + ω ^ (0 : Ordinal.{0}))) = _
          rw [opow_zero]
        obtain ⟨f1, f2⟩ := U.rep_facts 0 (t5 c')
        simp only [zero_add] at f1 f2
        refine ⟨fun m a => by rw [e, ho]; exact MH_strict (lt_op5 i) a (f1 _), fun a => ?_⟩
        simp only [e]
        rw [ho]
        exact MH_iSup (lt_op5 i) a (fun m => ω ^ t5 c' * ((2 ^ (m + 1) : ℕ) : Ordinal))
          (fun m => f1 _) f2
      · obtain ⟨h1, h2⟩ := ihk.1 hk hkL
        have e : ∀ m, op5 (E5 m (tr i k)) = MH (op5 i) (ω ^ t5 (E5 m k)) := fun m => by
          rw [E5_tr_of_lim m i hkL]; rfl
        have ho : op5 (tr i k) = MH (op5 i) (ω ^ t5 k) := rfl
        have hlt : ∀ m, ω ^ t5 (E5 m k) < ω ^ t5 k := fun m =>
          (opow_lt_opow_iff_right one_lt_omega0).2 (h1 m)
        have hsup : ⨆ m : ℕ, ω ^ t5 (E5 (m + 1) k) = ω ^ t5 k := by
          rw [← h2]
          exact ((isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small).symm
        refine ⟨fun m a => by rw [e, ho]; exact MH_strict (lt_op5 i) a (hlt m), fun a => ?_⟩
        simp only [e]
        rw [ho]
        exact MH_iSup (lt_op5 i) a (fun m => ω ^ t5 (E5 (m + 1) k)) (fun m => hlt _) hsup
  | trc i k _ _ => exact ⟨fun h => (by cases h), fun _ h => h.elim⟩

end U5

open U5

/-! ### Rank = valuation -/

/-- Qi's rank (Definition 4.10) over the rules on `U5`. -/
inductive HasRankU5 : U5 → Ordinal.{0} → Prop
  | nil : HasRankU5 U5.nil 0
  | succ {i : U5} {α : Ordinal.{0}} : HasRankU5 i α → HasRankU5 (U5.child i U5.nil) (α + 1)
  | trans {x : U5} {α : Ordinal.{0}} : steps5 x ≠ 0 → HasRankU5 (M5 x) α → HasRankU5 x α
  | lim {x : U5} (hx : Lim5 x) (f : ℕ → Ordinal.{0}) :
      (∀ m, HasRankU5 (E5 (m + 1) x) (f m)) → HasRankU5 x (⨆ m, f m)

theorem hasRankU5_t : ∀ (α : Ordinal.{0}) (n : ℕ) (x : U5),
    Ok x → t5 x = α → steps5 x = n → HasRankU5 x (t5 x) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ihα =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro x hok hx hn
      by_cases hs : steps5 x = 0
      · have limit_case : Lim5 x → HasRankU5 x (t5 x) := by
          intro hL
          obtain ⟨h1, h2⟩ := (E5_facts x).1 hok hL
          have key := HasRankU5.lim hL (fun m => t5 (E5 (m + 1) x))
            (fun m => ihα _ (hx ▸ h1 (m + 1)) _ _ ((ok_E5 (m + 1) x).1 hok) rfl rfl)
          rw [h2] at key
          exact key
        cases x with
        | nil => exact HasRankU5.nil
        | child i k =>
          by_cases hk : k = U5.nil
          · subst hk
            cases hok with
            | child hi _ =>
              have ht : t5 (U5.child i U5.nil) = t5 i + 1 := by
                show t5 i + ω ^ (0 : Ordinal.{0}) = _
                rw [opow_zero]
              have hlt : t5 i < α := by rw [← hx, ht]; exact lt_add_one _
              have := HasRankU5.succ (ihα (t5 i) hlt _ i hi rfl rfl)
              rw [ht]; exact this
          · exact limit_case ⟨hk, hs⟩
        | unit i l =>
          by_cases hl : l = U5.nil
          · subst hl; simp [steps5] at hs
          · exact limit_case ⟨hl, hs⟩
        | tr i k => cases hok
        | trc i k => cases hok
      · have h1 := (val_M5 x).1 hok hs
        have h2 := (steps5_M5 x).1 hok hs
        have := ihn (steps5 (M5 x)) (by omega) (M5 x) ((ok_M5 x).1 hok) (h1.trans hx) rfl
        rw [h1] at this
        exact HasRankU5.trans hs this

/-- **Theorem J for marker forests**: every well-formed term has rank its valuation. -/
theorem theorem_J5 {x : U5} (h : Ok x) : HasRankU5 x (t5 x) := hasRankU5_t _ _ x h rfl rfl

theorem hasRankU5_unique {x : U5} {α β : Ordinal.{0}} (h1 : HasRankU5 x α) (h2 : HasRankU5 x β) :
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
theorem hasRankU5_iff {x : U5} (h : Ok x) (α : Ordinal.{0}) : HasRankU5 x α ↔ α = t5 x :=
  ⟨fun h' => hasRankU5_unique h' (theorem_J5 h), fun h' => h' ▸ theorem_J5 h⟩

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.theorem_J5
#print axioms LogicUnity.TrackA.hasRankU5_iff
