import LogicUnity.TrackA.RankTwo

/-!
# LogicUnity.TrackA.RankOp

Theorem J for transfer rows (notes A-R22): the operator valuation of A-R21 is Qi's rank
over operational rules on terms.

Terms `U3`: unit forests in which the limit forest of a unit may contain transfer markers
(`tr`).  A unit is evaluated by an operator built from its limit forest:
`op nil = (t ↦ t + ω ^ t)`, `op (child l k) = Hier (op l) (ω ^ t3 k)`,
`op (tr l) = (t ↦ Hier (op l) (ω ^ t) t)`.

* Part 1: two more facts about hierarchies — additivity in the index (`Hier_add`) and
  continuity in the index along a sequence (`Hier_iSup`).
* Part 2: terms, valuation, well-formedness (`Ok`, `OkF`), rules (`steps3`, `M3`, `E3`).
* Part 3: `theorem_J3 : Ok x → HasRankU3 x (t3 x)`, with uniqueness.
-/

namespace LogicUnity.TrackA

open Ordinal Order

/-! ### Part 1: additivity and continuity of hierarchies -/

section hier2

variable {g : Ordinal.{0} → Ordinal.{0}} (hg : ∀ x, x < g x)

include hg

/-- Iterating `ω ^ a` times and then `ω ^ b` times is iterating `ω ^ (a + b)` times. -/
theorem Hier_add (a : Ordinal.{0}) : ∀ b x : Ordinal.{0}, Hier (Hier g a) b x = Hier g (a + b) x := by
  intro b
  induction b using Ordinal.limitRecOn with
  | zero => intro x; rw [Hier_zero, add_zero]
  | add_one b ih =>
    intro x
    rw [Hier_add_one, ← add_assoc, Hier_add_one]
    have : Hier (Hier g a) b = Hier g (a + b) := funext ih
    rw [this]
  | limit b hb ih =>
    intro x
    have hab : IsSuccLimit (a + b) := isSuccLimit_add a hb
    rw [Hier_limit _ hb, Hier_limit _ hab]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro μ
      rw [ih μ.1 μ.2 x]
      exact Ordinal.le_iSup (fun ν : Set.Iio (a + b) => Hier g ν.1 x)
        ⟨a + μ.1, (add_lt_add_iff_left a).2 μ.2⟩
    · apply Ordinal.iSup_le
      intro ν
      -- ν < a + b: either ν ≤ a, or ν = a + μ' with μ' < b
      rcases le_or_gt ν.1 a with h | h
      · have h0 : (0 : Ordinal.{0}) < b := pos_iff_ne_zero.2 hb.ne_bot
        have e : Hier (Hier g a) 0 x = Hier g a x := by rw [Hier_zero]
        calc Hier g ν.1 x ≤ Hier g a x := Hier_idx_mono hg x h
          _ = Hier (Hier g a) 0 x := e.symm
          _ ≤ _ := Ordinal.le_iSup (fun μ : Set.Iio b => Hier (Hier g a) μ.1 x) ⟨0, h0⟩
      · have hsub : a + (ν.1 - a) = ν.1 := Ordinal.add_sub_cancel_of_le h.le
        have hμ : ν.1 - a < b := by
          have : a + (ν.1 - a) < a + b := by rw [hsub]; exact ν.2
          exact (add_lt_add_iff_left a).1 this
        have e : Hier (Hier g a) (ν.1 - a) x = Hier g ν.1 x := by rw [ih _ hμ x, hsub]
        rw [← e]
        exact Ordinal.le_iSup (fun μ : Set.Iio b => Hier (Hier g a) μ.1 x) ⟨ν.1 - a, hμ⟩

/-- Continuity in the index along a sequence from below. -/
theorem Hier_iSup (a : Ordinal.{0}) {c : Ordinal.{0}} (f : ℕ → Ordinal.{0}) (hf : ∀ m, f m < c)
    (hsup : ⨆ m, f m = c) : ⨆ m, Hier g (f m) a = Hier g c a := by
  have hlim : IsSuccLimit c := by
    rcases zero_or_succ_or_isSuccLimit c with h | ⟨b, hb⟩ | h
    · exact absurd (hf 0) (by rw [h]; exact not_lt.2 zero_le)
    · exfalso
      have hle : ⨆ m, f m ≤ b := Ordinal.iSup_le fun m => by
        have := hf m
        rw [← hb] at this
        exact Order.lt_succ_iff.1 this
      rw [hsup, ← hb] at hle
      exact absurd hle (not_le.2 (Order.lt_succ b))
    · exact h
  rw [Hier_limit g hlim]
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun ν : Set.Iio c => Hier g ν.1 a) ⟨f m, hf m⟩
  · apply Ordinal.iSup_le
    intro ν
    have hν : ν.1 < ⨆ m, f m := by rw [hsup]; exact ν.2
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hν
    exact (Hier_idx_mono hg a hm.le).trans (Ordinal.le_iSup (fun m => Hier g (f m) a) m)

end hier2

/-! ### Part 2: terms, valuation, rules -/

/-- Unit forests with transfer markers. -/
inductive U3 : Type
  | nil : U3
  | child (init kids : U3) : U3
  | unit (init lam : U3) : U3
  | tr (init : U3) : U3

namespace U3

/-- Value of a term read as the items of a node, and operator of a term read as the limit
forest of a unit. -/
noncomputable def val3 : U3 → Ordinal.{0} × (Ordinal.{0} → Ordinal.{0})
  | nil => (0, fun t => t + ω ^ t)
  | child i k => ((val3 i).1 + ω ^ (val3 k).1, Hier (val3 i).2 (ω ^ (val3 k).1))
  | unit i l => ((val3 l).2 (val3 i).1, (val3 i).2)
  | tr i => ((val3 i).1, fun t => Hier (val3 i).2 (ω ^ t) t)

/-- The valuation. -/
noncomputable def t3 (x : U3) : Ordinal.{0} := (val3 x).1

/-- The operator of a limit forest. -/
noncomputable def op3 (x : U3) : Ordinal.{0} → Ordinal.{0} := (val3 x).2

theorem lt_op3 : ∀ (x : U3) (t : Ordinal.{0}), t < op3 x t
  | nil, t => lt_add_of_pos_right t (opow_pos t omega0_pos)
  | child i _, t => lt_Hier (lt_op3 i) _ t
  | unit i _, t => lt_op3 i t
  | tr i, t => lt_Hier (lt_op3 i) _ t

/-- `i` followed by `n` children (or limit rows) with items `c`. -/
def rep3 : ℕ → U3 → U3 → U3
  | 0, i, _ => i
  | n + 1, i, c => child (rep3 n i c) c

/-- `i` followed by `n` units with limit forest `l`. -/
def repUnit3 : ℕ → U3 → U3 → U3
  | 0, i, _ => i
  | n + 1, i, l => unit (repUnit3 n i l) l

/-- Number of transient steps. -/
def steps3 : U3 → ℕ
  | nil => 0
  | child _ k => steps3 k
  | unit i l =>
    match l with
    | nil => steps3 i + 1
    | child _ _ => steps3 l
    | unit _ _ => steps3 l
    | tr _ => steps3 i + 1
  | tr _ => 0

/-- The transient step.  New: a transfer row as last row becomes a limit row carrying a
copy of the items of the node. -/
def M3 : U3 → U3
  | nil => nil
  | child i k => child i (M3 k)
  | unit i l =>
    match l with
    | nil => child i i
    | child _ _ => unit i (M3 l)
    | unit _ _ => unit i (M3 l)
    | tr l' => unit i (child l' i)
  | tr i => tr i

/-- The fundamental sequence. -/
def E3 (m : ℕ) : U3 → U3
  | nil => nil
  | child i k =>
    match k with
    | nil => i
    | child c' d =>
      match d with
      | nil => rep3 (2 ^ m) i c'
      | child _ _ => child i (E3 m k)
      | unit _ _ => child i (E3 m k)
      | tr _ => child i (E3 m k)
    | unit _ _ => child i (E3 m k)
    | tr _ => child i (E3 m k)
  | unit i l =>
    match l with
    | nil => unit i nil
    | child l' d =>
      match d with
      | nil => repUnit3 (2 ^ m) i l'
      | child _ _ => unit i (E3 m l)
      | unit _ _ => unit i (E3 m l)
      | tr _ => unit i (E3 m l)
    | unit _ _ => unit i (E3 m l)
    | tr _ => unit i l
  | tr i => tr i

/-- Limit type. -/
def Lim3 : U3 → Prop
  | nil => False
  | child _ k => k ≠ nil ∧ steps3 k = 0
  | unit i l => l ≠ nil ∧ steps3 (unit i l) = 0
  | tr _ => False

mutual
/-- Well-formed as the items of a node. -/
inductive Ok : U3 → Prop
  | nil : Ok nil
  | child {i k : U3} : Ok i → Ok k → Ok (child i k)
  | unit {i l : U3} : Ok i → OkF l → Ok (unit i l)
/-- Well-formed as a limit forest: limit rows and transfer markers. -/
inductive OkF : U3 → Prop
  | nil : OkF nil
  | root {l k : U3} : OkF l → Ok k → OkF (child l k)
  | tr {l : U3} : OkF l → OkF (tr l)
end

theorem Lim3.steps_eq {x : U3} (h : Lim3 x) : steps3 x = 0 := by
  cases x with
  | nil => exact h.elim
  | child _ k => exact h.2
  | unit _ l => exact h.2
  | tr _ => exact h.elim

theorem leaf_or_lim3 {k : U3} (hok : Ok k) (hk : k ≠ nil) (hs : steps3 k = 0) :
    (∃ c', k = child c' nil) ∨ Lim3 k := by
  cases k with
  | nil => exact absurd rfl hk
  | child c' d =>
    by_cases hd : d = nil
    · exact Or.inl ⟨c', by rw [hd]⟩
    · exact Or.inr ⟨hd, hs⟩
  | unit c' l =>
    by_cases hl : l = nil
    · subst hl; simp [steps3] at hs
    · exact Or.inr ⟨hl, hs⟩
  | tr c' => cases hok

theorem E3_child_of_lim (m : ℕ) (i : U3) {k : U3} (hk : Lim3 k) :
    E3 m (child i k) = child i (E3 m k) := by
  cases k with
  | nil => exact hk.elim
  | child c' d =>
    cases d with
    | nil => exact absurd rfl hk.1
    | child _ _ => rfl
    | unit _ _ => rfl
    | tr _ => rfl
  | unit _ _ => rfl
  | tr _ => exact hk.elim

theorem E3_unit_child (m : ℕ) (i l' : U3) {d : U3} (hd : d ≠ nil) :
    E3 m (unit i (child l' d)) = unit i (E3 m (child l' d)) := by
  cases d with
  | nil => exact absurd rfl hd
  | child _ _ => rfl
  | unit _ _ => rfl
  | tr _ => rfl

theorem t3_rep3 (n : ℕ) (i c : U3) : t3 (rep3 n i c) = t3 i + ω ^ t3 c * n := by
  induction n with
  | zero => simp [rep3]
  | succ n ih =>
    show t3 (rep3 n i c) + ω ^ t3 c = _
    rw [ih, Nat.cast_succ, mul_add_one, add_assoc]

theorem op3_rep3 (n : ℕ) (l c : U3) : op3 (rep3 n l c) = Hier (op3 l) (ω ^ t3 c * n) := by
  induction n with
  | zero =>
    show op3 l = _
    rw [Nat.cast_zero, mul_zero, Hier_zero]
  | succ n ih =>
    show Hier (op3 (rep3 n l c)) (ω ^ t3 c) = _
    rw [ih, Nat.cast_succ, mul_add_one]
    exact funext fun x => Hier_add (lt_op3 l) _ _ x

theorem t3_repUnit3 (n : ℕ) (i l : U3) : t3 (repUnit3 n i l) = (op3 l)^[n] (t3 i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show op3 l (t3 (repUnit3 n i l)) = _
    rw [ih]

theorem ok_rep3 {i c : U3} (hi : Ok i) (hc : Ok c) : ∀ n, Ok (rep3 n i c)
  | 0 => hi
  | n + 1 => Ok.child (ok_rep3 hi hc n) hc

theorem okF_rep3 {l c : U3} (hl : OkF l) (hc : Ok c) : ∀ n, OkF (rep3 n l c)
  | 0 => hl
  | n + 1 => OkF.root (okF_rep3 hl hc n) hc

theorem ok_repUnit3 {i l : U3} (hi : Ok i) (hl : OkF l) : ∀ n, Ok (repUnit3 n i l)
  | 0 => hi
  | n + 1 => Ok.unit (ok_repUnit3 hi hl n) hl

/-- Well-formedness is kept by the transient step (items and limit forests). -/
theorem ok_M3 (x : U3) : (Ok x → Ok (M3 x)) ∧ (OkF x → OkF (M3 x)) := by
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
      | tr l' =>
        cases hl with
        | tr hl' => exact Ok.unit hi (OkF.root hl' hi)
  | tr i _ => exact ⟨fun h => (by cases h), fun h => h⟩

/-- Well-formedness is kept by the fundamental sequence. -/
theorem ok_E3 (m : ℕ) (x : U3) : (Ok x → Ok (E3 m x)) ∧ (OkF x → OkF (E3 m x)) := by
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
            | child hc _ => exact ok_rep3 hi hc _
          | child _ _ => exact Ok.child hi (ihk.1 hk)
          | unit _ _ => exact Ok.child hi (ihk.1 hk)
          | tr _ => exact Ok.child hi (ihk.1 hk)
        | unit _ _ => exact Ok.child hi (ihk.1 hk)
        | tr _ => cases hk
    · cases h with
      | root hl hk =>
        cases k with
        | nil => exact hl
        | child c' d =>
          cases d with
          | nil =>
            cases hk with
            | child hc _ => exact okF_rep3 hl hc _
          | child _ _ => exact OkF.root hl (ihk.1 hk)
          | unit _ _ => exact OkF.root hl (ihk.1 hk)
          | tr _ => exact OkF.root hl (ihk.1 hk)
        | unit _ _ => exact OkF.root hl (ihk.1 hk)
        | tr _ => cases hk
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
          | root hl' _ => exact ok_repUnit3 hi hl' _
        | child _ _ => exact Ok.unit hi (ihl.2 hl)
        | unit _ _ => exact Ok.unit hi (ihl.2 hl)
        | tr _ => exact Ok.unit hi (ihl.2 hl)
      | unit a b => cases hl
      | tr l' => exact Ok.unit hi hl
  | tr i _ => exact ⟨fun h => (by cases h), fun h => h⟩

/-- A transient step preserves the valuation (items) and the operator (limit forests). -/
theorem val_M3 (x : U3) :
    (Ok x → steps3 x ≠ 0 → t3 (M3 x) = t3 x) ∧ (OkF x → steps3 x ≠ 0 → op3 (M3 x) = op3 x) := by
  induction x with
  | nil => exact ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | child i k _ ihk =>
    refine ⟨fun h hs => ?_, fun h hs => ?_⟩
    · cases h with
      | child hi hk =>
        show t3 i + ω ^ t3 (M3 k) = t3 i + ω ^ t3 k
        rw [ihk.1 hk hs]
    · cases h with
      | root hl hk =>
        show Hier (op3 i) (ω ^ t3 (M3 k)) = Hier (op3 i) (ω ^ t3 k)
        rw [ihk.1 hk hs]
  | unit i l _ ihl =>
    refine ⟨fun h hs => ?_, fun h => by cases h⟩
    cases h with
    | unit hi hl =>
      cases l with
      | nil => rfl
      | child l' k =>
        show op3 (M3 (child l' k)) (t3 i) = op3 (child l' k) (t3 i)
        rw [ihl.2 hl hs]
      | unit a b => cases hl
      | tr l' => rfl
  | tr i _ => exact ⟨fun h => (by cases h), fun _ h => absurd rfl h⟩

/-- A transient step lowers the count by one. -/
theorem steps3_M3 (x : U3) :
    (Ok x → steps3 x ≠ 0 → steps3 (M3 x) + 1 = steps3 x) ∧
      (OkF x → steps3 x ≠ 0 → steps3 (M3 x) + 1 = steps3 x) := by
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
      | tr l' => rfl
  | tr i _ => exact ⟨fun h => (by cases h), fun _ h => absurd rfl h⟩

/-- Along the fundamental sequence: the valuation of items, and the operator of a limit
forest, are smaller and converge. -/
theorem E3_facts (x : U3) :
    (Ok x → Lim3 x → (∀ m, t3 (E3 m x) < t3 x) ∧ ⨆ m : ℕ, t3 (E3 (m + 1) x) = t3 x) ∧
    (OkF x → Lim3 x → (∀ m a, op3 (E3 m x) a < op3 x a) ∧
      ∀ a, ⨆ m : ℕ, op3 (E3 (m + 1) x) a = op3 x a) := by
  induction x with
  | nil => exact ⟨fun _ h => h.elim, fun _ h => h.elim⟩
  | child i k _ ihk =>
    refine ⟨fun h hL => ?_, fun h hL => ?_⟩
    · cases h with
      | child hi hk =>
        rcases leaf_or_lim3 hk hL.1 hL.2 with ⟨c', rfl⟩ | hkL
        · have e : ∀ m, t3 (E3 m (child i (child c' nil))) =
              t3 i + ω ^ t3 c' * ((2 ^ m : ℕ) : Ordinal) := fun m => t3_rep3 _ _ _
          have ho : t3 (child i (child c' nil)) = t3 i + ω ^ (t3 c' + 1) := by
            show t3 i + ω ^ (t3 c' + ω ^ (0 : Ordinal.{0})) = _
            rw [opow_zero]
          obtain ⟨f1, f2⟩ := U.rep_facts (t3 i) (t3 c')
          refine ⟨fun m => by rw [e, ho]; exact f1 _, ?_⟩
          simp only [e]
          rw [ho]; exact f2
        · obtain ⟨h1, h2⟩ := ihk.1 hk hkL
          have e : ∀ m, t3 (E3 m (child i k)) = t3 i + ω ^ t3 (E3 m k) := fun m => by
            rw [E3_child_of_lim m i hkL]; rfl
          refine ⟨fun m => ?_, ?_⟩
          · rw [e]
            exact (add_lt_add_iff_left _).2 ((opow_lt_opow_iff_right one_lt_omega0).2 (h1 m))
          · simp only [e]
            show _ = t3 i + ω ^ t3 k
            rw [← h2, (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
              (isNormal_add_right (t3 i)).map_iSup Ordinal.bddAbove_of_small]
    · cases h with
      | root hl hk =>
        rcases leaf_or_lim3 hk hL.1 hL.2 with ⟨c', rfl⟩ | hkL
        · -- the last limit row has a last leaf below it: the limit row is repeated
          have e : ∀ m, op3 (E3 m (child i (child c' nil))) =
              Hier (op3 i) (ω ^ t3 c' * ((2 ^ m : ℕ) : Ordinal)) := fun m => op3_rep3 _ _ _
          have ho : op3 (child i (child c' nil)) = Hier (op3 i) (ω ^ (t3 c' + 1)) := by
            show Hier (op3 i) (ω ^ (t3 c' + ω ^ (0 : Ordinal.{0}))) = _
            rw [opow_zero]
          obtain ⟨f1, f2⟩ := U.rep_facts 0 (t3 c')
          simp only [zero_add] at f1 f2
          refine ⟨fun m a => by rw [e, ho]; exact Hier_strict (lt_op3 i) a (f1 _), fun a => ?_⟩
          simp only [e]
          rw [ho]
          exact Hier_iSup (lt_op3 i) a (fun m => ω ^ t3 c' * ((2 ^ (m + 1) : ℕ) : Ordinal))
            (fun m => f1 _) f2
        · obtain ⟨h1, h2⟩ := ihk.1 hk hkL
          have e : ∀ m, op3 (E3 m (child i k)) = Hier (op3 i) (ω ^ t3 (E3 m k)) := fun m => by
            rw [E3_child_of_lim m i hkL]; rfl
          have ho : op3 (child i k) = Hier (op3 i) (ω ^ t3 k) := rfl
          have hlt : ∀ m, ω ^ t3 (E3 m k) < ω ^ t3 k := fun m =>
            (opow_lt_opow_iff_right one_lt_omega0).2 (h1 m)
          have hsup : ⨆ m : ℕ, ω ^ t3 (E3 (m + 1) k) = ω ^ t3 k := by
            rw [← h2]
            exact ((isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small).symm
          refine ⟨fun m a => by rw [e, ho]; exact Hier_strict (lt_op3 i) a (hlt m), fun a => ?_⟩
          simp only [e]
          rw [ho]
          exact Hier_iSup (lt_op3 i) a (fun m => ω ^ t3 (E3 (m + 1) k)) (fun m => hlt _) hsup
  | unit i l _ ihl =>
    refine ⟨fun h hL => ?_, fun h => by cases h⟩
    cases h with
    | unit hi hl =>
      cases l with
      | nil => exact absurd rfl hL.1
      | child l' d =>
        by_cases hd : d = nil
        · subst hd
          -- a leaf limit row: the unit is repeated, markers and all
          have e : ∀ m, t3 (E3 m (unit i (child l' nil))) = (op3 l')^[2 ^ m] (t3 i) :=
            fun m => t3_repUnit3 _ _ _
          have ho : t3 (unit i (child l' nil)) = ⨆ n : ℕ, (op3 l')^[n] (t3 i) := by
            show Hier (op3 l') (ω ^ (0 : Ordinal.{0})) (t3 i) = _
            rw [opow_zero]
            have := Hier_add_one (op3 l') 0 (t3 i)
            rwa [zero_add, Hier_zero] at this
          obtain ⟨f1, f2⟩ := iter_facts (lt_op3 l') (t3 i)
          refine ⟨fun m => by rw [e, ho]; exact f1 _, ?_⟩
          simp only [e]
          rw [ho]; exact f2
        · have hLl : Lim3 (child l' d) := ⟨hd, hL.2⟩
          obtain ⟨h1, h2⟩ := ihl.2 hl hLl
          have e : ∀ m, t3 (E3 m (unit i (child l' d))) = op3 (E3 m (child l' d)) (t3 i) :=
            fun m => by rw [E3_unit_child m i l' hd]; rfl
          refine ⟨fun m => by rw [e]; exact h1 m (t3 i), ?_⟩
          simp only [e]
          exact h2 (t3 i)
      | unit a b => cases hl
      | tr l' => exact absurd hL.2 (Nat.succ_ne_zero _)
  | tr i _ => exact ⟨fun h => (by cases h), fun _ h => h.elim⟩

end U3

open U3

/-! ### Part 3: rank = valuation -/

/-- Qi's rank (Definition 4.10) over the rules on `U3`. -/
inductive HasRankU3 : U3 → Ordinal.{0} → Prop
  | nil : HasRankU3 U3.nil 0
  | succ {i : U3} {α : Ordinal.{0}} : HasRankU3 i α → HasRankU3 (U3.child i U3.nil) (α + 1)
  | trans {x : U3} {α : Ordinal.{0}} : steps3 x ≠ 0 → HasRankU3 (M3 x) α → HasRankU3 x α
  | lim {x : U3} (hx : Lim3 x) (f : ℕ → Ordinal.{0}) :
      (∀ m, HasRankU3 (E3 (m + 1) x) (f m)) → HasRankU3 x (⨆ m, f m)

theorem hasRankU3_t : ∀ (α : Ordinal.{0}) (n : ℕ) (x : U3),
    Ok x → t3 x = α → steps3 x = n → HasRankU3 x (t3 x) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ihα =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro x hok hx hn
      by_cases hs : steps3 x = 0
      · have limit_case : Lim3 x → HasRankU3 x (t3 x) := by
          intro hL
          obtain ⟨h1, h2⟩ := (E3_facts x).1 hok hL
          have key := HasRankU3.lim hL (fun m => t3 (E3 (m + 1) x))
            (fun m => ihα _ (hx ▸ h1 (m + 1)) _ _ ((ok_E3 (m + 1) x).1 hok) rfl rfl)
          rw [h2] at key
          exact key
        cases x with
        | nil => exact HasRankU3.nil
        | child i k =>
          by_cases hk : k = U3.nil
          · subst hk
            cases hok with
            | child hi _ =>
              have ht : t3 (U3.child i U3.nil) = t3 i + 1 := by
                show t3 i + ω ^ (0 : Ordinal.{0}) = _
                rw [opow_zero]
              have hlt : t3 i < α := by rw [← hx, ht]; exact lt_add_one _
              have := HasRankU3.succ (ihα (t3 i) hlt _ i hi rfl rfl)
              rw [ht]; exact this
          · exact limit_case ⟨hk, hs⟩
        | unit i l =>
          by_cases hl : l = U3.nil
          · subst hl; simp [steps3] at hs
          · exact limit_case ⟨hl, hs⟩
        | tr i => cases hok
      · have h1 := (val_M3 x).1 hok hs
        have h2 := (steps3_M3 x).1 hok hs
        have := ihn (steps3 (M3 x)) (by omega) (M3 x) ((ok_M3 x).1 hok) (h1.trans hx) rfl
        rw [h1] at this
        exact HasRankU3.trans hs this

/-- **Theorem J for transfer rows**: every well-formed term has rank its operator
valuation. -/
theorem theorem_J3 {x : U3} (h : Ok x) : HasRankU3 x (t3 x) := hasRankU3_t _ _ x h rfl rfl

theorem hasRankU3_unique {x : U3} {α β : Ordinal.{0}} (h1 : HasRankU3 x α) (h2 : HasRankU3 x β) :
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

theorem hasRankU3_iff {x : U3} (h : Ok x) (α : Ordinal.{0}) : HasRankU3 x α ↔ α = t3 x :=
  ⟨fun h' => hasRankU3_unique h' (theorem_J3 h), fun h' => h' ▸ theorem_J3 h⟩

/-! ### Two named terms -/

/-- Root, child, and on the child one unit with limit forest `F`. -/
def wrap3 (F : U3) : U3 := .child .nil (.child .nil (.unit .nil F))

/-- `Θ₂`: `p_ep` with one transfer row before its limit row. -/
def theta2 : U3 := wrap3 (.child (.tr .nil) .nil)

theorem ok_theta2 : Ok theta2 :=
  Ok.child Ok.nil (Ok.child Ok.nil (Ok.unit Ok.nil (OkF.root (OkF.tr OkF.nil) Ok.nil)))

theorem iter_eq_useq : ∀ n : ℕ, (op3 (U3.tr U3.nil))^[n] 0 = useq n
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', iter_eq_useq n]
    rfl

/-- The value of `Θ₂` is `φ(2,0)`. -/
theorem t3_theta2 : t3 theta2 = veblen 2 0 := by
  have hu : t3 (U3.unit U3.nil (U3.child (U3.tr U3.nil) U3.nil)) = phi20 := by
    show Hier (op3 (U3.tr U3.nil)) (ω ^ (0 : Ordinal.{0})) 0 = _
    rw [opow_zero]
    have h := Hier_add_one (op3 (U3.tr U3.nil)) 0 0
    rw [zero_add, Hier_zero] at h
    rw [h]
    simp only [iter_eq_useq]
    exact iSup_useq
  show (0 : Ordinal.{0}) + ω ^ ((0 : Ordinal.{0}) + ω ^ t3 (U3.unit U3.nil (U3.child (U3.tr U3.nil) U3.nil))) = _
  rw [hu, zero_add, zero_add, opow_phi20, opow_phi20]

/-- **`Θ₂` has rank `φ(2,0)`** over the rules. -/
theorem rank_theta2 : HasRankU3 theta2 (veblen 2 0) := by
  rw [← t3_theta2]; exact theorem_J3 ok_theta2

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.theorem_J3
#print axioms LogicUnity.TrackA.hasRankU3_iff
#print axioms LogicUnity.TrackA.rank_theta2
