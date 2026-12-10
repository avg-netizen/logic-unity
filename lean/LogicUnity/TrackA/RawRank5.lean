import LogicUnity.TrackA.RawMarkerM
import LogicUnity.TrackA.RawOmega

/-!
# LogicUnity.TrackA.RawRank5

Ranks of marker forests from Qi's literal rows (notes A-R33).

* `raw_of_U5` — the term rank relation `HasRankU5` is Qi's rank relation on the patterns.
* `raw_rank5` — for a whole-pattern term: `HasRankRaw (pat5 x) α ↔ α = t5 x`.
* `raw_rank4_range` — the ranks of the patterns of marker forests (`U4`), computed by
  Qi's operations on the literal rows, are exactly the ordinals below `Γ₀`.
* `raw_rank_gamma0` — the seven literal rows
  `(0,1,2)/1 (0,1,2,3)/1 (0,1,2,3,4)/2 (0,1,2,3,4,5)/3 (0,1,2,5,6)/2 (0,1,2,6,7)/2 (2,6,7,8)/1`
  have rank `Γ₀`.
-/

namespace LogicUnity.TrackA.Raw

open Ordinal U5

/-! ### Whole-pattern terms are closed under the rules -/

theorem wf5_rep5 {i c : U5} (hi : Wf5 i) (hc : Wf5 c) : ∀ n : ℕ, Wf5 (rep5 n i c)
  | 0 => hi
  | n + 1 => Wf5.child (wf5_rep5 hi hc n) hc

theorem wfF5_rep5 {l c : U5} (hl : WfF5 l) (hc : Wf5 c) : ∀ n : ℕ, WfF5 (rep5 n l c)
  | 0 => hl
  | n + 1 => WfF5.root (wfF5_rep5 hl hc n) hc

theorem kids5_rep5 {i c : U5} (hi : Kids5 i) (hc : Wf5 c) : ∀ n : ℕ, Kids5 (rep5 n i c)
  | 0 => hi
  | n + 1 => Kids5.child (kids5_rep5 hi hc n) hc

theorem top5_rep5 {i c : U5} (hi : Top5 i) (hc : Kids5 c) : ∀ n : ℕ, Top5 (rep5 n i c)
  | 0 => hi
  | n + 1 => Top5.child (top5_rep5 hi hc n) hc

theorem wf5_repUnit5 {i l : U5} (hi : Wf5 i) (hl : WfF5 l) : ∀ n : ℕ, Wf5 (repUnit5 n i l)
  | 0 => hi
  | n + 1 => Wf5.unit (wf5_repUnit5 hi hl n) hl

theorem wfF5_repTr5 {l k : U5} (hl : WfF5 l) (hk : Kids5 k) : ∀ n : ℕ, WfF5 (repTr5 n l k)
  | 0 => hl
  | n + 1 => WfF5.tr (wfF5_repTr5 hl hk n) hk

theorem wf5_M5 (x : U5) :
    (Wf5 x → Wf5 (M5 x)) ∧ (WfF5 x → WfF5 (M5 x)) ∧ (Kids5 x → Kids5 (M5 x)) := by
  induction x with
  | nil => exact ⟨fun h => h, fun h => h, fun h => h⟩
  | child i k _ ihk =>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · cases h with
      | child hi hk => exact Wf5.child hi (ihk.1 hk)
    · cases h with
      | root hl hk => exact WfF5.root hl (ihk.1 hk)
    · cases h with
      | child hi hk => exact Kids5.child hi (ihk.1 hk)
  | unit i l _ ihl =>
    refine ⟨fun h => ?_, fun h => (by cases h), fun h => (by cases h)⟩
    cases h with
    | unit hi hl =>
      cases l with
      | nil => exact Wf5.child hi hi
      | child l' k => exact Wf5.unit hi (ihl.2.1 hl)
      | unit a b => cases hl
      | tr l' k =>
        by_cases hk : k = nil
        · subst hk
          cases hl with
          | tr hl' _ => exact Wf5.unit hi (WfF5.root hl' hi)
        · rw [M5_unit_tr i l' hk]; exact Wf5.unit hi (ihl.2.1 hl)
      | trc l' k' =>
        cases hl with
        | trc hl' hk' => exact Wf5.unit hi (WfF5.tr hl' (Kids5.child hk' hi))
  | tr i k _ ihk =>
    refine ⟨fun h => (by cases h), fun h => ?_, fun h => (by cases h)⟩
    cases h with
    | tr hl hk => exact WfF5.tr hl (ihk.2.2 hk)
  | trc i k _ _ => exact ⟨fun h => (by cases h), fun h => h, fun h => (by cases h)⟩

theorem wf5_E5 (m : ℕ) (x : U5) :
    (Wf5 x → Wf5 (E5 m x)) ∧ (WfF5 x → WfF5 (E5 m x)) ∧ (Kids5 x → Kids5 (E5 m x)) := by
  induction x with
  | nil => exact ⟨fun h => h, fun h => h, fun h => h⟩
  | child i k _ ihk =>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · cases h with
      | child hi hk =>
        cases k with
        | nil => exact hi
        | child c' d =>
          cases d with
          | nil =>
            cases hk with
            | child hc _ => exact wf5_rep5 hi hc _
          | child _ _ => exact Wf5.child hi (ihk.1 hk)
          | unit _ _ => exact Wf5.child hi (ihk.1 hk)
          | tr _ _ => exact Wf5.child hi (ihk.1 hk)
          | trc _ _ => exact Wf5.child hi (ihk.1 hk)
        | unit _ _ => exact Wf5.child hi (ihk.1 hk)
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
            | child hc _ => exact wfF5_rep5 hl hc _
          | child _ _ => exact WfF5.root hl (ihk.1 hk)
          | unit _ _ => exact WfF5.root hl (ihk.1 hk)
          | tr _ _ => exact WfF5.root hl (ihk.1 hk)
          | trc _ _ => exact WfF5.root hl (ihk.1 hk)
        | unit _ _ => exact WfF5.root hl (ihk.1 hk)
        | tr _ _ => cases hk
        | trc _ _ => cases hk
    · cases h with
      | child hi hk =>
        cases k with
        | nil => exact hi
        | child c' d =>
          cases d with
          | nil =>
            cases hk with
            | child hc _ => exact kids5_rep5 hi hc _
          | child _ _ => exact Kids5.child hi (ihk.1 hk)
          | unit _ _ => exact Kids5.child hi (ihk.1 hk)
          | tr _ _ => exact Kids5.child hi (ihk.1 hk)
          | trc _ _ => exact Kids5.child hi (ihk.1 hk)
        | unit _ _ => exact Kids5.child hi (ihk.1 hk)
        | tr _ _ => cases hk
        | trc _ _ => cases hk
  | unit i l _ ihl =>
    refine ⟨fun h => ?_, fun h => (by cases h), fun h => (by cases h)⟩
    cases h with
    | unit hi hl =>
      cases l with
      | nil => exact Wf5.unit hi hl
      | child l' d =>
        cases d with
        | nil =>
          cases hl with
          | root hl' _ => exact wf5_repUnit5 hi hl' _
        | child _ _ => exact Wf5.unit hi (ihl.2.1 hl)
        | unit _ _ => exact Wf5.unit hi (ihl.2.1 hl)
        | tr _ _ => exact Wf5.unit hi (ihl.2.1 hl)
        | trc _ _ => exact Wf5.unit hi (ihl.2.1 hl)
      | unit a b => cases hl
      | tr l' k =>
        by_cases hk : k = nil
        · subst hk; exact Wf5.unit hi hl
        · rw [E5_unit_tr m i l' hk]; exact Wf5.unit hi (ihl.2.1 hl)
      | trc _ _ => exact Wf5.unit hi hl
  | tr i k _ ihk =>
    refine ⟨fun h => (by cases h), fun h => ?_, fun h => (by cases h)⟩
    cases h with
    | tr hl hk =>
      cases k with
      | nil => exact WfF5.tr hl hk
      | child k' d =>
        cases d with
        | nil =>
          cases hk with
          | child hk' _ => exact wfF5_repTr5 hl hk' _
        | child _ _ => exact WfF5.tr hl (ihk.2.2 hk)
        | unit _ _ => exact WfF5.tr hl (ihk.2.2 hk)
        | tr _ _ => exact WfF5.tr hl (ihk.2.2 hk)
        | trc _ _ => exact WfF5.tr hl (ihk.2.2 hk)
      | unit _ _ => cases hk
      | tr _ _ => cases hk
      | trc _ _ => cases hk
  | trc i k _ _ => exact ⟨fun h => (by cases h), fun h => h, fun h => (by cases h)⟩

theorem top5_M5 {x : U5} (h : Top5 x) : Top5 (M5 x) := by
  cases h with
  | nil => exact Top5.nil
  | child hi hk => exact Top5.child hi ((wf5_M5 _).2.2 hk)

theorem top5_E5 (m : ℕ) {x : U5} (h : Top5 x) : Top5 (E5 m x) := by
  cases h with
  | nil => exact Top5.nil
  | @child i k hi hk =>
    cases k with
    | nil => exact hi
    | child c' d =>
      cases d with
      | nil =>
        cases hk with
        | child hc' _ => exact top5_rep5 hi hc' _
      | child _ _ => exact Top5.child hi ((wf5_E5 m _).2.2 hk)
      | unit _ _ => exact Top5.child hi ((wf5_E5 m _).2.2 hk)
      | tr _ _ => exact Top5.child hi ((wf5_E5 m _).2.2 hk)
      | trc _ _ => exact Top5.child hi ((wf5_E5 m _).2.2 hk)
    | unit _ _ => cases hk
    | tr _ _ => cases hk
    | trc _ _ => cases hk

/-! ### The rank theorems from the literal rows -/

/-- The term rank relation is Qi's rank relation on the patterns. -/
theorem raw_of_U5 {x : U5} {α : Ordinal.{0}} (h : HasRankU5 x α) :
    Top5 x → HasRankRaw (pat5 x) α := by
  induction h with
  | nil => intro _; exact HasRankRaw.zero rfl
  | @succ i α _ ih =>
    intro hx
    have hi : Top5 i := by
      cases hx with
      | child hi _ => exact hi
    have e : pat5 (.child i .nil) = base ++ enc5 i 0 0 0 3 ++ [nodeRow 0 (3 + size5 i)] := by
      simp [pat5, enc5, List.append_assoc]
    refine HasRankRaw.succ ?_ ?_
    · rw [e, case_node]; rfl
    · rw [e, List.dropLast_concat]; exact ih hi
  | @trans x α hs _ ih =>
    intro hx
    exact HasRankRaw.trans (case_pat5_trans hx hs) (M_pat5 hx hs) (ih (top5_M5 hx))
  | @lim x hl f _ ih =>
    intro hx
    exact HasRankRaw.lim f (fun m => pat5 (E5 (m + 1) x)) (case_pat5_lim hx.ok hl)
      (fun m => E_pat5 (m + 1) hx.ok hl) (fun m => ih m (top5_E5 (m + 1) hx))

/-- **Theorem J for marker forests with a pending copy, from Qi's literal rows.** -/
theorem raw_theorem_J5 {x : U5} (hx : Top5 x) : HasRankRaw (pat5 x) (t5 x) :=
  raw_of_U5 (theorem_J5 hx.ok) hx

/-- Qi's rank of the pattern of a whole-pattern term is exactly its valuation. -/
theorem raw_rank5 {x : U5} (hx : Top5 x) (α : Ordinal.{0}) :
    HasRankRaw (pat5 x) α ↔ α = t5 x :=
  ⟨fun h => hasRankRaw_unique h (raw_theorem_J5 hx), fun h => h ▸ raw_theorem_J5 hx⟩

/-! ### Marker forests (`U4`): the range from the rows -/

/-- A marker forest as a term of `U5` (no pending copy). -/
def emb : U4 → U5
  | .nil => .nil
  | .child i k => .child (emb i) (emb k)
  | .unit i l => .unit (emb i) (emb l)
  | .tr i k => .tr (emb i) (emb k)

theorem val5_emb : ∀ x : U4, U5.val5 (emb x) = U4.val4 x
  | .nil => rfl
  | .child i k => by simp [emb, U5.val5, U4.val4, val5_emb i, val5_emb k]
  | .unit i l => by simp [emb, U5.val5, U4.val4, val5_emb i, val5_emb l]
  | .tr i k => by simp [emb, U5.val5, U4.val4, val5_emb i, val5_emb k]

theorem t5_emb (x : U4) : t5 (emb x) = U4.t4 x := congrArg Prod.fst (val5_emb x)

theorem emb_wf (x : U4) :
    (Wf x → Wf5 (emb x)) ∧ (WfF x → WfF5 (emb x)) ∧ (Kids x → Kids5 (emb x)) := by
  induction x with
  | nil => exact ⟨fun _ => Wf5.nil, fun _ => WfF5.nil, fun _ => Kids5.nil⟩
  | child i k ihi ihk =>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · cases h with
      | child hi hk => exact Wf5.child (ihi.1 hi) (ihk.1 hk)
    · cases h with
      | root hl hk => exact WfF5.root (ihi.2.1 hl) (ihk.1 hk)
    · cases h with
      | child hi hk => exact Kids5.child (ihi.2.2 hi) (ihk.1 hk)
  | unit i l ihi ihl =>
    refine ⟨fun h => ?_, fun h => (by cases h), fun h => (by cases h)⟩
    cases h with
    | unit hi hl => exact Wf5.unit (ihi.1 hi) (ihl.2.1 hl)
  | tr i k ihi ihk =>
    refine ⟨fun h => (by cases h), fun h => ?_, fun h => (by cases h)⟩
    cases h with
    | tr hl hk => exact WfF5.tr (ihi.2.1 hl) (ihk.2.2 hk)

theorem emb_top {x : U4} (h : Top4 x) : Top5 (emb x) := by
  induction h with
  | nil => exact Top5.nil
  | child _ hk ih => exact Top5.child ih ((emb_wf _).2.2 hk)

/-- The pattern of a marker forest: its literal rows. -/
def pat4 (x : U4) : Pat := pat5 (emb x)

/-- Qi's rank of the pattern of a marker forest, on the literal rows, is its valuation. -/
theorem raw_rank4 {x : U4} (hx : Top4 x) (α : Ordinal.{0}) :
    HasRankRaw (pat4 x) α ↔ α = U4.t4 x := by
  unfold pat4
  rw [raw_rank5 (emb_top hx), t5_emb]

/-- **The ranks of the patterns of marker forests, computed by Qi's operations on the
literal rows, are exactly the ordinals below the Feferman–Schütte ordinal `Γ₀`.** -/
theorem raw_rank4_range (α : Ordinal.{0}) :
    (∃ x : U4, Top4 x ∧ HasRankRaw (pat4 x) α) ↔ α < Γ₀ :=
  ⟨fun ⟨x, hx, h⟩ => by rw [(raw_rank4 hx α).1 h]; exact t4_lt_gamma hx.ok,
    fun h => by
      obtain ⟨x, hx, e⟩ := top4_surjective α h
      exact ⟨x, hx, (raw_rank4 hx α).2 e.symm⟩⟩

/-! ### The seven-row pattern -/

theorem top5_gammaEnd : Top5 gammaEnd :=
  Top5.child (Top5.child (Top5.child Top5.nil (Kids5.child Kids5.nil Wf5.nil)) Kids5.nil)
    (Kids5.child Kids5.nil
      (Wf5.unit Wf5.nil (WfF5.root (WfF5.trc WfF5.nil Kids5.nil) Wf5.nil)))

/-- The end pattern of the seven-row pattern has rank `Γ₀` on its literal rows. -/
theorem raw_rank_gammaEnd : HasRankRaw (pat5 gammaEnd) Γ₀ :=
  raw_of_U5 ((rank_gammaEnd Γ₀).2 rfl) top5_gammaEnd

/-- **The seven-row pattern `N(0) N(3) N(0) N(0) C(2,6)` has rank `Γ₀` under Qi's
operations on its literal rows.** -/
theorem raw_rank_gamma0 :
    HasRankRaw [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3),
      ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 6, 7], 2), ([2, 6, 7, 8], 1)] Γ₀ := by
  have h := raw_rank_gammaEnd
  have e : pat5 gammaEnd = [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 3, 4, 5], 3), ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 6, 7], 2),
      ([0, 1, 2, 6, 7, 8], 3), ([6, 7, 8, 9], 1), ([6, 7, 8, 9, 10], 2),
      ([6, 7, 8, 9, 10, 11], 3), ([0, 1, 2, 8, 11, 12], 3)] := by
    decide
  rw [e] at h
  exact rank_trans3 (by decide)
    (by decide : M _ = some [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 3, 4, 5], 3), ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 6, 7], 2),
      ([0, 1, 2, 6, 7, 8], 3), ([0, 1, 2, 6, 7, 8, 9], 3)])
    (by decide)
    (by decide : M _ = some [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 3, 4, 5], 3), ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 6, 7], 2),
      ([0, 1, 2, 6, 7, 8], 3), ([6, 7, 8, 9], 1), ([6, 7, 8, 9, 10], 2),
      ([6, 7, 8, 9, 10, 11], 3), ([6, 7, 8, 11, 12], 2)])
    (by decide) (by decide) h

end LogicUnity.TrackA.Raw

#print axioms LogicUnity.TrackA.Raw.raw_rank5
#print axioms LogicUnity.TrackA.Raw.raw_rank4_range
#print axioms LogicUnity.TrackA.Raw.raw_rank_gamma0
