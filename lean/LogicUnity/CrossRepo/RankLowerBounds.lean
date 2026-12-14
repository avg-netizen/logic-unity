import LogicUnity.CrossRepo.RawValidCallOrder
import Mathlib.SetTheory.Ordinal.Notation
import LogicUnity.CrossRepo.DeepPairsExact
import LogicUnity.CrossRepo.BOCutSeries

/-! # Lower bounds from rank existence (front 4, two-sided calibration)

`Ranked P` is, on valid patterns, accessibility of `P` in the literal call
relation `StepR rawStep` (`RawBLPWellFormed.ranked_iff_acc`).  This file
records the combinatorial core of the reverse-mathematics reading
"Ranked(P) ⊢ WO(notation)".

1. `acc_notation_of_acc_calls` / `acc_calls_of_acc_notation`: an abstract
   transfer.  If a notation map `ρ` on a class of call-tree nodes is
   *cofinal* (every notation below `ρ x` is dominated by `ρ` of some call
   of `x`), accessibility of the call tree gives accessibility of the
   notation; if `ρ` strictly *descends* along calls, the converse holds.
   Neither proof uses well-foundedness of anything but the hypothesis.
2. `ranked_cofinal`, `ranked_child_le`: every exact rank `HasRankRaw p α`
   is cofinal and monotone along literal calls, so each exact-rank theorem
   already contains the semantic half of a lower bound.
3. Forest patterns against Cantor normal form (`ONote`, Mathlib):
   `forest_ranked_iff` : `Acc (StepR rawStep) (pat x) ↔ Acc (·<·) (ofF x)`;
   `wo_onote_of_forests_ranked` : ranks for all forest patterns give
   well-foundedness of `ONote` (the ε₀ notation system);
   `wo_onote_of_universal` : `WellFounded AddressLT` (equivalently rank
   existence for all valid patterns) gives the same.

Caveat on reading: inside Lean, `ONote.lt` is defined through ordinal values,
so the conclusions are also provable directly.  The content is the *route*:
the proofs go through the call-tree hypothesis and the explicit maps
`ofF`, `toF` (computable), which is what an RCA₀ formalization replays. -/
namespace LogicUnity.CrossRepo.RankLowerBounds

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder

/-! ## 1. Abstract transfer -/

section Template

variable {S X N : Type*} (step : S → ℕ → Option S) (e : X → S) (ρ : X → N)
  (lt : N → N → Prop)

/-- **Lower-bound transfer.** Cofinality of `ρ` along calls turns an
accessible call tree into an accessible notation. -/
theorem acc_notation_of_acc_calls
    (cof : ∀ x a, lt a (ρ x) → ∃ j y, step (e x) j = some (e y) ∧ ∀ b, lt b a → lt b (ρ y))
    {p : S} (h : Acc (StepR step) p) : ∀ x, e x = p → Acc lt (ρ x) := by
  induction h with
  | intro p _ ih =>
    intro x hx
    refine .intro _ ?_
    intro a ha
    obtain ⟨j, y, hj, hy⟩ := cof x a ha
    have child : StepR step (e y) p := ⟨j, hx ▸ hj⟩
    refine .intro _ ?_
    intro b hb
    exact (ih (e y) child y rfl).inv (hy b hb)

/-- **Upper-bound transfer.** Strict descent of `ρ` along calls turns an
accessible notation into an accessible call tree. -/
theorem acc_calls_of_acc_notation
    (down : ∀ x j q, step (e x) j = some q → ∃ y, q = e y ∧ lt (ρ y) (ρ x))
    {n : N} (h : Acc lt n) : ∀ x, ρ x = n → Acc (StepR step) (e x) := by
  induction h with
  | intro n _ ih =>
    intro x hx
    refine .intro _ ?_
    rintro q ⟨j, hj⟩
    obtain ⟨y, rfl, hy⟩ := down x j q hj
    exact ih (ρ y) (hx ▸ hy) y rfl

end Template

/-! ## 2. Every exact rank is cofinal and monotone along literal calls -/

theorem ranked_cofinal {p : Pat} {α : Ordinal.{0}} (h : HasRankRaw p α)
    {γ : Ordinal.{0}} (hγ : γ < α) :
    ∃ j q β, rawStep p j = some q ∧ HasRankRaw q β ∧ γ ≤ β := by
  cases h with
  | zero _ => exact absurd hγ not_lt_zero
  | del hc r => exact ⟨0, _, _, by simp [rawStep, hc], r, hγ.le⟩
  | succ hc r => exact ⟨0, _, _, by simp [rawStep, hc], r, Order.lt_add_one_iff.mp hγ⟩
  | lim f q hc hq hr =>
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hγ
    exact ⟨m, q m, f m, by simpa [rawStep, hc] using hq m, hr m, hm.le⟩
  | trans hc hM r => exact ⟨0, _, _, by simp [rawStep, hc, hM], r, hγ.le⟩

theorem ranked_child_le {p q : Pat} {α β : Ordinal.{0}} (h : HasRankRaw p α) {j : ℕ}
    (hs : rawStep p j = some q) (hq : HasRankRaw q β) : β ≤ α := by
  cases h with
  | zero hc => simp [rawStep, hc] at hs
  | del hc r =>
    have e : p.dropLast = q := by
      by_cases j0 : j = 0
      · simpa [rawStep, hc, j0] using hs
      · simp [rawStep, hc, j0] at hs
    exact (hasRankRaw_unique hq (e ▸ r)).le
  | succ hc r =>
    have e : p.dropLast = q := by
      by_cases j0 : j = 0
      · simpa [rawStep, hc, j0] using hs
      · simp [rawStep, hc, j0] at hs
    exact (hasRankRaw_unique hq (e ▸ r)).le.trans (Order.le_succ _)
  | lim f qs hc hq' hr =>
    have hm : E p (j + 1) = some q := by simpa [rawStep, hc] using hs
    have e : qs j = q := Option.some.inj ((hq' j).symm.trans hm)
    rw [hasRankRaw_unique hq (e ▸ hr j)]
    exact Ordinal.le_iSup f j
  | trans hc hM r =>
    rename_i q'
    have e : q' = q := by
      by_cases j0 : j = 0
      · simpa [rawStep, hc, j0, hM] using hs
      · simp [rawStep, hc, j0] at hs
    exact (hasRankRaw_unique hq (e ▸ r)).le

/-! ## 3. Forest patterns and Cantor normal form below ε₀ -/

/-- Concatenation of ordered forests (snoc lists). -/
def fapp : F → F → F
  | x, .nil => x
  | x, .snoc i c => .snoc (fapp x i) c

theorem o_fapp (x : F) : ∀ y : F, (fapp x y).o = x.o + y.o
  | .nil => by simp [fapp, F.o]
  | .snoc i c => by simp [fapp, F.o, o_fapp x i, add_assoc]

/-- Cantor normal form notation → forest: `ω^e·n + a` is `n` trees with
children `toF e`, followed by `toF a`. -/
def toF : ONote → F
  | .zero => .nil
  | .oadd e n a => fapp (F.rep n .nil (toF e)) (toF a)

theorem o_toF : ∀ a : ONote, (toF a).o = a.repr
  | .zero => rfl
  | .oadd e n a => by
    simp [toF, o_fapp, F.o_rep, o_toF e, o_toF a, F.o]

/-- Forest → Cantor normal form, computed by `ONote` addition. -/
def ofF : F → ONote
  | .nil => 0
  | .snoc i c => ofF i + ONote.oadd (ofF c) 1 0

theorem ofF_nf : ∀ x : F, (ofF x).NF
  | .nil => ONote.NF.zero
  | .snoc i c => by
    haveI := ofF_nf i
    haveI := ofF_nf c
    exact ONote.add_nf _ _

theorem repr_ofF : ∀ x : F, (ofF x).repr = x.o
  | .nil => rfl
  | .snoc i c => by
    haveI := ofF_nf i
    haveI := ofF_nf c
    simp [ofF, F.o, ONote.repr_add, repr_ofF i, repr_ofF c]

theorem pat_leaf_dropLast (i : F) : (pat (.snoc i .nil)).dropLast = pat i := by
  rw [pat_snoc_leaf, List.dropLast_concat]; rfl

theorem case_pat_leaf (i : F) : case (pat (.snoc i .nil)) = .successor := by
  rw [pat_snoc_leaf, case_node]; rfl

theorem case_pat_nil : case (pat .nil) = .zero := rfl

/-- The literal calls of a forest pattern. -/
theorem rawStep_pat_leaf (i : F) (j : ℕ) :
    rawStep (pat (.snoc i .nil)) j = if j = 0 then some (pat i) else none := by
  simp [rawStep, case_pat_leaf, pat_leaf_dropLast]

theorem rawStep_pat_limit (i c : F) (hc : c ≠ .nil) (j : ℕ) :
    rawStep (pat (.snoc i c)) j = some (pat (F.E (j + 1) (.snoc i c))) := by
  simp [rawStep, case_pat_limit i c hc, E_pat (j + 1) i c hc]

/-- Calls of a forest pattern are forest patterns of smaller notation. -/
theorem forest_down (x : F) (j : ℕ) (q : Pat) (hs : rawStep (pat x) j = some q) :
    ∃ y, q = pat y ∧ ofF y < ofF x := by
  simp only [ONote.lt_def]
  cases x with
  | nil => simp [rawStep, case_pat_nil] at hs
  | snoc i c =>
    by_cases hc : c = .nil
    · subst hc
      rw [rawStep_pat_leaf] at hs
      by_cases j0 : j = 0
      · simp only [j0, if_true, Option.some.injEq] at hs
        refine ⟨i, hs.symm, ?_⟩
        simp [repr_ofF, F.o]
      · simp [j0] at hs
    · rw [rawStep_pat_limit i c hc] at hs
      refine ⟨_, (Option.some.inj hs).symm, ?_⟩
      rw [repr_ofF, repr_ofF]
      exact (F.E_facts c hc i).1 (j + 1)

/-- Every notation below a forest pattern is dominated by one of its calls. -/
theorem forest_cofinal (x : F) (a : ONote) (ha : a < ofF x) :
    ∃ j y, rawStep (pat x) j = some (pat y) ∧ ∀ b, b < a → b < ofF y := by
  rw [ONote.lt_def, repr_ofF] at ha
  cases x with
  | nil => exact absurd ha not_lt_zero
  | snoc i c =>
    by_cases hc : c = .nil
    · subst hc
      refine ⟨0, i, by simp [rawStep_pat_leaf], ?_⟩
      have h1 : a.repr ≤ i.o := by
        have : (F.snoc i .nil).o = i.o + 1 := by simp [F.o]
        exact Order.lt_add_one_iff.mp (this ▸ ha)
      intro b hb
      rw [ONote.lt_def] at hb ⊢
      rw [repr_ofF]
      exact hb.trans_le h1
    · obtain ⟨_, hsup⟩ := F.E_facts c hc i
      rw [← hsup] at ha
      obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp ha
      refine ⟨m, _, rawStep_pat_limit i c hc m, ?_⟩
      intro b hb
      rw [ONote.lt_def] at hb ⊢
      rw [repr_ofF]
      exact hb.trans hm

/-- **Lower bound for a single forest pattern.** -/
theorem forest_lower (x : F) (h : Acc (StepR rawStep) (pat x)) :
    Acc (· < · : ONote → ONote → Prop) (ofF x) :=
  acc_notation_of_acc_calls rawStep pat ofF (· < ·) forest_cofinal h x rfl

/-- **Upper bound for a single forest pattern.** -/
theorem forest_upper (x : F) (h : Acc (· < · : ONote → ONote → Prop) (ofF x)) :
    Acc (StepR rawStep) (pat x) :=
  acc_calls_of_acc_notation rawStep pat ofF (· < ·) forest_down h x rfl

theorem forest_ranked_iff (x : F) :
    Acc (StepR rawStep) (pat x) ↔ Acc (· < · : ONote → ONote → Prop) (ofF x) :=
  ⟨forest_lower x, forest_upper x⟩

/-- **Rank existence for all forest patterns gives WO(ε₀)**, in the form:
well-foundedness of Cantor normal form notation. -/
theorem wo_onote_of_forests_ranked (h : ∀ x : F, Acc (StepR rawStep) (pat x)) :
    WellFounded (· < · : ONote → ONote → Prop) := by
  refine ⟨fun a => ?_⟩
  have acc := forest_lower (toF a) (h (toF a))
  refine .intro _ ?_
  intro b hb
  apply acc.inv
  rw [ONote.lt_def] at hb ⊢
  rw [repr_ofF, o_toF]
  exact hb

/-! ## 4. Forest patterns are valid BLPs, hence the universal order bounds ε₀ -/

section Validity

open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.RawMacroLeaves (Ranked)

/-- Rows of `P`, numbered from `s`, are well formed. -/
def RowsFrom (s : ℕ) (P : Pat) : Prop := ∀ k (h : k < P.length), RowAt (s + k) P[k]

theorem rowsFrom_nil (s : ℕ) : RowsFrom s [] := fun k h => absurd h (by simp)

theorem rowsFrom_append {s : ℕ} {A B : Pat} (hA : RowsFrom s A)
    (hB : RowsFrom (s + A.length) B) : RowsFrom s (A ++ B) := by
  intro k hk
  by_cases lt : k < A.length
  · rw [List.getElem_append_left lt]; exact hA k lt
  · have hk' : k - A.length < B.length := by simp at hk; omega
    rw [List.getElem_append_right (by omega)]
    have e : s + A.length + (k - A.length) = s + k := by omega
    exact e ▸ hB _ hk'

theorem rowsFrom_cons {s : ℕ} {r : Row × ℕ} {B : Pat} (hr : RowAt s r)
    (hB : RowsFrom (s + 1) B) : RowsFrom s (r :: B) := by
  intro k hk
  cases k with
  | zero => simpa using hr
  | succ k =>
    have e : s + 1 + k = s + (k + 1) := by omega
    exact e ▸ hB k (by simpa using hk)

theorem rowAt_nodeRow {p j : ℕ} (hj : 3 ≤ j) (hp : p = 0 ∨ (3 ≤ p ∧ p < j)) :
    RowAt j (nodeRow p j) := by
  by_cases p0 : p = 0
  · subst p0
    refine ⟨?_, by simp [nodeRow], rfl, rfl, ?_⟩
    · simp [nodeRow, Increasing]; omega
    · left; simp [nodeRow]
  · have hp' : 3 ≤ p ∧ p < j := hp.resolve_left p0
    have e : nodeRow p j = ([0, 1, 2, p, j, j + 1], 3) := by simp [nodeRow, p0]
    rw [e]
    refine ⟨?_, by simp, rfl, rfl, ?_⟩
    · simp [Increasing]; omega
    · right; right; simp

theorem rowsFrom_enc : ∀ (x : F) (p i : ℕ), 3 ≤ i → (p = 0 ∨ (3 ≤ p ∧ p < i)) →
    RowsFrom i (enc x p i)
  | .nil, _, i, _, _ => rowsFrom_nil i
  | .snoc init kids, p, i, hi, hp => by
    simp only [enc]
    refine rowsFrom_append (rowsFrom_enc init p i hi hp) ?_
    rw [length_enc]
    refine rowsFrom_cons (rowAt_nodeRow (by omega) ?_) ?_
    · rcases hp with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, by omega⟩
    · exact rowsFrom_enc kids _ _ (by omega) (Or.inr ⟨by omega, by omega⟩)

theorem rowsFrom_base : RowsFrom 1 base := by
  intro k hk
  have : k < 2 := by simpa [base] using hk
  interval_cases k
  · show RowAt (1 + 0) (([0, 1, 2] : Row), 1)
    exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩
  · show RowAt (1 + 1) (([0, 1, 2, 3] : Row), 1)
    exact ⟨by unfold Increasing; decide, by decide, rfl, rfl, by unfold StepAllowed; decide⟩

theorem valid_pat (x : F) : Valid (pat x) := by
  refine ⟨List.prefix_append _ _, ?_⟩
  have h : RowsFrom 1 (pat x) :=
    rowsFrom_append rowsFrom_base (rowsFrom_enc x 0 3 le_rfl (Or.inl rfl))
  intro i hi
  have e : 1 + i = i + 1 := by omega
  exact e ▸ h i hi

/-- **Rank existence for every valid pattern gives WO(ε₀).** -/
theorem wo_onote_of_all_ranked (h : ∀ P, Valid P → Ranked P) :
    WellFounded (· < · : ONote → ONote → Prop) :=
  wo_onote_of_forests_ranked fun x => (ranked_iff_acc (valid_pat x)).mp (h _ (valid_pat x))

/-- The same, read off the single recursive universal order `AddressLT`. -/
theorem wo_onote_of_universal (h : WellFounded AddressLT) :
    WellFounded (· < · : ONote → ONote → Prop) :=
  wo_onote_of_all_ranked (universal_literal_order_iff.mp h)

/-- Literal forest patterns have rank exactly the value of their CNF notation. -/
theorem forest_rank_is_notation (x : F) : HasRankRaw (pat x) (ofF x).repr :=
  repr_ofF x ▸ raw_theorem_O x

end Validity

/-! ## 5. The rank is below the order type of the literal KB order

`Ranked P` is equivalent (on valid `P`) to well-foundedness of one recursive
linear order, the Kleene–Brouwer order on the live addresses of `P`.  Its
order type strictly exceeds the rank.  This is what turns any exact rank
into a lower bound on the Π¹₁-ordinal of a theory proving `Ranked P`,
with no notation system needed. -/

section LiteralType

/-- The literal KB order of one pattern. -/
abbrev LitLT (p : Pat) (a b : {s : List ℕ // Live rawStep p s}) : Prop := KB a.1 b.1

theorem walk_snoc_raw {p q r : Pat} {s : List ℕ} {i : ℕ}
    (at_q : walk rawStep p s = some q) (move : rawStep q i = some r) :
    walk rawStep p (s ++ [i]) = some r := by
  rw [walk_append, at_q, Option.bind_some]
  simp [walk, move]

theorem rank_le_label (p : Pat) (label : List ℕ → Ordinal.{0})
    (rise : ∀ s q r i, walk rawStep p s = some q → rawStep q i = some r →
      label (s ++ [i]) < label s)
    {q : Pat} {a : Ordinal.{0}} (rank : HasRankRaw q a)
    (s : List ℕ) (at_q : walk rawStep p s = some q) : a ≤ label s := by
  induction rank generalizing s with
  | zero => exact zero_le
  | @del q a h r ih =>
    have m : rawStep q 0 = some q.dropLast := by simp [rawStep, h]
    exact (ih _ (walk_snoc_raw at_q m)).trans (rise _ _ _ _ at_q m).le
  | @succ q a h r ih =>
    have m : rawStep q 0 = some q.dropLast := by simp [rawStep, h]
    exact Order.add_one_le_of_lt ((ih _ (walk_snoc_raw at_q m)).trans_lt (rise _ _ _ _ at_q m))
  | @trans q t a h hm r ih =>
    have m : rawStep q 0 = some t := by simp [rawStep, h, hm]
    exact (ih _ (walk_snoc_raw at_q m)).trans (rise _ _ _ _ at_q m).le
  | @lim q f qs h ep rr ih =>
    apply Ordinal.iSup_le
    intro i
    have m : rawStep q i = some (qs i) := by simpa [rawStep, h] using ep i
    exact (ih i _ (walk_snoc_raw at_q m)).trans (rise _ _ _ _ at_q m).le

theorem litLT_isWellOrder {p : Pat} (acc : Acc (StepR rawStep) p) :
    IsWellOrder {s : List ℕ // Live rawStep p s} (LitLT p) := by
  refine { wf := kb_wellFounded acc, trichotomous := ?_ }
  intro x y hxy hyx
  rcases kb_trichotomy x.1 y.1 with h | h | h
  · exact (hxy h).elim
  · exact Subtype.ext h
  · exact (hyx h).elim

/-- **The rank of a pattern is below the order type of its literal KB order.** -/
theorem rank_lt_literal_type {p : Pat} {a : Ordinal.{0}} (rank : HasRankRaw p a) :
    letI := litLT_isWellOrder (raw_calls_accessible rank)
    a < Ordinal.type (LitLT p) := by
  letI := litLT_isWellOrder (raw_calls_accessible rank)
  classical
  let label (xs : List ℕ) : Ordinal.{0} :=
    if h : Live rawStep p xs then Ordinal.typein (LitLT p) ⟨xs, h⟩ else 0
  have rise : ∀ s q r i, walk rawStep p s = some q → rawStep q i = some r →
      label (s ++ [i]) < label s := by
    intro s q r i at_q m
    have last := walk_snoc_raw at_q m
    have a₀ : Live rawStep p s := by simp [Live, at_q]
    have a₁ : Live rawStep p (s ++ [i]) := by simp [Live, last]
    change (if h : Live rawStep p (s ++ [i]) then Ordinal.typein (LitLT p) ⟨s ++ [i], h⟩ else 0) <
      (if h : Live rawStep p s then Ordinal.typein (LitLT p) ⟨s, h⟩ else 0)
    rw [dif_pos a₁, dif_pos a₀, Ordinal.typein_lt_typein]
    exact kb_extension s i
  have root : Live rawStep p [] := rfl
  have bound := rank_le_label p label rise rank [] rfl
  have idx : label [] = Ordinal.typein (LitLT p) ⟨[], root⟩ := dif_pos root
  exact (idx ▸ bound).trans_lt (Ordinal.typein_lt_type (LitLT p) _)

/-- The first BO stage has rank exactly the small Veblen ordinal (existing
Lean results, `BOCutSeries.gain_one` route). -/
theorem svo_stage_rank :
    HasRankRaw (LogicUnity.Lanes.AstraA7.Floor.bare 2) LogicUnity.Lanes.AstraA6.smallVeblenOrdinal :=
  LogicUnity.Lanes.AstraA6.candidate_eq_smallVeblenOrdinal ▸
    (LogicUnity.Lanes.AstraA7.Floor.paired_iff 1 _).mp LogicUnity.Lanes.AstraA3.first_pair_rank

/-- **The literal KB order of the first BO stage has order type above SVO.** -/
theorem svo_lt_literal_type :
    letI := litLT_isWellOrder (raw_calls_accessible svo_stage_rank)
    LogicUnity.Lanes.AstraA6.smallVeblenOrdinal <
      Ordinal.type (LitLT (LogicUnity.Lanes.AstraA7.Floor.bare 2)) :=
  rank_lt_literal_type svo_stage_rank

/-- **The literal KB order of the 8-row witness has order type above L(1).** -/
theorem long_lt_literal_type :
    letI := litLT_isWellOrder (raw_calls_accessible DeepPairsExact.part_rank)
    longMinimum 1 < Ordinal.type (LitLT (BOGainMultiplication.part 1 5)) :=
  rank_lt_literal_type DeepPairsExact.part_rank

/-- Under rank existence for all valid patterns, the single universal order
`AddressLT` has order type above L(1). -/
theorem long_lt_universalBound
    (rank : ∀ p, OmegaLinedSeeds.patternSyntax p = true → ∃ a, HasRankRaw p a) :
    longMinimum 1 < universalBound rank :=
  pattern_below_universalBound rank (by decide) DeepPairsExact.part_rank

end LiteralType

end LogicUnity.CrossRepo.RankLowerBounds

#print axioms LogicUnity.CrossRepo.RankLowerBounds.acc_notation_of_acc_calls
#print axioms LogicUnity.CrossRepo.RankLowerBounds.acc_calls_of_acc_notation
#print axioms LogicUnity.CrossRepo.RankLowerBounds.ranked_cofinal
#print axioms LogicUnity.CrossRepo.RankLowerBounds.ranked_child_le
#print axioms LogicUnity.CrossRepo.RankLowerBounds.forest_ranked_iff
#print axioms LogicUnity.CrossRepo.RankLowerBounds.wo_onote_of_forests_ranked
#print axioms LogicUnity.CrossRepo.RankLowerBounds.valid_pat
#print axioms LogicUnity.CrossRepo.RankLowerBounds.wo_onote_of_all_ranked
#print axioms LogicUnity.CrossRepo.RankLowerBounds.wo_onote_of_universal
#print axioms LogicUnity.CrossRepo.RankLowerBounds.forest_rank_is_notation
#print axioms LogicUnity.CrossRepo.RankLowerBounds.rank_lt_literal_type
#print axioms LogicUnity.CrossRepo.RankLowerBounds.svo_lt_literal_type
#print axioms LogicUnity.CrossRepo.RankLowerBounds.long_lt_literal_type
#print axioms LogicUnity.CrossRepo.RankLowerBounds.long_lt_universalBound
