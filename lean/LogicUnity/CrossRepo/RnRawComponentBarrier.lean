import LogicUnity.CrossRepo.RnEncoderRawBLP
import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnRowKComponents
import LogicUnity.CrossRepo.AppTopFinite

/-! A positional encoding is not a row-edge simulation.
   We also test the augmentation by ordinary ordinal successors. -/

namespace LogicUnity.CrossRepo.RnRawComponentBarrier

open OriginalProblems.Patterns Proofs.N61 Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnEncoderRawBLP
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnRowKComponents
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {rows : Rows}

/-- The full Carlson component of an index, bounded by its actual greatest reach. -/
def Rep (rows : Rows) (ξ x : O) : Prop :=
  kappaVal rows ξ ≤ x ∧ x ≤ lhVal ξ

theorem root_of_rep (hR : presents (· ≤ 2) false rows)
    {ξ x : O} (hξ : ξ < canonicalAnswer 2) (hx : Rep rows ξ x) :
    root (rows 1) x = kappaVal rows ξ := by
  have h := kappaVal_spec hR hξ
  apply (mem_compK_iff_rootK_eq hR (k := 1) (by decide)
    (fun _ _ hle => hle.trans (by decide : 1 ≤ 2)) h.1).mp
  exact (component_mem_iff (laws hR) h.2.1 x).2 hx

theorem root_eq_of_positive_row (hR : presents (· ≤ 2) false rows)
    {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2) {a b : O} (hab : rows j a b) :
    root (rows 1) a = root (rows 1) b := by
  have hr : rows 1 a b := presented_row_down hR (by decide : 1 ≤ 2) h2 h1 hab
  exact rootK_eq_of_rowK hR (k := 1) (by decide)
    (fun _ _ hle => hle.trans (by decide : 1 ≤ 2)) hr

/-- Connected by positive rows, with either orientation at each step.
    Including arbitrary intermediates outside the component cannot help. -/
def PositiveWalk (rows : Rows) (a b : O) : Prop :=
  Relation.ReflTransGen
    (fun x y => ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 ∧ (rows j x y ∨ rows j y x)) a b

theorem positiveWalk_iff_root_eq (hR : presents (· ≤ 2) false rows) (a b : O) :
    PositiveWalk rows a b ↔ root (rows 1) a = root (rows 1) b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨j, h1, h2, hj | hj⟩ := h
      · exact ih.trans (root_eq_of_positive_row hR h1 h2 hj)
      · exact ih.trans (root_eq_of_positive_row hR h1 h2 hj).symm
  · intro h
    have ha := rootK_mem hR (k := 1) (by decide) (by decide : 1 ≤ 2) a
    have hb := rootK_mem hR (k := 1) (by decide) (by decide : 1 ≤ 2) b
    change rows 1 (root (rows 1) a) a at ha
    change rows 1 (root (rows 1) b) b at hb
    rw [← h] at hb
    exact (Relation.ReflTransGen.single ⟨1, le_rfl, by decide, Or.inr ha⟩).tail
      ⟨1, le_rfl, by decide, Or.inl hb⟩

theorem kappa_inj_below (hR : presents (· ≤ 2) false rows)
    {ξ η : O} (hξ : ξ < canonicalAnswer 2) (hη : η < canonicalAnswer 2) :
    kappaVal rows ξ = kappaVal rows η ↔ ξ = η := by
  constructor
  · intro e
    rcases lt_trichotomy ξ η with h | h | h
    · exact ((kappaVal_strictMono hR h hη).ne e).elim
    · exact h
    · exact ((kappaVal_strictMono hR h hξ).ne e.symm).elim
  · rintro rfl
    rfl

/-- Exactly the equal-rank pairs of the A-R1137 encoder admit a positive-row walk.
    This holds for *every* choice of representatives. -/
theorem positiveWalk_raw_iff (hR : presents (· ≤ 2) false rows)
    {p q : Pat} {v w : canonicalRange 2}
    (_hp : HasValueRaw 2 p v) (_hq : HasValueRaw 2 q w)
    {a b : O} (ha : Rep rows (valueIndex v) a) (hb : Rep rows (valueIndex w) b) :
    PositiveWalk rows a b ↔ valueIndex v = valueIndex w := by
  rw [positiveWalk_iff_root_eq hR, root_of_rep hR (valueIndex_lt_answer v) ha,
    root_of_rep hR (valueIndex_lt_answer w) hb]
  exact kappa_inj_below hR (valueIndex_lt_answer v) (valueIndex_lt_answer w)

/-- Even adding reversible ordinary successor moves does not cross a limit component. -/
def LocalMove (rows : Rows) (x y : O) : Prop :=
  (∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 ∧ (rows j x y ∨ rows j y x)) ∨
    Order.succ x = y ∨ Order.succ y = x

def LocalWalk (rows : Rows) (a b : O) : Prop :=
  Relation.ReflTransGen (LocalMove rows) a b

theorem below_kappa_limit_succ (hR : presents (· ≤ 2) false rows)
    {lim x : O} (hl : Order.IsSuccLimit lim) (hLim : lim < canonicalAnswer 2)
    (hx : x < kappaVal rows lim) : Order.succ x < kappaVal rows lim := by
  haveI : Small.{0} (Set.Iio lim) := small_Iio _
  rw [kappaVal_limit hR hl hLim] at hx
  obtain ⟨⟨i, hi⟩, hxi⟩ := Ordinal.lt_iSup_iff.1 hx
  exact (Order.succ_le_of_lt hxi).trans_lt (kappaVal_strictMono hR hi hLim)

theorem below_kappa_of_forward_row (hR : presents (· ≤ 2) false rows)
    {i a b : O} (hi : i < canonicalAnswer 2) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ 2) (hab : rows j a b) :
    a < kappaVal rows i ↔ b < kappaVal rows i := by
  have hr : rows 1 a b := presented_row_down hR (by decide : 1 ≤ 2) h2 h1 hab
  constructor
  · intro ha
    by_contra! hb
    have hmin := (kappaVal_spec hR hi).1
    exact hmin a ha ((laws hR).between hr ha.le hb)
  · intro hb
    exact ((laws hR).le hr).trans_lt hb

theorem localWalk_preserves_limit_cut (hR : presents (· ≤ 2) false rows)
    {lim a b : O} (hl : Order.IsSuccLimit lim) (hLim : lim < canonicalAnswer 2)
    (h : LocalWalk rows a b) : a < kappaVal rows lim ↔ b < kappaVal rows lim := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    apply Iff.trans ih
    rcases hs with ⟨j, h1, h2, hr | hr⟩ | e | e
    · exact below_kappa_of_forward_row hR hLim h1 h2 hr
    · exact (below_kappa_of_forward_row hR hLim h1 h2 hr).symm
    · rw [← e]
      exact ⟨below_kappa_limit_succ hR hl hLim, fun hs' => (Order.le_succ _).trans_lt hs'⟩
    · rw [← e]
      exact ⟨fun hs' => (Order.le_succ _).trans_lt hs', below_kappa_limit_succ hR hl hLim⟩

/-- A strict jump into any represented limit-rank component cannot be read even as
    a mixed finite walk (positive rows and adjacent underlying ordinals). -/
theorem no_localWalk_into_limit_component (hR : presents (· ≤ 2) false rows)
    {α β a b : O} (hαβ : α < β) (hβ : β < canonicalAnswer 2)
    (hlim : Order.IsSuccLimit β) (ha : Rep rows α a) (hb : Rep rows β b) :
    ¬ LocalWalk rows a b := by
  intro h
  have ha' := ha.2.trans_lt (lhVal_lt_kappaVal_of_lt hR hαβ hβ)
  exact (not_lt_of_ge hb.1) ((localWalk_preserves_limit_cut hR hlim hβ h).1 ha')

/-- A successor-rank call has just the opposite behavior after augmentation:
    at the facing endpoints one ordinary successor connects the components. -/
theorem successor_facing_move (hR : presents (· ≤ 2) false rows)
    {α : O} (ha : α + 1 < canonicalAnswer 2) :
    LocalMove rows (lhVal α) (kappaVal rows (α + 1)) := by
  right; left
  rw [Order.succ_eq_add_one, kappaVal_succ hR ha]


theorem localWalk_of_positiveWalk {a b : O} (h : PositiveWalk rows a b) :
    LocalWalk rows a b :=
  h.mono (fun _ _ ht => Or.inl ht)

theorem localWalk_finite_gap (hR : presents (· ≤ 2) false rows)
    {α a : O} (n : ℕ) (hn : α + (n : O) < canonicalAnswer 2)
    (ha : Rep rows α a) {b : O} (hb : Rep rows (α + (n : O)) b) :
    LocalWalk rows a b := by
  induction n generalizing b with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hn hb
    apply localWalk_of_positiveWalk
    exact (positiveWalk_iff_root_eq hR _ _).2
      ((root_of_rep hR hn ha).trans (root_of_rep hR hn hb).symm)
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc] at hn hb
    have hn' := (lt_add_one (α + (n : O))).trans hn
    have hleft : Rep rows (α + (n : O)) (lhVal (α + (n : O))) :=
      ⟨kappaVal_le_lhVal hR hn', le_rfl⟩
    have hright : Rep rows (α + (n : O) + 1) (kappaVal rows (α + (n : O) + 1)) :=
      ⟨le_rfl, kappaVal_le_lhVal hR hn⟩
    have hwalk := (ih hn' hleft).tail (successor_facing_move hR hn)
    apply hwalk.trans
    apply localWalk_of_positiveWalk
    exact (positiveWalk_iff_root_eq hR _ _).2
      ((root_of_rep hR hn hright).trans (root_of_rep hR hn hb).symm)

/-- Exact classification after adding ordinary successor steps: the larger
    index must be less than the smaller plus omega. -/
theorem localWalk_rep_iff (hR : presents (· ≤ 2) false rows)
    {α β a b : O} (hαβ : α ≤ β) (hβ : β < canonicalAnswer 2)
    (ha : Rep rows α a) (hb : Rep rows β b) :
    LocalWalk rows a b ↔ β < α + ω := by
  constructor
  · intro h
    by_contra! hGap
    have hCut := hGap.trans_lt hβ
    have hαCut : α < α + ω := lt_add_of_pos_right _ omega0_pos
    have ha' := ha.2.trans_lt (lhVal_lt_kappaVal_of_lt hR hαCut hCut)
    have hkb : kappaVal rows (α + ω) ≤ b := by
      rcases eq_or_lt_of_le hGap with he | hl
      · simpa only [he] using hb.1
      · exact (kappaVal_strictMono hR hl hβ).le.trans hb.1
    exact (not_lt_of_ge hkb) ((localWalk_preserves_limit_cut hR
      (isSuccLimit_add α isSuccLimit_omega0) hCut h).1 ha')
  · intro h
    have eq := Ordinal.add_sub_cancel_of_le hαβ
    have hsub : β - α < ω := by
      apply (add_lt_add_iff_left α).1
      rwa [eq]
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub
    have hβn : α + (n : O) = β := by rw [← hn, eq]
    exact localWalk_finite_gap hR n (hβn.symm ▸ hβ) ha (hβn.symm ▸ hb)

open LogicUnity.CrossRepo.AppTopFinite (firstLimit firstLimit_kind firstLimit_rank firstLimit_child)
open LogicUnity.CrossRepo.AppRank (succPat rank_succPat)

theorem literal_E_step (m : ℕ) : RawStep firstLimit (succPat (2^(m+1))) := by
  apply RawStep.lim m firstLimit_kind
  simpa only [LogicUnity.CrossRepo.RawCallOrder.rawStep, firstLimit_kind] using firstLimit_child m

/-- Explicitly tie the obstruction to every actual copy width of the first raw
    limit, not just to a possible pair of ranks. -/
theorem first_limit_E_no_local_simulation (hR : presents (· ≤ 2) false rows)
    (m : ℕ) {a b : O} (ha : Rep rows (((2^(m+1) : ℕ) : O)) a)
    (hb : Rep rows ω b) :
    RawStep firstLimit (succPat (2^(m+1))) ∧
    HasRankRaw firstLimit ω ∧ HasRankRaw (succPat (2^(m+1))) (((2^(m+1) : ℕ) : O)) ∧
    ¬ LocalWalk rows a b := by
  refine ⟨literal_E_step m, firstLimit_rank, rank_succPat _, ?_⟩
  exact no_localWalk_into_limit_component hR (natCast_lt_omega0 _)
    (lt_canonicalAnswer_of_le_eps0 (omega0_lt_epsilon 0).le) isSuccLimit_omega0 ha hb

open R1Calculator
private def noteOne : ONote := .oadd .zero 1 .zero
private def noteTwo : ONote := .oadd .zero 2 .zero
private def noteOmega : ONote := .oadd noteOne 1 .zero
private def noteOmegaOne : ONote := .oadd noteOne 1 noteOne
private def noteOmegaTwo : ONote := .oadd noteOne 1 noteTwo

/-- Calculator control for the two facing components in the E(1) example. -/
theorem r1check_first_E :
    endpoint noteTwo = noteTwo ∧ endpoint noteOmega = noteOmegaOne ∧
    endpoint noteOmegaOne = noteOmegaOne ∧
    intervalCheck ⟨noteTwo, by decide⟩ ⟨noteOmega, by decide⟩ = false ∧
    intervalCheck ⟨noteOmega, by decide⟩ ⟨noteOmegaOne, by decide⟩ = true ∧
    intervalCheck ⟨noteOmega, by decide⟩ ⟨noteOmegaTwo, by decide⟩ = false := by decide

#print axioms localWalk_rep_iff
#print axioms first_limit_E_no_local_simulation
#print axioms r1check_first_E

#print axioms positiveWalk_iff_root_eq
#print axioms positiveWalk_raw_iff
#print axioms localWalk_preserves_limit_cut
#print axioms no_localWalk_into_limit_component
#print axioms successor_facing_move

end LogicUnity.CrossRepo.RnRawComponentBarrier
