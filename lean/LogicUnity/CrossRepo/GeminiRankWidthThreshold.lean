import LogicUnity.CrossRepo.RoadRankBDecide
import LogicUnity.CrossRepo.RoadRankCSix
import LogicUnity.CrossRepo.RankWidthSeed
import LogicUnity.CrossRepo.SubtleCompletionReduction

/-!
# RANK (Active 2): Arbitrary-width `NoSuitable` rank-zero law, exact calibration of `narrowSup n`
for `n ≤ 4`, unconditional `¬ Reaches n` (`n ≤ 4`), sharp width-5 threshold, and finite-rank
bound for width-≤5 step-0 suitable tapes.

## Main results

1. **`NoSuitable` arbitrary-width rank-zero law.**
   Call a tape `p` `NoSuitable` when no row of `p` is `suitable` (no row has odd length `≥ 5`;
   rows of length `≤ 3` and arbitrary even lengths `4, 6, 8, …`, including `.limit` rows of
   length `6`, are allowed). `NoSuitable` is closed under `dropLast`, `copied`, `M` (with
   `M p = copied p`), `E`, and `StepR rawStep`, implies `Stable p`, and excludes `.successor`.
   Consequently:
   * `rank_zero_of_noSuitable`: every ranked `NoSuitable` tape has rank `0` (unconditional:
     no `Valid`, `Stable`, or display hypothesis, arbitrary row width).
   * `noSuitable_acc_completionStep`: every `NoSuitable` tape has zero `CompletionStep`
     predecessors, hence is unconditionally `Acc CompletionStep`.
   * `noSuitable_ranked_zero_of_ineffable`: given `∀ n, ∃ κ, Ineffable κ n`, every valid
     `NoSuitable` tape satisfies `HasRankRaw p 0`.

2. **Exact calibration of `narrowSup n` for `n ≤ 4` and sharp width-5 threshold.**
   Every tape of width `≤ 4` satisfies `NoSuitable`, so:
   * `rank_zero_of_width_four`: every ranked tape of width `≤ 4` has rank `0`.
   * `narrowRanks_lt_four_empty`: `narrowRanks n = ∅` for `n < 4`.
   * `narrowRanks_four_eq`: `narrowRanks 4 = {0}`.
   * `narrowSup_eq_zero`: `narrowSup n = 0` for all `n ≤ 4` (unconditional).
   * `not_reaches_le_four`: `¬ Reaches n` for all `n ≤ 4` (unconditional, no display hypothesis).
   * `width_five_sharp_threshold`: `narrowSup 4 = 0` while `ε₀ ≤ narrowSup 5`
     (`RankWidth.width_five_lower`).

3. **Finite-rank bound for width-≤5 step-0 suitable tapes.**
   For `NoGenStep5 p` (every row has length `≤ 5` and every `suitable` row has step `0`),
   `fullcomp` is a no-op (`M p = copied p`), `.limit` is excluded, and the class is closed under
   `dropLast`, `copied`, and `M`, so `rank_lt_omega_of_noGenStep5 : NoGenStep5 p → HasRankRaw p α → α < ω`.
-/

namespace LogicUnity.CrossRepo.GeminiRankWidthThreshold

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawStableFrontier RawCallOrder
open RoadRankB RoadRankC RankWidth SubtleReflection
open BOPath.Projection (stableSup)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Length and step preservation of `optMap`, `ap`, and `copied` -/

theorem optMap_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : optMap f xs = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases h
    rfl
  | cons x xs ih =>
    simp only [optMap] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : optMap f xs with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp [hx, hxs] at h
        subst h
        simp [ih hxs]

theorem mem_optMap {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : optMap f xs = some ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    cases h
    cases hy
  | cons x xs ih =>
    simp only [optMap] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some z =>
      cases hxs : optMap f xs with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp [hx, hxs] at h
        subst h
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact ⟨x, List.mem_cons_self, hx⟩
        · obtain ⟨x', hx', hfx'⟩ := ih hxs hmem
          exact ⟨x', List.mem_cons_of_mem x hx', hfx'⟩

theorem ap_length {s t s' : Row} {l : ℕ} (h : ap s t l = some s') :
    s'.length = s.length := by
  simp [ap] at h
  exact optMap_length h.2

theorem copiedWith_mem_length {p q : Pat} {t : Row} {l : ℕ}
    (h : copiedWith p t l = some q) {r : Row × ℕ} (hr : r ∈ q) :
    ∃ r' ∈ p, r.1.length = r'.1.length ∧ r.2 = r'.2 := by
  simp [copiedWith] at h
  obtain ⟨_, copiedRows, hopt, rfl⟩ := h
  rcases List.mem_append.mp hr with hr1 | hr2
  · exact ⟨r, List.mem_of_mem_dropLast hr1, rfl, rfl⟩
  · obtain ⟨r', hr', hfr'⟩ := mem_optMap hopt hr2
    have hr'p : r' ∈ p := List.mem_of_mem_drop (List.mem_of_mem_take hr')
    cases hap : ap r'.1 t l with
    | none => simp [hap] at hfr'
    | some s' =>
      simp [hap] at hfr'
      subst hfr'
      exact ⟨r', hr'p, ap_length hap, rfl⟩

theorem copied_mem_length {p q : Pat} (h : copied p = some q) {r : Row × ℕ} (hr : r ∈ q) :
    ∃ r' ∈ p, r.1.length = r'.1.length ∧ r.2 = r'.2 := by
  simp [copied] at h
  obtain ⟨_, hmatch⟩ := h
  cases hlast : p.getLast? with
  | none => simp [hlast] at hmatch
  | some tl =>
    simp [hlast] at hmatch
    exact copiedWith_mem_length hmatch hr

/-! ### 2. The `NoSuitable` arbitrary-width rank-zero law -/

/-- A tape has no `suitable` row (no row of odd length `≥ 5`). Rows of length `≤ 3` and
arbitrary even lengths (`4, 6, 8, …`, including `.limit` rows of length `6`) are permitted. -/
def NoSuitable (p : Pat) : Prop := ∀ r ∈ p, suitable r.1 = false

theorem NoSuitable.stable {p : Pat} (h : NoSuitable p) : Stable p :=
  stable_of_local fun r hr hsuit => by simp [h r hr] at hsuit

theorem NoSuitable.dropLast_closed {p : Pat} (h : NoSuitable p) : NoSuitable p.dropLast :=
  fun r hr => h r (List.mem_of_mem_dropLast hr)

theorem NoSuitable.copied_closed {p q : Pat} (h : NoSuitable p) (hc : Raw.copied p = some q) :
    NoSuitable q := by
  intro r hr
  obtain ⟨r', hr', hlen, _⟩ := copied_mem_length hc hr
  have hfalse := h r' hr'
  simp only [suitable] at hfalse ⊢
  rw [hlen]
  exact hfalse

theorem NoSuitable.filter_empty {q : Pat} (h : NoSuitable q) :
    ((List.range q.length).reverse.filter (fun k => suitable (q.getD k ([], 0)).1)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro k hk
  have hlt : k < q.length := List.mem_range.mp (List.mem_reverse.mp hk)
  have hget : q.getD k ([], 0) = q[k] := by
    simp [List.getD, hlt]
  rw [hget]
  have hf := h q[k] (List.getElem_mem hlt)
  simp [hf]

theorem NoSuitable.M_eq_copied {p : Pat} (h : NoSuitable p) : Raw.M p = Raw.copied p := by
  unfold Raw.M
  cases hc : Raw.copied p with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.some.injEq]
    rw [NoSuitable.filter_empty (h.copied_closed hc)]
    rfl

theorem NoSuitable.M_closed {p q : Pat} (h : NoSuitable p) (hM : Raw.M p = some q) :
    NoSuitable q := by
  rw [h.M_eq_copied] at hM
  exact h.copied_closed hM

theorem suitable_triple (a b c : ℕ) : suitable [a, b, c] = false := by
  simp [suitable]

theorem NoSuitable.Estep_closed {p q : Pat} {a : ℕ} (h : NoSuitable p)
    (he : Raw.Estep a p = some q) : NoSuitable q := by
  unfold Raw.Estep at he
  apply NoSuitable.copied_closed _ he
  intro r hr
  rcases List.mem_append.mp hr with hr1 | hr2
  · exact h r hr1
  · simp only [List.mem_singleton] at hr2
    subst hr2
    exact suitable_triple _ _ _

theorem NoSuitable.Eiter_closed {p q : Pat} {a m : ℕ} (h : NoSuitable p)
    (he : Raw.Eiter a m p = some q) : NoSuitable q := by
  induction m generalizing p with
  | zero =>
    simp [Raw.Eiter] at he
    subst he
    exact h
  | succ m ih =>
    simp only [Raw.Eiter, Option.bind_eq_some_iff] at he
    obtain ⟨p', hp', he'⟩ := he
    exact ih (h.Estep_closed hp') he'

theorem NoSuitable.E_closed {p q : Pat} {m : ℕ} (h : NoSuitable p) (he : Raw.E p m = some q) :
    NoSuitable q := by
  unfold Raw.E at he
  cases hlast : p.getLast? with
  | none => simp [hlast] at he
  | some tl =>
    simp [hlast] at he
    exact h.dropLast_closed.Eiter_closed he

theorem NoSuitable.case_ne_succ {p : Pat} (h : NoSuitable p) : Raw.case p ≠ .successor := by
  intro hc
  unfold Raw.case at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    · unfold Raw.kind at hc
      cases hlast : p.getLast? with
      | none =>
        simp [hlast] at hc
        split at hc <;> cases hc
      | some sl =>
        simp only [hlast] at hc
        split at hc
        · cases hc
        · split at hc
          · cases hc
          · split at hc
            · have hmem : sl ∈ p := List.mem_of_getLast? hlast
              have hfalse := h sl hmem
              rename_i hsuit
              simp [suitable, hsuit.2] at hfalse
            · cases hc

/-- **Arbitrary-width `NoSuitable` rank-zero law.** Every ranked tape with no `suitable` row
has rank `0`, regardless of row width, validity, stability, or presence of `.limit` rows. -/
theorem rank_zero_of_noSuitable {p : Pat} {α : O} (h : NoSuitable p) (hr : HasRankRaw p α) :
    α = 0 := by
  induction hr with
  | zero _ => rfl
  | del _ _ ih => exact ih h.dropLast_closed
  | succ hc _ _ => exact absurd hc h.case_ne_succ
  | lim f q _ hq _ ih =>
    have hall : ∀ m, f m = 0 := fun m => ih m (h.E_closed (hq m))
    simp [hall]
  | trans _ hM _ ih => exact ih (h.M_closed hM)

theorem NoSuitable.stepR_closed {p q : Pat} (h : NoSuitable p) (hs : StepR rawStep q p) :
    NoSuitable q := by
  obtain ⟨m, hm⟩ := hs
  cases hc : Raw.case p with
  | zero =>
    simp [rawStep, hc] at hm
  | del =>
    simp [rawStep, hc] at hm
    rcases hm with ⟨_, rfl⟩
    exact h.dropLast_closed
  | successor => exact (h.case_ne_succ hc).elim
  | limit =>
    have hE : Raw.E p (m + 1) = some q := by
      simpa [rawStep, hc] using hm
    exact h.E_closed hE
  | M =>
    simp [rawStep, hc] at hm
    exact h.M_closed hm.2

theorem NoSuitable.reflTransGen_closed {p r : Pat} (h : NoSuitable p)
    (reach : Relation.ReflTransGen (fun a b => PlainStep b a) p r) : NoSuitable r := by
  induction reach with
  | refl => exact h
  | tail _ hstep ih => exact ih.stepR_closed hstep.1

theorem NoSuitable.not_genuine {p q : Pat} (h : NoSuitable p) : ¬ Genuine q p := by
  intro hg
  have h1 := hg.2.1
  rw [h.M_eq_copied] at h1
  exact hg.2.2 h1

theorem NoSuitable.not_completionStep {p q : Pat} (h : NoSuitable p) :
    ¬ CompletionStep q p := by
  rintro ⟨r, reach, hg⟩
  exact (h.reflTransGen_closed reach).not_genuine hg

/-- Every `NoSuitable` tape is unconditionally accessible for `CompletionStep`. -/
theorem noSuitable_acc_completionStep {p : Pat} (h : NoSuitable p) :
    Acc CompletionStep p :=
  .intro p fun _ hstep => (h.not_completionStep hstep).elim

/-- Given `n`-ineffable cardinals for every `n`, every valid `NoSuitable` tape is ranked with
rank exactly `0`. -/
theorem noSuitable_ranked_zero_of_ineffable
    (large : ∀ n : ℕ, ∃ κ : Cardinal.{u}, Ineffable κ n)
    {p : Pat} (v : Valid p) (h : NoSuitable p) : HasRankRaw p 0 := by
  obtain ⟨α, hα⟩ := (ranked_iff_completion_acc large v).mpr (noSuitable_acc_completionStep h)
  rwa [rank_zero_of_noSuitable h hα] at hα

/-! ### 3. Exact calibration of `narrowSup n` for `n ≤ 4` and the sharp width-5 threshold -/

theorem noSuitable_of_width_four {p : Pat} (hw : ∀ r ∈ p, r.1.length ≤ 4) : NoSuitable p := by
  intro r hr
  have hle := hw r hr
  simp only [suitable, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  omega

/-- Every ranked tape whose rows have length at most `4` has rank `0`. -/
theorem rank_zero_of_width_four {p : Pat} {α : O}
    (hw : ∀ r ∈ p, r.1.length ≤ 4) (hr : HasRankRaw p α) : α = 0 :=
  rank_zero_of_noSuitable (noSuitable_of_width_four hw) hr

theorem mem_base_row2 {p : Pat} (v : Valid p) : ([0, 1, 2, 3], 1) ∈ p :=
  v.1.subset (by simp [base])

/-- No valid tape has all rows of length strictly less than `4`. -/
theorem narrowRanks_lt_four_empty {n : ℕ} (hn : n < 4) : narrowRanks n = ∅ := by
  ext α
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨p, v, _, hw, _⟩
  have h4 := hw ([0, 1, 2, 3], 1) (mem_base_row2 v)
  simp at h4
  omega

theorem base_valid : Valid base := valid_iff_syntax.mpr (by decide)

theorem base_width_four : ∀ r ∈ base, r.1.length ≤ 4 := by
  intro r hr
  simp only [base, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl <;> decide

theorem base_stable : Stable base := (noSuitable_of_width_four base_width_four).stable

theorem base_rank_zero : HasRankRaw base 0 :=
  HasRankRaw.zero (by decide)

/-- The set of stable width-4 ranks is `{0}`. -/
theorem narrowRanks_four_eq : narrowRanks 4 = {0} := by
  ext α
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, _, _, hw, hr⟩
    exact rank_zero_of_width_four hw hr
  · rintro rfl
    exact ⟨base, base_valid, base_stable, base_width_four, base_rank_zero⟩

/-- **Exact unconditional calibration of `narrowSup n` for `n ≤ 4`.** -/
theorem narrowSup_eq_zero {n : ℕ} (hn : n ≤ 4) : narrowSup n = 0 := by
  unfold narrowSup
  rcases Nat.lt_or_eq_of_le hn with hlt | rfl
  · rw [narrowRanks_lt_four_empty hlt]
    exact csSup_empty
  · rw [narrowRanks_four_eq]
    exact csSup_singleton 0

/-- **Unconditional `¬ Reaches n` for all `n ≤ 4`** (no display hypothesis). -/
theorem not_reaches_le_four {n : ℕ} (hn : n ≤ 4) : ¬ Reaches n := by
  intro h
  have h0eps : (0 : O) < ε₀ := by
    rw [← Ordinal.omega0_opow_epsilon 0]
    exact Ordinal.opow_pos _ Ordinal.omega0_pos
  have hpos : (0 : O) < stableSup :=
    h0eps.trans_le (width_five_lower.trans (narrow_le 5))
  obtain ⟨p, α, _, hw, hr, hlt⟩ := h 0 hpos
  have h0 : α = 0 := rank_zero_of_width_four (fun r m => (hw r m).trans hn) hr
  rw [h0] at hlt
  exact lt_irrefl 0 hlt

/-- **Sharp width-5 threshold.** Every width `≤ 4` has `narrowSup n = 0` and `¬ Reaches n`,
while width `5` already satisfies `ε₀ ≤ narrowSup 5`. -/
theorem width_five_sharp_threshold :
    (∀ n ≤ 4, narrowSup n = 0 ∧ ¬ Reaches n) ∧ ε₀ ≤ narrowSup 5 :=
  ⟨fun _ hn => ⟨narrowSup_eq_zero hn, not_reaches_le_four hn⟩, width_five_lower⟩

/-! ### 4. Finite-rank bound for width-≤5 step-0 suitable tapes -/

/-- Every row has length `≤ 5`, and every `suitable` row has step `0`. -/
def NoGenStep5 (p : Pat) : Prop :=
  ∀ r ∈ p, r.1.length ≤ 5 ∧ (suitable r.1 = true → r.2 = 0)

theorem chainXs_self (p : Pat) (x : ℕ) : chainXs p x x x = [x] := by
  cases x with
  | zero => rfl
  | succ k =>
    simp [chainXs]

theorem fullcomp_step_zero (p : Pat) (i : ℕ) (s : Row) (h : p[i - 1]? = some (s, 0)) :
    fullcomp p i = p := by
  unfold fullcomp
  rw [h]
  simp only [Nat.zero_sub, chainXs_self, List.drop_succ_cons, List.drop_zero, List.dropLast_nil]
  simp [comp]

theorem NoGenStep5.dropLast_closed {p : Pat} (h : NoGenStep5 p) : NoGenStep5 p.dropLast :=
  fun r hr => h r (List.mem_of_mem_dropLast hr)

theorem NoGenStep5.copied_closed {p q : Pat} (h : NoGenStep5 p) (hc : Raw.copied p = some q) :
    NoGenStep5 q := by
  intro r hr
  obtain ⟨r', hr', hlen, hstep⟩ := copied_mem_length hc hr
  obtain ⟨hl, hs⟩ := h r' hr'
  refine ⟨hlen.symm ▸ hl, fun hsuit => ?_⟩
  rw [hstep]
  apply hs
  simpa [suitable, hlen] using hsuit

theorem NoGenStep5.foldl_fullcomp {q : Pat} (h : NoGenStep5 q) (ks : List ℕ)
    (hks : ∀ k ∈ ks, k < q.length ∧ suitable (q.getD k ([], 0)).1 = true) :
    ks.foldl (fun acc k => fullcomp acc (k + 1)) q = q := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons]
    obtain ⟨hlt, hsuit⟩ := hks k List.mem_cons_self
    have hget : q.getD k ([], 0) = q[k] := by simp [List.getD, hlt]
    rw [hget] at hsuit
    have hstep0 : q[k].2 = 0 := (h q[k] (List.getElem_mem hlt)).2 hsuit
    have hidx : q[k + 1 - 1]? = some (q[k].1, 0) := by
      simp [hlt, ← hstep0]
    rw [fullcomp_step_zero q (k + 1) q[k].1 hidx]
    exact ih (fun j hj => hks j (List.mem_cons_of_mem k hj))

theorem NoGenStep5.M_eq_copied {p : Pat} (h : NoGenStep5 p) : Raw.M p = Raw.copied p := by
  unfold Raw.M
  cases hc : Raw.copied p with
  | none => rfl
  | some q =>
    have hq := h.copied_closed hc
    simp only [Option.map_some, Option.some.injEq]
    apply hq.foldl_fullcomp
    intro k hk
    rw [List.mem_filter] at hk
    exact ⟨List.mem_range.mp (List.mem_reverse.mp hk.1), hk.2⟩

theorem NoGenStep5.M_closed {p q : Pat} (h : NoGenStep5 p) (hM : Raw.M p = some q) :
    NoGenStep5 q := by
  rw [h.M_eq_copied] at hM
  exact h.copied_closed hM

theorem NoGenStep5.case_ne_limit {p : Pat} (h : NoGenStep5 p) : Raw.case p ≠ .limit := by
  intro hc
  unfold Raw.case at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    · unfold Raw.kind at hc
      cases hlast : p.getLast? with
      | none =>
        simp [hlast] at hc
        split at hc <;> cases hc
      | some sl =>
        simp only [hlast] at hc
        split at hc
        · cases hc
        · split at hc
          · have hle := (h sl (List.mem_of_getLast? hlast)).1
            rename_i hlim
            omega
          · split at hc <;> cases hc

/-- **Finite-rank bound for width-≤5 step-0 suitable tapes.** Every ranked tape whose rows have
length `≤ 5` and whose `suitable` rows have step `0` has finite rank (`< ω`). -/
theorem rank_lt_omega_of_noGenStep5 {p : Pat} {α : O}
    (h : NoGenStep5 p) (hr : HasRankRaw p α) : α < ω := by
  induction hr with
  | zero _ => exact omega0_pos
  | del _ _ ih => exact ih h.dropLast_closed
  | succ _ _ ih =>
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp (ih h.dropLast_closed)
    rw [hk]
    have hadd : (k : O) + 1 = ((k + 1 : ℕ) : O) := by simp
    rw [hadd]
    exact natCast_lt_omega0 (k + 1)
  | lim _ _ hc _ _ _ => exact absurd hc h.case_ne_limit
  | trans _ hM _ ih => exact ih (h.M_closed hM)

/-! ### 5. Concrete witness: a valid, stable `NoSuitable` tape of width 6 with a `.limit` row -/

/-- A valid, stable tape of width 6 containing a genuine `.limit` row (`[0, 1, 2, 3, 4, 5]/3`),
yet satisfying `NoSuitable` — hence automatically `Stable` and having rank `0` by
`rank_zero_of_noSuitable`. -/
def limitZeroWitness : Pat :=
  [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([1, 2, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3)]

theorem limitZeroWitness_valid : Valid limitZeroWitness := valid_iff_syntax.mpr (by decide)

theorem limitZeroWitness_noSuitable : NoSuitable limitZeroWitness := by
  intro r hr
  simp only [limitZeroWitness, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

theorem limitZeroWitness_stable : Stable limitZeroWitness := limitZeroWitness_noSuitable.stable

theorem limitZeroWitness_is_limit : Raw.case limitZeroWitness = .limit := by decide

theorem limitZeroWitness_rank_zero {α : O} (hr : HasRankRaw limitZeroWitness α) : α = 0 :=
  rank_zero_of_noSuitable limitZeroWitness_noSuitable hr

end LogicUnity.CrossRepo.GeminiRankWidthThreshold

#print axioms LogicUnity.CrossRepo.GeminiRankWidthThreshold.rank_zero_of_noSuitable
#print axioms LogicUnity.CrossRepo.GeminiRankWidthThreshold.noSuitable_acc_completionStep
#print axioms LogicUnity.CrossRepo.GeminiRankWidthThreshold.noSuitable_ranked_zero_of_ineffable
#print axioms LogicUnity.CrossRepo.GeminiRankWidthThreshold.rank_zero_of_width_four
#print axioms LogicUnity.CrossRepo.GeminiRankWidthThreshold.narrowRanks_lt_four_empty
#print axioms LogicUnity.CrossRepo.GeminiRankWidthThreshold.narrowRanks_four_eq
#print axioms LogicUnity.CrossRepo.GeminiRankWidthThreshold.narrowSup_eq_zero
#print axioms LogicUnity.CrossRepo.GeminiRankWidthThreshold.not_reaches_le_four
#print axioms LogicUnity.CrossRepo.GeminiRankWidthThreshold.width_five_sharp_threshold
#print axioms LogicUnity.CrossRepo.GeminiRankWidthThreshold.rank_lt_omega_of_noGenStep5
#print axioms LogicUnity.CrossRepo.GeminiRankWidthThreshold.limitZeroWitness_valid
#print axioms LogicUnity.CrossRepo.GeminiRankWidthThreshold.limitZeroWitness_rank_zero
