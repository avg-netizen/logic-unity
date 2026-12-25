import LogicUnity.CrossRepo.RoadRankAboveStarts
import LogicUnity.CrossRepo.RoadCrossRootLeastFour
import LogicUnity.CrossRepo.ReflectionConverse
import LogicUnity.CrossRepo.GeminiRankNoSuccCollapse

/-!
# RANK (W) `wide-side`: Resolution of 11 of the 23 open 5-row width-6 tapes and reduction of the remaining 12 to 9 limit tapes

Target: the 23 open 5-row valid stable tapes of width 6 from
`lanes/main/agents-2026-12-23/wide-side/NOTE.md` (`hard.txt`), all extending
`S5 = [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2)]` by two rows.

Results (all unconditional in ZFC; zero `sorry`, zero `native_decide`):
1. **Helper lemmas (`wide-side/NOTE.md` §4)**: `del_iff` (rule 2 preserves rank) and
   `limit_le_bound` / `limit_le_narrowSup_five` (a limit tape whose calls all have rank `≤ B`
   has rank `≤ B`).
2. **Group A (5 tapes — `#14, #15, #18, #21, #22`)**: all 5 are unconditionally ranked with
   rank `≤ ω ^ ω = startRank 1 < narrowSup 5`:
   - `#18, #22`: exact rank `ω ^ ω`
   - `#15, #21`: exact rank `ω ^ 2`
   - `#14`: unconditionally ranked with rank `≤ ω ^ 2 < narrowSup 5`
3. **General Isolated-Tail Collapse (`TailAvoid234`) & Group B (6 tapes — `#1, #2, #5, #12, #13, #16`)**:
   the six budget-exceeding tapes all satisfy (immediately, or after one rule-5 step) the
   invariant `TailAvoid234 U P := P.take 4 = U ∧ ∀ r ∈ P.drop 4, ∀ x ∈ r.1, x ≤ 1 ∨ 5 ≤ x`.
   This invariant is preserved by `.del` and `M` and forbids `.successor`/`.limit` above length 4,
   yielding `HasRankRaw P α → HasRankRaw U α`:
   - `#1, #2, #5`: `HasRankRaw T α → α = ω ^ ω` (`< narrowSup 5`)
   - `#12, #13, #16`: `HasRankRaw T α → α = ω` (`< narrowSup 5`)
   (Note: this does NOT prove `Ranked T` for Group B; it proves that none of the 6 can witness
   any rank above `ω ^ ω` / `ω`, hence none can exceed `narrowSup 5`.)
4. **Group C (12 tapes — `#3, #4, #6, #7, #8, #9, #10, #11, #17, #19, #20, #23`)**:
   exact rank equivalences (`#4 ↔ #6 ↔ #8 ↔ lim4`, `#17 ↔ #20 ↔ lim17`, `#7 ↔ lim7`,
   `#19 ↔ lim19`, `#23 ↔ lim23`) and ordering/lower bounds (`ω ^ ω ≤ #3, #4, #6, #7, #8, #9, #10, #11, #19`;
   `#9 ≤ #4 = #6 = #8 ≤ #10 ≤ #7`), reducing the open 5-row width-6 frontier from 23 tapes
   to 9 distinct limit tapes.
-/

namespace LogicUnity.CrossRepo.GeminiRankWideSideFiveRows

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RawStableFrontier
open LogicUnity.CrossRepo.RawStablePrefixAccess (complete_prefix_reached)
open LogicUnity.CrossRepo.RawRankCutCertificates (rank_below_reaches)
open LogicUnity.CrossRepo.GeminiRankWidthFiveCompression
open LogicUnity.CrossRepo.GeminiRankNoSuccCollapse
open LogicUnity.CrossRepo.RoadRank.FiveRows (call_iff)
open LogicUnity.CrossRepo.RoadRankC (narrowRanks narrowSup)
open LogicUnity.CrossRepo.RoadCrossRoot.LeastFour (rank_lim rank_2345 rank_012345)
open LogicUnity.CrossRepo.ReflectionCertificates.Converse (twoLeaf twoLeaf_rank)

private abbrev O := Ordinal.{0}

/-! ### 1. Helper lemmas (`wide-side/NOTE.md` §4) and baseline ordinal bounds -/

/-- Rule 2 (`.del`) preserves rank. -/
theorem del_iff {P : Pat} {α : O} (c : Raw.case P = .del) :
    HasRankRaw P α ↔ HasRankRaw P.dropLast α := by
  refine ⟨fun r => ?_, .del c⟩
  cases r with
  | zero e => rw [c] at e; cases e
  | del _ r => exact r
  | succ e _ => rw [c] at e; cases e
  | lim _ _ e _ _ => rw [c] at e; cases e
  | trans e _ _ => rw [c] at e; cases e

/-- If every call of a limit tape has rank `≤ B`, then the limit tape has rank `≤ B`. -/
theorem limit_le_bound {P : Pat} {α B : O} (c : Raw.case P = .limit)
    (hcalls : ∀ m Q, E P (m + 1) = some Q → ∃ β ≤ B, HasRankRaw Q β)
    (hr : HasRankRaw P α) : α ≤ B := by
  cases hr with
  | zero e => rw [c] at e; cases e
  | del e _ => rw [c] at e; cases e
  | succ e _ => rw [c] at e; cases e
  | trans e _ _ => rw [c] at e; cases e
  | lim f q _ hE hrf =>
    refine Ordinal.iSup_le fun m => ?_
    obtain ⟨β, hβB, hrβ⟩ := hcalls m (q m) (hE m)
    exact (hasRankRaw_unique (hrf m) hrβ).le.trans hβB

theorem limit_le_narrowSup_five {P : Pat} {α : O} (c : Raw.case P = .limit)
    (hcalls : ∀ m Q, E P (m + 1) = some Q → ∃ β ≤ narrowSup 5, HasRankRaw Q β)
    (hr : HasRankRaw P α) : α ≤ narrowSup 5 :=
  limit_le_bound c hcalls hr

/-- Calling a limit tape at index `m` yields a tape with rank `≤` that of the limit tape. -/
theorem lim_call_rank_le {P Q : Pat} {α : O} (c : Raw.case P = .limit) (m : ℕ)
    (hE : E P (m + 1) = some Q) (hr : HasRankRaw P α) : ∃ β ≤ α, HasRankRaw Q β := by
  cases hr with
  | zero e => rw [c] at e; cases e
  | del e _ => rw [c] at e; cases e
  | succ e _ => rw [c] at e; cases e
  | trans e _ _ => rw [c] at e; cases e
  | lim f q _ hE' hrf =>
    have hq : q m = Q := Option.some.inj ((hE' m).symm.trans hE)
    exact ⟨f m, Ordinal.le_iSup f m, hq ▸ hrf m⟩

theorem startRank_one_eq : startRank 1 = ω ^ (ω : O) := by
  have h1 : Stages.startTape 1 = RoadCrossRoot.LeastFour.five ++ [([2, 3, 4, 5], 1)] := by
    decide
  exact hasRankRaw_unique (startRank_spec 1) (h1 ▸ rank_2345)

theorem omega_pow_omega_lt_narrowSup_five : ω ^ (ω : O) < narrowSup 5 := by
  rw [← startRank_one_eq]
  exact narrowRanks_lt_narrowSup le_rfl (startRank_mem_narrowRanks 1)

theorem omega_sq_lt_omega_pow_omega : (ω : O) ^ (2 : O) < ω ^ (ω : O) :=
  (Ordinal.isNormal_opow one_lt_omega0).strictMono (by exact_mod_cast Ordinal.natCast_lt_omega0 2)

theorem omega_lt_omega_pow_omega : (ω : O) < ω ^ (ω : O) := by
  have h := (Ordinal.isNormal_opow one_lt_omega0).strictMono one_lt_omega0
  simpa only [Ordinal.opow_one] using h

theorem omega_sq_lt_narrowSup_five : (ω : O) ^ (2 : O) < narrowSup 5 :=
  omega_sq_lt_omega_pow_omega.trans omega_pow_omega_lt_narrowSup_five

theorem omega_lt_narrowSup_five : (ω : O) < narrowSup 5 :=
  omega_lt_omega_pow_omega.trans omega_pow_omega_lt_narrowSup_five

/-! ### 2. The 4-row base prefixes and all 23 open 5-row width-6 tapes (`hard.txt`) -/

abbrev S5 : Pat := base ++ [([0, 1, 2, 3, 4], 2)]
abbrev U2 : Pat := S5 ++ [([0, 1, 2, 3, 4, 5], 2)]
abbrev U3 : Pat := S5 ++ [([0, 1, 2, 3, 4, 5], 3)]

theorem U2_rank : HasRankRaw U2 (ω ^ (ω : O)) := rank_012345
theorem U3_rank : HasRankRaw U3 ω := rank_lim

abbrev tape1  : Pat := U2 ++ [([1, 5, 6], 1)]
abbrev tape2  : Pat := U2 ++ [([2, 5, 6], 1)]
abbrev tape3  : Pat := U2 ++ [([3, 5, 6], 1)]
abbrev tape4  : Pat := U2 ++ [([4, 5, 6], 1)]
abbrev tape5  : Pat := U2 ++ [([0, 1, 5, 6], 1)]
abbrev tape6  : Pat := U2 ++ [([2, 3, 5, 6], 1)]
abbrev tape7  : Pat := U2 ++ [([2, 3, 4, 5, 6], 2)]
abbrev tape8  : Pat := U2 ++ [([0, 1, 2, 3, 5, 6], 2)]
abbrev tape9  : Pat := U2 ++ [([0, 1, 2, 3, 5, 6], 3)]
abbrev tape10 : Pat := U2 ++ [([0, 1, 2, 4, 5, 6], 3)]
abbrev tape11 : Pat := U2 ++ [([0, 1, 3, 4, 5, 6], 3)]

abbrev tape12 : Pat := U3 ++ [([1, 5, 6], 1)]
abbrev tape13 : Pat := U3 ++ [([2, 5, 6], 1)]
abbrev tape14 : Pat := U3 ++ [([3, 5, 6], 1)]
abbrev tape15 : Pat := U3 ++ [([4, 5, 6], 1)]
abbrev tape16 : Pat := U3 ++ [([0, 1, 5, 6], 1)]
abbrev tape17 : Pat := U3 ++ [([2, 3, 5, 6], 1)]
abbrev tape18 : Pat := U3 ++ [([3, 4, 5, 6], 1)]
abbrev tape19 : Pat := U3 ++ [([2, 3, 4, 5, 6], 2)]
abbrev tape20 : Pat := U3 ++ [([0, 1, 2, 3, 5, 6], 2)]
abbrev tape21 : Pat := U3 ++ [([0, 1, 2, 3, 5, 6], 3)]
abbrev tape22 : Pat := U3 ++ [([0, 1, 2, 4, 5, 6], 3)]
abbrev tape23 : Pat := U3 ++ [([0, 1, 3, 4, 5, 6], 3)]

/-! ### 3. Group A: 5 tapes (`#14, #15, #18, #21, #22`) unconditionally ranked `< narrowSup 5` -/

/-- `tape18` has exact rank `ω ^ ω` (`startTape 1` reduces in two rule-5 steps to `tape18`). -/
theorem tape18_rank : HasRankRaw tape18 (ω ^ (ω : O)) := by
  have h0 : HasRankRaw (S5 ++ [([2, 3, 4, 5], 1)]) (ω ^ (ω : O)) := rank_2345
  have h1 : HasRankRaw (U3 ++ [([0, 1, 2, 3, 4, 5, 6], 3)]) (ω ^ (ω : O)) :=
    (call_iff (by decide) (by decide)).mp h0
  exact (call_iff (by decide) (by decide)).mp h1

/-- `tape22` has exact rank `ω ^ ω` (one rule-5 step from `tape18`). -/
theorem tape22_rank : HasRankRaw tape22 (ω ^ (ω : O)) :=
  (call_iff (by decide) (by decide)).mp tape18_rank

/-- `tape21` is literally `ReflectionCertificates.Converse.twoLeaf`, so it has exact rank `ω ^ 2`. -/
theorem tape21_rank : HasRankRaw tape21 (ω ^ (2 : O)) := by
  have heq : tape21 = twoLeaf := by decide
  rw [heq]
  exact twoLeaf_rank

/-- `tape15` reduces in one rule-5 step to `tape21`, so it has exact rank `ω ^ 2`. -/
theorem tape15_rank : HasRankRaw tape15 (ω ^ (2 : O)) :=
  (call_iff (by decide) (by decide)).mpr tape21_rank

/-- `tape14` reduces in one rule-5 step to the `m = 0` call of `tape21`, so it is unconditionally
ranked with rank `≤ ω ^ 2 < narrowSup 5`. -/
theorem tape14_rank_le : ∃ α ≤ (ω : O) ^ (2 : O), HasRankRaw tape14 α := by
  obtain ⟨α, hle, hr⟩ := lim_call_rank_le (by decide) 0
    (Q := U3 ++ [([0, 1, 2, 5, 6], 2), ([0, 1, 2, 5, 6, 7], 3)]) (by decide) tape21_rank
  exact ⟨α, hle, (call_iff (by decide) (by decide)).mpr hr⟩

/-- All 5 Group A tapes (`#14, #15, #18, #21, #22`) are unconditionally ranked strictly below
`narrowSup 5`. -/
theorem groupA_all_lt_narrowSup_five :
    ∀ T ∈ [tape14, tape15, tape18, tape21, tape22], ∃ α < narrowSup 5, HasRankRaw T α := by
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨α, hle, hr⟩ := tape14_rank_le
    exact ⟨α, hle.trans_lt omega_sq_lt_narrowSup_five, hr⟩
  · exact ⟨ω ^ (2 : O), omega_sq_lt_narrowSup_five, tape15_rank⟩
  · exact ⟨ω ^ (ω : O), omega_pow_omega_lt_narrowSup_five, tape18_rank⟩
  · exact ⟨ω ^ (2 : O), omega_sq_lt_narrowSup_five, tape21_rank⟩
  · exact ⟨ω ^ (ω : O), omega_pow_omega_lt_narrowSup_five, tape22_rank⟩

/-! ### 4. General Isolated-Tail Collapse (`TailAvoid234`) & Group B (`#1, #2, #5, #12, #13, #16`) -/

/-- A 4-row base prefix `U` extending `S5` whose 4th row is not `suitable` (covers `U2` and `U3`). -/
def GoodBase4 (U : Pat) : Prop :=
  U.length = 4 ∧ U.take 3 = S5 ∧ suitable (U.getD 3 ([], 0)).1 = false

theorem goodBase4_U2 : GoodBase4 U2 := ⟨by decide, by decide, by decide⟩
theorem goodBase4_U3 : GoodBase4 U3 := ⟨by decide, by decide, by decide⟩

/-- Every row past the 4-row prefix `U` uses only entries in `{0, 1} ∪ [5, ∞)`. -/
def TailAvoid234 (U : Pat) (P : Pat) : Prop :=
  P.take 4 = U ∧ ∀ r ∈ P.drop 4, ∀ x ∈ r.1, x ≤ 1 ∨ 5 ≤ x

private theorem tailAvoid234_len_ge {U P : Pat} (hU : GoodBase4 U) (h : TailAvoid234 U P) :
    4 ≤ P.length := by
  have h1 : (P.take 4).length = 4 := by rw [h.1, hU.1]
  rw [List.length_take] at h1
  omega

private theorem tailAvoid234_getElem_lt3 {U P : Pat} (hU : GoodBase4 U) (h : TailAvoid234 U P) :
    P[0]? = some ([0, 1, 2], 1) ∧ P[1]? = some ([0, 1, 2, 3], 1) ∧
    P[2]? = some ([0, 1, 2, 3, 4], 2) := by
  have h3 : P.take 3 = S5 := by
    have := congrArg (List.take 3) h.1
    simpa [List.take_take, hU.2.1] using this
  have hlen : 4 ≤ P.length := tailAvoid234_len_ge hU h
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (fun L => L[0]?) h3
    simpa [List.getElem?_take_of_lt (by omega : 0 < 3), S5, base] using this
  · have := congrArg (fun L => L[1]?) h3
    simpa [List.getElem?_take_of_lt (by omega : 1 < 3), S5, base] using this
  · have := congrArg (fun L => L[2]?) h3
    simpa [List.getElem?_take_of_lt (by omega : 2 < 3), S5, base] using this

private theorem tailAvoid234_dropLast {U P : Pat} (h : TailAvoid234 U P)
    (hgt : 4 < P.length) : TailAvoid234 U P.dropLast := by
  refine ⟨?_, ?_⟩
  · rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega), h.1]
  · intro r hr x hx
    have hr' : r ∈ P.drop 4 := by
      rw [List.dropLast_eq_take] at hr
      have hsub : (P.take (P.length - 1)).drop 4 <+: P.drop 4 := by
        rw [List.drop_take]
        exact List.take_prefix _ _
      exact hsub.subset hr
    exact h.2 r hr' x hx

private theorem tailAvoid234_not_succ_or_lim {U P : Pat} (h : TailAvoid234 U P)
    (hgt : 4 < P.length) : Raw.case P ≠ .successor ∧ Raw.case P ≠ .limit := by
  have hne : P ≠ [] := by intro he; simp [he] at hgt
  have hlast_eq : P.getLast? = some P[P.length - 1] := by
    rw [List.getLast?_eq_getElem?]
    exact List.getElem?_eq_getElem (by omega)
  have hlast_mem : P[P.length - 1] ∈ P.drop 4 := by
    have : P[P.length - 1] = (P.drop 4)[P.length - 1 - 4]'(by simp; omega) := by
      rw [List.getElem_drop]; congr 1; omega
    rw [this]
    exact List.getElem_mem _
  have hno2 : 2 ∉ P[P.length - 1].1 := by
    intro h2
    have := h.2 _ hlast_mem 2 h2
    omega
  have htake3 : P[P.length - 1].1.take 3 ≠ [0, 1, 2] := by
    intro heq
    have h2in : 2 ∈ P[P.length - 1].1.take 3 := by rw [heq]; decide
    exact hno2 (List.mem_of_mem_take h2in)
  constructor <;> intro hc
  · unfold Raw.case kind at hc
    simp only [show P.length ≠ 2 by omega, ↓reduceIte, hlast_eq] at hc
    by_cases h1 : copied P = none
    · simp [h1] at hc
    · simp only [h1, ↓reduceIte] at hc
      by_cases h2 : P[P.length - 1].1.take 3 = [0, 1, 2] ∧ P[P.length - 1].1.length = 6 ∧ P[P.length - 1].2 = 3
      · exact htake3 h2.1
      · simp only [h2, ↓reduceIte] at hc
        by_cases h3 : P[P.length - 1].1.take 3 = [0, 1, 2] ∧ P[P.length - 1].1.length = 5
        · exact htake3 h3.1
        · simp [h3] at hc
  · unfold Raw.case kind at hc
    simp only [show P.length ≠ 2 by omega, ↓reduceIte, hlast_eq] at hc
    by_cases h1 : copied P = none
    · simp [h1] at hc
    · simp only [h1, ↓reduceIte] at hc
      by_cases h2 : P[P.length - 1].1.take 3 = [0, 1, 2] ∧ P[P.length - 1].1.length = 6 ∧ P[P.length - 1].2 = 3
      · exact htake3 h2.1
      · simp only [h2, ↓reduceIte] at hc
        by_cases h3 : P[P.length - 1].1.take 3 = [0, 1, 2] ∧ P[P.length - 1].1.length = 5
        · exact htake3 h3.1
        · simp [h3] at hc

private theorem stepAllowed_bounds {n l : ℕ} (hn : 3 ≤ n) (hs : StepAllowed n l) :
    1 ≤ l ∧ l + 2 ≤ n := by
  have h := (stepAllowed_iff_numeric hn).mp hs
  split at h
  · omega
  · split at h <;> omega

private theorem fromEnd_eq_getElem {s : Row} {k : ℕ} (hk : 0 < k) (hle : k ≤ s.length) :
    fromEnd s k = s[s.length - k]'(by omega) := by
  unfold fromEnd
  exact List.getD_eq_getElem s 0 (by omega)

private theorem tailAvoid234_copied {U P C : Pat} (v : Valid P)
    (h : TailAvoid234 U P) (hgt : 4 < P.length) (hc : copied P = some C) :
    TailAvoid234 U C := by
  unfold copied at hc
  split_ifs at hc with h2
  have hlast_eq : P.getLast? = some P[P.length - 1] := by
    rw [List.getLast?_eq_getElem?]
    exact List.getElem?_eq_getElem (by omega)
  rw [hlast_eq] at hc
  have hrow0 : RowAt (P.length - 1 + 1) P[P.length - 1] := v.rows (P.length - 1) (by omega)
  have ht_mem0 : P[P.length - 1] ∈ P.drop 4 := by
    have : P[P.length - 1] = (P.drop 4)[P.length - 1 - 4]'(by simp; omega) := by
      rw [List.getElem_drop]; congr 1; omega
    rw [this]
    exact List.getElem_mem _
  generalize htl : P[P.length - 1] = tl at hc hrow0 ht_mem0
  rcases tl with ⟨t, l⟩
  have hrow : RowAt (P.length - 1 + 1) (t, l) := hrow0
  have hinc : Increasing t := hrow.increasing
  have ht_av : ∀ x ∈ t, x ≤ 1 ∨ 5 ≤ x := h.2 (t, l) ht_mem0
  have ⟨hl1, hlfit⟩ := stepAllowed_bounds hrow.nontrivial hrow.step
  dsimp only at hl1 hlfit
  unfold copiedWith at hc
  dsimp only at hc
  split_ifs at hc with hcond
  obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.mp hc
  have ha_ne0 : fromEnd t (l + 2) ≠ 0 := by omega
  have ha_eq : fromEnd t (l + 2) = t[t.length - (l + 2)]'(by omega) :=
    fromEnd_eq_getElem (by omega) hlfit
  have hd_eq : fromEnd t 2 = t[t.length - 2]'(by omega) :=
    fromEnd_eq_getElem (by omega) (by omega)
  have ha_av : fromEnd t (l + 2) ≤ 1 ∨ 5 ≤ fromEnd t (l + 2) :=
    ht_av _ (ha_eq ▸ List.getElem_mem _)
  have hd_av : fromEnd t 2 ≤ 1 ∨ 5 ≤ fromEnd t 2 :=
    ht_av _ (hd_eq ▸ List.getElem_mem _)
  have ha_lt_d : fromEnd t (l + 2) < fromEnd t 2 := by
    rw [ha_eq, hd_eq]
    exact List.pairwise_iff_getElem.mp hinc _ _ (by omega) (by omega) (by omega)
  have hd_ge5 : 5 ≤ fromEnd t 2 := by omega
  refine ⟨?_, ?_⟩
  · have hdl : 4 ≤ P.dropLast.length := by simp; omega
    rw [List.take_append_of_le_length hdl]
    exact (tailAvoid234_dropLast h hgt).1
  · intro r hr y hy
    have hdl : 4 ≤ P.dropLast.length := by simp; omega
    rw [List.drop_append_of_le_length hdl] at hr
    rcases List.mem_append.mp hr with hrL | hrO
    · exact (tailAvoid234_dropLast h hgt).2 r hrL y hy
    · obtain ⟨src, hsrc_slice, hmap⟩ := optMap_mem hout hrO
      obtain ⟨s', hap, rfl⟩ := Option.map_eq_some_iff.mp hmap
      unfold ap at hap
      split_ifs at hap with hap_cond
      obtain ⟨x, hx_src, hape⟩ := optMap_mem hap hy
      unfold apEntry at hape
      by_cases h1 : fromEnd t (l + 1) < x
      · simp [h1] at hape
      · simp only [h1, ↓reduceIte] at hape
        by_cases h2 : x < t.headD 0
        · simp only [h2, ↓reduceIte, Option.some.injEq] at hape
          subst hape
          rcases ha_av with ha1 | ha5
          · have hhead_le_a : t.headD 0 ≤ fromEnd t (l + 2) := by
              have hhead_fn : ∀ (s : List ℕ) (hs : 0 < s.length), s.headD 0 = s[0]'hs := by
                rintro (_ | ⟨a, as⟩) hs
                · simp at hs
                · rfl
              rw [hhead_fn t (by omega), ha_eq]
              by_cases hz : 0 = t.length - (l + 2)
              · have : t[0]'(by omega) = t[t.length - (l + 2)]'(by omega) := by congr 1
                exact this.le
              · exact (List.pairwise_iff_getElem.mp hinc 0 (t.length - (l + 2))
                  (by omega) (by omega) (by omega)).le
            omega
          · have hsrc_drop4 : src ∈ P.drop 4 := by
              have hsrc_dropa : src ∈ P.drop (fromEnd t (l + 2) - 1) :=
                List.mem_of_mem_take hsrc_slice
              have hdrop_eq : P.drop (fromEnd t (l + 2) - 1) =
                  (P.drop 4).drop (fromEnd t (l + 2) - 1 - 4) := by
                rw [List.drop_drop]; congr 1; omega
              rw [hdrop_eq] at hsrc_dropa
              exact List.mem_of_mem_drop hsrc_dropa
            exact h.2 src hsrc_drop4 x hx_src
        · simp only [h2, ↓reduceIte] at hape
          by_cases h3 : x < fromEnd t (l + 2)
          · simp only [h3, ↓reduceIte] at hape
            by_cases h4 : x ∈ t
            · simp only [h4, ↓reduceIte, Option.some.injEq] at hape
              have hidx_lt : t.idxOf x < t.length := List.idxOf_lt_length_of_mem h4
              have hx_eq : t[t.idxOf x] = x := List.getElem_idxOf hidx_lt
              have hidx_lt_lo : t.idxOf x < t.length - (l + 2) := by
                by_contra hge
                have hle : t.length - (l + 2) ≤ t.idxOf x := Nat.le_of_not_lt hge
                rcases eq_or_lt_of_le hle with heq | hlt
                · have hsame : t[t.length - (l + 2)] = t[t.idxOf x] := by congr 1
                  omega
                · have hord := List.pairwise_iff_getElem.mp hinc _ _
                    (by omega) hidx_lt hlt
                  omega
              have hsum_lt : t.idxOf x + l < t.length := by omega
              rw [← hape, List.getD_eq_getElem t 0 hsum_lt]
              exact ht_av _ (List.getElem_mem _)
            · simp [h4] at hape
          · simp only [h3, ↓reduceIte, Option.some.injEq] at hape
            omega

private theorem tailAvoid234_chainXs {U P : Pat} (hU : GoodBase4 U) (h : TailAvoid234 U P)
    (lo : ℕ) : ∀ (fuel x : ℕ), (x ≤ 1 ∨ 5 ≤ x) →
      ∀ y ∈ chainXs P lo fuel x, y ≤ 1 ∨ 5 ≤ y := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx y hy
    simp only [chainXs, List.mem_singleton] at hy
    rwa [hy]
  | succ fuel ih =>
    intro x hx y hy
    simp only [chainXs] at hy
    split_ifs at hy with hlt
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · apply ih _ _ y hy'
        rcases hx with hx1 | hx5
        · have hx0 : x - 1 = 0 := by omega
          rw [hx0]
          have hp0 := (tailAvoid234_getElem_lt3 hU h).1
          have hget : P.getD 0 ([], 0) = ([0, 1, 2], 1) := by
            rw [List.getD_eq_getElem?_getD, hp0]; rfl
          rw [hget]
          left; decide
        · by_cases hltP : x - 1 < P.length
          · have hget : P.getD (x - 1) ([], 0) = P[x - 1] := List.getD_eq_getElem P ([], 0) hltP
            rw [hget]
            have hmem : P[x - 1] ∈ P.drop 4 := by
              have : P[x - 1] = (P.drop 4)[x - 1 - 4]'(by simp; omega) := by
                rw [List.getElem_drop]; congr 1; omega
              rw [this]; exact List.getElem_mem _
            unfold fromEnd
            by_cases h3 : 3 ≤ P[x - 1].1.length
            · rw [List.getD_eq_getElem _ 0 (by omega)]
              exact h.2 _ hmem _ (List.getElem_mem _)
            · by_cases hnil : P[x - 1].1 = []
              · simp [hnil]
              · have hpos : 0 < P[x - 1].1.length := List.length_pos_of_ne_nil hnil
                have hzero : P[x - 1].1.length - 3 = 0 := by omega
                rw [hzero, List.getD_eq_getElem _ 0 hpos]
                exact h.2 _ hmem _ (List.getElem_mem _)
          · have hnone : P[x - 1]? = none := List.getElem?_eq_none (by omega)
            have hget : P.getD (x - 1) ([], 0) = ([], 0) := by
              rw [List.getD_eq_getElem?_getD, hnone]; rfl
            rw [hget]; left; decide
    · simp only [List.mem_singleton] at hy
      rwa [hy]

private theorem tailAvoid234_fullcomp_three {U P : Pat} (hU : GoodBase4 U) (h : TailAvoid234 U P) :
    fullcomp P 3 = P := by
  have ⟨_, hp1, hp2⟩ := tailAvoid234_getElem_lt3 hU h
  unfold fullcomp
  simp only [Nat.reduceSub, hp2]
  have hch : chainXs P (([0, 1, 2, 3, 4] : Row).getD (2 - 1) 0)
      (([0, 1, 2, 3, 4] : Row).getD 2 0) (([0, 1, 2, 3, 4] : Row).getD 2 0) = [2, 1] := by
    change chainXs P 1 2 2 = [2, 1]
    simp [chainXs, hp1, fromEnd]
  rw [hch]
  simp [comp]

private theorem tailAvoid234_comp {U P : Pat} {j : ℕ} {T : List ℕ}
    (hU : GoodBase4 U) (h : TailAvoid234 U P) (hj : 4 ≤ j)
    (hT : ∀ y ∈ T, y ≤ 1 ∨ 5 ≤ y) : TailAvoid234 U (comp P (j + 1) T) := by
  have hpre : P.take j <+: comp P (j + 1) T := by
    simpa [Nat.add_sub_cancel] using comp_take_prefix P (j + 1) T
  have htake4 : (comp P (j + 1) T).take 4 = U := by
    have h4 : (P.take j).take 4 = U := by
      rw [List.take_take, Nat.min_eq_left hj, h.1]
    have hlen : 4 ≤ (P.take j).length := by
      rw [List.length_take]
      have := tailAvoid234_len_ge hU h
      omega
    obtain ⟨D, hD⟩ := hpre
    rw [← hD, List.take_append_of_le_length hlen, h4]
  refine ⟨htake4, ?_⟩
  unfold comp
  dsimp only
  split_ifs with hu
  · exact h.2
  · cases hp : P[j]? with
    | none =>
      simp only [Nat.add_sub_cancel, hp]
      exact h.2
    | some sl =>
      rcases sl with ⟨s, l⟩
      simp only [Nat.add_sub_cancel, hp]
      have hs_mem : (s, l) ∈ P.drop 4 := by
        have hlt : j < P.length := (List.getElem?_eq_some_iff.mp hp).1
        have heq : P[j] = (s, l) := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hp)
        have hdrop : P[j] = (P.drop 4)[j - 4]'(by simp; omega) := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← heq, hdrop]
        exact List.getElem_mem _
      have hs_av : ∀ x ∈ s, x ≤ 1 ∨ 5 ≤ x := h.2 (s, l) hs_mem
      have hTsort : ∀ y ∈ T.insertionSort (· ≤ ·), y ≤ 1 ∨ 5 ≤ y := fun y hy =>
        hT y ((List.perm_insertionSort (· ≤ ·) T).mem_iff.mp hy)
      have hlen_take : 4 ≤ (P.take j).length := by
        rw [List.length_take]
        have := tailAvoid234_len_ge hU h
        omega
      intro r hr x hx
      rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length hlen_take] at hr
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr
      rcases hr with hr1 | ⟨k, _, rfl⟩ | rfl | ⟨q, hq, rfl⟩
      · have hrP : r ∈ P.drop 4 := by
          rw [List.drop_take] at hr1
          exact List.mem_of_mem_take hr1
        exact h.2 r hrP x hx
      · simp only [List.mem_append] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · exact hs_av x (List.mem_of_mem_take hx)
        · exact hTsort x (List.mem_of_mem_take hx)
        · exact hs_av x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
        · obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hx
          omega
      · simp only [List.mem_append] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · exact hs_av x (List.mem_of_mem_take hx)
        · exact hTsort x hx
        · exact hs_av x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
        · obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hx
          omega
      · have hq4 : q ∈ P.drop 4 := by
          have heq : P.drop (j + 1) = (P.drop 4).drop (j + 1 - 4) := by
            rw [List.drop_drop]; congr 1; omega
          rw [heq] at hq
          exact List.mem_of_mem_drop hq
        obtain ⟨e, heq, rfl⟩ := List.mem_map.mp hx
        have he_av := h.2 q hq4 e heq
        split_ifs <;> omega

private theorem tailAvoid234_fullcomp {U P : Pat} {j : ℕ}
    (hU : GoodBase4 U) (h : TailAvoid234 U P) (hj : j = 2 ∨ 4 ≤ j) :
    TailAvoid234 U (fullcomp P (j + 1)) := by
  rcases hj with rfl | hj4
  · rw [tailAvoid234_fullcomp_three hU h]; exact h
  · unfold fullcomp
    simp only [Nat.add_sub_cancel]
    cases hp : P[j]? with
    | none => exact h
    | some sl =>
      rcases sl with ⟨s, l⟩
      apply tailAvoid234_comp hU h hj4
      intro y hy
      have hs_mem : (s, l) ∈ P.drop 4 := by
        have hlt : j < P.length := (List.getElem?_eq_some_iff.mp hp).1
        have heq : P[j] = (s, l) := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hp)
        have hdrop : P[j] = (P.drop 4)[j - 4]'(by simp; omega) := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← heq, hdrop]
        exact List.getElem_mem _
      have hsl_av : s.getD l 0 ≤ 1 ∨ 5 ≤ s.getD l 0 := by
        by_cases hl : l < s.length
        · rw [List.getD_eq_getElem s 0 hl]
          exact h.2 (s, l) hs_mem _ (List.getElem_mem _)
        · have : s[l]? = none := List.getElem?_eq_none (by omega)
          rw [List.getD_eq_getElem?_getD, this]; left; decide
      have hy_ch : y ∈ chainXs P (s.getD (l - 1) 0) (s.getD l 0) (s.getD l 0) :=
        List.mem_of_mem_drop (List.mem_of_mem_dropLast hy)
      exact tailAvoid234_chainXs hU h _ _ _ hsl_av y hy_ch

private theorem tailAvoid234_M {U P Q : Pat} (hU : GoodBase4 U) (v : Valid P)
    (h : TailAvoid234 U P) (hgt : 4 < P.length) (hM : M P = some Q) :
    TailAvoid234 U Q := by
  unfold M at hM
  obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hM
  have hTC : TailAvoid234 U C := tailAvoid234_copied v h hgt hC
  have hfold : ∀ (is : List ℕ) (acc : Pat), TailAvoid234 U acc →
      (∀ j ∈ is, j = 2 ∨ 4 ≤ j) →
      TailAvoid234 U (is.foldl (fun a j => fullcomp a (j + 1)) acc) := by
    intro is
    induction is with
    | nil => intro acc hacc _; exact hacc
    | cons j js ih =>
      intro acc hacc his
      apply ih _ (tailAvoid234_fullcomp hU hacc (his j (List.mem_cons_self ..)))
      intro m hm
      exact his m (List.mem_cons_of_mem _ hm)
  apply hfold _ C hTC
  intro j hj
  have hfilt := List.mem_filter.mp hj
  have hsuit := hfilt.2
  by_cases hj4 : 4 ≤ j
  · exact Or.inr hj4
  · left
    have hlt4 : j < 4 := by omega
    have hlenC : 4 ≤ C.length := tailAvoid234_len_ge hU hTC
    have hgetC : C.getD j ([], 0) = U.getD j ([], 0) := by
      have h1 : C[j]? = (C.take 4)[j]? := (List.getElem?_take_of_lt hlt4).symm
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1, hTC.1]
    rw [hgetC] at hsuit
    have ⟨hU0, hU1, _⟩ := tailAvoid234_getElem_lt3 hU hTC
    interval_cases j
    · have : U.getD 0 ([], 0) = ([0, 1, 2], 1) := by
        rw [List.getD_eq_getElem?_getD, ← hTC.1, List.getElem?_take_of_lt (by omega), hU0]; rfl
      rw [this] at hsuit; exact absurd hsuit (by decide)
    · have : U.getD 1 ([], 0) = ([0, 1, 2, 3], 1) := by
        rw [List.getD_eq_getElem?_getD, ← hTC.1, List.getElem?_take_of_lt (by omega), hU1]; rfl
      rw [this] at hsuit; exact absurd hsuit (by decide)
    · rfl
    · rw [hU.2.2] at hsuit; cases hsuit

/-- **Isolated-Tail Rank Collapse (`TailAvoid234`)**:
If `P` is a valid tape extending a 4-row base `U` (`GoodBase4 U`, e.g. `U2` or `U3`) such that
every row beyond the 4th uses only entries in `{0, 1} ∪ [5, ∞)`, then any rank of `P` must equal
the rank of `U`. -/
theorem tailAvoid234_rank_collapse {U P : Pat} {α : O}
    (hU : GoodBase4 U) (v : Valid P) (h : TailAvoid234 U P) (hr : HasRankRaw P α) :
    HasRankRaw U α := by
  induction hr with
  | @zero p hc =>
    have hlen := tailAvoid234_len_ge hU h
    have hne2 : p.length ≠ 2 := by omega
    unfold Raw.case kind at hc
    simp only [hne2, ↓reduceIte] at hc
    by_cases hcp : copied p = none
    · simp [hcp] at hc
    · simp only [hcp, ↓reduceIte] at hc
      cases hlast : p.getLast? with
      | none => rw [hlast] at hc; cases hc
      | some tl =>
        rw [hlast] at hc
        dsimp only at hc
        split_ifs at hc
  | @del p _ hc hr' ih =>
    have hlen := tailAvoid234_len_ge hU h
    rcases eq_or_lt_of_le hlen with heq | hgt
    · have hPU : p = U := by simpa [heq] using h.1
      rw [← hPU]; exact .del hc hr'
    · exact ih (v.dropLast (by omega)) (tailAvoid234_dropLast h hgt)
  | @succ p _ hc hr' _ =>
    have hlen := tailAvoid234_len_ge hU h
    rcases eq_or_lt_of_le hlen with heq | hgt
    · have hPU : p = U := by simpa [heq] using h.1
      rw [← hPU]; exact .succ hc hr'
    · exact absurd hc (tailAvoid234_not_succ_or_lim h hgt).1
  | @lim p f q hc hE hrf _ =>
    have hlen := tailAvoid234_len_ge hU h
    rcases eq_or_lt_of_le hlen with heq | hgt
    · have hPU : p = U := by simpa [heq] using h.1
      rw [← hPU]; exact .lim f q hc hE hrf
    · exact absurd hc (tailAvoid234_not_succ_or_lim h hgt).2
  | @trans p q _ hc hM hr' ih =>
    have hlen := tailAvoid234_len_ge hU h
    rcases eq_or_lt_of_le hlen with heq | hgt
    · have hPU : p = U := by simpa [heq] using h.1
      rw [← hPU]; exact .trans hc hM hr'
    · exact ih (M_valid v hM) (tailAvoid234_M hU v h hgt hM)

/-! #### Application to all 6 Group B ("budget-exceeded") tapes -/

private theorem check_tailAvoid234 {U P : Pat} (h1 : P.take 4 = U)
    (h2 : ((P.drop 4).all (fun r => r.1.all (fun x => decide (x ≤ 1 ∨ 5 ≤ x)))) = true) :
    TailAvoid234 U P := by
  refine ⟨h1, fun r hr x hx => ?_⟩
  have h1' := List.all_eq_true.mp h2 r hr
  exact of_decide_eq_true (List.all_eq_true.mp h1' x hx)

theorem tape1_rank_eq {α : O} (hr : HasRankRaw tape1 α) : α = ω ^ (ω : O) :=
  hasRankRaw_unique (tailAvoid234_rank_collapse goodBase4_U2
    (valid_iff_syntax.mpr (by decide)) (check_tailAvoid234 (by decide) (by decide)) hr) U2_rank

theorem tape5_rank_eq {α : O} (hr : HasRankRaw tape5 α) : α = ω ^ (ω : O) :=
  hasRankRaw_unique (tailAvoid234_rank_collapse goodBase4_U2
    (valid_iff_syntax.mpr (by decide)) (check_tailAvoid234 (by decide) (by decide)) hr) U2_rank

theorem tape2_rank_eq {α : O} (hr : HasRankRaw tape2 α) : α = ω ^ (ω : O) := by
  have h1 : HasRankRaw (U2 ++ [([0, 1, 5, 6], 1), ([0, 1, 5, 6, 7], 2), ([0, 1, 5, 6, 7, 8], 2)]) α :=
    (call_iff (by decide) (by decide)).mp hr
  exact hasRankRaw_unique (tailAvoid234_rank_collapse goodBase4_U2
    (valid_iff_syntax.mpr (by decide)) (check_tailAvoid234 (by decide) (by decide)) h1) U2_rank

theorem tape12_rank_eq {α : O} (hr : HasRankRaw tape12 α) : α = ω :=
  hasRankRaw_unique (tailAvoid234_rank_collapse goodBase4_U3
    (valid_iff_syntax.mpr (by decide)) (check_tailAvoid234 (by decide) (by decide)) hr) U3_rank

theorem tape16_rank_eq {α : O} (hr : HasRankRaw tape16 α) : α = ω :=
  hasRankRaw_unique (tailAvoid234_rank_collapse goodBase4_U3
    (valid_iff_syntax.mpr (by decide)) (check_tailAvoid234 (by decide) (by decide)) hr) U3_rank

theorem tape13_rank_eq {α : O} (hr : HasRankRaw tape13 α) : α = ω := by
  have h1 : HasRankRaw (U3 ++ [([0, 1, 5, 6], 1), ([0, 1, 5, 6, 7], 2), ([0, 1, 5, 6, 7, 8], 3)]) α :=
    (call_iff (by decide) (by decide)).mp hr
  exact hasRankRaw_unique (tailAvoid234_rank_collapse goodBase4_U3
    (valid_iff_syntax.mpr (by decide)) (check_tailAvoid234 (by decide) (by decide)) h1) U3_rank

/-- All 6 Group B tapes (`#1, #2, #5, #12, #13, #16`) cannot witness any rank `≥ narrowSup 5`
(conditional on `HasRankRaw T α`; none is claimed to be `Ranked`). -/
theorem groupB_all_lt_narrowSup_five :
    ∀ T ∈ [tape1, tape2, tape5, tape12, tape13, tape16],
      ∀ α, HasRankRaw T α → α < narrowSup 5 := by
  intro T hT α hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [tape1_rank_eq hr]; exact omega_pow_omega_lt_narrowSup_five
  · rw [tape2_rank_eq hr]; exact omega_pow_omega_lt_narrowSup_five
  · rw [tape5_rank_eq hr]; exact omega_pow_omega_lt_narrowSup_five
  · rw [tape12_rank_eq hr]; exact omega_lt_narrowSup_five
  · rw [tape13_rank_eq hr]; exact omega_lt_narrowSup_five
  · rw [tape16_rank_eq hr]; exact omega_lt_narrowSup_five

/-! ### 5. Group C: Exact reductions and ordering among the remaining 12 tapes (9 limit tapes) -/

abbrev lim4  : Pat := U2 ++ [([0, 1, 2, 3, 5, 6], 3), ([0, 1, 2, 5, 6, 7], 3)]
abbrev lim7  : Pat := U2 ++ [([0, 1, 2, 4, 5, 6], 3), ([0, 1, 2, 3, 4, 5, 6, 7], 4), ([0, 1, 2, 6, 7, 8], 3)]
abbrev lim17 : Pat := U3 ++ [([0, 1, 2, 3, 5, 6], 3), ([0, 1, 2, 3, 5, 6, 7], 3), ([5, 7, 8], 1),
    ([0, 1, 2, 3, 8, 9], 3), ([0, 1, 2, 3, 8, 9, 10], 3), ([0, 1, 2, 3, 10, 11], 3),
    ([0, 1, 2, 10, 11, 12], 3)]
abbrev lim19 : Pat := U3 ++ [([0, 1, 2, 4, 5, 6], 3), ([0, 1, 2, 3, 4, 5, 6, 7], 4), ([0, 1, 2, 6, 7, 8], 3)]
abbrev lim23 : Pat := U3 ++ [([4, 5, 6], 1), ([0, 1, 2, 3, 6, 7], 3), ([0, 1, 2, 3, 7, 8], 3)]

/-- `#6`, `#8`, and `#4` all have the exact same rank as the 6-row limit tape `lim4`. -/
theorem tape6_iff_lim4 {α : O} : HasRankRaw tape6 α ↔ HasRankRaw lim4 α :=
  (call_iff (Q := U2 ++ [([0, 1, 2, 3, 5, 6], 3), ([0, 1, 2, 3, 5, 6, 7], 3), ([0, 1, 3, 5, 7, 8], 2)])
    (by decide) (by decide)).trans <|
  (del_iff (by decide)).trans <|
  (call_iff (Q := U2 ++ [([0, 1, 2, 3, 5, 6], 3), ([3, 5, 6, 7], 1)]) (by decide) (by decide)).trans <|
  call_iff (by decide) (by decide)

theorem tape8_iff_lim4 {α : O} : HasRankRaw tape8 α ↔ HasRankRaw lim4 α :=
  (call_iff (Q := tape6) (by decide) (by decide)).trans tape6_iff_lim4

theorem tape4_iff_lim4 {α : O} : HasRankRaw tape4 α ↔ HasRankRaw lim4 α :=
  (call_iff (Q := tape8) (by decide) (by decide)).trans tape8_iff_lim4

/-- `#17` and `#20` have the exact same rank as the 11-row limit tape `lim17`. -/
theorem tape17_iff_lim17 {α : O} : HasRankRaw tape17 α ↔ HasRankRaw lim17 α :=
  (call_iff (Q := U3 ++ [([0, 1, 2, 3, 5, 6], 3), ([0, 1, 2, 3, 5, 6, 7], 3), ([0, 1, 3, 5, 7, 8], 3)])
    (by decide) (by decide)).trans <|
  (call_iff (Q := U3 ++ [([0, 1, 2, 3, 5, 6], 3), ([0, 1, 2, 3, 5, 6, 7], 3), ([5, 7, 8], 1), ([5, 7, 8, 9], 1)])
    (by decide) (by decide)).trans <|
  (call_iff (Q := U3 ++ [([0, 1, 2, 3, 5, 6], 3), ([0, 1, 2, 3, 5, 6, 7], 3), ([5, 7, 8], 1), ([7, 8, 9], 1)])
    (by decide) (by decide)).trans <|
  (call_iff (Q := U3 ++ [([0, 1, 2, 3, 5, 6], 3), ([0, 1, 2, 3, 5, 6, 7], 3), ([5, 7, 8], 1), ([5, 8, 9], 1)])
    (by decide) (by decide)).trans <|
  (call_iff (Q := U3 ++ [([0, 1, 2, 3, 5, 6], 3), ([0, 1, 2, 3, 5, 6, 7], 3), ([5, 7, 8], 1),
      ([0, 1, 2, 3, 8, 9], 3), ([0, 1, 2, 3, 8, 9, 10], 3), ([8, 10, 11], 1)])
    (by decide) (by decide)).trans <|
  (call_iff (Q := U3 ++ [([0, 1, 2, 3, 5, 6], 3), ([0, 1, 2, 3, 5, 6, 7], 3), ([5, 7, 8], 1),
      ([0, 1, 2, 3, 8, 9], 3), ([0, 1, 2, 3, 8, 9, 10], 3), ([0, 1, 2, 3, 10, 11], 3),
      ([0, 1, 2, 3, 10, 11, 12], 3)])
    (by decide) (by decide)).trans <|
  (call_iff (Q := U3 ++ [([0, 1, 2, 3, 5, 6], 3), ([0, 1, 2, 3, 5, 6, 7], 3), ([5, 7, 8], 1),
      ([0, 1, 2, 3, 8, 9], 3), ([0, 1, 2, 3, 8, 9, 10], 3), ([0, 1, 2, 3, 10, 11], 3),
      ([3, 10, 11, 12], 1)])
    (by decide) (by decide)).trans <|
  call_iff (by decide) (by decide)

theorem tape20_iff_lim17 {α : O} : HasRankRaw tape20 α ↔ HasRankRaw lim17 α :=
  (call_iff (Q := tape17) (by decide) (by decide)).trans tape17_iff_lim17

/-- `#7` and `#19` reduce in 3 rule-5 steps to `lim7` and `lim19` (width-6 analogues of
`AboveStarts.top`). -/
theorem tape7_iff_lim7 {α : O} : HasRankRaw tape7 α ↔ HasRankRaw lim7 α :=
  (call_iff (Q := U2 ++ [([0, 1, 2, 4, 5, 6], 3), ([0, 1, 2, 3, 4, 5, 6, 7], 4),
      ([0, 1, 2, 3, 4, 5, 6, 7, 8], 4)]) (by decide) (by decide)).trans <|
  (call_iff (Q := U2 ++ [([0, 1, 2, 4, 5, 6], 3), ([0, 1, 2, 3, 4, 5, 6, 7], 4),
      ([4, 5, 6, 7, 8], 2)]) (by decide) (by decide)).trans <|
  call_iff (by decide) (by decide)

theorem tape19_iff_lim19 {α : O} : HasRankRaw tape19 α ↔ HasRankRaw lim19 α :=
  (call_iff (Q := U3 ++ [([0, 1, 2, 4, 5, 6], 3), ([0, 1, 2, 3, 4, 5, 6, 7], 4),
      ([0, 1, 2, 3, 4, 5, 6, 7, 8], 4)]) (by decide) (by decide)).trans <|
  (call_iff (Q := U3 ++ [([0, 1, 2, 4, 5, 6], 3), ([0, 1, 2, 3, 4, 5, 6, 7], 4),
      ([4, 5, 6, 7, 8], 2)]) (by decide) (by decide)).trans <|
  call_iff (by decide) (by decide)

theorem tape23_iff_lim23 {α : O} : HasRankRaw tape23 α ↔ HasRankRaw lim23 α :=
  (call_iff (Q := U3 ++ [([4, 5, 6], 1), ([4, 5, 6, 7], 1)]) (by decide) (by decide)).trans <|
  (call_iff (Q := U3 ++ [([4, 5, 6], 1), ([5, 6, 7], 1)]) (by decide) (by decide)).trans <|
  (call_iff (Q := U3 ++ [([4, 5, 6], 1), ([4, 6, 7], 1)]) (by decide) (by decide)).trans <|
  (call_iff (Q := U3 ++ [([4, 5, 6], 1), ([0, 1, 2, 3, 6, 7], 3), ([6, 7, 8], 1)])
    (by decide) (by decide)).trans <|
  call_iff (by decide) (by decide)

/-- Prefix monotonicity helper: any valid stable ranked tape has rank `≥` its `k`-row prefix (`2 ≤ k`). -/
private theorem prefix_rank_le {P : Pat} {α : O} (v : Valid P) (s : Stable P)
    (hr : HasRankRaw P α) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ P.length) :
    ∃ β ≤ α, HasRankRaw (P.take k) β :=
  rank_below_reaches hr (complete_prefix_reached v s ⟨α, hr⟩ hk2 hk)

/-- `tape10`'s `m = 0` call is `tape8`, so `rank(#4) = rank(#6) = rank(#8) ≤ rank(#10)`. -/
theorem tape10_ge_tape8 {α : O} (hr : HasRankRaw tape10 α) :
    ∃ β ≤ α, HasRankRaw tape8 β :=
  lim_call_rank_le (by decide) 0 (Q := tape8) (by decide) hr

/-- `tape10` is the 5-row prefix of `lim7`, so `rank(#10) ≤ rank(#7)`. -/
theorem tape7_ge_tape10 {α : O} (hr : HasRankRaw tape7 α) :
    ∃ β ≤ α, HasRankRaw tape10 β := by
  have hr' := tape7_iff_lim7.mp hr
  obtain ⟨β, hle, hβ⟩ := prefix_rank_le (valid_iff_syntax.mpr (by decide))
    (stable_of_local (by decide)) hr' (k := 5) (by decide) (by decide)
  have htake : lim7.take 5 = tape10 := by decide
  rw [htake] at hβ
  exact ⟨β, hle, hβ⟩

/-- `tape9` is the 5-row prefix of `lim4`, so `rank(#9) ≤ rank(#4) = rank(#6) = rank(#8)`. -/
theorem tape4_ge_tape9 {α : O} (hr : HasRankRaw tape4 α) :
    ∃ β ≤ α, HasRankRaw tape9 β := by
  have hr' := tape4_iff_lim4.mp hr
  obtain ⟨β, hle, hβ⟩ := prefix_rank_le (valid_iff_syntax.mpr (by decide))
    (stable_of_local (by decide)) hr' (k := 5) (by decide) (by decide)
  have htake : lim4.take 5 = tape9 := by decide
  rw [htake] at hβ
  exact ⟨β, hle, hβ⟩

/-- `tape22` (rank `ω ^ ω`) is the 5-row prefix of `lim19`, so `ω ^ ω ≤ rank(#19)`. -/
theorem tape19_ge_omega_pow_omega {α : O} (hr : HasRankRaw tape19 α) :
    ω ^ (ω : O) ≤ α := by
  have hr' := tape19_iff_lim19.mp hr
  obtain ⟨β, hle, hβ⟩ := prefix_rank_le (valid_iff_syntax.mpr (by decide))
    (stable_of_local (by decide)) hr' (k := 5) (by decide) (by decide)
  have htake : lim19.take 5 = tape22 := by decide
  rw [htake] at hβ
  exact hasRankRaw_unique hβ tape22_rank ▸ hle

/-- Every valid stable tape extending `U2` has rank `≥ ω ^ ω` (applies to `#3, #4, #6, #7, #8, #9, #10, #11`). -/
theorem groupC_u2_ge_omega_pow_omega :
    ∀ T ∈ [tape3, tape4, tape6, tape7, tape8, tape9, tape10, tape11],
      ∀ α, HasRankRaw T α → ω ^ (ω : O) ≤ α := by
  intro T hT α hr
  have hv : Valid T := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact valid_iff_syntax.mpr (by decide)
  have hs : Stable T := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact stable_of_local (by decide)
  have htake : T.take 4 = U2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hlen : 4 ≤ T.length := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨β, hle, hβ⟩ := prefix_rank_le hv hs hr (k := 4) (by decide) hlen
  rw [htake] at hβ
  exact hasRankRaw_unique hβ U2_rank ▸ hle

end LogicUnity.CrossRepo.GeminiRankWideSideFiveRows

#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.del_iff
#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.limit_le_narrowSup_five
#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.groupA_all_lt_narrowSup_five
#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tailAvoid234_rank_collapse
#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.groupB_all_lt_narrowSup_five
#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape4_iff_lim4
#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape17_iff_lim17
#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape7_iff_lim7
#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape19_iff_lim19
#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape23_iff_lim23
#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape10_ge_tape8
#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape7_ge_tape10
#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape4_ge_tape9
#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.tape19_ge_omega_pow_omega
#print axioms LogicUnity.CrossRepo.GeminiRankWideSideFiveRows.groupC_u2_ge_omega_pow_omega
