import LogicUnity.CrossRepo.ImageCoreCrossingClosureCases

/-!
# CLOSURE on I (`S = K`): Positive-Stage Classification of `stageOneI`, `stageJump`, and Exact `ReplyMatrix` Pinning

Self-contained against the repository (imports only `ImageCoreCrossingClosureCases`).
All theorems are unconditional in ZFC (holding in every `Reg Ω` well-order, with no normal
measure or large-cardinal hypothesis).

## Main results

1. **Positive-stage jump threshold `stageJump reg` of `S := stageOneI reg`:**
   - `stageJump reg` is the least `z` with `S ≤ posNext z`.
   - `stageJump_le`, `stageOneI_le_posNext_stageJump`, `posNext_lt_of_lt_stageJump`,
     `stageOneI_le_posNext_of_ge_stageJump`, `stageJump_eq_iff`.
   - `posCoreI_of_stageJump_eq`: `stageJump reg = S → PosCoreI S` (equivalently,
     `¬PosCoreI S → stageJump reg < S`).
   - `posNext_eq_of_posCoreI_ge_stageJump`: when `PosCoreI S`, every `z ∈ [stageJump reg, S]`
     satisfies `posNext z = S`, and no positive core lies in `[stageJump reg, S)`.

2. **Exact `posNext` pinning of `InteriorRequest` / `ReplyMatrix` / `InteriorObstruction`:**
   - `ReplyMatrix.posCoreI_stageOneI`: every `ReplyMatrix reg S ...` forces `PosCoreI S`.
   - `ReplyMatrix.stageOneI_le_posNext` and `ReplyMatrix.posNext_eq`: every `ReplyMatrix` cut
     `q < S` satisfies `posNext q = S` (and hence `stageJump reg ≤ q`).
   - `ReplyMatrix.not_posCoreI_between`: no positive core lies in `[q, S)` (in particular `¬PosCoreI q`).
   - `InteriorObstruction.stageJump_lt`: `InteriorObstruction reg → PosCoreI S ∧ stageJump reg < S`.
   - `InteriorObstruction.finite_posNext_tower`: if `InteriorObstruction reg` holds, then either
     `S = D` and `∃ n, positive reg n = S`, or `D < S` and there is a greatest positive core
     `c₀ < stageJump reg < S` with `∃ n, posNext^[n] (stepUp reg c₀) = S`.

3. **Unconditional `CutLimit` closure theorems:**
   - `CutLimit.eq_of_cut_posNext_lt`: `CutLimit S → (∀ q < S, Cut q → posNext q < S) → S = K`.
   - `CutLimit.eq_of_stageJump_eq`: `CutLimit S → stageJump reg = S → S = K`.
   - `CutLimit.eq_of_posCore_cofinal`: `CutLimit S → (∀ b < S, ∃ c, b < c ∧ c < S ∧ PosCoreI c) → S = K`.

4. **Non-core terminal stabilization and 3-class global classification of `S`:**
   - `noncore_terminal_stable`: for any countable non-core head `p`, `Fact (W ++ [q]) l ↔ Fact (W ++ [r]) l`
     for all `q, r ≥ posNext (posNext p)`.
   - `noncore_cofinal_loss_le_posNext_two`: any cofinal terminal loss at a countable non-core head `p`
     occurs at or below `posNext (posNext p)`.
   - `not_posCoreI_implies_lastObstruction`: `¬PosCoreI S → LastObstruction reg ∧ S < K ∧ ¬InteriorObstruction reg`.
   - `stageOneI_posStage_classification`: exhaustive 3-class split of `S` into
     Class I (`stageJump reg = S`), Class II (`PosCoreI S ∧ stageJump reg < S`), and
     Class III (`¬PosCoreI S`), with the exact closure/obstruction consequences in each class.
-/

namespace LogicUnity.CrossRepo.GeminiClosureIPosStages

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreEscapeBandAndSignedLimit ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t x y z : Ω} {W xs : List Ω} {l n : ℕ}
variable {Y B : ℕ → Ω}

local notation "O" => botI reg
local notation "D" => leastPosCoreI reg
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg

/-! ### 1. Positive-stage jump threshold `stageJump reg` of `S` -/

section StageJump

include reg

theorem Iio_stageOneI_countable : (Set.Iio S).Countable :=
  (next_spec reg (Iio_botI_countable reg)).2.2.1

theorem Iio_countable_of_le_stageOneI (hz : z ≤ S) : (Set.Iio z).Countable :=
  (Iio_stageOneI_countable reg).mono (fun _ hx => hx.trans_le hz)

theorem stageOneI_isLimit (hb : b < S) : ∃ y, b < y ∧ y < S := by
  have hc := cov_step reg b
  refine ⟨stepUp reg b, hc.1, ?_⟩
  exact (le_of_not_gt fun h => hc.2 hb h).lt_of_ne (fun e => stageOneI_not_covBy reg (e ▸ hc))

private theorem stageJump_nonempty : ({z : Ω | S ≤ posNext z}).Nonempty :=
  ⟨S, (posNext_spec reg (Iio_stageOneI_countable reg)).1⟩

/-- The least `z : Ω` such that `S ≤ posNext z`. -/
noncomputable def stageJump : Ω :=
  open Classical in
  WellFounded.min wellFounded_lt {z : Ω | S ≤ posNext z} (stageJump_nonempty reg)

theorem stageOneI_le_posNext_stageJump : S ≤ posNext (stageJump reg) := by
  unfold stageJump
  exact WellFounded.min_mem wellFounded_lt {z : Ω | S ≤ posNext z} (stageJump_nonempty reg)

theorem stageJump_le_of_le_posNext (h : S ≤ posNext z) : stageJump reg ≤ z := by
  unfold stageJump
  exact wellFounded_lt.min_le (s := {z : Ω | S ≤ posNext z}) h

theorem stageJump_le : stageJump reg ≤ S :=
  stageJump_le_of_le_posNext reg (posNext_spec reg (Iio_stageOneI_countable reg)).1

theorem posNext_lt_of_lt_stageJump (hz : z < stageJump reg) : posNext z < S := by
  by_contra h
  push Not at h
  exact hz.not_ge (stageJump_le_of_le_posNext reg h)

theorem stageOneI_le_posNext_of_ge_stageJump (hj : stageJump reg ≤ z) (hz : z ≤ S) :
    S ≤ posNext z :=
  (stageOneI_le_posNext_stageJump reg).trans
    (posNext_mono reg (Iio_countable_of_le_stageOneI reg hz) hj)

theorem stageJump_eq_iff : stageJump reg = S ↔ ∀ z < S, posNext z < S := by
  constructor
  · intro heq z hz
    exact posNext_lt_of_lt_stageJump reg (heq ▸ hz)
  · intro hall
    refine (stageJump_le reg).eq_of_not_lt fun hlt => ?_
    exact (hall (stageJump reg) hlt).not_ge (stageOneI_le_posNext_stageJump reg)

theorem stageJump_lt_iff : stageJump reg < S ↔ ∃ z < S, S ≤ posNext z := by
  constructor
  · intro hlt
    exact ⟨stageJump reg, hlt, stageOneI_le_posNext_stageJump reg⟩
  · rintro ⟨z, hzS, hSz⟩
    exact (stageJump_le_of_le_posNext reg hSz).trans_lt hzS

/-- If `∀ z < S, posNext z < S` (equivalently `stageJump reg = S`), then `PosCoreI S` holds. -/
theorem posCoreI_of_stageJump_eq (heq : stageJump reg = S) : PosCoreI S := by
  classical
  have hall : ∀ z < S, posNext z < S := (stageJump_eq_iff reg).mp heq
  intro F
  let L := insert O (F.filter (· < S))
  have hLne : L.Nonempty := Finset.insert_nonempty _ _
  have hLmax : L.max' hLne < S :=
    (Finset.mem_insert.mp (L.max'_mem hLne)).elim
      (fun e => e ▸ botI_lt_stageOneI reg)
      (fun hx => (Finset.mem_filter.mp hx).2)
  obtain ⟨b, hLb, hbS⟩ := stageOneI_isLimit reg hLmax
  have cb : (Set.Iio b).Countable := Iio_countable_of_le_stageOneI reg hbS.le
  obtain ⟨f, hf, hflt⟩ := (posNext_spec reg cb).2.1 F
  have hnb : posNext b < S := hall b hbS
  refine ⟨f, ⟨hf.1, fun x hx hxS => ?_, hf.2.2⟩, fun x hx => (hflt x hx).trans hnb⟩
  have hxL : x ∈ L := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, hxS⟩)
  exact hf.2.1 x hx ((Finset.le_max' L x hxL).trans_lt hLb)

theorem stageJump_lt_of_not_posCoreI (hnp : ¬PosCoreI S) : stageJump reg < S :=
  (stageJump_le reg).lt_of_ne fun heq => hnp (posCoreI_of_stageJump_eq reg heq)

theorem posNext_le_of_posCoreI (hpos : PosCoreI d) (cz : (Set.Iio z).Countable) (hzd : z ≤ d) :
    posNext z ≤ d :=
  (posNext_spec reg cz).2.2.1 d (posCovers_mono_left hzd hpos)

theorem posNext_eq_of_posCoreI_ge_stageJump (hpos : PosCoreI S)
    (hj : stageJump reg ≤ z) (hz : z ≤ S) : posNext z = S :=
  le_antisymm
    (posNext_le_of_posCoreI reg hpos (Iio_countable_of_le_stageOneI reg hz) hz)
    (stageOneI_le_posNext_of_ge_stageJump reg hj hz)

theorem not_posCoreI_of_stageJump_le_lt (hj : stageJump reg ≤ c) (hcS : c < S) :
    ¬PosCoreI c := by
  intro hc
  have hle : posNext c = c :=
    (posNext_eq_iff reg (Iio_countable_of_le_stageOneI reg hcS.le)).mpr hc
  have hge : S ≤ posNext c := stageOneI_le_posNext_of_ge_stageJump reg hj hcS.le
  exact hcS.not_ge (hge.trans_eq hle)

end StageJump

/-! ### 2. General supremum of positive cores and `posNext`-iterates -/

section PosCoreSup

include reg

omit reg in
/-- If `M` is a nonempty set of positive cores bounded above by `u` with `(Set.Iio u).Countable`,
then the least upper bound `c₀` of `M` is itself a positive core (`PosCoreI c₀`). -/
theorem exists_sup_posCoreI (M : Set Ω) (hne : M.Nonempty) (hM : ∀ c ∈ M, PosCoreI c)
    (hbdd : ∃ u, ∀ c ∈ M, c ≤ u) :
    ∃ c₀, PosCoreI c₀ ∧ (∀ c ∈ M, c ≤ c₀) ∧ (∀ u, (∀ c ∈ M, c ≤ u) → c₀ ≤ u) := by
  classical
  let U : Set Ω := {u | ∀ c ∈ M, c ≤ u}
  have hUne : U.Nonempty := hbdd
  let c₀ := WellFounded.min wellFounded_lt U hUne
  have hc₀_ub : ∀ c ∈ M, c ≤ c₀ := WellFounded.min_mem wellFounded_lt U hUne
  have hc₀_min : ∀ u, (∀ c ∈ M, c ≤ u) → c₀ ≤ u :=
    fun u hu => wellFounded_lt.min_le (s := U) hu
  have hc₀_pos : PosCoreI c₀ := by
    by_cases hmem : c₀ ∈ M
    · exact hM c₀ hmem
    · intro F
      let L := F.filter (· < c₀)
      rcases L.eq_empty_or_nonempty with hLe | hLne
      · obtain ⟨c, hcM⟩ := hne
        obtain ⟨f, hf, hflt⟩ := hM c hcM F
        have hcc₀ : c ≤ c₀ := hc₀_ub c hcM
        refine ⟨f, ⟨hf.1, fun x hx hxc₀ => ?_, hf.2.2⟩, fun x hx => (hflt x hx).trans_le hcc₀⟩
        have hxL : x ∈ L := Finset.mem_filter.mpr ⟨hx, hxc₀⟩
        rw [hLe] at hxL
        exact (Finset.notMem_empty x hxL).elim
      · have hmax_lt : L.max' hLne < c₀ := (Finset.mem_filter.mp (L.max'_mem hLne)).2
        have hnot_ub : ¬ ∀ c ∈ M, c ≤ L.max' hLne :=
          fun hub => (hc₀_min _ hub).not_gt hmax_lt
        push Not at hnot_ub
        obtain ⟨c, hcM, hltc⟩ := hnot_ub
        have hcc₀ : c ≤ c₀ := hc₀_ub c hcM
        obtain ⟨f, hf, hflt⟩ := hM c hcM F
        refine ⟨f, ⟨hf.1, fun x hx hxc₀ => ?_, hf.2.2⟩, fun x hx => (hflt x hx).trans_le hcc₀⟩
        have hxL : x ∈ L := Finset.mem_filter.mpr ⟨hx, hxc₀⟩
        exact hf.2.1 x hx ((Finset.le_max' L x hxL).trans_lt hltc)
  exact ⟨c₀, hc₀_pos, hc₀_ub, hc₀_min⟩

/-- The least upper bound of a bounded `posNext`-orbit `n ↦ posNext^[n] a` is a positive core. -/
theorem exists_sup_posNext_orbit (a u : Ω) (cu : (Set.Iio u).Countable)
    (hbdd : ∀ n, posNext^[n] a ≤ u) :
    ∃ w, PosCoreI w ∧ a ≤ w ∧ w ≤ u ∧ (∀ n, posNext^[n] a ≤ w) ∧
      ∀ v, (∀ n, posNext^[n] a ≤ v) → w ≤ v := by
  classical
  let U : Set Ω := {v | ∀ n, posNext^[n] a ≤ v}
  have hUne : U.Nonempty := ⟨u, hbdd⟩
  let w := WellFounded.min wellFounded_lt U hUne
  have hw_ub : ∀ n, posNext^[n] a ≤ w := WellFounded.min_mem wellFounded_lt U hUne
  have hw_min : ∀ v, (∀ n, posNext^[n] a ≤ v) → w ≤ v :=
    fun v hv => wellFounded_lt.min_le (s := U) hv
  have hwu : w ≤ u := hw_min u hbdd
  have hwa : a ≤ w := hw_ub 0
  have hw_pos : PosCoreI w := by
    by_cases hhit : ∃ n, posNext^[n] a = w
    · obtain ⟨n, hn⟩ := hhit
      have cw : (Set.Iio w).Countable := cu.mono (fun _ hx => hx.trans_le hwu)
      have hle : posNext w ≤ w := by
        calc posNext w = posNext (posNext^[n] a) := by rw [hn]
          _ = posNext^[n + 1] a := (Function.iterate_succ_apply' posNext n a).symm
          _ ≤ w := hw_ub (n + 1)
      exact (posNext_eq_iff reg cw).mp (le_antisymm hle (posNext_spec reg cw).1)
    · push Not at hhit
      intro F
      let L := F.filter (· < w)
      rcases L.eq_empty_or_nonempty with hLe | hLne
      · have ca : (Set.Iio a).Countable := cu.mono (fun _ hx => hx.trans_le (hwa.trans hwu))
        obtain ⟨f, hf, hflt⟩ := (posNext_spec reg ca).2.1 F
        have h1w : posNext a ≤ w := hw_ub 1
        refine ⟨f, ⟨hf.1, fun x hx hxw => ?_, hf.2.2⟩, fun x hx => (hflt x hx).trans_le h1w⟩
        have hxL : x ∈ L := Finset.mem_filter.mpr ⟨hx, hxw⟩
        rw [hLe] at hxL
        exact (Finset.notMem_empty x hxL).elim
      · have hmax_lt : L.max' hLne < w := (Finset.mem_filter.mp (L.max'_mem hLne)).2
        have hnot_ub : ¬ ∀ n, posNext^[n] a ≤ L.max' hLne :=
          fun hub => (hw_min _ hub).not_gt hmax_lt
        push Not at hnot_ub
        obtain ⟨n, hn⟩ := hnot_ub
        have cn : (Set.Iio (posNext^[n] a)).Countable :=
          cu.mono (fun _ hx => hx.trans_le (hbdd n))
        obtain ⟨f, hf, hflt⟩ := (posNext_spec reg cn).2.1 F
        have hsucc : posNext (posNext^[n] a) ≤ w := by
          rw [← Function.iterate_succ_apply' posNext n a]
          exact hw_ub (n + 1)
        refine ⟨f, ⟨hf.1, fun x hx hxw => ?_, hf.2.2⟩, fun x hx => (hflt x hx).trans_le hsucc⟩
        have hxL : x ∈ L := Finset.mem_filter.mpr ⟨hx, hxw⟩
        exact hf.2.1 x hx ((Finset.le_max' L x hxL).trans_lt hn)
  exact ⟨w, hw_pos, hwa, hwu, hw_ub, hw_min⟩

/-- When `PosCoreI S` and `stageJump reg < S`, `S` is reached in finitely many `posNext` steps:
either `S = D` and `∃ n, positive reg n = S`, or `D < S` and there is a greatest positive core
`c₀ < stageJump reg < S` with `∃ n, posNext^[n] (stepUp reg c₀) = S`. -/
theorem finite_posNext_tower_of_posCoreI_stageJump_lt (hpos : PosCoreI S)
    (hj : stageJump reg < S) :
    (S = D ∧ ∃ n, positive reg n = S) ∨
    (∃ c₀, D ≤ c₀ ∧ c₀ < stageJump reg ∧ PosCoreI c₀ ∧
      (∀ c < S, PosCoreI c → c ≤ c₀) ∧ ∃ n, posNext^[n] (stepUp reg c₀) = S) := by
  have hDS : D ≤ S := leastPosCoreI_le reg hpos
  rcases hDS.eq_or_lt with heq | hlt
  · left
    refine ⟨heq.symm, ?_⟩
    by_contra! hall
    have horbit_le : ∀ n, posNext^[n] O ≤ S := fun n =>
      (iterPosNext_le_leastPosCoreI reg n).trans heq.le
    have hlt_orbit : ∀ n, posNext^[n] O < S := fun n =>
      (horbit_le n).lt_of_ne (hall n)
    obtain ⟨w, hw_pos, _, hw_le_S, _, hw_min⟩ :=
      exists_sup_posNext_orbit reg O S (Iio_stageOneI_countable reg) horbit_le
    have hw_eq_S : w = S := le_antisymm hw_le_S (heq.symm.trans_le (leastPosCoreI_le reg hw_pos))
    have hnot_ub : ¬ ∀ n, posNext^[n] O ≤ stageJump reg :=
      fun hub => (hw_min _ hub).not_gt (hw_eq_S ▸ hj)
    push Not at hnot_ub
    obtain ⟨n, hn⟩ := hnot_ub
    have hS_le : S ≤ posNext (posNext^[n] O) :=
      stageOneI_le_posNext_of_ge_stageJump reg hn.le (horbit_le n)
    rw [← Function.iterate_succ_apply' posNext n O] at hS_le
    exact (hlt_orbit (n + 1)).not_ge hS_le
  · right
    let M : Set Ω := {c | c < S ∧ PosCoreI c}
    have hMne : M.Nonempty := ⟨D, hlt, leastPosCoreI_posCoreI reg⟩
    have hMbdd : ∃ u, ∀ c ∈ M, c ≤ u :=
      ⟨stageJump reg, fun c hc => le_of_not_gt fun hgt =>
        not_posCoreI_of_stageJump_le_lt reg hgt.le hc.1 hc.2⟩
    obtain ⟨c₀, hc₀_pos, hc₀_ub, hc₀_min⟩ :=
      exists_sup_posCoreI M hMne (fun _ hc => hc.2) hMbdd
    have hc₀_le_j : c₀ ≤ stageJump reg := hc₀_min (stageJump reg) (fun c hc =>
      le_of_not_gt fun hgt => not_posCoreI_of_stageJump_le_lt reg hgt.le hc.1 hc.2)
    have hc₀_lt_j : c₀ < stageJump reg := hc₀_le_j.lt_of_ne (fun e =>
      not_posCoreI_of_stageJump_le_lt reg le_rfl hj (e ▸ hc₀_pos))
    have hc₀_lt_S : c₀ < S := hc₀_lt_j.trans hj
    have hD_le_c₀ : D ≤ c₀ := hc₀_ub D ⟨hlt, leastPosCoreI_posCoreI reg⟩
    have hstep_lt_S : stepUp reg c₀ < S := by
      have hc := cov_step reg c₀
      exact (le_of_not_gt fun h => hc.2 hc₀_lt_S h).lt_of_ne
        (fun e => stageOneI_not_covBy reg (e ▸ hc))
    have horbit_le : ∀ n, posNext^[n] (stepUp reg c₀) ≤ S := by
      intro n
      induction n with
      | zero => exact hstep_lt_S.le
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact posNext_le_of_posCoreI reg hpos (Iio_countable_of_le_stageOneI reg ih) ih
    refine ⟨c₀, hD_le_c₀, hc₀_lt_j, hc₀_pos, fun c hcS hcpos => hc₀_ub c ⟨hcS, hcpos⟩, ?_⟩
    by_contra! hne
    have hlt_orbit : ∀ n, posNext^[n] (stepUp reg c₀) < S :=
      fun n => (horbit_le n).lt_of_ne (hne n)
    obtain ⟨w, hw_pos, hstep_le_w, hw_le_S, hw_ub, hw_min⟩ :=
      exists_sup_posNext_orbit reg (stepUp reg c₀) S (Iio_stageOneI_countable reg) horbit_le
    have hw_eq_S : w = S := hw_le_S.eq_of_not_lt fun hwS =>
      ((cov_step reg c₀).1.trans_le hstep_le_w).not_ge (hc₀_ub w ⟨hwS, hw_pos⟩)
    have hnot_ub : ¬ ∀ n, posNext^[n] (stepUp reg c₀) ≤ stageJump reg :=
      fun hub => (hw_min _ hub).not_gt (hw_eq_S ▸ hj)
    push Not at hnot_ub
    obtain ⟨n, hn⟩ := hnot_ub
    have hS_le : S ≤ posNext (posNext^[n] (stepUp reg c₀)) :=
      stageOneI_le_posNext_of_ge_stageJump reg hn.le (horbit_le n)
    rw [← Function.iterate_succ_apply' posNext n (stepUp reg c₀)] at hS_le
    exact (hlt_orbit (n + 1)).not_ge hS_le

end PosCoreSup

/-! ### 3. Exact `posNext` pinning of `InteriorRequest`, `ReplyMatrix`, and `InteriorObstruction` -/

section InteriorPinning

include reg

/-- If an `InteriorRequest` at `S` has no `BestReply`, then `S ≤ posNext q`. -/
theorem InteriorRequest.stageOneI_le_posNext (v : InteriorRequest reg S p xs l x q)
    (hno : ∀ a, ¬BestReply reg q S xs l x a) : S ≤ posNext q := by
  by_contra! hlt
  have cq : (Set.Iio q).Countable := Iio_countable_of_le_stageOneI reg v.room.le
  have hspec := posNext_spec reg cq
  have hcov_y : PosCovers q (posNext q) := hspec.2.1
  have hcov_S : PosCovers q S := posCovers_mono_right hlt.le hcov_y
  have hsafe : Safe p q := Cut.safe v.cut v.above
  have hfact_y : Fact (xs ++ [posNext q]) l := v.parent reg hspec.1 hlt
  have hfact_S : Fact (xs ++ [S]) l :=
    ImageCoreBlocks.change hcov_S hcov_y hsafe v.head (v.low reg) hfact_y
  exact v.top_fails reg hno hfact_S

/-- Every `ReplyMatrix` at `S` forces `CutLimit S` and `PosCoreI S`. -/
theorem ReplyMatrix.posCoreI_stageOneI (m : ReplyMatrix reg S p xs l x q b Y B) :
    PosCoreI S :=
  (m.test.cofinal.limit reg m.test.room).positive reg (signed_stage_cofinal reg)

/-- Every `ReplyMatrix` cut `q < S` jumps directly to `S` in one `posNext` step: `posNext q = S`. -/
theorem ReplyMatrix.posNext_eq (m : ReplyMatrix reg S p xs l x q b Y B) :
    posNext q = S :=
  le_antisymm
    (posNext_le_of_posCoreI reg (ReplyMatrix.posCoreI_stageOneI reg m)
      (Iio_countable_of_le_stageOneI reg m.test.room.le) m.test.room.le)
    (InteriorRequest.stageOneI_le_posNext reg m.test (m.no_best reg))

/-- Every `ReplyMatrix` cut `q < S` lies at or above `stageJump reg`. -/
theorem ReplyMatrix.stageJump_le (m : ReplyMatrix reg S p xs l x q b Y B) :
    stageJump reg ≤ q :=
  stageJump_le_of_le_posNext reg (ReplyMatrix.posNext_eq reg m).ge

/-- No positive core can lie in `[q, S)` for any `ReplyMatrix` cut `q < S` (in particular `¬PosCoreI q`). -/
theorem ReplyMatrix.not_posCoreI_between (m : ReplyMatrix reg S p xs l x q b Y B)
    (hqc : q ≤ c) (hcS : c < S) : ¬PosCoreI c :=
  not_posCoreI_of_stageJump_le_lt reg ((ReplyMatrix.stageJump_le reg m).trans hqc) hcS

theorem ReplyMatrix.not_posCoreI_cut (m : ReplyMatrix reg S p xs l x q b Y B) :
    ¬PosCoreI q :=
  ReplyMatrix.not_posCoreI_between reg m le_rfl m.test.room

/-- `InteriorObstruction reg` forces `PosCoreI S` and `stageJump reg < S`. -/
theorem InteriorObstruction.stageJump_lt (h : InteriorObstruction reg) :
    PosCoreI S ∧ stageJump reg < S := by
  obtain ⟨p, xs, l, x, q, b, Y, B, m⟩ := h
  exact ⟨ReplyMatrix.posCoreI_stageOneI reg m, (ReplyMatrix.stageJump_le reg m).trans_lt m.test.room⟩

/-- `InteriorObstruction reg` forces `S` to be reached in finitely many `posNext` steps from below. -/
theorem InteriorObstruction.finite_posNext_tower (h : InteriorObstruction reg) :
    (S = D ∧ ∃ n, positive reg n = S) ∨
    (∃ c₀, D ≤ c₀ ∧ c₀ < stageJump reg ∧ PosCoreI c₀ ∧
      (∀ c < S, PosCoreI c → c ≤ c₀) ∧ ∃ n, posNext^[n] (stepUp reg c₀) = S) := by
  obtain ⟨hpos, hj⟩ := InteriorObstruction.stageJump_lt reg h
  exact finite_posNext_tower_of_posCoreI_stageJump_lt reg hpos hj

/-- **Unconditional `CutLimit` closure from `posNext`-closure on cuts:**
if cuts are cofinal in `S` and every cut `q < S` satisfies `posNext q < S`, then `S = K`. -/
theorem CutLimit.eq_of_cut_posNext_lt (c : CutLimit S)
    (h : ∀ q < S, Cut q → posNext q < S) : S = K := by
  refine (stageOneI_le_leastCoreI reg).eq_of_not_lt fun hlt => ?_
  obtain ⟨p, xs, l, x, hmat⟩ := (c.matrix_iff reg).mp hlt
  obtain ⟨q, _, b, Y, B, m⟩ := hmat O (botI_lt_stageOneI reg)
  exact (h q m.test.room m.test.cut).ne (ReplyMatrix.posNext_eq reg m)

/-- If cuts are cofinal in `S` and `stageJump reg = S` (`∀ z < S, posNext z < S`), then `S = K`. -/
theorem CutLimit.eq_of_stageJump_eq (c : CutLimit S) (hj : stageJump reg = S) : S = K :=
  CutLimit.eq_of_cut_posNext_lt reg c (fun q hq _ => (stageJump_eq_iff reg).mp hj q hq)

/-- If cuts are cofinal in `S` and positive cores are cofinal in `S`, then `S = K`. -/
theorem CutLimit.eq_of_posCore_cofinal (c : CutLimit S)
    (hcof : ∀ b < S, ∃ c, b < c ∧ c < S ∧ PosCoreI c) : S = K := by
  apply CutLimit.eq_of_stageJump_eq reg c
  rw [stageJump_eq_iff]
  intro z hzS
  obtain ⟨d, hzd, hdS, hdpos⟩ := hcof z hzS
  exact (posNext_le_of_posCoreI reg hdpos
    (Iio_countable_of_le_stageOneI reg hzS.le) hzd.le).trans_lt hdS

end InteriorPinning

/-! ### 4. General non-core terminal stabilization and 3-class global classification of `S` -/

section GlobalClassification

include reg

/-- For any countable non-core head `p`, every row `W ++ [q]` with head `p` and `l + 1 ≤ W.length`
stabilizes uniformly from `posNext (posNext p)` onward. -/
theorem noncore_terminal_stable (cp : (Set.Iio p).Countable) (hnp : ¬PosCoreI p)
    (hd : W.head? = some p) (hlen : l + 1 ≤ W.length)
    (hq : posNext (posNext p) ≤ q) (hr : posNext (posNext p) ≤ r) :
    Fact (W ++ [q]) l ↔ Fact (W ++ [r]) l := by
  have hp_lt : p < posNext p :=
    (posNext_spec reg cp).1.lt_of_ne (fun e => hnp ((posNext_eq_iff reg cp).mp e.symm))
  have cnp : (Set.Iio (posNext p)).Countable := (posNext_spec reg cp).2.2.2
  have hcov_base : PosCovers (posNext p) (posNext (posNext p)) := (posNext_spec reg cnp).2.1
  have hcov_q : PosCovers (posNext p) q := posCovers_mono_right hq hcov_base
  have hcov_r : PosCovers (posNext p) r := posCovers_mono_right hr hcov_base
  have hsafe : Safe p (posNext p) := safe_next reg cp le_rfl hp_lt
  have hbound : ∀ {u : Ω}, Fact (W ++ [u]) l → ∀ x ∈ W, x < posNext p := by
    intro u hu
    obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.mp hd
    have hlen' : l + 1 < ((p :: w) ++ [u]).length := by simp at hlen ⊢; omega
    have hbelow := below_all reg cp hu hlen' le_rfl hp_lt
    simpa only [List.dropLast_concat] using hbelow
  exact ⟨fun hu => ImageCoreBlocks.change hcov_r hcov_q hsafe hd (hbound hu) hu,
         fun hu => ImageCoreBlocks.change hcov_q hcov_r hsafe hd (hbound hu) hu⟩

/-- Any cofinal terminal loss at a countable non-core head `p` occurs at or below `posNext (posNext p)`. -/
theorem noncore_cofinal_loss_le_posNext_two (cp : (Set.Iio p).Countable) (hnp : ¬PosCoreI p)
    (hd : W.head? = some p) (hlen : l + 1 ≤ W.length)
    (hfail : ¬Fact (W ++ [q]) l) (hcof : ∀ t < q, ∃ y, t < y ∧ y < q ∧ Fact (W ++ [y]) l) :
    q ≤ posNext (posNext p) := by
  by_contra! hlt
  obtain ⟨y, hy1, _, hyf⟩ := hcof (posNext (posNext p)) hlt
  exact hfail ((noncore_terminal_stable reg cp hnp hd hlen hy1.le hlt.le).mp hyf)

/-- In Class I (`stageJump reg = S`), every non-core head `p < S` has its terminal signs
stabilizing strictly below `S` (by `posNext (posNext p) < S`). -/
theorem classI_noncore_stabilizes_below (hj : stageJump reg = S) (hpS : p < S) (hnp : ¬PosCoreI p) :
    posNext (posNext p) < S ∧
    ∀ {W : List Ω} {l : ℕ} {q r : Ω}, W.head? = some p → l + 1 ≤ W.length →
      posNext (posNext p) ≤ q → posNext (posNext p) ≤ r →
      (Fact (W ++ [q]) l ↔ Fact (W ++ [r]) l) := by
  have hall := (stageJump_eq_iff reg).mp hj
  have h1 : posNext p < S := hall p hpS
  have h2 : posNext (posNext p) < S := hall (posNext p) h1
  exact ⟨h2, fun hd hlen hq hr =>
    noncore_terminal_stable reg (Iio_countable_of_le_stageOneI reg hpS.le) hnp hd hlen hq hr⟩

/-- If `¬PosCoreI S`, then `InteriorObstruction reg` is impossible, `S < K`, and `LastObstruction reg`
holds automatically. -/
theorem not_posCoreI_implies_lastObstruction (hnp : ¬PosCoreI S) :
    ¬InteriorObstruction reg ∧ S < K ∧ LastObstruction reg := by
  have hnoInt : ¬InteriorObstruction reg := fun h => hnp (InteriorObstruction.stageJump_lt reg h).1
  have hSK : S < K := (stageOneI_le_leastCoreI reg).lt_of_ne fun heq =>
    hnp (posCoreI_of_coreI (heq.symm ▸ (leastCoreI_spec reg).2.2.1))
  have hLast : LastObstruction reg :=
    ((signed_gap_exact reg).mp hSK).resolve_left hnoInt
  exact ⟨hnoInt, hSK, hLast⟩

/-- **Complete 3-class classification of `S = stageOneI reg` relative to positive parameter stages:**
- **Class I (`stageJump reg = S`)**: `PosCoreI S`, `¬InteriorObstruction reg`, `CutLimit S → S = K`,
  `S < K ↔ LastObstruction reg`, and every non-core `p < S` stabilizes strictly below `S`.
- **Class II (`PosCoreI S ∧ stageJump reg < S`)**: `posNext z = S` on `[stageJump reg, S]`,
  no positive core in `[stageJump reg, S)`, `S` is reached in finitely many `posNext` steps from below,
  and this is the unique class where `InteriorObstruction reg` can occur.
- **Class III (`¬PosCoreI S`)**: `stageJump reg < S`, `S < posNext S`, `¬CutLimit S`,
  `¬InteriorObstruction reg`, `S < K`, and `LastObstruction reg`. -/
theorem stageOneI_posStage_classification :
    (stageJump reg = S ∧ PosCoreI S ∧ ¬InteriorObstruction reg ∧
      (CutLimit S → S = K) ∧ (S < K ↔ LastObstruction reg) ∧
      ∀ p < S, ¬PosCoreI p → posNext (posNext p) < S) ∨
    (PosCoreI S ∧ stageJump reg < S ∧
      (∀ z, stageJump reg ≤ z → z ≤ S → posNext z = S) ∧
      (∀ c, stageJump reg ≤ c → c < S → ¬PosCoreI c) ∧
      ((S = D ∧ ∃ n, positive reg n = S) ∨
        ∃ c₀, D ≤ c₀ ∧ c₀ < stageJump reg ∧ PosCoreI c₀ ∧
          (∀ c < S, PosCoreI c → c ≤ c₀) ∧ ∃ n, posNext^[n] (stepUp reg c₀) = S)) ∨
    (¬PosCoreI S ∧ stageJump reg < S ∧ S < posNext S ∧ ¬CutLimit S ∧
      ¬InteriorObstruction reg ∧ S < K ∧ LastObstruction reg) := by
  by_cases hpos : PosCoreI S
  · rcases (stageJump_le reg).eq_or_lt with heq | hlt
    · left
      have hnoInt : ¬InteriorObstruction reg :=
        fun h => heq.not_lt (InteriorObstruction.stageJump_lt reg h).2
      refine ⟨heq, hpos, hnoInt, fun c => CutLimit.eq_of_stageJump_eq reg c heq, ?_, ?_⟩
      · exact (signed_gap_exact reg).trans (or_iff_right hnoInt)
      · intro p hpS hnp
        exact (classI_noncore_stabilizes_below reg heq hpS hnp).1
    · right; left
      exact ⟨hpos, hlt,
        fun z hj hz => posNext_eq_of_posCoreI_ge_stageJump reg hpos hj hz,
        fun c hj hcS => not_posCoreI_of_stageJump_le_lt reg hj hcS,
        finite_posNext_tower_of_posCoreI_stageJump_lt reg hpos hlt⟩
  · right; right
    have hj : stageJump reg < S := stageJump_lt_of_not_posCoreI reg hpos
    have hSlt : S < posNext S :=
      (posNext_spec reg (Iio_stageOneI_countable reg)).1.lt_of_ne
        (fun e => hpos ((posNext_eq_iff reg (Iio_stageOneI_countable reg)).mp e.symm))
    have hnoCut : ¬CutLimit S := fun c => hpos (c.positive reg (signed_stage_cofinal reg))
    obtain ⟨hnoInt, hSK, hLast⟩ := not_posCoreI_implies_lastObstruction reg hpos
    exact ⟨hpos, hj, hSlt, hnoCut, hnoInt, hSK, hLast⟩

end GlobalClassification

#print axioms stageOneI_le_posNext_stageJump
#print axioms stageJump_le
#print axioms stageJump_eq_iff
#print axioms posCoreI_of_stageJump_eq
#print axioms posNext_eq_of_posCoreI_ge_stageJump
#print axioms not_posCoreI_of_stageJump_le_lt
#print axioms exists_sup_posCoreI
#print axioms exists_sup_posNext_orbit
#print axioms finite_posNext_tower_of_posCoreI_stageJump_lt
#print axioms InteriorRequest.stageOneI_le_posNext
#print axioms ReplyMatrix.posCoreI_stageOneI
#print axioms ReplyMatrix.posNext_eq
#print axioms ReplyMatrix.stageJump_le
#print axioms ReplyMatrix.not_posCoreI_between
#print axioms InteriorObstruction.stageJump_lt
#print axioms InteriorObstruction.finite_posNext_tower
#print axioms CutLimit.eq_of_cut_posNext_lt
#print axioms CutLimit.eq_of_stageJump_eq
#print axioms CutLimit.eq_of_posCore_cofinal
#print axioms noncore_terminal_stable
#print axioms noncore_cofinal_loss_le_posNext_two
#print axioms classI_noncore_stabilizes_below
#print axioms not_posCoreI_implies_lastObstruction
#print axioms stageOneI_posStage_classification

end LogicUnity.CrossRepo.GeminiClosureIPosStages
