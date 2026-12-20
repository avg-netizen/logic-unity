import LogicUnity.CrossRepo.ImageCoreHighLossCompression

/-!
# Exact reach cut `reachBound`, jump threshold `jumpThreshold`, sharp escape barrier, and `Screen`-splice characterization of `HighLoss`

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side) directly
after `ImageCoreHighLossCompression`.

All results are unconditional in ZFC (holding in every `Reg Ω` well-order, with no normal
measure or large-cardinal hypothesis).

## Main results

1. **Limit structure of `D` and the exact reach cut `reachBound reg p` (`R(p)`):**
   - `leastPosCoreI_isLimit`: `D := leastPosCoreI reg` is a limit ordinal (`∀ b < D, ∃ y, b < y ∧ y < D`).
   - `not_reach_posNext`: for every `p < D`, `¬ Reach p (posNext p)`.
   - `reachBound reg p` is the least `q ≥ p` with `¬ Reach p q`. For every `p < D`:
     `p < reachBound reg p ≤ posNext p`, `reachBound reg p < D`, `Safe p (reachBound reg p)`,
     `∀ q, p ≤ q → q < reachBound reg p → Reach p q`, and `∀ c, reachBound reg p ≤ c → ¬ Reach p c`.
   - `reachBound_le_of_blocks` and `reachBound_lt_of_blocks_limit`: `Blocks a` bounds `reachBound reg p ≤ a`
     (and strictly `< a` when `a` is a limit).
   - `reply_mem_lt_reachBound`: every reply entry `z ∈ ys` to any suitable request starting at `p < D`
     satisfies `z < reachBound reg p` (sharpening `reply_mem_lt_posNext`).

2. **Exact stabilization criterion and the least jump threshold `jumpThreshold reg` (`J`):**
   - `exists_posNext_eq_D_iff_stabilizes`: `(∃ q < D, posNext q = D) ↔ (∃ n, positive reg n = D)`.
   - `forall_posNext_lt_D_iff_proper_limit`: `(∀ q < D, posNext q < D) ↔ (∀ n, positive reg n < D)`.
   - `jumpThreshold reg` is the least `q` with `posNext q = D`. It satisfies `jumpThreshold reg ≤ D`,
     `posNext (jumpThreshold reg) = D`, `∀ q < jumpThreshold reg, posNext q < D`,
     `∀ q, jumpThreshold reg ≤ q → q ≤ D → posNext q = D`,
     `jumpThreshold reg < D ↔ ∃ n, positive reg n = D`, and
     `jumpThreshold reg = D ↔ ∀ n, positive reg n < D`.
   - `jumpThreshold_between_positive`: on the stabilizing branch with least `n₀ ≥ 1`,
     `jumpThreshold reg ≤ positive reg (n₀ - 1) < D`, `2 ≤ n₀ → positive reg (n₀ - 2) < jumpThreshold reg`,
     and `n₀ = 1 ↔ jumpThreshold reg = botI reg`.

3. **Sharp `reachBound`/`jumpThreshold` escape barrier:**
   - `closedHead_of_not_reach_posNext_lt`: `p ≤ q → q < D → ¬ Reach p q → posNext q < D → ClosedHead D p`.
   - `closedHead_of_posNext_reachBound_lt`: `p < D → posNext (reachBound reg p) < D → ClosedHead D p`.
   - `escapeAt_reachBound_ge_jumpThreshold`: `EscapeAt D p → jumpThreshold reg ≤ reachBound reg p ∧ posNext (reachBound reg p) = D ∧ jumpThreshold reg ≤ posNext p`.
   - `escapeAt_reach_lt_jumpThreshold`: `EscapeAt D p → ∀ q, p ≤ q → q < jumpThreshold reg → Reach p q`.
   - `not_escapeAt_of_blocks_limit_jumpThreshold`: if `Blocks (jumpThreshold reg)` and `jumpThreshold reg`
     is a limit, then `∀ p < jumpThreshold reg, ¬ EscapeAt D p`.
   - `escapeAt_jumpThreshold_dichotomy`: exact split between `J ≤ p` (`posNext p = D`) and
     `p < J ≤ reachBound reg p ≤ posNext p < D` with `∀ q ∈ [p, J), Reach p q`.

4. **Exact `Screen`-splice characterization of `HighLoss` and pointwise `InClass` duality:**
   - `posCopy_splice_of_screen`, `not_highLoss_of_posTerminal_copy`, `posTerminal_copy_of_not_highLoss`.
   - `not_highLoss_iff_posTerminal_copy_screen` & `highLoss_iff_no_posTerminal_copy_screen`:
     exact equivalence for arbitrary finite `F < D` with `Screen F b` and `b ∈ F`.
   - `posTerminal_sub_invariant_reach`: the positive terminal-type condition is invariant along `Reach` intervals above `b`.
   - `inClass_pointwise_of_not_highLoss`: pointwise `InClass` duality for a fixed `F < D` with no escaping heads.
   - `highLoss_compress_below_jumpThreshold`: `HighLoss` low-parameter compression at any `Blocks a` with `a < jumpThreshold reg`.
-/

namespace LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreSignedRestart
open ImageCoreEscapeBandAndSignedLimit ImageCoreHighLossCompression

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}

local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg
local notation "D" => leastPosCoreI reg

/-! ### 1. Limit structure of `D` and the exact reach cut `reachBound reg p` -/

section ReachCut

include reg

/-- `D := leastPosCoreI reg` is a limit ordinal: every point strictly below `D` has a strictly
larger point still strictly below `D`. -/
theorem leastPosCoreI_isLimit (hb : b < D) : ∃ y, b < y ∧ y < D := by
  classical
  obtain ⟨f, hf, hflt⟩ := leastPosCoreI_posCoreI reg ({b, D} : Finset Ω)
  have hb_mem : b ∈ ({b, D} : Finset Ω) := by simp
  have hD_mem : D ∈ ({b, D} : Finset Ω) := by simp
  have hfb : f b = b := hf.2.1 b hb_mem hb
  have hlt : b < f D := hfb ▸ hf.1 b hb_mem D hD_mem hb
  exact ⟨f D, hlt, hflt D hD_mem⟩

/-- No point `p < D` can reach `posNext p`. -/
theorem not_reach_posNext (hp : p < D) : ¬ Reach p (posNext p) := by
  classical
  intro hr
  have cp : (Set.Iio p).Countable :=
    (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans hp)
  have hpc : PosCoreI p := by
    intro H
    obtain ⟨f, hf, hflt⟩ := (posNext_spec reg cp).2.1 H
    have himg : ∀ z ∈ H.image f, z < posNext p := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact hflt x hx
    obtain ⟨g, hg, hglt⟩ := hr.2 (H.image f) himg
    have hmem : ∀ x ∈ H, f x ∈ H.image f := fun x hx => Finset.mem_image_of_mem f hx
    exact ⟨g ∘ f, posCopy_comp le_rfl hf hmem hg, fun x hx => hglt (f x) (hmem x hx)⟩
  exact hp.not_ge (leastPosCoreI_le reg hpc)

/-- The exact reach cut of `p`: the least `q ≥ p` with `¬ Reach p q` (defined whenever such `q`
exists, in particular for every `p < D`). -/
noncomputable def reachBound (_reg : Reg Ω) (p : Ω) : Ω :=
  open Classical in
  if h : ({q : Ω | p ≤ q ∧ ¬ Reach p q}).Nonempty then
    WellFounded.min wellFounded_lt {q : Ω | p ≤ q ∧ ¬ Reach p q} h
  else p

private theorem reachBound_nonempty (hp : p < D) :
    ({q : Ω | p ≤ q ∧ ¬ Reach p q}).Nonempty :=
  ⟨D, hp.le, (least_blocks reg).stopped reg p hp⟩

theorem reachBound_mem (hp : p < D) :
    p ≤ reachBound reg p ∧ ¬ Reach p (reachBound reg p) := by
  have hne := reachBound_nonempty reg hp
  unfold reachBound
  rw [dif_pos hne]
  exact WellFounded.min_mem wellFounded_lt _ hne

theorem reachBound_le_of_not_reach (hp : p < D) (hpq : p ≤ q) (hnr : ¬ Reach p q) :
    reachBound reg p ≤ q := by
  have hne := reachBound_nonempty reg hp
  unfold reachBound
  rw [dif_pos hne]
  exact not_lt.mp (WellFounded.not_lt_min wellFounded_lt {q : Ω | p ≤ q ∧ ¬ Reach p q} ⟨hpq, hnr⟩)

theorem lt_reachBound (hp : p < D) : p < reachBound reg p := by
  have hm := reachBound_mem reg hp
  refine hm.1.lt_of_ne ?_
  intro heq
  exact hm.2 (heq ▸ ⟨le_rfl, Local.of_le le_rfl⟩)

theorem reachBound_lt_D (hp : p < D) : reachBound reg p < D := by
  obtain ⟨b, hbD, hpb, hstop⟩ := stop_bound hp ((least_blocks reg).stopped reg p hp)
  obtain ⟨y, hby, hyD⟩ := leastPosCoreI_isLimit reg hbD
  exact (reachBound_le_of_not_reach reg hp (hpb.trans hby.le) (hstop y hby)).trans_lt hyD

theorem reachBound_le_posNext (hp : p < D) : reachBound reg p ≤ posNext p :=
  reachBound_le_of_not_reach reg hp (lt_posNext_of_lt_D reg hp).le (not_reach_posNext reg hp)

theorem reach_of_lt_reachBound (hp : p < D) (hpq : p ≤ q) (hq : q < reachBound reg p) :
    Reach p q := by
  by_contra hnr
  exact hq.not_ge (reachBound_le_of_not_reach reg hp hpq hnr)

theorem not_reach_of_reachBound_le (hp : p < D) (hrc : reachBound reg p ≤ c) :
    ¬ Reach p c := by
  intro hrc'
  exact (reachBound_mem reg hp).2 (hrc'.trim (reachBound_mem reg hp).1 hrc)

theorem safe_reachBound (hp : p < D) : Safe p (reachBound reg p) :=
  safe_of_stop (reachBound_mem reg hp).1 (reachBound_mem reg hp).2

theorem reachBound_le_of_blocks (hp : p < D) (hb : Blocks a) (hpa : p < a) :
    reachBound reg p ≤ a :=
  reachBound_le_of_not_reach reg hp hpa.le (hb.stopped reg p hpa)

theorem reachBound_lt_of_blocks_limit (hp : p < D) (hb : Blocks a)
    (hlim : ∀ r < a, ∃ y, r < y ∧ y < a) (hpa : p < a) :
    reachBound reg p < a := by
  obtain ⟨r, hra, hpr, hstop⟩ := stop_bound hpa (hb.stopped reg p hpa)
  obtain ⟨y, hry, hya⟩ := hlim r hra
  exact (reachBound_le_of_not_reach reg hp (hpr.trans hry.le) (hstop y hry)).trans_lt hya

/-- Sharp reply-entry bound: every entry `z ∈ ys` of any reply to any suitable request starting at
`p < D` satisfies `z < reachBound reg p` (sharpening `reply_mem_lt_posNext`). -/
theorem reply_mem_lt_reachBound (hp : p < D) (hhead : xs.head? = some p)
    (hs : Suitable (xs ++ [d]) l) (hrep : Reply c xs l us ys) (hz : z ∈ ys) :
    z < reachBound reg p := by
  by_contra hge
  exact not_reach_of_reachBound_le reg hp (not_lt.mp hge) (reply_reach hhead hs hrep hz)

end ReachCut

/-! ### 2. Exact stabilization criterion and the least jump threshold `jumpThreshold reg` -/

section JumpThreshold

include reg

/-- Exact equivalence between stabilization of the `positive reg n` sequence and existence of
a point `q < D` with `posNext q = D`. -/
theorem exists_posNext_eq_D_iff_stabilizes :
    (∃ q < D, posNext q = D) ↔ (∃ n, positive reg n = D) := by
  constructor
  · rintro ⟨q, hqD, hqnext⟩
    by_contra hno
    push Not at hno
    obtain ⟨n, hqn⟩ := cofinal reg hqD
    have hle : posNext q ≤ positive reg (n + 1) := by
      rw [positive_succ]
      exact posNext_mono reg (positive_countable reg n) hqn.le
    have hlt : positive reg (n + 1) < D :=
      ((positive_isLUB reg).1 (Set.mem_range_self (n + 1))).lt_of_ne (hno (n + 1))
    exact hlt.not_ge (hqnext ▸ hle)
  · intro hstab
    obtain ⟨n₀, _, _, _, _, hprev_lt, hprev_next, _⟩ := stabilize_least_stage reg hstab
    exact ⟨positive reg (n₀ - 1), hprev_lt, hprev_next⟩

/-- Contrapositive: the proper-limit branch is equivalent to `posNext` mapping `Iio D` into `Iio D`. -/
theorem forall_posNext_lt_D_iff_proper_limit :
    (∀ q < D, posNext q < D) ↔ (∀ n, positive reg n < D) := by
  constructor
  · intro hall n
    have hne : positive reg n ≠ D := by
      intro heq
      obtain ⟨q, hqD, hqnext⟩ := (exists_posNext_eq_D_iff_stabilizes reg).mpr ⟨n, heq⟩
      exact (hall q hqD).ne hqnext
    exact ((positive_isLUB reg).1 (Set.mem_range_self n)).lt_of_ne hne
  · intro hlim q hqD
    have hne : posNext q ≠ D := by
      intro heq
      obtain ⟨n, hn⟩ := (exists_posNext_eq_D_iff_stabilizes reg).mp ⟨q, hqD, heq⟩
      exact (hlim n).ne hn
    exact (posNext_le_leastPosCoreI reg hqD.le).lt_of_ne hne

private theorem posNext_D_eq_D : posNext D = D :=
  (posNext_eq_iff reg (Iio_leastPosCoreI_countable reg)).mpr (leastPosCoreI_posCoreI reg)

/-- The least jump threshold `J := min {q | posNext q = D}`.
Equals `D` on the proper-limit branch, and lies strictly below `D` on the stabilizing branch. -/
noncomputable def jumpThreshold : Ω :=
  WellFounded.min wellFounded_lt {q : Ω | posNext q = D} ⟨D, posNext_D_eq_D reg⟩

theorem posNext_jumpThreshold : posNext (jumpThreshold reg) = D :=
  WellFounded.min_mem wellFounded_lt {q : Ω | posNext q = D} ⟨D, posNext_D_eq_D reg⟩

theorem jumpThreshold_le_of_posNext_eq (hq : posNext q = D) : jumpThreshold reg ≤ q :=
  not_lt.mp (WellFounded.not_lt_min wellFounded_lt {q : Ω | posNext q = D} hq)

theorem jumpThreshold_le_D : jumpThreshold reg ≤ D :=
  jumpThreshold_le_of_posNext_eq reg (posNext_D_eq_D reg)

theorem posNext_lt_D_of_lt_jumpThreshold (hq : q < jumpThreshold reg) : posNext q < D := by
  have hqD : q < D := hq.trans_le (jumpThreshold_le_D reg)
  refine (posNext_le_leastPosCoreI reg hqD.le).lt_of_ne ?_
  intro heq
  exact hq.not_ge (jumpThreshold_le_of_posNext_eq reg heq)

theorem posNext_eq_D_of_jumpThreshold_le (hJq : jumpThreshold reg ≤ q) (hqD : q ≤ D) :
    posNext q = D := by
  have cq : (Set.Iio q).Countable :=
    (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans_le hqD)
  exact le_antisymm (posNext_le_leastPosCoreI reg hqD)
    ((posNext_jumpThreshold reg) ▸ posNext_mono reg cq hJq)

theorem jumpThreshold_lt_D_iff_stabilizes :
    jumpThreshold reg < D ↔ (∃ n, positive reg n = D) := by
  rw [← exists_posNext_eq_D_iff_stabilizes reg]
  constructor
  · intro hlt
    exact ⟨jumpThreshold reg, hlt, posNext_jumpThreshold reg⟩
  · rintro ⟨q, hqD, hqnext⟩
    exact (jumpThreshold_le_of_posNext_eq reg hqnext).trans_lt hqD

theorem jumpThreshold_eq_D_iff_proper_limit :
    jumpThreshold reg = D ↔ (∀ n, positive reg n < D) := by
  constructor
  · intro heq n
    have hlt : ¬ (∃ m, positive reg m = D) := by
      rw [← jumpThreshold_lt_D_iff_stabilizes reg, heq]
      exact lt_irrefl D
    exact ((positive_isLUB reg).1 (Set.mem_range_self n)).lt_of_ne (fun h => hlt ⟨n, h⟩)
  · intro hlim
    refine (jumpThreshold_le_D reg).eq_or_lt.resolve_right ?_
    intro hlt
    obtain ⟨n, hn⟩ := (jumpThreshold_lt_D_iff_stabilizes reg).mp hlt
    exact (hlim n).ne hn

/-- Placement of `jumpThreshold reg` relative to `positive reg (n₀ - 2)` and `positive reg (n₀ - 1)`
on the stabilizing branch. -/
theorem jumpThreshold_between_positive (hstab : ∃ n, positive reg n = D) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ positive reg n₀ = D ∧
      (∀ k < n₀, positive reg k < D) ∧
      jumpThreshold reg ≤ positive reg (n₀ - 1) ∧
      positive reg (n₀ - 1) < D ∧
      (2 ≤ n₀ → positive reg (n₀ - 2) < jumpThreshold reg) ∧
      (n₀ = 1 ↔ jumpThreshold reg = botI reg) := by
  obtain ⟨n₀, hn₀_pos, hn₀_eq, hn₀_lt, _, hprev_lt, hprev_next, _⟩ :=
    stabilize_least_stage reg hstab
  refine ⟨n₀, hn₀_pos, hn₀_eq, hn₀_lt, jumpThreshold_le_of_posNext_eq reg hprev_next,
    hprev_lt, ?_, ?_⟩
  · intro h2
    have hadd : n₀ - 2 + 1 = n₀ - 1 := by omega
    have hnext_lt : posNext (positive reg (n₀ - 2)) < D := by
      rw [← positive_succ, hadd]
      exact hprev_lt
    by_contra hge
    have hJle : jumpThreshold reg ≤ positive reg (n₀ - 2) := not_lt.mp hge
    have hltD : positive reg (n₀ - 2) < D := hn₀_lt (n₀ - 2) (by omega)
    exact hnext_lt.ne (posNext_eq_D_of_jumpThreshold_le reg hJle hltD.le)
  · constructor
    · intro h1
      have h0 : n₀ - 1 = 0 := by omega
      have hJle : jumpThreshold reg ≤ botI reg := by
        have := jumpThreshold_le_of_posNext_eq reg hprev_next
        rwa [h0] at this
      exact le_antisymm hJle (botI_le reg _)
    · intro hJbot
      have hP : positive reg 1 = D := by
        rw [positive_succ]
        change posNext (botI reg) = D
        rw [← hJbot]
        exact posNext_jumpThreshold reg
      by_contra hne1
      have h1lt : 1 < n₀ := by omega
      exact (hn₀_lt 1 h1lt).ne hP

end JumpThreshold

/-! ### 3. Sharp `reachBound`/`jumpThreshold` escape barrier -/

section SharpEscapeBarrier

include reg

/-- If `p ≤ q < D`, `¬ Reach p q`, and `posNext q < D`, then `ClosedHead D p`. -/
theorem closedHead_of_not_reach_posNext_lt (hpq : p ≤ q) (hqD : q < D)
    (hnr : ¬ Reach p q) (hnext : posNext q < D) : ClosedHead D p := by
  intro xs l hhead hr
  by_cases hs : Suitable (xs ++ [D]) l
  · have cq : (Set.Iio q).Countable :=
      (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans hqD)
    have hsafe : Safe p q := safe_of_stop hpq hnr
    obtain ⟨y, _, hny, hfact⟩ := hr.above hnext
    have hsy : Suitable (xs ++ [y]) l := ⟨by simpa using hs.1, hs.2⟩
    have hxs_lt : ∀ x ∈ xs, x < q := hsafe hhead hfact hsy
    have hcov : PosCovers q (posNext q) := (posNext_spec reg cq).2.1
    exact change (posCovers_mono_right hnext.le hcov) (posCovers_mono_right hny.le hcov)
      hsafe hhead hxs_lt hfact
  · exact hr.nonsuitable hs

/-- If `p < D` and `posNext (reachBound reg p) < D`, then `ClosedHead D p` (and `¬ EscapeAt D p`). -/
theorem closedHead_of_posNext_reachBound_lt (hp : p < D)
    (hnext : posNext (reachBound reg p) < D) : ClosedHead D p :=
  closedHead_of_not_reach_posNext_lt reg (reachBound_mem reg hp).1 (reachBound_lt_D reg hp)
    (reachBound_mem reg hp).2 hnext

theorem not_escapeAt_of_posNext_reachBound_lt (hp : p < D)
    (hnext : posNext (reachBound reg p) < D) : ¬ EscapeAt D p := by
  rw [escape_iff (leastPosCoreI_posCoreI reg) hp]
  exact not_not.mpr (closedHead_of_posNext_reachBound_lt reg hp hnext)

/-- **Sharp escape barrier:** every escaping head `p < D` has `reachBound reg p ≥ jumpThreshold reg`,
`posNext (reachBound reg p) = D`, and `jumpThreshold reg ≤ posNext p`. -/
theorem escapeAt_reachBound_ge_jumpThreshold (hp : p < D) (hesc : EscapeAt D p) :
    jumpThreshold reg ≤ reachBound reg p ∧
      posNext (reachBound reg p) = D ∧
      jumpThreshold reg ≤ posNext p := by
  have hnext_eq : posNext (reachBound reg p) = D := by
    refine (posNext_le_leastPosCoreI reg (reachBound_lt_D reg hp).le).eq_or_lt.resolve_right ?_
    intro hlt
    exact not_escapeAt_of_posNext_reachBound_lt reg hp hlt hesc
  have hJle : jumpThreshold reg ≤ reachBound reg p :=
    jumpThreshold_le_of_posNext_eq reg hnext_eq
  exact ⟨hJle, hnext_eq, hJle.trans (reachBound_le_posNext reg hp)⟩

/-- Every escaping head `p < D` reaches EVERY point `q` in `[p, jumpThreshold reg)`. -/
theorem escapeAt_reach_lt_jumpThreshold (hp : p < D) (hesc : EscapeAt D p)
    (hpq : p ≤ q) (hqJ : q < jumpThreshold reg) : Reach p q :=
  reach_of_lt_reachBound reg hp hpq (hqJ.trans_le (escapeAt_reachBound_ge_jumpThreshold reg hp hesc).1)

/-- If `Blocks (jumpThreshold reg)` holds and `jumpThreshold reg` is a limit ordinal, then NO
point strictly below `jumpThreshold reg` can be an escaping head. -/
theorem not_escapeAt_of_blocks_limit_jumpThreshold (hb : Blocks (jumpThreshold reg))
    (hlim : ∀ r < jumpThreshold reg, ∃ y, r < y ∧ y < jumpThreshold reg)
    (hpJ : p < jumpThreshold reg) : ¬ EscapeAt D p := by
  intro hesc
  have hpD : p < D := hpJ.trans_le (jumpThreshold_le_D reg)
  have hlt : reachBound reg p < jumpThreshold reg :=
    reachBound_lt_of_blocks_limit reg hpD hb hlim hpJ
  exact hlt.not_ge (escapeAt_reachBound_ge_jumpThreshold reg hpD hesc).1

/-- Exact dichotomy for an escaping head `p < D` relative to `jumpThreshold reg`:
either `J ≤ p` (with `posNext p = D`), or `p < J ≤ reachBound reg p ≤ posNext p < D` with
`∀ q ∈ [p, J), Reach p q`. -/
theorem escapeAt_jumpThreshold_dichotomy (hp : p < D) (hesc : EscapeAt D p) :
    (jumpThreshold reg ≤ p ∧ posNext p = D) ∨
      (p < jumpThreshold reg ∧ jumpThreshold reg ≤ reachBound reg p ∧
        reachBound reg p ≤ posNext p ∧ posNext p < D ∧
        ∀ q, p ≤ q → q < jumpThreshold reg → Reach p q) := by
  rcases le_or_gt (jumpThreshold reg) p with hle | hlt
  · exact .inl ⟨hle, posNext_eq_D_of_jumpThreshold_le reg hle hp.le⟩
  · refine .inr ⟨hlt, (escapeAt_reachBound_ge_jumpThreshold reg hp hesc).1,
      reachBound_le_posNext reg hp, posNext_lt_D_of_lt_jumpThreshold reg hlt,
      fun q hpq hqJ => escapeAt_reach_lt_jumpThreshold reg hp hesc hpq hqJ⟩

end SharpEscapeBarrier

/-! ### 4. Exact `Screen`-splice characterization of `HighLoss` and pointwise `InClass` duality -/

section ScreenSpliceHighLoss

include reg

/-- Positive-terminal splice: given `Screen F b` with `b < D`, any signed copy `g` of `G ⊆ Ici D`
into `(b, D)` preserving `TerminalType F D` forward (`TerminalType F D ≤ TerminalType F (g y)`)
splices with the identity on `F` to give a `PosCopy D (F ∪ G)` into `Iio D` with `¬ Adds G`. -/
theorem posCopy_splice_of_screen (hscr : Screen F b) (hbD : b < D)
    (hG : ∀ y ∈ G, D ≤ y) (hcopy : Copy (botI reg) G g)
    (hg : ∀ y ∈ G, b < g y ∧ g y < D)
    (hposT : ∀ y ∈ G, ∀ xs l, TerminalType F D xs l → TerminalType F (g y) xs l) :
    let φ : Ω → Ω := fun x => if x < D then x else g x
    PosCopy D (F ∪ G) φ ∧ (∀ x ∈ F ∪ G, φ x < D) ∧ ¬ Adds G φ := by
  classical
  intro φ
  have hlow : ∀ x ∈ F, x < D := fun x hx => (hscr x hx).1.trans_lt hbD
  have hφF : ∀ x ∈ F, φ x = x := fun x hx => if_pos (hlow x hx)
  have hφG : ∀ y ∈ G, φ y = g y := fun y hy => if_neg (hG y hy).not_gt
  have hmono : ∀ x ∈ F ∪ G, ∀ y ∈ F ∪ G, x < y → φ x < φ y := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxF | hxG <;>
      rcases Finset.mem_union.mp hy with hyF | hyG
    · rw [hφF x hxF, hφF y hyF]; exact hxy
    · rw [hφF x hxF, hφG y hyG]; exact (hscr x hxF).1.trans_lt (hg y hyG).1
    · exact ((hlow y hyF).trans_le (hG x hxG)).not_gt hxy |>.elim
    · rw [hφG x hxG, hφG y hyG]; exact hcopy.1 x hxG y hyG hxy
  have hfix : ∀ x ∈ F ∪ G, x < D → φ x = x := fun _ _ hxD => if_pos hxD
  have hfact : ∀ zs l, (∀ z ∈ zs, z ∈ F ∪ G) → Fact zs l → Fact (zs.map φ) l := by
    intro zs l hmem hf
    by_cases hallF : ∀ z ∈ zs, z < D
    · have hmap : zs.map φ = zs :=
        (List.map_congr_left (g := id) (fun z hz => if_pos (hallF z hz))).trans (List.map_id _)
      rwa [hmap]
    · by_cases hallG : ∀ z ∈ zs, z ∈ G
      · have hmap : zs.map φ = zs.map g :=
          List.map_congr_left (fun z hz => hφG z (hallG z hz))
        rw [hmap]
        exact (hcopy.2.2 zs l hallG).mp hf
      · rcases lt_or_ge zs.length (l + 2) with hlt | hge
        · have hsh : ShapedFacts.Shape (zs.map φ) l :=
            (shape_map_iff_of_strictMonoOn hmono hmem).mp (fact_shape hf)
          exact (fact_iff_shape_of_len_lt (by simpa using hlt)).mpr hsh
        · push Not at hallF hallG
          obtain ⟨x0, hx0_zs, hx0_notG⟩ := hallG
          have hx0_F : x0 ∈ F :=
            (Finset.mem_union.mp (hmem x0 hx0_zs)).resolve_right hx0_notG
          obtain ⟨i0, hi0, rfl⟩ := List.mem_iff_getElem.mp hx0_zs
          have h0_lt : zs[0]'(by omega) < D :=
            (low_of_at (fact_shape hf).1 hi0 (Nat.zero_le _) le_rfl).trans_lt (hlow _ hx0_F)
          have h0_F : zs[0]'(by omega) ∈ F :=
            (Finset.mem_union.mp (hmem _ (List.getElem_mem (by omega)))).resolve_right
              (fun h => h0_lt.not_ge (hG _ h))
          have hdl_le_b : ∀ x ∈ zs.dropLast, x ≤ b := hscr.proper hf hge h0_F
          have hdl_F : ∀ x ∈ zs.dropLast, x ∈ F := fun x hx =>
            (Finset.mem_union.mp (hmem x (List.mem_of_mem_dropLast hx))).resolve_right
              (fun hxG => ((hdl_le_b x hx).trans_lt hbD).not_ge (hG x hxG))
          have hne : zs ≠ [] := by intro he; simp [he] at hge
          obtain ⟨x1, hx1_zs, hx1_ge⟩ := hallF
          rw [← List.dropLast_append_getLast hne] at hx1_zs
          have hlast_ge : D ≤ zs.getLast hne := by
            rcases List.mem_append.mp hx1_zs with hdl | hsing
            · exact (((hdl_le_b x1 hdl).trans_lt hbD).not_ge hx1_ge).elim
            · exact hx1_ge.trans_eq (List.mem_singleton.mp hsing)
          have hlast_G : zs.getLast hne ∈ G :=
            (Finset.mem_union.mp (hmem _ (List.getLast_mem hne))).resolve_left
              (fun hF => hlast_ge.not_gt (hlow _ hF))
          have hdl_lt_D : ∀ x ∈ zs.dropLast, x < D := fun x hx => hlow x (hdl_F x hx)
          have hf_split : Fact (zs.dropLast ++ [zs.getLast hne]) l := by
            simpa [List.dropLast_append_getLast hne] using hf
          have hf_D : Fact (zs.dropLast ++ [D]) l :=
            (least_terminal reg hlast_ge hdl_lt_D).mp hf_split
          have hf_g : Fact (zs.dropLast ++ [g (zs.getLast hne)]) l :=
            (hposT (zs.getLast hne) hlast_G zs.dropLast l ⟨hdl_F, hf_D⟩).2
          have hdl_map : zs.dropLast.map φ = zs.dropLast :=
            (List.map_congr_left (g := id) (fun x hx => hφF x (hdl_F x hx))).trans (List.map_id _)
          rw [← List.dropLast_append_getLast hne, List.map_append, hdl_map, List.map_singleton,
            hφG _ hlast_G]
          exact hf_g
  refine ⟨⟨hmono, hfix, hfact⟩, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxF | hxG
    · rw [hφF x hxF]; exact hlow x hxF
    · rw [hφG x hxG]; exact (hg x hxG).2
  · rintro ⟨xs, l, hxsG, _, _, hnf, hf⟩
    have hmap : xs.map φ = xs.map g := List.map_congr_left (fun x hx => hφG x (hxsG x hx))
    rw [hmap] at hf
    exact hnf ((hcopy.2.2 xs l hxsG).mpr hf)

/-- Sufficient condition for `¬ HighLoss D F G` from a positive-terminal-preserving signed copy
of `G` above a screen `b` for `F`. -/
theorem not_highLoss_of_posTerminal_copy (hscr : Screen F b) (hbD : b < D)
    (hG : ∀ y ∈ G, D ≤ y) (hcopy : Copy (botI reg) G g)
    (hg : ∀ y ∈ G, b < g y ∧ g y < D)
    (hposT : ∀ y ∈ G, ∀ xs l, TerminalType F D xs l → TerminalType F (g y) xs l) :
    ¬ HighLoss D F G := by
  intro hloss
  obtain ⟨hpc, hflt, hna⟩ := posCopy_splice_of_screen reg hscr hbD hG hcopy hg hposT
  exact hna (hloss.2.2 _ hpc hflt)

/-- Necessary condition for `¬ HighLoss D F G`: there exists a signed copy `g` of `G` in `Iio D`
above every element of `F` and preserving `TerminalType F D` forward on every `y ∈ G`. -/
theorem posTerminal_copy_of_not_highLoss (hF : ∀ x ∈ F, x < D) (hG : ∀ y ∈ G, D ≤ y)
    (hnloss : ¬ HighLoss D F G) :
    ∃ g, Copy (botI reg) G g ∧
      ∀ y ∈ G, (∀ x ∈ F, x < g y) ∧ g y < D ∧
        ∀ xs l, TerminalType F D xs l → TerminalType F (g y) xs l := by
  have hm : ¬ ∀ f, PosCopy D (F ∪ G) f → (∀ x ∈ F ∪ G, f x < D) → Adds G f :=
    fun ha => hnloss ⟨hF, hG, ha⟩
  push Not at hm
  obtain ⟨g, hpc, hglt, hna⟩ := hm
  have hpcG : PosCopy D G g := ImageCorePosStageOne.posCopy_mono_subset hpc Finset.subset_union_right
  have hcopyD : Copy D G g := (no_add_iff hpcG).mp hna
  have hcopyBot : Copy (botI reg) G g :=
    ⟨hcopyD.1, fun x hx hxb => hcopyD.2.1 x hx (hxb.trans_le (botI_le reg D)), hcopyD.2.2⟩
  refine ⟨g, hcopyBot, fun y hy => ?_⟩
  refine ⟨fun x hx => ?_, hglt y (Finset.mem_union_right _ hy), fun xs l hT => ?_⟩
  · have hgx : g x = x := hpc.2.1 x (Finset.mem_union_left _ hx) (hF x hx)
    exact hgx ▸ hpc.1 x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy)
      ((hF x hx).trans_le (hG y hy))
  · refine ⟨hT.1, ?_⟩
    have hfy : Fact (xs ++ [y]) l :=
      (least_terminal reg (hG y hy) (fun x hx => hF x (hT.1 x hx))).mpr hT.2
    exact positive_type hF hpc Finset.subset_union_left (Finset.mem_union_right _ hy) xs l hT.1 hfy

/-- **Exact `Screen`-splice characterization of `¬ HighLoss D F G`** whenever `Screen F b`, `b < D`,
and `b ∈ F` (in particular for `insert b F`). -/
theorem not_highLoss_iff_posTerminal_copy_screen (hscr : Screen F b) (hbD : b < D)
    (hbF : b ∈ F) (hG : ∀ y ∈ G, D ≤ y) :
    ¬ HighLoss D F G ↔
      ∃ g, Copy (botI reg) G g ∧
        ∀ y ∈ G, b < g y ∧ g y < D ∧
          ∀ xs l, TerminalType F D xs l → TerminalType F (g y) xs l := by
  have hF : ∀ x ∈ F, x < D := fun x hx => (hscr x hx).1.trans_lt hbD
  constructor
  · intro hnloss
    obtain ⟨g, hcopy, hg⟩ := posTerminal_copy_of_not_highLoss reg hF hG hnloss
    exact ⟨g, hcopy, fun y hy => ⟨(hg y hy).1 b hbF, (hg y hy).2.1, (hg y hy).2.2⟩⟩
  · rintro ⟨g, hcopy, hg⟩
    exact not_highLoss_of_posTerminal_copy reg hscr hbD hG hcopy
      (fun y hy => ⟨(hg y hy).1, (hg y hy).2.1⟩) (fun y hy => (hg y hy).2.2)

/-- Contrapositive exact characterization of `HighLoss D F G` when `Screen F b`, `b < D`, and `b ∈ F`. -/
theorem highLoss_iff_no_posTerminal_copy_screen (hscr : Screen F b) (hbD : b < D)
    (hbF : b ∈ F) (hG : ∀ y ∈ G, D ≤ y) :
    HighLoss D F G ↔
      ∀ g, Copy (botI reg) G g → (∀ y ∈ G, b < g y ∧ g y < D) →
        ∃ y ∈ G, ∃ xs l, TerminalType F D xs l ∧ ¬ TerminalType F (g y) xs l := by
  rw [← not_iff_not, not_highLoss_iff_posTerminal_copy_screen reg hscr hbD hbF hG]
  push Not
  constructor
  · rintro ⟨g, hcopy, hg⟩
    exact ⟨g, hcopy, fun y hy => ⟨(hg y hy).1, (hg y hy).2.1⟩, fun y hy => (hg y hy).2.2⟩
  · rintro ⟨g, hcopy, hgb, hT⟩
    exact ⟨g, hcopy, fun y hy => ⟨(hgb y hy).1, (hgb y hy).2, hT y hy⟩⟩

/-- The positive terminal-type condition `TerminalType F D ≤ TerminalType F y` is invariant along
every `Reach` interval above a screen `b` for `F`. -/
theorem posTerminal_sub_invariant_reach (hscr : Screen F b) (hby₁ : b < y₁)
    (hreach : Reach y₁ y₂) :
    (∀ xs l, TerminalType F D xs l → TerminalType F y₁ xs l) ↔
      (∀ xs l, TerminalType F D xs l → TerminalType F y₂ xs l) := by
  have heq : TerminalType F y₂ = TerminalType F y₁ := hscr.interval hby₁ hreach
  rw [heq]

/-- **Pointwise `InClass` duality:** for a FIXED finite `F < D` with no escaping heads, `G ⊆ Ici D`,
and `b < D`, there is a single `r < D` (`b < r`) such that `¬ HighLoss D (insert r F) G` alone
yields a signed copy of `G` in `(b, D)` with exact `TerminalType F (g y) = TerminalType F D`. -/
theorem inClass_pointwise_of_not_highLoss (hF : ∀ x ∈ F, x < D) (hG : ∀ y ∈ G, D ≤ y)
    (hnoEsc : ∀ x ∈ F, ¬ EscapeAt D x) (hbD : b < D) :
    ∃ r < D, b < r ∧
      (¬ HighLoss D (insert r F) G →
        ∃ g, Copy (botI reg) G g ∧
          ∀ y ∈ G, b < g y ∧ g y < D ∧ TerminalType F (g y) = TerminalType F D) := by
  classical
  obtain ⟨b', hbb', hb'D⟩ := leastPosCoreI_isLimit reg hbD
  obtain ⟨r, hrD, hb'r, hw⟩ := no_escape_tail (leastPosCoreI_posCoreI reg) hb'D hF hnoEsc
  have hbr : b < r := hbb'.trans_le hb'r
  refine ⟨r, hrD, hbr, fun hnloss => ?_⟩
  have hL : ∀ x ∈ insert r F, x < D := fun x hx =>
    (Finset.mem_insert.mp hx).elim (fun h => h ▸ hrD) (hF x)
  obtain ⟨g, hcopy, hg⟩ := posTerminal_copy_of_not_highLoss reg hL hG hnloss
  refine ⟨g, hcopy, fun y hy => ?_⟩
  have hry : r < g y := (hg y hy).1 r (Finset.mem_insert_self r F)
  have hgyD : g y < D := (hg y hy).2.1
  refine ⟨hbr.trans hry, hgyD, ?_⟩
  funext xs l
  apply propext
  apply and_congr_right
  intro hxsF
  refine ⟨hw (g y) hry hgyD xs l hxsF, fun hD => ?_⟩
  have hxsL : ∀ x ∈ xs, x ∈ insert r F := fun x hx => Finset.mem_insert_of_mem (hxsF x hx)
  exact ((hg y hy).2.2 xs l ⟨hxsL, hD⟩).2

/-- `HighLoss` low-parameter compression at any `Blocks a` strictly below `jumpThreshold reg`. -/
theorem highLoss_compress_below_jumpThreshold (hb : Blocks a) (ca : (Set.Iio a).Countable)
    (haJ : a < jumpThreshold reg) (hloss : HighLoss D F G) :
    HighLoss D (insert (posNext a) (F.filter (a ≤ ·))) G :=
  highLoss_compress_low reg hb ca (posNext_lt_D_of_lt_jumpThreshold reg haJ) hloss

end ScreenSpliceHighLoss

end LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut

#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.leastPosCoreI_isLimit
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.not_reach_posNext
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.reachBound_mem
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.reachBound_le_of_not_reach
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.lt_reachBound
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.reachBound_lt_D
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.reachBound_le_posNext
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.reach_of_lt_reachBound
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.not_reach_of_reachBound_le
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.safe_reachBound
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.reachBound_le_of_blocks
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.reachBound_lt_of_blocks_limit
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.reply_mem_lt_reachBound
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.exists_posNext_eq_D_iff_stabilizes
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.forall_posNext_lt_D_iff_proper_limit
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.posNext_jumpThreshold
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.jumpThreshold_le_of_posNext_eq
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.jumpThreshold_le_D
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.posNext_lt_D_of_lt_jumpThreshold
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.posNext_eq_D_of_jumpThreshold_le
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.jumpThreshold_lt_D_iff_stabilizes
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.jumpThreshold_eq_D_iff_proper_limit
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.jumpThreshold_between_positive
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.closedHead_of_not_reach_posNext_lt
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.closedHead_of_posNext_reachBound_lt
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.not_escapeAt_of_posNext_reachBound_lt
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.escapeAt_reachBound_ge_jumpThreshold
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.escapeAt_reach_lt_jumpThreshold
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.not_escapeAt_of_blocks_limit_jumpThreshold
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.escapeAt_jumpThreshold_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.posCopy_splice_of_screen
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.not_highLoss_of_posTerminal_copy
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.posTerminal_copy_of_not_highLoss
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.not_highLoss_iff_posTerminal_copy_screen
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.highLoss_iff_no_posTerminal_copy_screen
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.posTerminal_sub_invariant_reach
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.inClass_pointwise_of_not_highLoss
#print axioms LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut.highLoss_compress_below_jumpThreshold
