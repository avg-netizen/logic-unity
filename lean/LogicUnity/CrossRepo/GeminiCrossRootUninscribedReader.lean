import LogicUnity.CrossRepo.RoadCrossRootTreeJoint
import LogicUnity.CrossRepo.RoadCrossRootWriteTape

/-!
# CROSS-ROOT: Raw-tape reader, gap-free compiler, canonical tapes, and joint translator clause for uninscribed steps of stage `k ≥ 1`

This module extends the CROSS-ROOT recursive class `TreeBase` / `TreeIn` / `WideZ` with
uninscribed stage-`k` (`k ≥ 1`) closing, open, and interior rows over `TreeBase` bases and mixed
words (`lifted epsStep k` top steps with lower absorbed `lifted epsStep i` and inscribed steps
`i < k`, plus `cap` / `inn` / `ptr` closed subwords and concatenation).

Main results (all Lean-checked, zero `sorry`, zero `native_decide`):
1. **Part 1 (`stageAfter`, `UDesc`, `cmpU`, `UDesc.unique`)**: Non-fixed avoidance in `Expr`/`Desc`,
   index extraction `idxU`/`idxDU`, exact rank laws `unins_rank_law` and `unins_rank_law_low`
   (with the `.low f` boundary `offset_stage_low_eq_zero`), canonical uniqueness `UDesc.unique`,
   and exact computable comparator `cmpU_spec`.
2. **Part 2 (`uninsNameC`, `nameUC`)**: Gap-free walk-name compiler using `writeC`/`writeCS`
   (no scan over tape codes) and `Gen.nameC` on `.base`, yielding unconditional `nameUC_total`
   for every `U.Ok` with no `Far` gap.
3. **Part 3 (`tapeU`, `tapeU_reads`, `tapeU_inj`)**: Direct recursive canonical tape for every
   `UDesc` via `tapeD` and `blkS (lifted epsStep k)`.
4. **Part 4 (`readU`, `UninsBase`, `cmpUT`, `canonU`)**: Bounded raw-tape reader `readU`
   extending `treeG` with uninscribed stage-`k` (`1 ≤ k ≤ S.length`) mixed words over `TreeBase`
   bases; soundness (`readU_sound`), completeness on `UninsBase` (`UninsBase.found`), exact
   comparison without names (`cmpUT_sound`, `cmpUT_settles`), and canonical tape equivalence
   (`canonU_sound`, `canonU_settles`, `canonU_iff`).
5. **Part 5 (`uninsC`, `allU`, `WideU`, `nameZU`, `uninsWitness_*`)**: Joint translator clause
   strictly enlarging `WideZ` (`nameZU_sound`, `nameZU_total`, `translator_restU`), witnessed by
   `uninsWitness k` for every `k ≥ 1`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some')
open scoped Ordinal

private abbrev O := Ordinal.{0}
private abbrev GDesc := LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Desc
local notation "εF" => (fun a : O => ε_ a)

set_option maxHeartbeats 1600000

/-! ## Part 1: `stageAfter`, obstruction, index extraction, rank law, `UDesc`, `cmpU` -/

/-- The shifted uninscribed stage function starting immediately above `coreBound`. -/
noncomputable def stageAfter (k : ℕ) (x : O) : O :=
  stage εF k (offset (stage εF k) coreBound + x)

theorem stageAfter_normal (k : ℕ) : IsNormal (stageAfter k) :=
  (support epsilon_jump k).normal.comp (isNormal_add_right _)

theorem stageAfter_zero (k : ℕ) (hk : 1 ≤ k) :
    stageAfter k 0 = ceilingAt (stage εF (k - 1)) := by
  unfold stageAfter ceilingAt
  rw [add_zero, offset_next (support epsilon_jump k).normal coreBound]
  have heq : k = (k - 1) + 1 := by omega
  conv_lhs => rw [heq, stage_succ]

theorem stageAfter_gt_core (k : ℕ) (x : O) : coreBound < stageAfter k x := by
  have j := support epsilon_jump k
  exact lt_of_lt_of_le (offset_spec j.normal coreBound).1 (j.normal.monotone le_self_add)

theorem stageAfter_eps (k : ℕ) (x : O) : (ω : O) ^ stageAfter k x = stageAfter k x :=
  (support epsilon_jump k).eps _

theorem stageAfter_mem (k : ℕ) (x : O) : stageAfter k x ∈ Set.range (stage εF k) :=
  ⟨_, rfl⟩

theorem stage_eps_fixed {k : ℕ} (hk : 1 ≤ k) (x : O) : ε_ (stage εF k x) = stage εF k x :=
  (stage_large_mem epsilon_jump (n₁ := 0) (n₂ := k) hk ⟨x, rfl⟩).1

theorem stage_fixes_lower {j k : ℕ} (hjk : j < k) (x : O) :
    stage εF j (stage εF k x) = stage εF k x :=
  (stage_large_mem epsilon_jump hjk ⟨x, rfl⟩).1

/-- For any normal ε-valued function `G`, `offset G p < G (offset G p)`. -/
theorem offset_lt_apply {G : O → O} (hn : IsNormal G) (he : EpsilonRange G) (p : O) :
    offset G p < G (offset G p) := by
  by_contra h
  have hfix : G (offset G p) = offset G p := le_antisymm (not_lt.mp h) hn.strictMono.le_apply
  set a := offset G p
  have hlt : p < a := hfix ▸ (offset_spec hn p).1
  have ha_eps : (ω : O) ^ a = a := by
    have := he a
    rwa [hfix] at this
  have h1a : (1 : O) < a := by
    have hpos : (0 : O) < a := zero_le.trans_lt hlt
    calc (1 : O) < ω := one_lt_omega0
      _ = (ω : O) ^ (1 : O) := (opow_one _).symm
      _ ≤ (ω : O) ^ a := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr hpos)
      _ = a := ha_eps
  have hsucc_lt : ∀ c < a, c + 1 < a := by
    intro c hc
    have hp := isPrincipal_add_omega0_opow a
    rw [ha_eps] at hp
    exact hp hc h1a
  haveI : Nonempty (Set.Iio a) := ⟨⟨0, zero_le.trans_lt hlt⟩⟩
  have ha_sup : a = ⨆ b : Set.Iio a, b.1 := by
    refine le_antisymm ?_ (Ordinal.iSup_le fun b => b.2.le)
    by_contra hlt_sup
    have hc : (⨆ b : Set.Iio a, b.1) < a := lt_of_not_ge hlt_sup
    have hle1 : (⨆ b : Set.Iio a, b.1) + 1 ≤ ⨆ b : Set.Iio a, b.1 :=
      le_ciSup bddAbove_of_small (⟨(⨆ b : Set.Iio a, b.1) + 1, hsucc_lt _ hc⟩ : Set.Iio a)
    exact (lt_add_one _).not_ge hle1
  have hsup : G a = ⨆ b : Set.Iio a, G b.1 := by
    conv_lhs => rw [ha_sup]
    exact hn.map_iSup bddAbove_of_small
  rw [hfix] at hsup
  have hlt' : p < ⨆ b : Set.Iio a, G b.1 := hsup ▸ hlt
  obtain ⟨⟨b, hb⟩, hpb⟩ := Ordinal.lt_iSup_iff.mp hlt'
  exact absurd ((offset_spec hn p).2 hpb) (not_le.mpr hb)

theorem stageAfter_not_fixed {k : ℕ} (hk : 1 ≤ k) {δ : O}
    (hδ0 : 0 < δ) (hδ : δ < ceilingAt (stage εF (k - 1))) :
    stageAfter k δ < stage εF k (stageAfter k δ) := by
  have j := support epsilon_jump k
  have h0 : offset (stage εF k) coreBound < ceilingAt (stage εF (k - 1)) := by
    rw [← stageAfter_zero k hk]
    unfold stageAfter
    rw [add_zero]
    exact offset_lt_apply j.normal j.eps coreBound
  have hadd : offset (stage εF k) coreBound + δ < ceilingAt (stage εF (k - 1)) := by
    have he := stageAfter_eps k 0
    rw [stageAfter_zero k hk] at he
    have hp := isPrincipal_add_omega0_opow (ceilingAt (stage εF (k - 1)))
    rw [he] at hp
    exact hp h0 hδ
  have hlt : offset (stage εF k) coreBound + δ < stageAfter k δ := by
    refine hadd.trans ?_
    rw [← stageAfter_zero k hk]
    exact (stageAfter_normal k).strictMono hδ0
  exact j.normal.strictMono hlt

/-- Every `w : Expr` with `w.WF εF` avoids every non-fixed point `y ∈ Set.range (stage εF k)`
strictly above `coreBound`. -/
theorem expr_avoids_nonfixed {k : ℕ} {y : O}
    (hy_mem : y ∈ Set.range (stage εF k)) (hy_core : coreBound < y)
    (hy_nfix : y < stage εF k y) :
    ∀ n : ℕ, ∀ w : Expr, w.wt ≤ n → w.WF εF → w.val εF ≠ y := by
  have g := epsilon_jump
  have jk := support g k
  have hy_eps : (ω : O) ^ y = y := by
    obtain ⟨t, rfl⟩ := hy_mem
    exact jk.eps t
  have hy_add : ∀ {a b : O}, a < y → b < y → a + b < y := by
    intro a b ha hb
    have h := isPrincipal_add_omega0_opow y
    rw [hy_eps] at h
    exact h ha hb
  intro n
  induction n with
  | zero =>
    intro w hw
    cases w <;> simp [Expr.wt] at hw
  | succ n ih =>
    intro w hw wf
    cases w with
    | seed => exact ne_of_lt hy_core
    | move i p q c =>
      obtain ⟨wp, wq, hca, hch⟩ := wf
      have hc : cnfSorted εF c := ⟨hca, hch⟩
      by_cases hki : k ≤ i
      · intro heq
        have ji := support g i
        have hmem : y ∈ Set.range (level (p.val εF) (stage εF i) (q.val εF)) := by
          rw [← heq]
          exact ((section_tail ji.normal ji.eps _ _ _).mp ⟨cnfVal εF c, rfl⟩).2
        have hfixi : stage εF i y = y :=
          base_fix_of_sec (p.val εF) ji.normal (ji.eps.pos 0) (q.val_pos g) hmem
        have hfixk : stage εF k y ≤ y := (stage_mono g hki y).trans_eq hfixi
        exact hy_nfix.not_ge hfixk
      · have hik : i < k := Nat.lt_of_not_ge hki
        intro heq
        have ji := support g i
        have hp_lt : p.val εF < y := by
          rw [← heq]
          exact ((section_tail ji.normal ji.eps _ _ _).mp ⟨cnfVal εF c, rfl⟩).1
        have hq_le : q.val εF ≤ y := by
          rw [← heq]
          exact reach_coeff ji.normal ji.eps
            (((section_tail ji.normal ji.eps _ _ _).mp ⟨cnfVal εF c, rfl⟩).2)
        have hq_ne : q.val εF ≠ y := ih q (by simp [Expr.wt] at hw; omega) wq
        have hq_lt : q.val εF < y := lt_of_le_of_ne hq_le hq_ne
        have hdiag : Diag (p.val εF) (stage εF i) y = y :=
          (stage_large_mem g hik hy_mem).2 _ hp_lt
        have hcmp := (sectionAfter_cmp_of_diag ji.normal ji.eps hp_lt hdiag
          (b := q.val εF) (c := cnfVal εF c)).2.2 hq_lt
        have hce : cnfVal εF c = y := by
          rcases lt_trichotomy (cnfVal εF c) y with hlt | heqc | hgt
          · exact absurd heq (ne_of_lt (hcmp.1 hlt))
          · exact heqc
          · exact absurd heq (ne_of_gt (hcmp.2.2 hgt))
        have hsub : ∀ d : Cnf, cnfWt d ≤ n → cnfSorted εF d → cnfVal εF d ≤ y → cnfVal εF d < y := by
          intro d hdw hds hdy
          induction d with
          | nil => exact zero_le.trans_lt hy_core
          | cons hd tl iht =>
            rcases hd with ⟨o, e⟩
            have htl_le : cnfVal εF tl ≤ y := by
              cases o <;> exact le_add_self.trans hdy
            have htl : cnfVal εF tl < y :=
              iht (by cases o <;> simp [cnfWt] at hdw <;> omega) (cnfSorted_tail hds) htl_le
            cases o with
            | none =>
              have h1 : (ω : O) ^ e.repr < coreBound :=
                (opow_le_opow_right omega0_pos epsilon_jump.normal.strictMono.le_apply).trans_lt
                  (by rw [eps_range]; exact low_lt_core e)
              exact hy_add (h1.trans hy_core) htl
            | some u =>
              have hu_wf : u.WF εF := hds.1.1
              have hu_ne : u.val εF ≠ y := ih u (by simp [cnfWt] at hdw; omega) hu_wf
              have hu_le : u.val εF ≤ y :=
                ((le_sum_iff g hds (Expr.val_eps g u) (u.val_ge_coreBound g)).mpr le_rfl).trans hdy
              have hu_lt : u.val εF < y := lt_of_le_of_ne hu_le hu_ne
              have he_lt : e.repr < y :=
                (epsilon_jump.normal.strictMono.le_apply.trans_lt (low_lt_core e)).trans hy_core
              have hpow : (ω : O) ^ (u.val εF + e.repr) < y := by
                rw [← hy_eps]
                exact (opow_lt_opow_iff_right one_lt_omega0).mpr (hy_add hu_lt he_lt)
              exact hy_add hpow htl
        exact absurd hce (ne_of_lt (hsub c (by simp [Expr.wt] at hw; omega) hc hce.le))

/-- Every `D : GDesc` with `D.Ok` avoids every non-fixed point `y ∈ Set.range (stage εF k)`
(`k ≥ 1`) strictly above `coreBound`. -/
theorem desc_avoids_nonfixed {k : ℕ} (hk : 1 ≤ k) {y : O}
    (hy_mem : y ∈ Set.range (stage εF k)) (hy_core : coreBound < y)
    (hy_nfix : y < stage εF k y) {D : GDesc} (ok : D.Ok) : D.rank ≠ y := by
  have hy_eps_fix : ε_ y = y := by
    obtain ⟨t, rfl⟩ := hy_mem
    exact stage_eps_fixed hk t
  have hy_eps : (ω : O) ^ y = y := by
    obtain ⟨t, rfl⟩ := hy_mem
    exact (support epsilon_jump k).eps t
  cases D with
  | low f => exact ne_of_lt ((low_lt_core f).trans hy_core)
  | idx c =>
    obtain ⟨gc, _, w, f, t, rfl⟩ := ok
    intro heq
    have hval : cnfVal εF ((some w, f) :: t) = y :=
      epsilon_jump.normal.strictMono.injective (heq.trans hy_eps_fix.symm)
    have hy_add : ∀ {a b : O}, a < y → b < y → a + b < y := by
      intro a b ha hb
      have h := isPrincipal_add_omega0_opow y
      rw [hy_eps] at h
      exact h ha hb
    have hsub : ∀ d : Cnf, cnfSorted εF d → cnfVal εF d ≤ y → cnfVal εF d < y := by
      intro d hds hdy
      induction d with
      | nil => exact zero_le.trans_lt hy_core
      | cons hd tl iht =>
        rcases hd with ⟨o, e⟩
        have htl_le : cnfVal εF tl ≤ y := by cases o <;> exact le_add_self.trans hdy
        have htl : cnfVal εF tl < y := iht (cnfSorted_tail hds) htl_le
        cases o with
        | none =>
          have h1 : (ω : O) ^ e.repr < coreBound :=
            (opow_le_opow_right omega0_pos epsilon_jump.normal.strictMono.le_apply).trans_lt
              (by rw [eps_range]; exact low_lt_core e)
          exact hy_add (h1.trans hy_core) htl
        | some u =>
          have hu_wf : u.WF εF := hds.1.1
          have hu_ne : u.val εF ≠ y :=
            expr_avoids_nonfixed hy_mem hy_core hy_nfix u.wt u le_rfl hu_wf
          have hu_le : u.val εF ≤ y :=
            ((le_sum_iff epsilon_jump hds (Expr.val_eps epsilon_jump u)
              (u.val_ge_coreBound epsilon_jump)).mpr le_rfl).trans hdy
          have hu_lt : u.val εF < y := lt_of_le_of_ne hu_le hu_ne
          have he_lt : e.repr < y :=
            (epsilon_jump.normal.strictMono.le_apply.trans_lt (low_lt_core e)).trans hy_core
          have hpow : (ω : O) ^ (u.val εF + e.repr) < y := by
            rw [← hy_eps]
            exact (opow_lt_opow_iff_right one_lt_omega0).mpr (hy_add hu_lt he_lt)
          exact hy_add hpow htl
    exact absurd hval (ne_of_lt (hsub _ gc.sorted hval.le))

theorem onote_repr_lt_eps0 : ∀ o : ONote, o.repr < ε_ (0 : O)
  | .zero => epsilon_jump.eps.pos 0
  | .oadd a n b => by
    have ha := onote_repr_lt_eps0 a
    have hb := onote_repr_lt_eps0 b
    have he : (ω : O) ^ (ε_ (0 : O)) = ε_ (0 : O) := eps_range 0
    have hpr := isPrincipal_add_omega0_opow (ε_ (0 : O))
    rw [he] at hpr
    have hpow : (ω : O) ^ a.repr < ε_ (0 : O) := by
      rw [← he]
      exact (opow_lt_opow_iff_right one_lt_omega0).mpr ha
    have hmul : (ω : O) ^ a.repr * ((n : ℕ) : O) < ε_ (0 : O) := by
      have hm : ∀ m : ℕ, (ω : O) ^ a.repr * (m : O) < ε_ (0 : O) := by
        intro m
        induction m with
        | zero => simp [epsilon_jump.eps.pos 0]
        | succ m ih =>
          rw [Nat.cast_succ, mul_add_one]
          exact hpr ih hpow
      exact hm n
    exact hpr hmul hb

/-- Exact boundary for low bases `D = .low f`: for every `k ≥ 1`, `ε_ f.repr < stage εF k 0`,
so `offset (stage εF k) (ε_ f.repr) = 0`. -/
theorem offset_stage_low_eq_zero {k : ℕ} (hk : 1 ≤ k) (f : NONote) :
    offset (stage εF k) (ε_ f.repr) = 0 := by
  have jk := support epsilon_jump k
  have h1 : ε_ f.repr < stage εF 1 0 := by
    have hfix : ε_ (stage εF 1 0) = stage εF 1 0 := stage_eps_fixed le_rfl 0
    have hlt_eps0 : f.repr < stage εF 1 0 := by
      have h0 : ε_ (0 : O) ≤ stage εF 1 0 := by
        rw [← hfix]
        exact epsilon_jump.normal.monotone zero_le
      exact (onote_repr_lt_eps0 f.1).trans_le h0
    rw [← hfix]
    exact epsilon_jump.normal.strictMono hlt_eps0
  have hle : stage εF 1 0 ≤ stage εF k 0 := stage_mono epsilon_jump hk 0
  exact offset_zero jk.normal (h1.trans_le hle)

/-! ### Index extraction `idxU` / `idxDU` and exact rank laws -/

def idxU (k : ℕ) : ℕ → Expr → Cnf
  | 0, _ => []
  | _ + 1, .seed => []
  | n + 1, .move i u v s =>
    if k ≤ i then [(some (.move i u v s), 0)]
    else idxU k n (topE u v s)

theorem stageAfter_fixed_of_stage_fixed {k : ℕ} {z : O}
    (hz : coreBound < z) (hfix : stage εF k z = z) : stageAfter k z = z := by
  unfold stageAfter
  have jk := support epsilon_jump k
  have he : (ω : O) ^ z = z := by
    have := jk.eps z
    rwa [hfix] at this
  rw [offset_absorb jk.normal hz he]
  exact hfix

theorem idxU_spec {k : ℕ} :
    ∀ (n : ℕ) (w : Expr), w.wt ≤ n → Clean εF w → w.WF εF → Fine 0 w →
      IdxK k εF (stageAfter k) (idxU k n w) (w.val εF) := by
  have g := epsilon_jump
  have jk := support g k
  have nSA := stageAfter_normal k
  intro n
  induction n with
  | zero =>
    intro w hw
    cases w <;> simp [Expr.wt] at hw
  | succ n ih =>
    intro w hw cl wf pw
    cases w with
    | seed =>
      rw [idxU, Expr.val]
      refine .nil ?_
      rw [offset_zero nSA (stageAfter_gt_core k 0)]
      exact zero_le
    | move i u v s =>
      have cl' := cl
      have wf' := wf
      have pw' := pw
      obtain ⟨pr, cu, cv, cs, ss⟩ := cl
      obtain ⟨wu, wv, _, _⟩ := wf
      obtain ⟨_, pu, pv, ps⟩ := pw
      rw [idxU]
      by_cases hki : k ≤ i
      · rw [if_pos hki]
        have ji := support g i
        have hdat := head_data g i u v s
        have hfixi : stage εF i (headVal εF i u v s) = headVal εF i u v s :=
          base_fix_of_sec (u.val εF) ji.normal (ji.eps.pos 0) (v.val_pos g) hdat.2
        have hfixk : stage εF k (headVal εF i u v s) = headVal εF i u v s :=
          le_antisymm ((stage_mono g hki _).trans_eq hfixi) jk.normal.strictMono.le_apply
        have hcore : coreBound < headVal εF i u v s :=
          (u.val_ge_coreBound g).trans_lt hdat.1
        have hSA : stageAfter k (headVal εF i u v s) = headVal εF i u v s :=
          stageAfter_fixed_of_stage_fixed hcore hfixk
        exact IdxK.self g wf' cl' ⟨hki, pu, pv, ps⟩ (offset_fixed nSA hSA)
      · rw [if_neg hki]
        have hik : i < k := Nat.lt_of_not_ge hki
        have hdat := head_data g i u v s
        have top : ∀ c, _ := fun c => topE_spec (i := i) (j := i) g wu wv ss
          (stageAfter_eps k c) (stageAfter_gt_core k c).le cs cu cv pu pv ps
        have ji := support g i
        have key : ∀ c, stageAfter k c ≤ headVal εF i u v s ↔
            stageAfter k c ≤ (topE u v s).val εF := by
          intro c
          rw [(top c).2.2.2.1]
          constructor
          · intro h
            by_cases hu : stageAfter k c ≤ u.val εF
            · exact .inl hu
            by_cases hv : stageAfter k c ≤ v.val εF
            · exact .inr (.inl hv)
            have hdiag : Diag (u.val εF) (stage εF i) (stageAfter k c) = stageAfter k c :=
              (stage_large_mem g hik (stageAfter_mem k c)).2 _ (not_le.mp hu)
            have hmem := (diag_eq_self_iff (u.val εF) ji.normal (ji.eps.pos 0)
              (zero_le.trans_lt (stageAfter_gt_core k c |> fun h => (v.val_pos g).trans_le (not_le.mp hv).le))).mp hdiag
            have hsec := (sec_fix (u.val εF) ji.normal (ji.eps.pos 0) (not_le.mp hv) hmem).1
            exact .inr (.inr ((point_le_head ji.normal ji.eps hsec (not_le.mp hu)
              (stageAfter_eps k c) _).mp h))
          · rintro (h | h | h)
            · exact h.trans hdat.1.le
            · exact h.trans pr.coeff.le
            · exact h.trans pr.last.le
        obtain ⟨t1, t2, t3, _, t5⟩ := top 0
        exact (ih (topE u v s) (by omega) t2 t1 (t3.lower (Nat.zero_le _))).move (offset_congr key)

def idxDU (k : ℕ) : GDesc → Cnf
  | .idx ((some w, _) :: _) => idxU k w.wt w
  | _ => []

theorem offset_leadU {k : ℕ} (hk : 1 ≤ k) {w : Expr} {f : NONote} {t : Cnf}
    (ss : cnfSorted εF ((some w, f) :: t)) :
    offset (stageAfter k) (ε_ (cnfVal εF ((some w, f) :: t))) =
      offset (stageAfter k) (w.val εF) := by
  refine offset_congr fun c => ?_
  have fx : ε_ (stageAfter k c) = stageAfter k c := stage_eps_fixed hk _
  rw [← le_sum_iff epsilon_jump ss (stageAfter_eps k c) (stageAfter_gt_core k c).le]
  conv_lhs => rw [← fx]
  exact epsilon_jump.normal.strictMono.le_iff_le

theorem idxDU_ok {k : ℕ} (hk : 1 ≤ k) {D : GDesc} (ok : D.Ok) :
    IdxK k εF (stageAfter k) (idxDU k D) D.rank := by
  cases D with
  | low f =>
    refine .nil ?_
    rw [Gen.Desc.rank, offset_zero (stageAfter_normal k) ((low_lt_core f).trans (stageAfter_gt_core k 0))]
    exact zero_le
  | idx c =>
    obtain ⟨gc, _, w, f, t, rfl⟩ := ok
    have r := idxU_spec (k := k) w.wt w le_rfl gc.clean.1 gc.sorted.1.1
      (gc.fine _ _ List.mem_cons_self w rfl)
    exact r.move (offset_leadU hk gc.sorted)

/-- For `coreBound ≤ z`, `offset (stage εF k) z = offset (stage εF k) coreBound + offset (stageAfter k) z`. -/
theorem offset_stage_eq_add {k : ℕ} {z : O} (hz : coreBound ≤ z) :
    offset (stage εF k) z = offset (stage εF k) coreBound + offset (stageAfter k) z := by
  have jk := support epsilon_jump k
  have nSA := stageAfter_normal k
  have hle : offset (stage εF k) coreBound ≤ offset (stage εF k) z :=
    offset_mono jk.normal hz
  obtain ⟨ξ, hξ⟩ := exists_add_of_le hle
  rw [hξ]
  congr 1
  refine le_antisymm ?_ ?_
  · have hlt : z < stage εF k (offset (stage εF k) coreBound + offset (stageAfter k) z) :=
      (offset_spec nSA z).1
    have hge := (offset_spec jk.normal z).2 hlt
    rw [hξ] at hge
    exact (add_le_add_iff_left _).mp hge
  · have hlt : z < stageAfter k ξ := by
      unfold stageAfter
      rw [← hξ]
      exact (offset_spec jk.normal z).1
    exact (offset_spec nSA z).2 hlt

/-- **Exact rank law for uninscribed stage `k ≥ 1`** over any `D = .idx c` base. -/
theorem unins_rank_law {k : ℕ} (hk : 1 ≤ k) {c d : Cnf}
    (ok : (Gen.Desc.idx c).Ok) (gd : Good d) (fd : Digs (Fine k) d) (pd : Pos d) (nd : d ≠ []) :
    stage εF k (offset (stage εF k) (Gen.Desc.idx c).rank + cnfVal εF d) =
      stageAfter k (cnfVal εF (cnfAdd (idxDU k (.idx c)) d)) ∧
    Good (cnfAdd (idxDU k (.idx c)) d) ∧
    Digs (Fine k) (cnfAdd (idxDU k (.idx c)) d) ∧
    Pos (cnfAdd (idxDU k (.idx c)) d) ∧
    cnfAdd (idxDU k (.idx c)) d ≠ [] := by
  have ix := idxDU_ok hk ok
  have fI : Digs (Fine k) (idxDU k (.idx c)) := digs_of_fine _ ix.print
  have gI : Good (idxDU k (.idx c)) := ⟨ix.sorted, ix.clean, fun o e m w ow =>
    (fI o e m w ow).lower (Nat.zero_le _)⟩
  have pI : Pos (idxDU k (.idx c)) := none_pos_of_fine _ ix.print
  have om : (ω : O) ≤ cnfVal εF d := omega_le_sum pd nd
  have vJ := gI.val_add gd
  have ne : cnfAdd (idxDU k (.idx c)) d ≠ [] := fun h => by
    rw [h] at vJ
    have : (0 : O) = _ + _ := vJ
    exact absurd (this ▸ om.trans le_add_self) (not_le.mpr omega0_pos)
  refine ⟨?_, gI.add gd, fI.add fd, pI.add pd, ne⟩
  have hge : coreBound ≤ (Gen.Desc.idx c).rank := idx_ge ok.2.2
  rw [offset_stage_eq_add hge, add_assoc, absorb_one ix.lo ix.hi om, ← vJ]
  rfl

theorem add_opow_absorb {a b : O} (h : a < (ω : O) ^ b) : a + (ω : O) ^ b = (ω : O) ^ b := by
  refine le_antisymm ?_ le_add_self
  by_contra hgt
  obtain ⟨c, hc⟩ := exists_add_of_le h.le
  have hlt : c < (ω : O) ^ b := by
    by_contra hge
    have : a + (ω : O) ^ b ≤ a + c := (add_le_add_iff_left a).mpr (not_lt.mp hge)
    exact hgt (this.trans_eq hc.symm)
  exact (isPrincipal_add_omega0_opow b h hlt).ne hc.symm

/-- Decidable check that a `Cnf` leads with a term strictly above `coreBound` (i.e. `some (.move ..)`
or `some .seed` with nonzero exponent). -/
def leadGtCoreB : Cnf → Bool
  | (some .seed, e) :: _ => decide (e.1 ≠ .zero)
  | (some (.move _ _ _ _), _) :: _ => true
  | _ => false

theorem leadGtCore_term {d : Cnf} (hd : leadGtCoreB d = true) :
    ∃ w e t, d = (some w, e) :: t ∧ coreBound + 1 < (ω : O) ^ (w.val εF + e.repr) := by
  rcases d with _ | ⟨⟨_ | w, e⟩, t⟩
  · simp [leadGtCoreB] at hd
  · simp [leadGtCoreB] at hd
  · cases w with
    | seed =>
      simp only [leadGtCoreB, decide_eq_true_eq] at hd
      have he : (1 : O) ≤ e.repr := by
        have hpos : (0 : O) < e.repr := by
          rcases e with ⟨o, ho⟩
          cases o with
          | zero => exact absurd rfl hd
          | oadd a n b =>
            change 0 < (ω : O) ^ a.repr * ((n : ℕ) : O) + b.repr
            exact lt_of_lt_of_le (mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast n.pos)) le_self_add
        exact Order.one_le_iff_pos.mpr hpos
      refine ⟨.seed, e, t, rfl, ?_⟩
      change coreBound + 1 < (ω : O) ^ (coreBound + e.repr)
      have h1 : coreBound + 1 < (ω : O) ^ (coreBound + 1) := by
        rw [opow_add, opow_one, core_power]
        have hlt : (1 : O) < coreBound := one_lt_omega0.trans_le (epsilon_ge core_power)
        calc coreBound + 1 < coreBound + coreBound := (add_lt_add_iff_left _).mpr hlt
          _ = coreBound * ((2 : ℕ) : O) := by rw [Nat.cast_ofNat, ← one_add_one_eq_two, mul_add, mul_one]
          _ < coreBound * ω := (isNormal_mul_right (zero_le.trans_lt hlt)).strictMono (natCast_lt_omega0 2)
      exact h1.trans_le (opow_le_opow_right omega0_pos ((add_le_add_iff_left _).mpr he))
    | move i u v s =>
      refine ⟨.move i u v s, e, t, rfl, ?_⟩
      have hgt : coreBound < (Expr.move i u v s).val εF :=
        (u.val_ge_coreBound epsilon_jump).trans_lt (head_data epsilon_jump i u v s).1
      have heps : (ω : O) ^ (Expr.move i u v s).val εF = (Expr.move i u v s).val εF :=
        Expr.val_eps epsilon_jump _
      have h1 : (1 : O) < (Expr.move i u v s).val εF :=
        one_lt_omega0.trans_le (epsilon_ge heps)
      have hpr := isPrincipal_add_omega0_opow ((Expr.move i u v s).val εF)
      rw [heps] at hpr
      calc coreBound + 1 < (Expr.move i u v s).val εF := hpr hgt h1
        _ = (ω : O) ^ (Expr.move i u v s).val εF := heps.symm
        _ ≤ (ω : O) ^ ((Expr.move i u v s).val εF + e.repr) :=
          opow_le_opow_right omega0_pos le_self_add

/-- **Absorbed rank law for uninscribed stage `k ≥ 1`** over a low base `D = .low f` with a
leading term strictly above `coreBound + 1`. -/
theorem unins_rank_law_low {k : ℕ} (hk : 1 ≤ k) (f : NONote) {d : Cnf}
    (hgt : leadGtCoreB d = true) :
    stage εF k (offset (stage εF k) (Gen.Desc.low f).rank + cnfVal εF d) =
      stageAfter k (cnfVal εF d) := by
  rw [Gen.Desc.rank, offset_stage_low_eq_zero hk f, zero_add]
  unfold stageAfter
  have jk := support epsilon_jump k
  obtain ⟨w, e, t, rfl, hlt⟩ := leadGtCore_term hgt
  have hoff : offset (stage εF k) coreBound ≤ coreBound + 1 :=
    (offset_spec jk.normal coreBound).2 ((lt_add_one coreBound).trans_le jk.normal.strictMono.le_apply)
  have habs : offset (stage εF k) coreBound + (ω : O) ^ (w.val εF + e.repr) =
      (ω : O) ^ (w.val εF + e.repr) :=
    add_opow_absorb (hoff.trans_lt hlt)
  change stage εF k ((ω : O) ^ (w.val εF + e.repr) + cnfVal εF t) =
    stage εF k (offset (stage εF k) coreBound + ((ω : O) ^ (w.val εF + e.repr) + cnfVal εF t))
  rw [← add_assoc, habs]

/-! ### Extended canonical descriptions `UDesc` and exact comparator `cmpU` -/

/-- Extended descriptions: either a standard `Gen.Desc` or a normalized uninscribed stage-`k`
(`k ≥ 1`) rank `stageAfter k (cnfVal εF J)`. -/
inductive UDesc where
  | base (D : GDesc)
  | unins (k : ℕ) (J : Cnf)

noncomputable def UDesc.rank : UDesc → O
  | .base D => D.rank
  | .unins k J => stageAfter k (cnfVal εF J)

/-- Validity invariant for `UDesc`: in `.unins k J`, `k ≥ 1`, `J` is good, fine at stage `k`,
positive, non-empty, and `J` is not a singleton fixed point `[(some w, 0)]` with `stageAfter k w = w`. -/
def UDesc.Ok : UDesc → Prop
  | .base D => D.Ok
  | .unins k J =>
    1 ≤ k ∧ Good J ∧ Digs (Fine k) J ∧ Pos J ∧ J ≠ [] ∧
      ∀ w : Expr, J = [(some w, 0)] → stageAfter k (w.val εF) ≠ w.val εF

/-- Decidable normalization of an uninscribed stage-`k` description: collapses a fixed-point
singleton `[(some (.move i u v s), 0)]` with `k ≤ i` back to `.base (pureD (.move i u v s))`. -/
def uninsNorm (k : ℕ) (J : Cnf) : UDesc :=
  match J with
  | [(some (.move i u v s), f)] =>
    if f.1 = .zero ∧ k ≤ i then .base (pureD (.move i u v s))
    else .unins k J
  | _ => .unins k J

theorem uninsNorm_spec {k : ℕ} (hk : 1 ≤ k) {J : Cnf}
    (gJ : Good J) (fJ : Digs (Fine k) J) (pJ : Pos J) (ne : J ≠ []) :
    (uninsNorm k J).Ok ∧ (uninsNorm k J).rank = stageAfter k (cnfVal εF J) := by
  unfold uninsNorm
  split
  next i u v s f =>
    split
    next h =>
      obtain ⟨hf0, hki⟩ := h
      have hf : f = 0 := Subtype.ext hf0
      subst hf
      have gw : GoodE (.move i u v s) :=
        ⟨gJ.sorted.1.1, gJ.clean.1, gJ.fine _ _ List.mem_cons_self _ rfl⟩
      have hval : cnfVal εF [(some (.move i u v s), 0)] = (Expr.move i u v s).val εF := by
        change (ω : O) ^ ((Expr.move i u v s).val εF + (0 : NONote).repr) + 0 = _
        rw [zero_repr, add_zero, add_zero, Expr.val_eps epsilon_jump]
      have ji := support epsilon_jump i
      have jk := support epsilon_jump k
      have hdat := head_data epsilon_jump i u v s
      have hfixi : stage εF i ((Expr.move i u v s).val εF) = (Expr.move i u v s).val εF :=
        base_fix_of_sec (u.val εF) ji.normal (ji.eps.pos 0) (v.val_pos epsilon_jump) hdat.2
      have hfixk : stage εF k ((Expr.move i u v s).val εF) = (Expr.move i u v s).val εF :=
        le_antisymm ((stage_mono epsilon_jump hki _).trans_eq hfixi) jk.normal.strictMono.le_apply
      have hSA : stageAfter k ((Expr.move i u v s).val εF) = (Expr.move i u v s).val εF :=
        stageAfter_fixed_of_stage_fixed ((u.val_ge_coreBound epsilon_jump).trans_lt hdat.1) hfixk
      exact ⟨pureD_ok gw, by rw [UDesc.rank, pureD_rank, hval, hSA]⟩
    next h =>
      refine ⟨⟨hk, gJ, fJ, pJ, ne, fun w hw => ?_⟩, rfl⟩
      have hEq := List.cons.inj hw
      have hpair := Prod.mk.inj hEq.1
      have hw' : w = .move i u v s := (Option.some.inj hpair.1).symm
      have hf' : f = 0 := hpair.2
      subst hw'; subst hf'
      have hki : ¬ k ≤ i := fun hle => h ⟨rfl, hle⟩
      have hfk : Fine k (.move i u v s) := fJ _ _ List.mem_cons_self _ rfl
      exact absurd hfk.1 hki
  next hnot =>
    refine ⟨⟨hk, gJ, fJ, pJ, ne, fun w hw => ?_⟩, rfl⟩
    cases w with
    | seed =>
      exact ne_of_gt (stageAfter_gt_core k coreBound)
    | move i u v s =>
      exact absurd hw (hnot i u v s 0)

theorem stageAfter_cnf_nfix {k : ℕ} {J : Cnf} (h : (UDesc.unins k J).Ok) :
    stageAfter k (cnfVal εF J) < stage εF k (stageAfter k (cnfVal εF J)) := by
  obtain ⟨hk, gJ, fJ, pJ, ne, hnfix⟩ := h
  have jk := support epsilon_jump k
  have nSA := stageAfter_normal k
  refine lt_of_le_of_ne jk.normal.strictMono.le_apply fun hfix => ?_
  have hSA : stageAfter k (stageAfter k (cnfVal εF J)) = stageAfter k (cnfVal εF J) :=
    stageAfter_fixed_of_stage_fixed (stageAfter_gt_core k _) hfix.symm
  have heq : stageAfter k (cnfVal εF J) = cnfVal εF J :=
    nSA.strictMono.injective hSA
  obtain ⟨w, rfl⟩ := single_of_eps gJ (stageAfter_eps k (cnfVal εF J))
    (stageAfter_gt_core k (cnfVal εF J)).le heq.symm
  have hval : cnfVal εF [(some w, 0)] = w.val εF := by
    change (ω : O) ^ (w.val εF + (0 : NONote).repr) + 0 = _
    rw [zero_repr, add_zero, add_zero, Expr.val_eps epsilon_jump]
  rw [hval] at heq
  exact hnfix w rfl heq

theorem stageAfter_gt_cnf {k : ℕ} {J : Cnf} (h : (UDesc.unins k J).Ok) :
    cnfVal εF J < stageAfter k (cnfVal εF J) := by
  have nSA := stageAfter_normal k
  have hnfix := stageAfter_cnf_nfix h
  refine lt_of_le_of_ne nSA.strictMono.le_apply fun heq => ?_
  have jk := support epsilon_jump k
  have hle : stage εF k (stageAfter k (cnfVal εF J)) ≤ stageAfter k (cnfVal εF J) := by
    calc stage εF k (stageAfter k (cnfVal εF J))
        = stage εF k (cnfVal εF J) := by rw [← heq]
      _ ≤ stage εF k (offset (stage εF k) coreBound + cnfVal εF J) := jk.normal.monotone le_add_self
      _ = stageAfter k (cnfVal εF J) := rfl
  exact hnfix.not_ge hle

theorem idxU_shape {k : ℕ} :
    ∀ (n : ℕ) (w : Expr), w.WF εF →
      idxU k n w = [] ∨ ∃ w' : Expr, idxU k n w = [(some w', 0)] ∧ stageAfter k (w'.val εF) = w'.val εF
  | 0, _, _ => .inl rfl
  | _ + 1, .seed, _ => .inl rfl
  | n + 1, .move i u v s, wf => by
    obtain ⟨wu, wv, hca, hch⟩ := wf
    rw [idxU]
    by_cases hki : k ≤ i
    · rw [if_pos hki]
      refine .inr ⟨.move i u v s, rfl, ?_⟩
      have ji := support epsilon_jump i
      have jk := support epsilon_jump k
      have hdat := head_data epsilon_jump i u v s
      have hfixi : stage εF i ((Expr.move i u v s).val εF) = (Expr.move i u v s).val εF :=
        base_fix_of_sec (u.val εF) ji.normal (ji.eps.pos 0) (v.val_pos epsilon_jump) hdat.2
      have hfixk : stage εF k ((Expr.move i u v s).val εF) = (Expr.move i u v s).val εF :=
        le_antisymm ((stage_mono epsilon_jump hki _).trans_eq hfixi) jk.normal.strictMono.le_apply
      exact stageAfter_fixed_of_stage_fixed ((u.val_ge_coreBound epsilon_jump).trans_lt hdat.1) hfixk
    · rw [if_neg hki]
      have hwf : (topE u v s).WF εF := by
        unfold topE
        rcases s with _ | ⟨⟨_ | w, _⟩, _⟩
        · dsimp only []; rcases maxE_cases u v with e | e <;> rw [e] <;> assumption
        · dsimp only []; rcases maxE_cases u v with e | e <;> rw [e] <;> assumption
        · dsimp only []; rcases maxE_cases (maxE u v) w with e | e
          · rw [e]; rcases maxE_cases u v with e' | e' <;> rw [e'] <;> assumption
          · rw [e]; exact hca.1
      exact idxU_shape n (topE u v s) hwf

theorem idxDU_shape {k : ℕ} {D : GDesc} (ok : D.Ok) :
    idxDU k D = [] ∨ ∃ w' : Expr, idxDU k D = [(some w', 0)] ∧ stageAfter k (w'.val εF) = w'.val εF := by
  cases D with
  | low _ => exact .inl rfl
  | idx c =>
    obtain ⟨gc, _, w, f, t, rfl⟩ := ok
    exact idxU_shape w.wt w gc.sorted.1.1

theorem opow_omega0_isSuccLimit {a : O} (ha : 0 < a) : Order.IsSuccLimit ((ω : O) ^ a) :=
  Ordinal.isSuccLimit_opow_left isSuccLimit_omega0 ha.ne'

theorem cnfVal_isSuccLimit : ∀ {J : Cnf}, Pos J → J ≠ [] → Order.IsSuccLimit (cnfVal εF J)
  | [], _, h => absurd rfl h
  | (o, e) :: t, pJ, _ => by
    have hterm : Order.IsSuccLimit (match o with
        | none => (ω : O) ^ e.repr
        | some w => (ω : O) ^ (w.val εF + e.repr)) := by
      cases o with
      | none => exact opow_omega0_isSuccLimit (pJ e List.mem_cons_self)
      | some w =>
        have hpos : (0 : O) < w.val εF + e.repr :=
          lt_of_lt_of_le (w.val_pos epsilon_jump) le_self_add
        exact opow_omega0_isSuccLimit hpos
    cases t with
    | nil =>
      cases o <;> simpa [cnfVal] using hterm
    | cons hd tl =>
      have ht : Order.IsSuccLimit (cnfVal εF (hd :: tl)) :=
        cnfVal_isSuccLimit (fun x hx => pJ x (List.mem_cons_of_mem _ hx)) (List.cons_ne_nil _ _)
      cases o <;> exact Ordinal.isSuccLimit_add _ ht

/-- Exact comparison of `.unins k J` against any `D : GDesc`. -/
def cmpUninsBase (k : ℕ) (J : Cnf) (D : GDesc) : Ordering :=
  let I := idxDU k D
  match cmpCnfFuel (cnfWt J + cnfWt I + 1) J I with
  | .lt => .lt
  | .gt => .gt
  | .eq => .gt

theorem cmpUninsBase_spec {k : ℕ} {J : Cnf} {D : GDesc}
    (hU : (UDesc.unins k J).Ok) (hD : D.Ok) :
    (cmpUninsBase k J D).Compares (stageAfter k (cnfVal εF J)) D.rank := by
  have hU' := hU
  obtain ⟨hk, gJ, _, pJ, ne, _⟩ := hU
  have nSA := stageAfter_normal k
  have ix := idxDU_ok hk hD
  have hcmp := (cmpFuel_correct epsilon_jump (cnfWt J + cnfWt (idxDU k D) + 1)).2.2
    J (idxDU k D) gJ.sorted ix.sorted (Nat.lt_succ_self _)
  unfold cmpUninsBase
  dsimp only []
  cases heq : cmpCnfFuel (cnfWt J + cnfWt (idxDU k D) + 1) J (idxDU k D) with
  | lt =>
    rw [heq] at hcmp
    have hlt_off : cnfVal εF J < offset (stageAfter k) D.rank := hcmp.trans_le ix.lo
    have hle : stageAfter k (cnfVal εF J) ≤ D.rank :=
      not_lt.mp fun hgt => (offset_spec nSA D.rank).2 hgt |>.not_gt hlt_off
    exact lt_of_le_of_ne hle (desc_avoids_nonfixed hk (stageAfter_mem k _)
      (stageAfter_gt_core k _) (stageAfter_cnf_nfix hU') hD).symm
  | eq =>
    rw [heq] at hcmp
    exfalso
    rcases idxDU_shape (k := k) hD with hnil | ⟨w', hI, hfix⟩
    · rw [hnil, cnfVal] at hcmp
      exact (omega_le_sum pJ ne).not_gt (hcmp ▸ omega0_pos)
    · rw [hI] at hcmp
      have hval : cnfVal εF [(some w', 0)] = w'.val εF := by
        change (ω : O) ^ (w'.val εF + (0 : NONote).repr) + 0 = _
        rw [zero_repr, add_zero, add_zero, Expr.val_eps epsilon_jump]
      rw [hval] at hcmp
      have hgt := stageAfter_gt_cnf hU'
      rw [hcmp, hfix] at hgt
      exact lt_irrefl _ hgt
  | gt =>
    rw [heq] at hcmp
    have hlim : Order.IsSuccLimit (cnfVal εF J) := cnfVal_isSuccLimit pJ ne
    have hge_off : offset (stageAfter k) D.rank ≤ cnfVal εF J :=
      ix.hi.trans (hlim.add_one_lt hcmp).le
    exact lt_of_lt_of_le (offset_spec nSA D.rank).1 (nSA.monotone hge_off)

theorem compares_swap {o : Ordering} {x y : O} (h : o.Compares x y) : o.swap.Compares y x := by
  cases o
  · exact h
  · exact h.symm
  · exact h

/-- Exact computable comparator for `UDesc`. -/
def cmpU : UDesc → UDesc → Ordering
  | .base D, .base E => cmpG D E
  | .unins k J, .base D => cmpUninsBase k J D
  | .base D, .unins k J => (cmpUninsBase k J D).swap
  | .unins k₁ J₁, .unins k₂ J₂ =>
    if k₁ < k₂ then
      match J₁ with
      | (some w, _) :: _ => (cmpUninsBase k₂ J₂ (pureD w)).swap
      | _ => .lt
    else if k₂ < k₁ then
      match J₂ with
      | (some w, _) :: _ => cmpUninsBase k₁ J₁ (pureD w)
      | _ => .gt
    else
      cmpCnfFuel (cnfWt J₁ + cnfWt J₂ + 1) J₁ J₂

theorem cmpU_spec {U V : UDesc} (hU : U.Ok) (hV : V.Ok) : (cmpU U V).Compares U.rank V.rank := by
  cases U with
  | base D =>
    cases V with
    | base E => exact cmpG_spec hU hV
    | unins k J => exact compares_swap (cmpUninsBase_spec hV hU)
  | unins k₁ J₁ =>
    cases V with
    | base D => exact cmpUninsBase_spec hU hV
    | unins k₂ J₂ =>
      dsimp only [cmpU, UDesc.rank]
      by_cases hlt : k₁ < k₂
      · rw [if_pos hlt]
        have hy_fix : stage εF k₁ (stageAfter k₂ (cnfVal εF J₂)) = stageAfter k₂ (cnfVal εF J₂) :=
          stage_fixes_lower hlt _
        have hy_SA : stageAfter k₁ (stageAfter k₂ (cnfVal εF J₂)) = stageAfter k₂ (cnfVal εF J₂) :=
          stageAfter_fixed_of_stage_fixed (stageAfter_gt_core k₂ _) hy_fix
        have hy_eps : (ω : O) ^ stageAfter k₂ (cnfVal εF J₂) = stageAfter k₂ (cnfVal εF J₂) :=
          stageAfter_eps k₂ _
        have hy_core : coreBound < stageAfter k₂ (cnfVal εF J₂) := stageAfter_gt_core k₂ _
        have hnfix₂ := stageAfter_cnf_nfix hV
        rcases J₁ with _ | ⟨⟨_ | w, f⟩, t⟩
        · exact absurd rfl hU.2.2.2.2.1
        · have hlt' : cnfVal εF ((none, f) :: t) < stageAfter k₂ (cnfVal εF J₂) :=
            (none_small hU.2.1.sorted).trans hy_core
          exact ((stageAfter_normal k₁).strictMono hlt').trans_eq hy_SA
        · have gw : GoodE w :=
            ⟨hU.2.1.sorted.1.1, hU.2.1.clean.1, hU.2.1.fine _ _ List.mem_cons_self w rfl⟩
          have hcmp := compares_swap (cmpUninsBase_spec hV (pureD_ok gw))
          rw [pureD_rank] at hcmp
          dsimp only []
          cases heq : (cmpUninsBase k₂ J₂ (pureD w)).swap with
          | lt =>
            rw [heq] at hcmp
            have hlt' : cnfVal εF ((some w, f) :: t) < stageAfter k₂ (cnfVal εF J₂) := by
              by_contra h
              exact hcmp.not_ge ((le_sum_iff epsilon_jump hU.2.1.sorted hy_eps hy_core.le).mp (not_lt.mp h))
            exact ((stageAfter_normal k₁).strictMono hlt').trans_eq hy_SA
          | eq =>
            rw [heq] at hcmp
            exact absurd hcmp (expr_avoids_nonfixed (stageAfter_mem k₂ _) hy_core hnfix₂ w.wt w le_rfl gw.wf)
          | gt =>
            rw [heq] at hcmp
            have hgt' : stageAfter k₂ (cnfVal εF J₂) < cnfVal εF ((some w, f) :: t) :=
              lt_of_lt_of_le hcmp ((le_sum_iff epsilon_jump hU.2.1.sorted
                (Expr.val_eps epsilon_jump w) (w.val_ge_coreBound epsilon_jump)).mpr le_rfl)
            change stageAfter k₂ (cnfVal εF J₂) < stageAfter k₁ (cnfVal εF ((some w, f) :: t))
            rw [← hy_SA]
            exact (stageAfter_normal k₁).strictMono hgt'
      · rw [if_neg hlt]
        by_cases hgt : k₂ < k₁
        · rw [if_pos hgt]
          have hy_fix : stage εF k₂ (stageAfter k₁ (cnfVal εF J₁)) = stageAfter k₁ (cnfVal εF J₁) :=
            stage_fixes_lower hgt _
          have hy_SA : stageAfter k₂ (stageAfter k₁ (cnfVal εF J₁)) = stageAfter k₁ (cnfVal εF J₁) :=
            stageAfter_fixed_of_stage_fixed (stageAfter_gt_core k₁ _) hy_fix
          have hy_eps : (ω : O) ^ stageAfter k₁ (cnfVal εF J₁) = stageAfter k₁ (cnfVal εF J₁) :=
            stageAfter_eps k₁ _
          have hy_core : coreBound < stageAfter k₁ (cnfVal εF J₁) := stageAfter_gt_core k₁ _
          have hnfix₁ := stageAfter_cnf_nfix hU
          rcases J₂ with _ | ⟨⟨_ | w, f⟩, t⟩
          · exact absurd rfl hV.2.2.2.2.1
          · have hlt' : cnfVal εF ((none, f) :: t) < stageAfter k₁ (cnfVal εF J₁) :=
              (none_small hV.2.1.sorted).trans hy_core
            exact ((stageAfter_normal k₂).strictMono hlt').trans_eq hy_SA
          · have gw : GoodE w :=
              ⟨hV.2.1.sorted.1.1, hV.2.1.clean.1, hV.2.1.fine _ _ List.mem_cons_self w rfl⟩
            have hcmp := cmpUninsBase_spec hU (pureD_ok gw)
            rw [pureD_rank] at hcmp
            dsimp only []
            cases heq : cmpUninsBase k₁ J₁ (pureD w) with
            | gt =>
              rw [heq] at hcmp
              have hlt' : cnfVal εF ((some w, f) :: t) < stageAfter k₁ (cnfVal εF J₁) := by
                by_contra h
                exact hcmp.not_ge ((le_sum_iff epsilon_jump hV.2.1.sorted hy_eps hy_core.le).mp (not_lt.mp h))
              exact ((stageAfter_normal k₂).strictMono hlt').trans_eq hy_SA
            | eq =>
              rw [heq] at hcmp
              exact absurd hcmp.symm (expr_avoids_nonfixed (stageAfter_mem k₁ _) hy_core hnfix₁ w.wt w le_rfl gw.wf)
            | lt =>
              rw [heq] at hcmp
              have hgt' : stageAfter k₁ (cnfVal εF J₁) < cnfVal εF ((some w, f) :: t) :=
                lt_of_lt_of_le hcmp ((le_sum_iff epsilon_jump hV.2.1.sorted
                  (Expr.val_eps epsilon_jump w) (w.val_ge_coreBound epsilon_jump)).mpr le_rfl)
              change stageAfter k₁ (cnfVal εF J₁) < stageAfter k₂ (cnfVal εF ((some w, f) :: t))
              rw [← hy_SA]
              exact (stageAfter_normal k₂).strictMono hgt'
        · rw [if_neg hgt]
          have hk : k₁ = k₂ := by omega
          subst hk
          have hcmp := (cmpFuel_correct epsilon_jump (cnfWt J₁ + cnfWt J₂ + 1)).2.2
            J₁ J₂ hU.2.1.sorted hV.2.1.sorted (Nat.lt_succ_self _)
          cases heq : cmpCnfFuel (cnfWt J₁ + cnfWt J₂ + 1) J₁ J₂ with
          | lt => rw [heq] at hcmp; exact (stageAfter_normal k₁).strictMono hcmp
          | eq => rw [heq] at hcmp; exact congrArg (stageAfter k₁) hcmp
          | gt => rw [heq] at hcmp; exact (stageAfter_normal k₁).strictMono hcmp

/-- **Canonical uniqueness of `UDesc`**: valid extended descriptions of equal rank are equal. -/
theorem UDesc.unique {U V : UDesc} (hU : U.Ok) (hV : V.Ok) (heq : U.rank = V.rank) : U = V := by
  cases U with
  | base D =>
    cases V with
    | base E => exact congrArg UDesc.base (Gen.Desc.unique hU hV heq)
    | unins k J =>
      exact absurd heq (desc_avoids_nonfixed hV.1 (stageAfter_mem k _)
        (stageAfter_gt_core k _) (stageAfter_cnf_nfix hV) hU)
  | unins k₁ J₁ =>
    cases V with
    | base D =>
      exact absurd heq.symm (desc_avoids_nonfixed hU.1 (stageAfter_mem k₁ _)
        (stageAfter_gt_core k₁ _) (stageAfter_cnf_nfix hU) hV)
    | unins k₂ J₂ =>
      have hk : k₁ = k₂ := by
        by_contra hne
        have hcmp := cmpU_spec hU hV
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · dsimp only [cmpU] at hcmp
          rw [if_pos hlt] at hcmp
          cases hJ : J₁ with
          | nil => exact hU.2.2.2.2.1 hJ
          | cons hd t =>
            rw [hJ] at hcmp heq
            rcases hd with ⟨_ | w, f⟩
            · dsimp only [] at hcmp; exact (ne_of_lt hcmp) heq
            · dsimp only [] at hcmp
              cases hc : (cmpUninsBase k₂ J₂ (pureD w)).swap with
              | lt => rw [hc] at hcmp; exact (ne_of_lt hcmp) heq
              | gt => rw [hc] at hcmp; exact (ne_of_gt hcmp) heq
              | eq =>
                have gw : GoodE w := by
                  rw [hJ] at hU
                  exact ⟨hU.2.1.sorted.1.1, hU.2.1.clean.1, hU.2.1.fine _ _ List.mem_cons_self w rfl⟩
                have h2 := compares_swap (cmpUninsBase_spec hV (pureD_ok gw))
                rw [hc, pureD_rank] at h2
                exact expr_avoids_nonfixed (stageAfter_mem k₂ _) (stageAfter_gt_core k₂ _)
                  (stageAfter_cnf_nfix hV) w.wt w le_rfl gw.wf h2
        · dsimp only [cmpU] at hcmp
          rw [if_neg (not_lt.mpr hgt.le), if_pos hgt] at hcmp
          cases hJ : J₂ with
          | nil => exact hV.2.2.2.2.1 hJ
          | cons hd t =>
            rw [hJ] at hcmp heq
            rcases hd with ⟨_ | w, f⟩
            · dsimp only [] at hcmp; exact (ne_of_gt hcmp) heq
            · dsimp only [] at hcmp
              cases hc : cmpUninsBase k₁ J₁ (pureD w) with
              | lt => rw [hc] at hcmp; exact (ne_of_lt hcmp) heq
              | gt => rw [hc] at hcmp; exact (ne_of_gt hcmp) heq
              | eq =>
                have gw : GoodE w := by
                  rw [hJ] at hV
                  exact ⟨hV.2.1.sorted.1.1, hV.2.1.clean.1, hV.2.1.fine _ _ List.mem_cons_self w rfl⟩
                have h2 := cmpUninsBase_spec hU (pureD_ok gw)
                rw [hc, pureD_rank] at h2
                exact expr_avoids_nonfixed (stageAfter_mem k₁ _) (stageAfter_gt_core k₁ _)
                  (stageAfter_cnf_nfix hU) w.wt w le_rfl gw.wf h2.symm
      subst hk
      have hval : cnfVal εF J₁ = cnfVal εF J₂ := (stageAfter_normal k₁).strictMono.injective heq
      have hJeq := (unique_pair epsilon_jump (cnfWt J₁ + 1)).2 J₁ J₂ (Nat.lt_succ_self _)
        hU.2.1.clean hV.2.1.clean hU.2.1.sorted hV.2.1.sorted hval
      rw [hJeq]

/-! ## Part 2: Gap-free walk-name compiler `uninsNameC` / `nameUC` -/

theorem lifted_add (T : ℕ → Pat) (k m : ℕ) : lifted (lifted T k) m = lifted T (k + m) := by
  unfold lifted
  rw [← Function.iterate_add_apply, Nat.add_comm]

theorem writeF_spareAtK {T : ℕ → Pat} {F : O → O} (g : Jumps T F) {k i n : ℕ}
    {u v : Expr} {s : Cnf} (hki : k ≤ i) (pw : Fine 0 (.move i u v s))
    (cl : Clean F (.move i u v s)) (l : lastStage (.move i u v s) ≤ n) :
    ∃ r, Hits (writeF T (.move i u v s)) r ∧
      Spare (ceilingRows T n) (upgrade (lifted T k)) r.1 ((Expr.move i u v s).val F) := by
  obtain ⟨pr, cu, cv, cs, ss⟩ := cl
  obtain ⟨_, pu, pv, ps⟩ := pw
  have a := l
  rw [lastStage] at a
  simp only [max_le_iff] at a
  obtain ⟨A, h₁, g₁⟩ := (writeF_aux g n (u.wt + 1)).1 i u (by omega) a.2.1 pu cu
  obtain ⟨B, h₂, g₂⟩ := (writeF_aux g n (v.wt + 1)).1 i v (by omega) a.2.2.1 pv cv
  obtain ⟨C, h₃, g₃⟩ := (writeF_aux g n (cnfWt s + 1)).2 i s (by omega) a.2.2.2 ps cs ss
  obtain ⟨out, R, y⟩ := record_spareR g g₁ g₂ g₃ pr a.1
  refine ⟨out, ?_, y.shorten ?_⟩
  · rw [writeF]
    exact h₁.next (h₂.next (h₃.next R))
  · have hup := upgrade_stage (lifted T k) A.1 B.1 (slot out.1) (i - k)
    rw [lifted_add T k (i - k), Nat.add_sub_cancel' hki] at hup
    exact hup

def uninsName (k : ℕ) (J : Cnf) : Trial (List Step) :=
  let N := max k (lastSum J)
  match J with
  | (some (.move i u v s), _) :: _ =>
    (writeF epsStep (.move i u v s)).thenDo fun r =>
      (writeFS epsStep J).thenDo fun c =>
        ((debitR r.1 c.1).thenDo fun e => spendR (lifted epsStep k) r.1 (e.getD [])).thenDo fun Y =>
          atRootR epsStep N Y
  | _ =>
    (writeFS epsStep J).thenDo fun c =>
      (spendR (lifted epsStep k) factorRows c.1).thenDo fun Y =>
        atRootR epsStep N Y

/-- Fast walk-name trial for `stageAfter k (cnfVal εF J)` using `writeC`/`writeCS` (no tape scan). -/
def uninsNameC (k : ℕ) (J : Cnf) : Trial (List Step) :=
  let N := max k (lastSum J)
  match J with
  | (some (.move i u v s), _) :: _ =>
    (writeC epsStep (.move i u v s)).thenDo fun r =>
      (writeCS epsStep J).thenDo fun c =>
        ((debitR r.1 c.1).thenDo fun e => spendR (lifted epsStep k) r.1 (e.getD [])).thenDo fun Y =>
          atRootR epsStep N Y
  | _ =>
    (writeCS epsStep J).thenDo fun c =>
      (spendR (lifted epsStep k) factorRows c.1).thenDo fun Y =>
        atRootR epsStep N Y

theorem uninsNameC_hits {k : ℕ} {J : Cnf} {m : List Step} (h : Hits (uninsName k J) m) :
    Hits (uninsNameC k J) m := by
  unfold uninsName at h
  unfold uninsNameC
  dsimp only [] at h ⊢
  cases J with
  | nil =>
    obtain ⟨c, hc, h⟩ := hits_split h
    exact (writeCS_hits epsStep [] hc).next h
  | cons hd tl =>
    rcases hd with ⟨o, f⟩
    cases o with
    | none =>
      obtain ⟨c, hc, h⟩ := hits_split h
      exact (writeCS_hits epsStep ((none, f) :: tl) hc).next h
    | some w =>
      cases w with
      | seed =>
        obtain ⟨c, hc, h⟩ := hits_split h
        exact (writeCS_hits epsStep ((some .seed, f) :: tl) hc).next h
      | move i u v s =>
        obtain ⟨r, hr, h⟩ := hits_split h
        obtain ⟨c, hc, h⟩ := hits_split h
        exact (writeC_hits epsStep (.move i u v s) hr).next
          ((writeCS_hits epsStep ((some (.move i u v s), f) :: tl) hc).next h)

theorem uninsName_hits {k : ℕ} {J : Cnf} (hU : (UDesc.unins k J).Ok) :
    ∃ m, Hits (uninsName k J) m ∧
      denotesC epsStep (max k (lastSum J), m) (stageAfter k (cnfVal εF J)) := by
  obtain ⟨hk, gJ, fJ, pJ, ne, _⟩ := hU
  have g := epsilon_jump
  have jk := support g k
  set N := max k (lastSum J) with hN
  have hB : Block (ceilingRows epsStep N) (ceilingAt (stage εF N)) :=
    ceiling_block (support g N)
  have hfine : FineSum k J := fineSum_of fJ pJ
  obtain ⟨s, hs, ws⟩ := (writeF_aux g N (cnfWt J + 1)).2 k J (Nat.lt_succ_self _)
    (le_max_right k (lastSum J)) hfine gJ.clean gJ.sorted
  have htail_eps : EpsilonRange (tailF (stage εF k) coreBound) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [tail_zero]; exact core_power
    · obtain ⟨ξ, rfl⟩ := one_add_form hx
      rw [tail_add]
      exact jk.eps _
  have om : ω ≤ cnfVal εF J := omega_le_sum pJ ne
  have htail_val : tailF (stage εF k) coreBound (0 + cnfVal εF J) = stageAfter k (cnfVal εF J) := by
    rw [zero_add]
    exact pre_absorb _ _ (Ordinal.one_add_of_omega0_le om)
  unfold uninsName
  dsimp only []
  rcases J with _ | ⟨⟨_ | w, e⟩, t⟩
  · exact absurd rfl ne
  · have sp : Spare (ceilingRows epsStep N) (upgrade (lifted epsStep k)) factorRows
        (tailF (stage εF k) coreBound 0) := by
      rw [tail_zero]
      exact (root_spare g (le_max_left k _)).shorten (upgrade_large (lifted epsStep k) (slot factorRows))
    obtain ⟨Y, hY, sy⟩ := spend_totalR hB (tail_adv jk core_power) htail_eps sp ws.cost
      (fun r hr _ => (none_small gJ.sorted).trans (by rw [tail_zero] at hr; exact hr))
    rw [htail_val] at sy
    obtain ⟨ms, q, z⟩ := atRootR_hits g (sy.here jk.toSegment)
    obtain ⟨_, _, y, e', m, _⟩ := nameCut_sound g z
    rw [hasRankRaw_unique e' sy.block.rank] at m
    exact ⟨ms, hs.next (hY.next q), m⟩
  · cases w with
    | seed =>
      have sp : Spare (ceilingRows epsStep N) (upgrade (lifted epsStep k)) factorRows
          (tailF (stage εF k) coreBound 0) := by
        rw [tail_zero]
        exact (root_spare g (le_max_left k _)).shorten (upgrade_large (lifted epsStep k) (slot factorRows))
      obtain ⟨Y, hY, sy⟩ := spend_totalR hB (tail_adv jk core_power) htail_eps sp ws.cost
        (fun r hr hfr => by
          rw [tail_zero] at hr
          have heps_r : (ω : O) ^ r = r := by
            have := htail_eps r
            rwa [hfr] at this
          by_contra h
          have hle := (le_sum_iff g gJ.sorted heps_r hr.le).mp (not_lt.mp h)
          exact hr.not_ge hle)
      rw [htail_val] at sy
      obtain ⟨ms, q, z⟩ := atRootR_hits g (sy.here jk.toSegment)
      obtain ⟨_, _, y, e', m, _⟩ := nameCut_sound g z
      rw [hasRankRaw_unique e' sy.block.rank] at m
      exact ⟨ms, hs.next (hY.next q), m⟩
    | move i u v s =>
      have hki : k ≤ i := (fJ _ _ List.mem_cons_self _ rfl).1
      have lw : lastStage (.move i u v s) ≤ N :=
        (le_max_left _ _).trans (le_max_right k (lastSum ((some (.move i u v s), e) :: t)))
      obtain ⟨r, hr, sp⟩ := writeF_spareAtK g hki
        (gJ.fine _ _ List.mem_cons_self _ rfl) gJ.clean.1 lw
      have wc : (Expr.move i u v s).val εF ≤ cnfVal εF ((some (.move i u v s), e) :: t) :=
        (le_sum_iff g gJ.sorted (Expr.val_eps g _) ((Expr.move i u v s).val_ge_coreBound g)).mpr le_rfl
      have ji := support g i
      have hdat := head_data g i u v s
      have hfixi : stage εF i ((Expr.move i u v s).val εF) = (Expr.move i u v s).val εF :=
        base_fix_of_sec (u.val εF) ji.normal (ji.eps.pos 0) (v.val_pos g) hdat.2
      have hfixk : stage εF k ((Expr.move i u v s).val εF) = (Expr.move i u v s).val εF :=
        le_antisymm ((stage_mono g hki _).trans_eq hfixi) jk.normal.strictMono.le_apply
      have hSA : stageAfter k (cnfVal εF ((some (.move i u v s), e) :: t)) =
          stage εF k (cnfVal εF ((some (.move i u v s), e) :: t)) := by
        unfold stageAfter
        have hgt : coreBound < (Expr.move i u v s).val εF :=
          (u.val_ge_coreBound g).trans_lt hdat.1
        have h1 : (1 : O) < (Expr.move i u v s).val εF :=
          one_lt_omega0.trans_le (epsilon_ge (Expr.val_eps g _))
        have hpr := isPrincipal_add_omega0_opow ((Expr.move i u v s).val εF)
        rw [Expr.val_eps g _] at hpr
        have hoff : offset (stage εF k) coreBound ≤ coreBound + 1 :=
          (offset_spec jk.normal coreBound).2 ((lt_add_one coreBound).trans_le jk.normal.strictMono.le_apply)
        have hlt_w : offset (stage εF k) coreBound < (ω : O) ^ ((Expr.move i u v s).val εF + e.repr) :=
          (hoff.trans_lt (hpr hgt h1)).trans_le (by
            rw [opow_add, Expr.val_eps g _]
            exact Ordinal.le_mul_left _ (opow_pos _ omega0_pos))
        change stage εF k (offset (stage εF k) coreBound + ((ω : O) ^ ((Expr.move i u v s).val εF + e.repr) + cnfVal εF t)) = _
        rw [← add_assoc, add_opow_absorb hlt_w]
        rfl
      obtain ⟨Y, hY, sy⟩ := spend_fixedR hB jk.advances jk.eps sp ws.cost hfixk wc
        (fun x lt fx => by
          have fx : stage εF k x = x := fx
          have es : (ω : O) ^ x = x := by
            have h := jk.eps x
            rwa [fx] at h
          refine lt_of_not_ge fun h => ?_
          exact absurd ((le_sum_iff g gJ.sorted es
            (((Expr.move i u v s).val_ge_coreBound g).trans lt.le)).mp h) (not_le.mpr lt))
      obtain ⟨ms, q, z⟩ := atRootR_hits g (sy.here jk.toSegment)
      obtain ⟨_, _, y, e', m, _⟩ := nameCut_sound g z
      rw [hasRankRaw_unique e' sy.block.rank, ← hSA] at m
      exact ⟨ms, hr.next (hs.next (hY.next q)), m⟩

/-- Gap-free walk-name compiler for all `UDesc`: uses `Gen.nameC` on `.base D` (no `Far` gap)
and `uninsNameC` on `.unins k J` (no scan over tape codes). -/
def nameUC (fuel : ℕ) : UDesc → Option CutAddr
  | .base D => nameC fuel D
  | .unins k J => ((uninsNameC k J).run fuel).map fun m => toE (max k (lastSum J), m)

theorem nameUC_sound {fuel : ℕ} {U : UDesc} {i : CutAddr} (ok : U.Ok)
    (h : nameUC fuel U = some i) : denotesE epsStep i U.rank := by
  cases U with
  | base D => exact nameC_sound ok h
  | unins k J =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨m', hit, d⟩ := uninsName_hits ok
    obtain rfl := trial_value (uninsNameC_hits hit) hm
    exact denotesE_of d

/-- **Unconditional halting of `nameUC`**: every valid `UDesc` is named, with no `Far` gap. -/
theorem nameUC_total {U : UDesc} (ok : U.Ok) : Some' fun fuel => nameUC fuel U := by
  cases U with
  | base D => exact nameC_total ok
  | unins k J =>
    obtain ⟨m, hit, _⟩ := uninsName_hits ok
    obtain ⟨N, hN⟩ := uninsNameC_hits hit
    refine ⟨N, fun fuel hf => ?_⟩
    change (((uninsNameC k J).run fuel).map _).isSome = true
    rw [(uninsNameC k J).stays hf hN]
    rfl

/-! ## Part 3: Canonical tapes `tapeU` -/

/-- A body `U` reads as the extended description `V`. -/
structure ReadsU (U : Pat) (V : UDesc) : Prop where
  block : Block U V.rank
  ok : V.Ok
  pos : 0 < U.length

theorem ReadsU.unique {U : Pat} {V₁ V₂ : UDesc} (a : ReadsU U V₁) (b : ReadsU U V₂) :
    V₁ = V₂ :=
  UDesc.unique a.ok b.ok (hasRankRaw_unique a.block.rank b.block.rank)

/-- Direct recursive canonical body for every `UDesc` (no search). -/
def tapeU : UDesc → Pat
  | .base D => tapeD D
  | .unins k J => blkS (lifted epsStep k) (factorRows ++ lifted epsStep k (slot factorRows)) J

/-- **Every valid `UDesc` is the rank of an explicit canonical tape.** -/
theorem tapeU_reads {V : UDesc} (ok : V.Ok) : ReadsU (tapeU V) V := by
  cases V with
  | base D =>
    have r := tapeD_reads ok
    exact ⟨r.block, r.ok, r.len⟩
  | unins k J =>
    have jk := support epsilon_jump k
    have l0 : 0 < factorRows.length := by simp [factorRows]
    have b0 : Block (factorRows ++ lifted epsStep k (slot factorRows))
        (stage εF k (offset (stage εF k) coreBound)) := by
      have b := jk.step factor_block core_power l0
      rwa [next_offset jk.normal] at b
    obtain ⟨b, l⟩ := blkS_block J jk b0 (by rw [List.length_append]; omega)
    exact ⟨b, ok, l⟩

/-- **Equal ranks, equal canonical tapes.** -/
theorem tapeU_inj {V₁ V₂ : UDesc} (a : V₁.Ok) (b : V₂.Ok) :
    tapeU V₁ = tapeU V₂ ↔ V₁.rank = V₂.rank := by
  constructor
  · intro h
    exact hasRankRaw_unique (tapeU_reads a).block.rank (h ▸ (tapeU_reads b).block.rank)
  · intro h
    rw [UDesc.unique a b h]

/-- **The ranks of extended descriptions are exactly the ranks of their canonical tapes.** -/
theorem describedU_iff {x : O} :
    (∃ V : UDesc, V.Ok ∧ V.rank = x) ↔ ∃ V : UDesc, V.Ok ∧ HasRankRaw (stem ++ tapeU V) x :=
  ⟨fun ⟨V, ok, e⟩ => ⟨V, ok, e ▸ (tapeU_reads ok).block.rank⟩,
   fun ⟨V, ok, h⟩ => ⟨V, ok, hasRankRaw_unique (tapeU_reads ok).block.rank h⟩⟩

/-! ## Part 4: Raw-tape reader `readU`, completeness on `UninsBase`, `cmpUT`, `canonU` -/

/-- Decidable check that an expression's value is at most `D.rank`. -/
def belowD (D : GDesc) (w : Expr) : Bool := (cmpG (pureD w) D != .gt)

theorem belowD_spec {D : GDesc} {w : Expr} (hD : D.Ok) (hw : GoodE w) (h : belowD D w = true) :
    w.val εF ≤ D.rank := by
  have hc := cmpG_spec (pureD_ok hw) hD
  rw [pureD_rank] at hc
  unfold belowD at h
  cases heq : cmpG (pureD w) D with
  | lt => rw [heq] at hc; exact hc.le
  | eq => rw [heq] at hc; exact hc.le
  | gt => rw [heq] at h; simp at h

theorem belowD_of_le {D : GDesc} {w : Expr} (hD : D.Ok) (hw : GoodE w) (hle : w.val εF ≤ D.rank) :
    belowD D w = true := by
  have hc := cmpG_spec (pureD_ok hw) hD
  rw [pureD_rank] at hc
  unfold belowD
  cases heq : cmpG (pureD w) D with
  | lt => rfl
  | eq => rfl
  | gt => rw [heq] at hc; exact absurd hle (not_le.mpr hc)

/-- A step candidate inside an uninscribed stage-`k` word: either an uninscribed stage `i ≤ k`
or an inscribed step of stage `i < k` with parts `≤ D.rank`. -/
inductive UCand where
  | unins (i : ℕ)
  | ins (x : Cand)

def UCand.step : UCand → ℕ → Pat
  | .unins i => lifted epsStep i
  | .ins x => x.step

def UCand.isTop (k : ℕ) : UCand → Bool
  | .unins i => decide (i = k)
  | .ins _ => false

noncomputable def UCand.fn : UCand → O → O
  | .unins i => stage εF i
  | .ins x => level (x.2.1.val εF) (stage εF x.1) (x.2.2.1.val εF)

/-- Semantic invariant for a step candidate `x` relative to base `D` and top stage `k`. -/
structure UCandOK (D : GDesc) (k : ℕ) (x : UCand) : Prop where
  jumps : Jumps x.step x.fn
  top_eq : x.isTop k = true → x.fn = stage εF k
  low_fix : x.isTop k = false → ∀ p, D.rank < p → p ∈ Set.range (stage εF k) → x.fn p = p

/-- Bounded list of step candidates in a word `S` at slot `j` for stage `k`. -/
def ucands (n : ℕ) (D : GDesc) (k : ℕ) (j : ℕ) (S : Pat) : List UCand :=
  ((List.range (k + 1)).map UCand.unins) ++
  ((cands (treeG n) j S).filter fun x =>
    decide (x.1 < k) && belowD D x.2.1 && belowD D x.2.2.1).map UCand.ins

theorem asExpr_good {D : GDesc} {w : Expr} (ok : D.Ok) (h : asExpr D = some w) :
    GoodE w ∧ D.rank = w.val εF := by
  cases D with
  | low _ => cases h
  | idx c =>
    cases c with
    | nil => cases h
    | cons hd tl =>
      rcases hd with ⟨o, e⟩
      cases o with
      | none => cases h
      | some u =>
        cases tl with
        | cons _ _ => cases h
        | nil =>
          simp only [asExpr] at h
          split at h
          next he =>
            obtain rfl := Option.some.inj h
            have he0 : e = 0 := Subtype.ext he
            subst he0
            obtain ⟨gc, _, _, _, _, hEq⟩ := ok
            have gw : GoodE u :=
              ⟨gc.sorted.1.1, gc.clean.1, gc.fine _ _ List.mem_cons_self u rfl⟩
            refine ⟨gw, ?_⟩
            change ε_ ((ω : O) ^ (u.val εF + (0 : NONote).repr) + 0) = u.val εF
            rw [zero_repr, add_zero, add_zero, Expr.val_eps epsilon_jump, expr_fixed u]
          next => cases h

theorem ucands_ok {n k j : ℕ} {D : GDesc} {S : Pat} (hD : D.Ok) :
    ∀ x ∈ ucands n D k j S, UCandOK D k x := by
  intro x hx
  unfold ucands at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hle : i ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    refine ⟨support epsilon_jump i, fun ht => ?_, fun hf p _ hp => ?_⟩
    · simp only [UCand.isTop, decide_eq_true_eq] at ht
      subst ht; rfl
    · simp only [UCand.isTop, decide_eq_false_iff_not] at hf
      have hik : i < k := lt_of_le_of_ne hle hf
      exact (stage_large_mem epsilon_jump hik hp).1
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hmem, hfilt⟩ := List.mem_filter.mp hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfilt
    obtain ⟨⟨hik, hbu⟩, hbv⟩ := hfilt
    simp only [cands, List.mem_flatMap, List.mem_filterMap] at hmem
    obtain ⟨t, _, i, _, a, _, b, _, hca⟩ := hmem
    unfold candAt at hca
    dsimp only [] at hca
    split at hca
    swap
    · cases hca
    obtain ⟨u, hu, hca⟩ := Option.bind_eq_some_iff.mp hca
    obtain ⟨v, hv, hEq⟩ := Option.map_eq_some_iff.mp hca
    obtain ⟨Dp, hDp, hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq, hDq, hv⟩ := Option.bind_eq_some_iff.mp hv
    have rP := treeG_sound hDp
    have rQ := treeG_sound hDq
    obtain ⟨gu, eu⟩ := asExpr_good rP.ok hu
    obtain ⟨gv, ev⟩ := asExpr_good rQ.ok hv
    subst hEq
    dsimp only [] at hik hbu hbv
    have bP : Block _ (u.val εF) := eu ▸ rP.block
    have bQ : Block _ (v.val εF) := ev ▸ rQ.block
    have hu_le : u.val εF ≤ D.rank := belowD_spec hD gu hbu
    have hv_le : v.val εF ≤ D.rank := belowD_spec hD gv hbv
    refine ⟨linked_level bP bQ (support epsilon_jump i), fun ht => Bool.noConfusion ht, fun _ p hp hmemp => ?_⟩
    have ji := support epsilon_jump i
    have hdiag : Diag (u.val εF) (stage εF i) p = p :=
      (stage_large_mem epsilon_jump hik hmemp).2 _ (hu_le.trans_lt hp)
    have hmem_sec := (diag_eq_self_iff (u.val εF) ji.normal (ji.eps.pos 0)
      (zero_le.trans_lt ((v.val_pos epsilon_jump).trans_le (hv_le.trans_lt hp).le))).mp hdiag
    exact (sec_fix (u.val εF) ji.normal (ji.eps.pos 0) (hv_le.trans_lt hp) hmem_sec).1

/-- Parse a single atom in step `x` at slot `j`. -/
def uatom (n : ℕ) (D : GDesc) (k : ℕ) (b : Bool) (x : UCand) (j : ℕ) (S : Pat) : Option Cnf :=
  if b = true ∧ x.isTop k = false then none
  else if S = x.step j then
    if x.isTop k = true then some [(none, 0)] else some []
  else
    let X := unl (j - 3) (j - 4 + (x.step j).length) (S.drop (x.step j).length)
    if S = Product.placed x.step X j then
      (((treeG n X).bind asExpr).bind fun w =>
        if x.isTop k = true then if fineB k w = true then some [(some w, 0)] else none
        else if belowD D w = true then some [] else none).orElse fun _ =>
      (smallG n X).map fun f => if x.isTop k = true then [(none, f)] else []
    else none

/-- Parse a closed subword (`cap`, `inn`, or `ptr`) using recursive reader `rec`. -/
def ushut (rec : Bool → ℕ → Pat → Option Cnf) (j : ℕ) (S : Pat) : Option Cnf :=
  let T := S.dropLast
  let W := T.dropLast
  (if S = T ++ [nodeRow j (j + T.length)] then
    (rec false j T).bind fun c => if c.isEmpty then none else some (cnfMulPow c nOne)
  else none).orElse fun _ =>
  if T = W ++ [nodeRow j (j + W.length)] then
    (if S = T ++ [nodeRow (j + W.length) (j + W.length + 1)] then
      (rec false j W).bind fun c => if c.isEmpty then none else some (cnfMulPow c omegaNote)
    else none).orElse fun _ =>
    (List.range W.length).findSome? fun q =>
      if S = T ++ [nodeRow (j + q) (j + W.length + 1)] then
        (rec false j (W.take q)).bind fun a =>
          (rec false (j + q) (W.drop q)).bind fun c =>
            if (cnfAdd a c).isEmpty then none else some (cnfMulPow (cnfAdd a c) omegaNote)
      else none
  else none

/-- Parse a mixed uninscribed stage-`k` word at slot `j`. When `b = true`, the word must end
at an exact point of `stage εF k`. -/
def uword (n : ℕ) (cs : List UCand) (D : GDesc) (k : ℕ) :
    ℕ → Bool → ℕ → Pat → Option Cnf
  | 0, _, _, _ => none
  | fuel + 1, b, j, S =>
    (cs.findSome? fun x => uatom n D k b x j S).orElse fun _ =>
    (ushut (uword n cs D k fuel) j S).orElse fun _ =>
    (List.range S.length).findSome? fun m =>
      (uword n cs D k fuel false j (S.take m)).bind fun a =>
        (uword n cs D k fuel b (j + m) (S.drop m)).map fun c => cnfAdd a c

/-- Combine base `D`, operation `o`, stage `k ≥ 1`, and word increment `c` into a normalized `UDesc`. -/
def finishU (o : Op) (k : ℕ) (D : GDesc) (c : Cnf) : Option UDesc :=
  (opAmt o c).bind fun d =>
    if d.isEmpty then none
    else match D with
      | .idx _ => some (uninsNorm k (cnfAdd (idxDU k D) d))
      | .low _ => if leadGtCoreB d then some (uninsNorm k d) else none

/-- Raw-tape reader extending `treeG` with uninscribed stage-`k` (`k ≥ 1`) rows over `TreeBase`
bases and mixed words. -/
def readU (n : ℕ) (U : Pat) : Option UDesc :=
  ((treeG n U).map UDesc.base).orElse fun _ =>
  (List.range U.length).findSome? fun m =>
    [Op.opn, Op.cls, Op.inn].findSome? fun o =>
      (cutOp o m U).bind fun S =>
        (treeG n (U.take m)).bind fun D =>
          ((List.range S.length).map (· + 1)).findSome? fun k =>
            let cs := ucands n D k (slot (U.take m)) S
            (uword n cs D k (S.length + 1) (decide (o = .opn)) (slot (U.take m)) S).bind
              (finishU o k D)

/-! ### Soundness of `uword` and `readU` -/

theorem top_exact {L : ℕ → Pat} {G : O → O} {S : ℕ → Pat} {z β : O}
    (j : Jumps L G) (e : (ω : O) ^ z = z) (h : 0 < β)
    (w : ∀ {F' : O → O}, Advances L F' → Segment S ∧ Acts S F' β) :
    Exact G z S β := fun V α r hV l m => by
  have act := (w (tail_adv j m.eps)).2
  have b := act (a := 0) (by rw [tail_zero]; exact hV) l
  rwa [zero_add, m.shift j e β h] at b

theorem Exact.two_right {G : O → O} {z β β' : O} {S S' : ℕ → Pat}
    (s : Pass G z S β) (t : Exact G z S' β') : Exact G z (two S S') (β + β') := by
  intro V α r hV l m
  obtain ⟨r1, b1, m1, _⟩ := s.move hV l m
  have b2 := t b1 (by rw [List.length_append]; omega) m1
  rw [add_assoc] at b2
  rw [two_at]
  exact b2

theorem Pass.cap_exact {L : ℕ → Pat} {G : O → O} {S : ℕ → Pat} {z β : O}
    (j : Jumps L G) (e : (ω : O) ^ z = z) (s : Pass G z S β) (h : 0 < β) :
    Exact G z (capStep S) (β * ω) := fun V α r hV l m => by
  rw [cap_eq]
  exact s.close j e h hV l m

theorem desc_rank_eps (D : GDesc) : (ω : O) ^ D.rank = D.rank := by
  cases D with
  | low f => exact eps_range f.repr
  | idx c => exact eps_range (cnfVal εF c)

/-- Bundled semantic soundness for a parsed subword `S` at slot `j`. -/
def UWordSem (D : GDesc) (k : ℕ) (b : Bool) (j : ℕ) (S : Pat) (c : Cnf) : Prop :=
  ∃ (seg : ℕ → Pat) (f : O → O),
    seg j = S ∧
    Moves seg f ∧
    Pass (stage εF k) D.rank seg (cnfVal εF c) ∧
    (b = true → Exact (stage εF k) D.rank seg (cnfVal εF c)) ∧
    Good c ∧
    Digs (Fine k) c ∧
    (b = true → c ≠ [])

theorem cnfVal_pos_of_ne {c : Cnf} (h : c ≠ []) : 0 < cnfVal εF c := by
  rcases c with _ | ⟨⟨_ | w, e⟩, t⟩
  · exact absurd rfl h
  · exact lt_of_lt_of_le (opow_pos _ omega0_pos) le_self_add
  · exact lt_of_lt_of_le (opow_pos _ omega0_pos) le_self_add

theorem cnfMulPow_fine {k : ℕ} {c : Cnf} {f : NONote} (fc : Digs (Fine k) c) :
    Digs (Fine k) (cnfMulPow c f) := by
  rcases c with _ | ⟨⟨o, e⟩, t⟩
  · exact fc
  · change Digs (Fine k) (if (0 : NONote) < f then [(o, e + f)] else (o, e) :: t)
    split
    · intro o' e' m w ow
      obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      exact fc _ e List.mem_cons_self w ow
    · exact fc

theorem cnfMulPow_ne {c : Cnf} {f : NONote} (h : c ≠ []) : cnfMulPow c f ≠ [] := by
  rcases c with _ | ⟨⟨o, e⟩, t⟩
  · exact absurd rfl h
  · change (if (0 : NONote) < f then [(o, e + f)] else (o, e) :: t) ≠ []
    split <;> exact List.cons_ne_nil _ _

theorem cnfAdd_ne_right {a c : Cnf} (ga : Good a) (gc : Good c) (hc : c ≠ []) :
    cnfAdd a c ≠ [] := by
  intro h
  have hv := ga.val_add gc
  rw [h, cnfVal] at hv
  have hpos : (0 : O) < cnfVal εF c := cnfVal_pos_of_ne hc
  exact hpos.not_ge (le_add_self.trans_eq hv.symm)

theorem good_nil' : Good [] :=
  ⟨⟨trivial, trivial⟩, trivial, fun _ _ hm => absurd hm List.not_mem_nil⟩

theorem uatom_sound {n k j : ℕ} {D : GDesc} {b : Bool} {x : UCand} {S : Pat} {c : Cnf}
    (hk : 1 ≤ k) (hD : D.Ok) (hx : UCandOK D k x) (h : uatom n D k b x j S = some c) :
    UWordSem D k b j S c := by
  have jk := support epsilon_jump k
  have eD : (ω : O) ^ D.rank = D.rank := desc_rank_eps D
  have hlow_one : ∀ (p : O), D.rank < p → p ∈ Set.range (stage εF k) → (1 : O) < p := by
    intro p _ hp
    obtain ⟨t, rfl⟩ := hp
    exact one_lt_omega0.trans_le (epsilon_ge (jk.eps t))
  have hlow_note : ∀ (f : NONote) (p : O), D.rank < p → p ∈ Set.range (stage εF k) →
      (ω : O) ^ f.repr < p := by
    intro f p _ hp
    obtain ⟨t, rfl⟩ := hp
    have h0 : ε_ (0 : O) ≤ stage εF k t := by
      have hfix := stage_eps_fixed hk t
      rw [← hfix]
      exact epsilon_jump.normal.monotone zero_le
    have h1 : (ω : O) ^ f.repr < ε_ (0 : O) := by
      have he0 : (ω : O) ^ (ε_ (0 : O)) = ε_ (0 : O) := eps_range 0
      rw [← he0]
      exact (opow_lt_opow_iff_right one_lt_omega0).mpr (onote_repr_lt_eps0 f.1)
    exact h1.trans_le h0
  unfold uatom at h
  split at h
  · cases h
  next hnb =>
  split at h
  next hS =>
    split at h
    next htop =>
      obtain rfl := Option.some.inj h
      have hfn := hx.top_eq htop
      have jx : Jumps x.step (stage εF k) := hfn ▸ hx.jumps
      have hact : ∀ {F' : O → O}, Advances x.step F' → Segment x.step ∧ Acts x.step F' 1 :=
        fun a => ⟨a.toSegment, fun _ _ hV l => a.step hV l⟩
      have hv : cnfVal εF [(none, 0)] = 1 := by simp [cnfVal, zero_repr]
      have hex : Exact (stage εF k) D.rank x.step (cnfVal εF [(none, 0)]) := by
        rw [hv]; exact top_exact jx eD zero_lt_one hact
      refine ⟨x.step, _, hS.symm, moves_atom jx zero_lt_one hact,
        hex.pass jx eD jx.toSegment (hv ▸ zero_lt_one), fun _ => hex,
        Good.one 0, (fun _ _ hm _ ow => by
          obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
          cases ow),
        fun _ => List.cons_ne_nil _ _⟩
    next hlow =>
      have hlf : x.isTop k = false := Bool.eq_false_iff.mpr hlow
      have hbf : b = false := by
        cases b with
        | false => rfl
        | true => exact absurd ⟨rfl, hlf⟩ hnb
      obtain rfl := Option.some.inj h
      have hact : ∀ {F' : O → O}, Advances x.step F' → Segment x.step ∧ Acts x.step F' 1 :=
        fun a => ⟨a.toSegment, fun _ _ hV l => a.step hV l⟩
      have hpass : Pass (stage εF k) D.rank x.step 0 :=
        low_pass jk eD hx.jumps (hx.low_fix hlf) hlow_one fun r _ er =>
          top_pass hx.jumps er zero_lt_one hact
      refine ⟨x.step, _, hS.symm, moves_atom hx.jumps zero_lt_one hact, hpass,
        (fun hb => by rw [hbf] at hb; cases hb), good_nil', fun _ _ hm => absurd hm List.not_mem_nil,
        (fun hb => by rw [hbf] at hb; cases hb)⟩
  next _ =>
    dsimp only [] at h
    split at h
    swap
    · cases h
    next hPl =>
    set X := unl (j - 3) (j - 4 + (x.step j).length) (S.drop (x.step j).length)
    rcases orElse_split h with h | h
    · obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨Dw, hDw, hw⟩ := Option.bind_eq_some_iff.mp hw
      have rX := treeG_sound hDw
      obtain ⟨gw, ew⟩ := asExpr_good rX.ok hw
      have bX : Block X (w.val εF) := ew ▸ rX.block
      have hpow : (ω : O) ^ w.val εF = w.val εF := Expr.val_eps epsilon_jump w
      have hact : ∀ {F' : O → O}, Advances x.step F' →
          Segment (fun j => Product.placed x.step X j) ∧
          Acts (fun j => Product.placed x.step X j) F' (w.val εF) := fun a =>
        ⟨a.toSegment.placed X, fun _ _ hV l => by
          have := a.index (hpow.symm ▸ bX) hV l
          rwa [hpow] at this⟩
      split at h
      next htop =>
        split at h
        swap
        · cases h
        next hfk =>
        obtain rfl := Option.some.inj h
        have hfn := hx.top_eq htop
        have jx : Jumps x.step (stage εF k) := hfn ▸ hx.jumps
        have hv : cnfVal εF [(some w, 0)] = w.val εF := by
          change (ω : O) ^ (w.val εF + (0 : NONote).repr) + 0 = _
          rw [zero_repr, add_zero, add_zero, hpow]
        have hex : Exact (stage εF k) D.rank (fun j => Product.placed x.step X j)
            (cnfVal εF [(some w, 0)]) := by
          rw [hv]; exact top_exact jx eD (w.val_pos epsilon_jump) hact
        refine ⟨fun j => Product.placed x.step X j, _, hPl.symm,
          moves_atom jx (w.val_pos epsilon_jump) hact,
          hex.pass jx eD (jx.toSegment.placed X) (hv ▸ w.val_pos epsilon_jump),
          fun _ => hex, gw.digit 0,
          (fun o e hm u ou => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
            obtain rfl := Option.some.inj ou
            exact fineB_spec hfk gw.fine),
          fun _ => List.cons_ne_nil _ _⟩
      next hlow =>
        have hlf : x.isTop k = false := Bool.eq_false_iff.mpr hlow
        have hbf : b = false := by
          cases b with
          | false => rfl
          | true => exact absurd ⟨rfl, hlf⟩ hnb
        split at h
        swap
        · cases h
        next hbd =>
        obtain rfl := Option.some.inj h
        have hw_le : w.val εF ≤ D.rank := belowD_spec hD gw hbd
        have hpass : Pass (stage εF k) D.rank (fun j => Product.placed x.step X j) 0 :=
          low_pass jk eD hx.jumps (hx.low_fix hlf) (fun p hp _ => hw_le.trans_lt hp)
            fun r _ er => top_pass hx.jumps er (w.val_pos epsilon_jump) hact
        refine ⟨fun j => Product.placed x.step X j, _, hPl.symm,
          moves_atom hx.jumps (w.val_pos epsilon_jump) hact, hpass,
          (fun hb => by rw [hbf] at hb; cases hb), good_nil',
          fun _ _ hm => absurd hm List.not_mem_nil,
          (fun hb => by rw [hbf] at hb; cases hb)⟩
    · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      have bX : Block X ((ω : O) ^ f.repr) := smallG_sound hf
      have hact : ∀ {F' : O → O}, Advances x.step F' →
          Segment (fun j => Product.placed x.step X j) ∧
          Acts (fun j => Product.placed x.step X j) F' ((ω : O) ^ f.repr) := fun a =>
        ⟨a.toSegment.placed X, fun _ _ hV l => a.index bX hV l⟩
      by_cases htop : x.isTop k = true
      · rw [if_pos htop]
        have hfn := hx.top_eq htop
        have jx : Jumps x.step (stage εF k) := hfn ▸ hx.jumps
        have hv : cnfVal εF [(none, f)] = (ω : O) ^ f.repr := by simp [cnfVal]
        have hex : Exact (stage εF k) D.rank (fun j => Product.placed x.step X j)
            (cnfVal εF [(none, f)]) := by
          rw [hv]; exact top_exact jx eD (opow_pos _ omega0_pos) hact
        refine ⟨fun j => Product.placed x.step X j, _, hPl.symm,
          moves_atom jx (opow_pos _ omega0_pos) hact,
          hex.pass jx eD (jx.toSegment.placed X) (hv ▸ opow_pos _ omega0_pos),
          fun _ => hex, Good.one f,
          (fun _ _ hm _ ow => by
            obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
            cases ow),
          fun _ => List.cons_ne_nil _ _⟩
      · have hlf : x.isTop k = false := Bool.eq_false_iff.mpr htop
        rw [if_neg htop]
        have hbf : b = false := by
          cases b with
          | false => rfl
          | true => exact absurd ⟨rfl, hlf⟩ hnb
        have hpass : Pass (stage εF k) D.rank (fun j => Product.placed x.step X j) 0 :=
          low_pass jk eD hx.jumps (hx.low_fix hlf) (hlow_note f)
            fun r _ er => top_pass hx.jumps er (opow_pos _ omega0_pos) hact
        refine ⟨fun j => Product.placed x.step X j, _, hPl.symm,
          moves_atom hx.jumps (opow_pos _ omega0_pos) hact, hpass,
          (fun hb => by rw [hbf] at hb; cases hb), good_nil',
          fun _ _ hm => absurd hm List.not_mem_nil,
          (fun hb => by rw [hbf] at hb; cases hb)⟩

theorem uword_sound {n k : ℕ} {cs : List UCand} {D : GDesc}
    (hk : 1 ≤ k) (hD : D.Ok) (hcs : ∀ x ∈ cs, UCandOK D k x) :
    ∀ fuel b j S c, uword n cs D k fuel b j S = some c → UWordSem D k b j S c
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, b, j, S, c, h => by
    have jk := support epsilon_jump k
    have eD : (ω : O) ^ D.rank = D.rank := desc_rank_eps D
    rw [uword] at h
    rcases orElse_split h with h | h
    · obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
      exact uatom_sound hk hD (hcs x hx) h
    rcases orElse_split h with h | h
    · -- ushut
      unfold ushut at h
      dsimp only [] at h
      set T := S.dropLast
      set W := T.dropLast
      rcases orElse_split h with h | h
      · split at h
        swap
        · cases h
        next hS =>
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · cases h
        next hne =>
        obtain rfl := Option.some.inj h
        have ha_ne : a ≠ [] := by cases a <;> simp_all
        obtain ⟨segA, fA, atA, movA, passA, _, goodA, fineA, _⟩ :=
          uword_sound hk hD hcs fuel false j T a ha
        have hpos : 0 < cnfVal εF a := cnfVal_pos_of_ne ha_ne
        have hv : cnfVal εF (cnfMulPow a nOne) = cnfVal εF a * ω := by
          rw [(cnfMulPow_spec goodA.sorted nOne).2, nOne_repr, opow_one]
        have hex : Exact (stage εF k) D.rank (capStep segA) (cnfVal εF (cnfMulPow a nOne)) := by
          rw [hv]; exact Pass.cap_exact jk eD passA hpos
        refine ⟨capStep segA, limF fA, ?_, movA.cap,
          hex.pass jk eD passA.seg.cap (hv ▸ mul_pos hpos omega0_pos),
          fun _ => hex, goodA.mul nOne, cnfMulPow_fine fineA,
          fun _ => cnfMulPow_ne ha_ne⟩
        rw [capStep, atA, ← hS]
      · split at h
        swap
        · cases h
        next hT =>
        rcases orElse_split h with h | h
        · split at h
          swap
          · cases h
          next hS =>
          obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
          split at h
          · cases h
          next hne =>
          obtain rfl := Option.some.inj h
          have ha_ne : a ≠ [] := by cases a <;> simp_all
          obtain ⟨segA, fA, atA, movA, passA, _, goodA, fineA, _⟩ :=
            uword_sound hk hD hcs fuel false j W a ha
          have hpos : 0 < cnfVal εF a := cnfVal_pos_of_ne ha_ne
          have hv : cnfVal εF (cnfMulPow a omegaNote) = cnfVal εF a * (ω : O) ^ (ω : O) := by
            rw [(cnfMulPow_spec goodA.sorted omegaNote).2, omegaNote_repr]
          have hex : Exact (stage εF k) D.rank (innStep segA) (cnfVal εF (cnfMulPow a omegaNote)) := by
            rw [hv]; exact innStep_exact jk eD passA hpos
          refine ⟨innStep segA, innF fA, ?_, movA.innS,
            hex.pass jk eD (segment_inn passA.seg) (hv ▸ mul_pos hpos (opow_pos _ omega0_pos)),
            fun _ => hex, goodA.mul omegaNote, cnfMulPow_fine fineA,
            fun _ => cnfMulPow_ne ha_ne⟩
          rw [innStep, capStep, atA, ← hT, ← hS]
        · obtain ⟨q, hq, h⟩ := List.exists_of_findSome?_eq_some h
          split at h
          swap
          · cases h
          next hS =>
          obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨c', hc', h⟩ := Option.bind_eq_some_iff.mp h
          split at h
          · cases h
          next hne =>
          obtain rfl := Option.some.inj h
          have hac_ne : cnfAdd a c' ≠ [] := by cases h1 : cnfAdd a c' <;> simp_all
          obtain ⟨segA, fA, atA, movA, passA, _, goodA, fineA, _⟩ :=
            uword_sound hk hD hcs fuel false j (W.take q) a ha
          obtain ⟨segC, fC, atC, movC, passC, _, goodC, fineC, _⟩ :=
            uword_sound hk hD hcs fuel false (j + q) (W.drop q) c' hc'
          have hvadd : cnfVal εF (cnfAdd a c') = cnfVal εF a + cnfVal εF c' :=
            goodA.val_add goodC
          have hpos : 0 < cnfVal εF a + cnfVal εF c' := hvadd ▸ cnfVal_pos_of_ne hac_ne
          have hv : cnfVal εF (cnfMulPow (cnfAdd a c') omegaNote) =
              (cnfVal εF a + cnfVal εF c') * (ω : O) ^ (ω : O) := by
            rw [(cnfMulPow_spec (goodA.add goodC).sorted omegaNote).2, omegaNote_repr, hvadd]
          have hex : Exact (stage εF k) D.rank (ptrStep segA segC)
              (cnfVal εF (cnfMulPow (cnfAdd a c') omegaNote)) := by
            rw [hv]; exact ptrStep_exact jk eD passA passC hpos movA movC
          have hq_le : q ≤ W.length := (List.mem_range.mp hq).le
          have hlen_take : (W.take q).length = q := by rw [List.length_take]; exact min_eq_left hq_le
          have htwo : two segA segC j = W := by
            rw [two, atA, hlen_take, atC, List.take_append_drop]
          refine ⟨ptrStep segA segC, innF (fC ∘ fA), ?_, movA.ptrS movC,
            hex.pass jk eD (segment_ptr passA.seg passC.seg)
              (hv ▸ mul_pos hpos (opow_pos _ omega0_pos)),
            fun _ => hex, (goodA.add goodC).mul omegaNote,
            cnfMulPow_fine (fineA.add fineC),
            fun _ => cnfMulPow_ne hac_ne⟩
          rw [ptrStep, capStep, htwo, atA, hlen_take, ← hT, ← hS]
    · -- cat
      obtain ⟨m, hm, h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨segA, fA, atA, movA, passA, _, goodA, fineA, _⟩ :=
        uword_sound hk hD hcs fuel false j (S.take m) a ha
      obtain ⟨segC, fC, atC, movC, passC, exactC, goodC, fineC, neC⟩ :=
        uword_sound hk hD hcs fuel b (j + m) (S.drop m) c' hc'
      have hm_le : m ≤ S.length := (List.mem_range.mp hm).le
      have hlen_take : (S.take m).length = m := by rw [List.length_take]; exact min_eq_left hm_le
      have htwo : two segA segC j = S := by
        rw [two, atA, hlen_take, atC, List.take_append_drop]
      have hv : cnfVal εF (cnfAdd a c') = cnfVal εF a + cnfVal εF c' := goodA.val_add goodC
      refine ⟨two segA segC, fC ∘ fA, htwo, movA.two movC,
        hv ▸ passA.two passC, fun hb => hv ▸ Exact.two_right passA (exactC hb),
        goodA.add goodC, fineA.add fineC, fun hb => cnfAdd_ne_right goodA goodC (neC hb)⟩

theorem opAmt_fine {k : ℕ} {o : Op} {c d : Cnf}
    (fc : Digs (Fine k) c) (h : opAmt o c = some d) : Digs (Fine k) d := by
  cases o with
  | opn =>
    change (if c.all (fun d => d.1.isSome || decide (0 < d.2)) = true then some c else none) = some d at h
    split at h
    · obtain rfl := Option.some.inj h; exact fc
    · cases h
  | cls =>
    obtain rfl := Option.some.inj h; exact cnfMulPow_fine fc
  | inn =>
    obtain rfl := Option.some.inj h; exact cnfMulPow_fine fc

/-- **Soundness of `readU`**: every answer of `readU n U` is a valid `UDesc` reading `U`. -/
theorem readU_sound {n : ℕ} {U : Pat} {V : UDesc} (h : readU n U = some V) : ReadsU U V := by
  unfold readU at h
  rcases orElse_split h with h | h
  · obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.mp h
    have r := treeG_sound hD
    exact ⟨r.block, r.ok, r.len⟩
  · obtain ⟨m, hm, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨o, _, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨S, hS, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k, hk_mem, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨k0, _, rfl⟩ := List.mem_map.mp hk_mem
    set k := k0 + 1
    have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le k0)
    obtain ⟨c, hc, hfin⟩ := Option.bind_eq_some_iff.mp h
    have eU : opRows o (U.take m) S = U := cutOp_some hS
    have rB := treeG_sound hD
    obtain ⟨segW, fW, atW, movW, passW, exactW, goodW, fineW, _⟩ :=
      uword_sound hk rB.ok (ucands_ok rB.ok) (S.length + 1) (decide (o = .opn))
        (slot (U.take m)) S c hc
    unfold finishU at hfin
    obtain ⟨d, hd, hfin⟩ := Option.bind_eq_some_iff.mp hfin
    split at hfin
    · cases hfin
    next hd_ne =>
    have hd_ne' : d ≠ [] := by cases d <;> simp_all
    have hc_ne : c ≠ [] := by
      cases o with
      | opn =>
        change (if c.all (fun d => d.1.isSome || decide (0 < d.2)) = true then some c else none) = some d at hd
        split at hd
        · obtain rfl := Option.some.inj hd; exact hd_ne'
        · cases hd
      | cls =>
        obtain rfl := Option.some.inj hd
        intro h0; rw [h0] at hd_ne'; exact hd_ne' rfl
      | inn =>
        obtain rfl := Option.some.inj hd
        intro h0; rw [h0] at hd_ne'; exact hd_ne' rfl
    obtain ⟨gd, pd, _, vd⟩ := opAmt_spec hd goodW (cnfVal_pos_of_ne hc_ne)
    have fd : Digs (Fine k) d := opAmt_fine fineW hd
    have om : ω ≤ cnfVal εF d := omega_le_sum pd hd_ne'
    have jk := support epsilon_jump k
    have eD : (ω : O) ^ D.rank = D.rank := desc_rank_eps D
    have hblk : Block U (stage εF k (offset (stage εF k) D.rank + cnfVal εF d)) := by
      rw [← eU, ← atW]
      cases o with
      | opn =>
        have hex := exactW rfl
        have b1 := hex rB.block rB.len (.start jk eD)
        rw [zero_add] at b1
        have vd' : cnfVal εF d = cnfVal εF c := vd
        have hq : tailF (stage εF k) D.rank (cnfVal εF c) =
            stage εF k (offset (stage εF k) D.rank + cnfVal εF c) :=
          pre_absorb _ _ (Ordinal.one_add_of_omega0_le (vd' ▸ om))
        rw [hq] at b1
        simpa [opRows, opAdd, vd'] using b1
      | cls =>
        have b1 := passW.rank jk eD (cnfVal_pos_of_ne hc_ne) rB.block rB.len
          (by decide) (vd ▸ om)
        rwa [← vd] at b1
      | inn =>
        have b1 := passW.rank jk eD (cnfVal_pos_of_ne hc_ne) rB.block rB.len
          (by decide) (vd ▸ om)
        rwa [← vd] at b1
    have hlenU : 0 < U.length := by
      have := List.mem_range.mp hm
      omega
    cases D with
    | idx cB =>
      dsimp only [] at hfin
      obtain rfl := Option.some.inj hfin
      obtain ⟨hrank, gJ, fJ, pJ, neJ⟩ := unins_rank_law hk rB.ok gd fd pd hd_ne'
      obtain ⟨hok, hval⟩ := uninsNorm_spec hk gJ fJ pJ neJ
      rw [hrank, ← hval] at hblk
      exact ⟨hblk, hok, hlenU⟩
    | low fB =>
      dsimp only [] at hfin
      split at hfin
      swap
      · cases hfin
      next hgt =>
      obtain rfl := Option.some.inj hfin
      have hrank := unins_rank_law_low hk fB hgt
      obtain ⟨hok, hval⟩ := uninsNorm_spec hk gd fd pd hd_ne'
      rw [hrank, ← hval] at hblk
      exact ⟨hblk, hok, hlenU⟩

/-!
## Part 4b: Completeness (`UninsBase.found`), Comparison (`cmpUT`), and Canonical Tapes (`canonU`)
-/

theorem isSome_orElse_left {α : Type*} {a b : Option α} (h : a.isSome = true) :
    (a.orElse fun _ => b).isSome = true := by
  cases a with
  | none => cases h
  | some _ => rfl

theorem isSome_orElse_right {α : Type*} {a b : Option α} (h : b.isSome = true) :
    (a.orElse fun _ => b).isSome = true := by
  cases a with
  | none => exact h
  | some _ => rfl

theorem isSome_findSome?_of_mem {α β : Type*} {f : α → Option β} {l : List α} {x : α}
    (hx : x ∈ l) (hf : (f x).isSome = true) : (l.findSome? f).isSome = true := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.findSome?]
    cases hhd : f hd with
    | some _ => rfl
    | none =>
      rcases List.mem_cons.mp hx with rfl | htl
      · rw [hhd] at hf; cases hf
      · exact ih htl

theorem cutOp_opRows (o : Op) (B S : Pat) : cutOp o B.length (opRows o B S) = some S := by
  have htake : (opRows o B S).take B.length = B := by
    cases o <;> simp [opRows, closeAt, List.append_assoc]
  have hcut : cutRows o ((opRows o B S).drop B.length) = S := by
    cases o with
    | opn => simp [opRows, cutRows]
    | cls =>
      simp only [opRows, closeAt, List.append_assoc, List.drop_left, cutRows]
      exact List.dropLast_concat
    | inn =>
      simp only [opRows, closeAt, List.append_assoc, List.drop_left, cutRows]
      rw [← List.append_assoc, List.dropLast_concat, List.dropLast_concat]
  unfold cutOp
  rw [htake, hcut, if_pos rfl]

/-- Any `c'` returned by `uword` on a subword `S` with `Pass` value `cnfVal εF c` at a
reachable slot `j` MUST equal `c` (by window disjointness `Mid.same` + `good_unique`). -/
theorem uword_eq_of_isSome {n k fuel j : ℕ} {cs : List UCand} {D : GDesc} {b : Bool}
    {S : Pat} {c c' : Cnf} {seg : ℕ → Pat}
    (hk : 1 ≤ k) (hD : D.Ok) (hcs : ∀ x ∈ cs, UCandOK D k x)
    (hAt : ∃ V α r, Block V r ∧ 0 < V.length ∧ slot V = j ∧ Mid (stage εF k) D.rank α r)
    (hseg : seg j = S) (hpass : Pass (stage εF k) D.rank seg (cnfVal εF c)) (hc : Good c)
    (hu : uword n cs D k fuel b j S = some c') : c' = c := by
  obtain ⟨seg', _, at', _, pass', _, gc', _, _⟩ := uword_sound hk hD hcs fuel b j S c' hu
  obtain ⟨V, α, r, bV, lV, sV, mV⟩ := hAt
  obtain ⟨r1, b1, m1, _⟩ := hpass.move bV lV mV
  obtain ⟨r2, b2, m2, _⟩ := pass'.move bV lV mV
  rw [sV, hseg] at b1
  rw [sV, at'] at b2
  have hr : r1 = r2 := hasRankRaw_unique b1.rank b2.rank
  rw [← hr] at m2
  have heq : α + cnfVal εF c' = α + cnfVal εF c :=
    m2.same (support epsilon_jump k) (desc_rank_eps D) m1
  exact good_unique gc' hc (add_left_cancel heq)

theorem Tr.found_ev (T : Tr) (h : T.desc.isSome = true) :
    ∃ N, ∀ n, N ≤ n → ∀ D, T.desc = some D → treeG n T.rows = some D := by
  have tb : TreeBase T.rows := ⟨T, rfl, h⟩
  obtain ⟨D0, r0, N, hf⟩ := tb.found
  refine ⟨N, fun n hn D hD => ?_⟩
  have r1 : Gen.Reads T.rows D := T.reads hD
  have hEq : D0 = D := r0.unique r1
  rw [hf n hn, hEq]

/-- Syntactic steps allowed in an uninscribed stage-`k` (`1 ≤ k`) word. -/
inductive UStep where
  | top (k : ℕ) : UStep
  | lowStage (m : ℕ) : UStep
  | lowIns (i : ℕ) (p q : Tr) : UStep

def UStep.step : UStep → ℕ → Pat
  | .top k => lifted epsStep k
  | .lowStage m => lifted epsStep m
  | .lowIns i p q => stp i p.rows q.rows

def UStep.isTop : UStep → Bool
  | .top _ => true
  | .lowStage _ => false
  | .lowIns _ _ _ => false

theorem UStep.len_pos (s : UStep) (j : ℕ) : 0 < (s.step j).length := by
  cases s with
  | top k =>
    have h := lifted_len epsStep j k
    have l2 : (epsStep j).length = 2 := rfl
    change 0 < (lifted epsStep k j).length; omega
  | lowStage m =>
    have h := lifted_len epsStep j m
    have l2 : (epsStep j).length = 2 := rfl
    change 0 < (lifted epsStep m j).length; omega
  | lowIns i p q => exact stp_pos i p.rows q.rows j

def UStep.Ok (D : GDesc) (k : ℕ) : UStep → Prop
  | .top k' => k' = k ∧ 1 ≤ k
  | .lowStage m => m < k
  | .lowIns i p q =>
      i < k ∧ ∃ Dp Dq u v, p.desc = some Dp ∧ q.desc = some Dq ∧
        asExpr Dp = some u ∧ asExpr Dq = some v ∧ belowD D u = true ∧ belowD D v = true

def UStep.Found (n : ℕ) : UStep → Prop
  | .top _ => True
  | .lowStage _ => True
  | .lowIns _ p q =>
      (∀ Dp, p.desc = some Dp → treeG n p.rows = some Dp) ∧
      (∀ Dq, q.desc = some Dq → treeG n q.rows = some Dq)

theorem UStep.found_ev {D : GDesc} {k : ℕ} {s : UStep} (h : s.Ok D k) :
    ∃ N, ∀ n, N ≤ n → s.Found n := by
  cases s with
  | top _ => exact ⟨0, fun _ _ => trivial⟩
  | lowStage _ => exact ⟨0, fun _ _ => trivial⟩
  | lowIns i p q =>
    obtain ⟨_, Dp, Dq, _, _, hp, hq, _, _, _, _⟩ := h
    obtain ⟨N1, h1⟩ := Tr.found_ev p (by rw [hp]; rfl)
    obtain ⟨N2, h2⟩ := Tr.found_ev q (by rw [hq]; rfl)
    exact ⟨max N1 N2, fun n hn => ⟨h1 n (le_trans (le_max_left _ _) hn),
      h2 n (le_trans (le_max_right _ _) hn)⟩⟩

/-- Syntactic mixed words over an uninscribed stage-`k` (`1 ≤ k`) top step. -/
inductive UWord where
  | one (s : UStep) : UWord
  | put (s : UStep) (X : Tr) : UWord
  | sm (s : UStep) (X : Pat) (n0 : ℕ) : UWord
  | cat (a b : UWord) : UWord
  | cap (a : UWord) : UWord
  | inn (a : UWord) : UWord
  | ptr (a b : UWord) : UWord

def UWord.den : UWord → ℕ → Pat
  | .one s => s.step
  | .put s X => fun j => Product.placed s.step X.rows j
  | .sm s X _ => fun j => Product.placed s.step X j
  | .cat a b => two a.den b.den
  | .cap a => capStep a.den
  | .inn a => innStep a.den
  | .ptr a b => ptrStep a.den b.den

theorem UWord.len_pos : ∀ (w : UWord) (j : ℕ), 0 < (w.den j).length
  | .one s, j => s.len_pos j
  | .put s X, j => by
    change 0 < (s.step j ++ _).length
    rw [List.length_append]; have := s.len_pos j; omega
  | .sm s X _, j => by
    change 0 < (s.step j ++ _).length
    rw [List.length_append]; have := s.len_pos j; omega
  | .cat a b, j => by
    change 0 < (a.den j ++ b.den (j + (a.den j).length)).length
    rw [List.length_append]; have := a.len_pos j; omega
  | .cap a, j => by
    change 0 < (a.den j ++ [_]).length
    simp [List.length_append]
  | .inn a, j => by
    change 0 < ((a.den j ++ [_]) ++ [_]).length
    simp [List.length_append]
  | .ptr a b, j => by
    change 0 < ((two a.den b.den j ++ [_]) ++ [_]).length
    simp [List.length_append]

/-- Syntactic validity and exact CNF increment of a `UWord`. -/
inductive UWord.Ok (D : GDesc) (k : ℕ) : Bool → UWord → Cnf → Prop where
  | oneTop {b : Bool} (hk : 1 ≤ k) : UWord.Ok D k b (.one (.top k)) [(none, 0)]
  | oneLow {s : UStep} (ht : s.isTop = false) (hs : s.Ok D k) : UWord.Ok D k false (.one s) []
  | putTop {b : Bool} {X : Tr} {DX : GDesc} {w : Expr} (hk : 1 ≤ k)
      (hX : X.desc = some DX) (hw : asExpr DX = some w) (hf : fineB k w = true) :
      UWord.Ok D k b (.put (.top k) X) [(some w, 0)]
  | putLow {s : UStep} {X : Tr} {DX : GDesc} {w : Expr}
      (ht : s.isTop = false) (hs : s.Ok D k)
      (hX : X.desc = some DX) (hw : asExpr DX = some w) (hb : belowD D w = true) :
      UWord.Ok D k false (.put s X) []
  | smTop {b : Bool} {X : Pat} {n0 : ℕ} {f : NONote} (hk : 1 ≤ k)
      (hsm : smallG n0 X = some f) :
      UWord.Ok D k b (.sm (.top k) X n0) [(none, f)]
  | smLow {s : UStep} {X : Pat} {n0 : ℕ} {f : NONote}
      (ht : s.isTop = false) (hs : s.Ok D k) (hsm : smallG n0 X = some f) :
      UWord.Ok D k false (.sm s X n0) []
  | cat {b : Bool} {a b' : UWord} {ca cb : Cnf}
      (ha : UWord.Ok D k false a ca) (hb : UWord.Ok D k b b' cb) :
      UWord.Ok D k b (.cat a b') (cnfAdd ca cb)
  | cap {b : Bool} {a : UWord} {ca : Cnf}
      (ha : UWord.Ok D k false a ca) (hne : ca ≠ []) :
      UWord.Ok D k b (.cap a) (cnfMulPow ca nOne)
  | inn {b : Bool} {a : UWord} {ca : Cnf}
      (ha : UWord.Ok D k false a ca) (hne : ca ≠ []) :
      UWord.Ok D k b (.inn a) (cnfMulPow ca omegaNote)
  | ptr {b : Bool} {a b' : UWord} {ca cb : Cnf}
      (ha : UWord.Ok D k false a ca) (hb : UWord.Ok D k false b' cb)
      (hne : cnfAdd ca cb ≠ []) :
      UWord.Ok D k b (.ptr a b') (cnfMulPow (cnfAdd ca cb) omegaNote)

def UWord.Found (n : ℕ) : UWord → Prop
  | .one s => s.Found n
  | .put s X => s.Found n ∧ (∀ DX, X.desc = some DX → treeG n X.rows = some DX)
  | .sm s X n0 => s.Found n ∧ (∀ f, smallG n0 X = some f → smallG n X = some f)
  | .cat a b => a.Found n ∧ b.Found n
  | .cap a => a.Found n
  | .inn a => a.Found n
  | .ptr a b => a.Found n ∧ b.Found n

theorem UWord.found_ev {D : GDesc} {k : ℕ} {b : Bool} {w : UWord} {c : Cnf}
    (h : w.Ok D k b c) : ∃ N, ∀ n, N ≤ n → w.Found n := by
  induction h with
  | oneTop _ => exact ⟨0, fun _ _ => trivial⟩
  | oneLow _ hs => exact UStep.found_ev hs
  | @putTop _ X _ _ _ hX _ _ =>
    obtain ⟨N, hN⟩ := Tr.found_ev X (by rw [hX]; rfl)
    exact ⟨N, fun n hn => ⟨trivial, hN n hn⟩⟩
  | @putLow _ X _ _ _ hs hX _ _ =>
    obtain ⟨N1, h1⟩ := UStep.found_ev hs
    obtain ⟨N2, h2⟩ := Tr.found_ev X (by rw [hX]; rfl)
    exact ⟨max N1 N2, fun n hn => ⟨h1 n (le_trans (le_max_left _ _) hn),
      h2 n (le_trans (le_max_right _ _) hn)⟩⟩
  | @smTop _ X n0 f _ hsm =>
    exact ⟨n0, fun n hn => ⟨trivial, fun f' hf' => by
      have h1 : smallG n X = some f := smallG_mono hn hsm
      rw [hsm] at hf'; obtain rfl := Option.some.inj hf'; exact h1⟩⟩
  | @smLow _ X n0 f _ hs hsm =>
    obtain ⟨N1, h1⟩ := UStep.found_ev hs
    exact ⟨max N1 n0, fun n hn => ⟨h1 n (le_trans (le_max_left _ _) hn), fun f' hf' => by
      have h2 : smallG n X = some f := smallG_mono (le_trans (le_max_right _ _) hn) hsm
      rw [hsm] at hf'; obtain rfl := Option.some.inj hf'; exact h2⟩⟩
  | cat _ _ iha ihb =>
    obtain ⟨N1, h1⟩ := iha; obtain ⟨N2, h2⟩ := ihb
    exact ⟨max N1 N2, fun n hn => ⟨h1 n (le_trans (le_max_left _ _) hn),
      h2 n (le_trans (le_max_right _ _) hn)⟩⟩
  | cap _ _ iha => exact iha
  | inn _ _ iha => exact iha
  | ptr _ _ _ iha ihb =>
    obtain ⟨N1, h1⟩ := iha; obtain ⟨N2, h2⟩ := ihb
    exact ⟨max N1 N2, fun n hn => ⟨h1 n (le_trans (le_max_left _ _) hn),
      h2 n (le_trans (le_max_right _ _) hn)⟩⟩

theorem UWord.hasTop_len {D : GDesc} {k : ℕ} {b : Bool} {w : UWord} {c : Cnf}
    (h : w.Ok D k b c) (hne : c ≠ []) (j : ℕ) : k < (w.den j).length := by
  induction h generalizing j with
  | oneTop _ =>
    have hl := lifted_len epsStep j k
    have l2 : (epsStep j).length = 2 := rfl
    change k < (lifted epsStep k j).length; omega
  | oneLow _ _ => exact absurd rfl hne
  | putTop _ _ _ _ =>
    have hl := lifted_len epsStep j k
    have l2 : (epsStep j).length = 2 := rfl
    change k < (lifted epsStep k j ++ _).length
    rw [List.length_append]; omega
  | putLow _ _ _ _ _ => exact absurd rfl hne
  | smTop _ _ =>
    have hl := lifted_len epsStep j k
    have l2 : (epsStep j).length = 2 := rfl
    change k < (lifted epsStep k j ++ _).length
    rw [List.length_append]; omega
  | smLow _ _ _ => exact absurd rfl hne
  | @cat _ a b' ca cb _ _ iha ihb =>
    change k < (a.den j ++ b'.den (j + (a.den j).length)).length
    rw [List.length_append]
    by_cases hca : ca = []
    · have hcb : cb ≠ [] := by
        intro h0; rw [hca, h0] at hne; exact hne rfl
      have := ihb hcb (j + (a.den j).length); omega
    · have := iha hca j; omega
  | cap _ hca iha =>
    change k < (_ ++ [_]).length
    rw [List.length_append]; have := iha hca j; omega
  | inn _ hca iha =>
    change k < ((_ ++ [_]) ++ [_]).length
    rw [List.length_append, List.length_append]; have := iha hca j; omega
  | @ptr _ a b' ca cb _ _ hac iha ihb =>
    change k < (((a.den j ++ b'.den (j + (a.den j).length)) ++ [_]) ++ [_]).length
    rw [List.length_append, List.length_append, List.length_append]
    by_cases hca : ca = []
    · have hcb : cb ≠ [] := by
        intro h0; rw [hca, h0] at hac; exact hac rfl
      have := ihb hcb (j + (a.den j).length); omega
    · have := iha hca j; omega

/-- Every `UStep.lowIns` occurring in `w` appears as a substring of `S` when `w.den j` is
embedded as `A ++ w.den j ++ R = S`. -/
def UWord.StepsIn (cs : List UCand) (D : GDesc) (k : ℕ) : UWord → Prop
  | .one (.lowIns i p q) =>
      ∀ Dp Dq u v, p.desc = some Dp → q.desc = some Dq →
        asExpr Dp = some u → asExpr Dq = some v →
        i < k → belowD D u = true → belowD D v = true →
        UCand.ins (i, u, v, p.rows, q.rows) ∈ cs
  | .put (.lowIns i p q) _ =>
      ∀ Dp Dq u v, p.desc = some Dp → q.desc = some Dq →
        asExpr Dp = some u → asExpr Dq = some v →
        i < k → belowD D u = true → belowD D v = true →
        UCand.ins (i, u, v, p.rows, q.rows) ∈ cs
  | .sm (.lowIns i p q) _ _ =>
      ∀ Dp Dq u v, p.desc = some Dp → q.desc = some Dq →
        asExpr Dp = some u → asExpr Dq = some v →
        i < k → belowD D u = true → belowD D v = true →
        UCand.ins (i, u, v, p.rows, q.rows) ∈ cs
  | .one _ => True
  | .put _ _ => True
  | .sm _ _ _ => True
  | .cat a b => a.StepsIn cs D k ∧ b.StepsIn cs D k
  | .cap a => a.StepsIn cs D k
  | .inn a => a.StepsIn cs D k
  | .ptr a b => a.StepsIn cs D k ∧ b.StepsIn cs D k

theorem UWord.stepsIn_ucands {n k j0 : ℕ} {D : GDesc} {S : Pat} :
    ∀ (w : UWord) (A R : Pat), w.Found n → A ++ w.den (j0 + A.length) ++ R = S →
      w.StepsIn (ucands n D k j0 S) D k := by
  intro w
  induction w with
  | one s =>
    intro A R hf hS
    cases s with
    | top _ => trivial
    | lowStage _ => trivial
    | lowIns i p q =>
      intro Dp Dq u v hp hq hu hv hik hbu hbv
      have hP : (treeG n p.rows).bind asExpr = some u := by rw [hf.1 Dp hp]; exact hu
      have hQ : (treeG n q.rows).bind asExpr = some v := by rw [hf.2 Dq hq]; exact hv
      have hmem := cand_mem R hP hQ hS
      unfold ucands
      refine List.mem_append_right _ (List.mem_map.mpr ⟨(i, u, v, p.rows, q.rows),
        List.mem_filter.mpr ⟨hmem, by simp [hik, hbu, hbv]⟩, rfl⟩)
  | put s X =>
    intro A R hf hS
    cases s with
    | top _ => trivial
    | lowStage _ => trivial
    | lowIns i p q =>
      intro Dp Dq u v hp hq hu hv hik hbu hbv
      have hP : (treeG n p.rows).bind asExpr = some u := by rw [hf.1.1 Dp hp]; exact hu
      have hQ : (treeG n q.rows).bind asExpr = some v := by rw [hf.1.2 Dq hq]; exact hv
      have hS' : A ++ stp i p.rows q.rows (j0 + A.length) ++
          (relabel (j0 + A.length - 3) (j0 + A.length - 4 + (stp i p.rows q.rows (j0 + A.length)).length) X.rows ++ R) = S := by
        simpa [UWord.den, UStep.step, Product.placed, List.append_assoc] using hS
      have hmem := cand_mem _ hP hQ hS'
      unfold ucands
      refine List.mem_append_right _ (List.mem_map.mpr ⟨(i, u, v, p.rows, q.rows),
        List.mem_filter.mpr ⟨hmem, by simp [hik, hbu, hbv]⟩, rfl⟩)
  | sm s X n0 =>
    intro A R hf hS
    cases s with
    | top _ => trivial
    | lowStage _ => trivial
    | lowIns i p q =>
      intro Dp Dq u v hp hq hu hv hik hbu hbv
      have hP : (treeG n p.rows).bind asExpr = some u := by rw [hf.1.1 Dp hp]; exact hu
      have hQ : (treeG n q.rows).bind asExpr = some v := by rw [hf.1.2 Dq hq]; exact hv
      have hS' : A ++ stp i p.rows q.rows (j0 + A.length) ++
          (relabel (j0 + A.length - 3) (j0 + A.length - 4 + (stp i p.rows q.rows (j0 + A.length)).length) X ++ R) = S := by
        simpa [UWord.den, UStep.step, Product.placed, List.append_assoc] using hS
      have hmem := cand_mem _ hP hQ hS'
      unfold ucands
      refine List.mem_append_right _ (List.mem_map.mpr ⟨(i, u, v, p.rows, q.rows),
        List.mem_filter.mpr ⟨hmem, by simp [hik, hbu, hbv]⟩, rfl⟩)
  | cat a b iha ihb =>
    intro A R hf hS
    refine ⟨iha A (b.den (j0 + A.length + (a.den (j0 + A.length)).length) ++ R) hf.1 ?_,
      ihb (A ++ a.den (j0 + A.length)) R hf.2 ?_⟩
    · simpa [UWord.den, two, List.append_assoc] using hS
    · simpa [UWord.den, two, List.append_assoc, List.length_append, Nat.add_assoc] using hS
  | cap a iha =>
    intro A R hf hS
    exact iha A ([nodeRow (j0 + A.length) (j0 + A.length + (a.den (j0 + A.length)).length)] ++ R)
      hf (by simpa [UWord.den, capStep, List.append_assoc] using hS)
  | inn a iha =>
    intro A R hf hS
    exact iha A ([nodeRow (j0 + A.length) (j0 + A.length + (a.den (j0 + A.length)).length)] ++
      [nodeRow (j0 + A.length + (a.den (j0 + A.length)).length)
        (j0 + A.length + (a.den (j0 + A.length)).length + 1)] ++ R)
      hf (by simpa [UWord.den, innStep, capStep, List.append_assoc] using hS)
  | ptr a b iha ihb =>
    intro A R hf hS
    set jA := j0 + A.length
    set W := two a.den b.den jA
    set R1 := [nodeRow jA (jA + W.length)] ++ [nodeRow (jA + (a.den jA).length) (jA + W.length + 1)] ++ R
    refine ⟨iha A (b.den (jA + (a.den jA).length) ++ R1) hf.1 ?_,
      ihb (A ++ a.den jA) R1 hf.2 ?_⟩
    · simpa [UWord.den, ptrStep, capStep, two, W, R1, jA, List.append_assoc] using hS
    · simpa [UWord.den, ptrStep, capStep, two, W, R1, jA, List.append_assoc, List.length_append, Nat.add_assoc] using hS

theorem uatom_of_step {k : ℕ} {D : GDesc} {s : UStep}
    {cs : List UCand} (hstages : ∀ i ≤ k, UCand.unins i ∈ cs)
    (ht : s.isTop = false) (hs : s.Ok D k)
    (hstep : match s with
      | .lowIns i p q => ∀ Dp Dq u v, p.desc = some Dp → q.desc = some Dq →
          asExpr Dp = some u → asExpr Dq = some v →
          i < k → belowD D u = true → belowD D v = true →
          UCand.ins (i, u, v, p.rows, q.rows) ∈ cs
      | _ => True) :
    ∃ x ∈ cs, x.step = s.step ∧ x.isTop k = false := by
  cases s with
  | top _ => cases ht
  | lowStage m =>
    exact ⟨.unins m, hstages m (Nat.le_of_lt hs), rfl, by simp [UCand.isTop, Nat.ne_of_lt hs]⟩
  | lowIns i p q =>
    obtain ⟨hik, Dp, Dq, u, v, hp, hq, hu, hv, hbu, hbv⟩ := hs
    exact ⟨.ins (i, u, v, p.rows, q.rows),
      hstep Dp Dq u v hp hq hu hv hik hbu hbv, rfl, rfl⟩

theorem placed_ne_step (L : ℕ → Pat) (X : Pat) (j : ℕ) (hX : 0 < X.length) :
    Product.placed L X j ≠ L j := by
  intro h
  have hl := congrArg List.length h
  simp only [Product.placed, List.length_append, relabel_len] at hl
  omega

theorem unl_placed_drop (L : ℕ → Pat) (X : Pat) (j : ℕ) :
    unl (j - 3) (j - 4 + (L j).length) ((Product.placed L X j).drop (L j).length) = X := by
  simp only [Product.placed, List.drop_left, unl_relabel]

theorem smallG_nil_zero {n : ℕ} {f : NONote} (h : smallG n [] = some f) : f = 0 := by
  have bX := smallG_sound h
  have h1 : HasRankRaw (stem ++ []) 1 := by simpa using stem_rank
  have hEq : (ω : O) ^ f.repr = 1 := hasRankRaw_unique bX.rank h1
  have hlist : ([(none, f)] : Cnf) = [(none, 0)] :=
    good_unique (Good.one f) (Good.one 0) (by simp [cnfVal, hEq, zero_repr])
  exact (Prod.mk.inj (List.cons.inj hlist).1).2

/-- Completeness of `uword`: for any valid `UWord`, once `treeG` and `smallG` have settled
on its leaves and `fuel > (w.den j).length`, `uword` returns the exact CNF `c`. -/
theorem UWord.complete {n k : ℕ} {cs : List UCand} {D : GDesc}
    (hk : 1 ≤ k) (hD : D.Ok)
    (hcs : ∀ x ∈ cs, UCandOK D k x)
    (hstages : ∀ i ≤ k, UCand.unins i ∈ cs) :
    ∀ {b : Bool} {w : UWord} {c : Cnf}, w.Ok D k b c → w.Found n → w.StepsIn cs D k →
      ∀ {fuel j : ℕ}, (w.den j).length < fuel →
      (∃ V α r, Block V r ∧ 0 < V.length ∧ slot V = j ∧ Mid (stage εF k) D.rank α r) →
      uword n cs D k fuel b j (w.den j) = some c := by
  intro b w c hok
  induction hok with
  | @oneTop b hk' =>
    intro _ _ fuel j hfuel hAt
    rcases fuel with _ | fuel
    · omega
    have hx : UCand.unins k ∈ cs := hstages k le_rfl
    have ha : uatom n D k b (.unins k) j (lifted epsStep k j) = some [(none, 0)] := by
      unfold uatom
      simp [UCand.isTop, UCand.step]
    have his : (uword n cs D k (fuel + 1) b j (lifted epsStep k j)).isSome = true := by
      rw [uword]
      exact isSome_orElse_left (isSome_findSome?_of_mem hx (by rw [ha]; rfl))
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨seg, _, atj, _, pass, _, gc, _, _⟩ := uatom_sound hk hD (hcs _ hx) ha
    change uword n cs D k (fuel + 1) b j (lifted epsStep k j) = some [(none, 0)]
    rw [hc', uword_eq_of_isSome hk hD hcs hAt atj pass gc hc']
  | @oneLow s ht hs =>
    intro _ hsin fuel j hfuel hAt
    rcases fuel with _ | fuel
    · omega
    obtain ⟨x, hx, hxs, hxt⟩ := uatom_of_step hstages ht hs (by cases s <;> exact hsin)
    have ha : uatom n D k false x j (s.step j) = some [] := by
      unfold uatom
      simp [hxt, hxs]
    have his : (uword n cs D k (fuel + 1) false j (s.step j)).isSome = true := by
      rw [uword]
      exact isSome_orElse_left (isSome_findSome?_of_mem hx (by rw [ha]; rfl))
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨seg, _, atj, _, pass, _, gc, _, _⟩ := uatom_sound hk hD (hcs _ hx) ha
    change uword n cs D k (fuel + 1) false j (s.step j) = some []
    rw [hc', uword_eq_of_isSome hk hD hcs hAt atj pass gc hc']
  | @putTop b X DX u hk' hX hu hfk =>
    intro hf _ fuel j hfuel hAt
    rcases fuel with _ | fuel
    · omega
    have hx : UCand.unins k ∈ cs := hstages k le_rfl
    have hXlen : 0 < X.rows.length := (X.reads hX).len
    have hne : Product.placed (lifted epsStep k) X.rows j ≠ lifted epsStep k j :=
      placed_ne_step (lifted epsStep k) X.rows j hXlen
    have htr : treeG n X.rows = some DX := hf.2 DX hX
    have ha : uatom n D k b (.unins k) j (Product.placed (lifted epsStep k) X.rows j) =
        some [(some u, 0)] := by
      unfold uatom
      simp only [UCand.isTop, decide_true, Bool.true_eq_false, and_false, ↓reduceIte,
        UCand.step, hne, unl_placed_drop, htr, Option.bind_some, hu, hfk, Option.orElse_some]
    have his : (uword n cs D k (fuel + 1) b j (Product.placed (lifted epsStep k) X.rows j)).isSome = true := by
      rw [uword]
      exact isSome_orElse_left (isSome_findSome?_of_mem hx (by rw [ha]; rfl))
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨seg, _, atj, _, pass, _, gc, _, _⟩ := uatom_sound hk hD (hcs _ hx) ha
    change uword n cs D k (fuel + 1) b j (Product.placed (lifted epsStep k) X.rows j) = some [(some u, 0)]
    rw [hc', uword_eq_of_isSome hk hD hcs hAt atj pass gc hc']
  | @putLow s X DX u ht hs hX hu hbd =>
    intro hf hsin fuel j hfuel hAt
    rcases fuel with _ | fuel
    · omega
    obtain ⟨x, hx, hxs, hxt⟩ := uatom_of_step hstages ht hs (by cases s <;> exact hsin)
    have hXlen : 0 < X.rows.length := (X.reads hX).len
    have hne : Product.placed s.step X.rows j ≠ s.step j :=
      placed_ne_step s.step X.rows j hXlen
    have htr : treeG n X.rows = some DX := hf.2 DX hX
    have ha : uatom n D k false x j (Product.placed s.step X.rows j) = some [] := by
      unfold uatom
      simp only [Bool.false_eq_true, false_and, ↓reduceIte, hxs, hne, unl_placed_drop,
        htr, Option.bind_some, hu, hxt, hbd, Option.orElse_some]
    have his : (uword n cs D k (fuel + 1) false j (Product.placed s.step X.rows j)).isSome = true := by
      rw [uword]
      exact isSome_orElse_left (isSome_findSome?_of_mem hx (by rw [ha]; rfl))
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨seg, _, atj, _, pass, _, gc, _, _⟩ := uatom_sound hk hD (hcs _ hx) ha
    change uword n cs D k (fuel + 1) false j (Product.placed s.step X.rows j) = some []
    rw [hc', uword_eq_of_isSome hk hD hcs hAt atj pass gc hc']
  | @smTop b X n0 f hk' hsm =>
    intro hf _ fuel j hfuel hAt
    rcases fuel with _ | fuel
    · omega
    have hx : UCand.unins k ∈ cs := hstages k le_rfl
    have hsm' : smallG n X = some f := hf.2 f hsm
    have ha : uatom n D k b (.unins k) j (Product.placed (lifted epsStep k) X j) =
        some [(none, f)] := by
      rcases X with _ | ⟨hd, tl⟩
      · obtain rfl := smallG_nil_zero hsm'
        unfold uatom
        simp [UCand.isTop, UCand.step, Product.placed, relabel]
      · have hne : Product.placed (lifted epsStep k) (hd :: tl) j ≠ lifted epsStep k j :=
          placed_ne_step (lifted epsStep k) (hd :: tl) j (Nat.succ_pos _)
        have htr_none : ((treeG n (hd :: tl)).bind asExpr).bind (fun w =>
            if fineB k w = true then some [(some w, (0 : NONote))] else none) = none := by
          cases htg : treeG n (hd :: tl) with
          | none => rfl
          | some DX =>
            cases hae : asExpr DX with
            | none => simp [hae]
            | some w =>
              exfalso
              have rX := treeG_sound htg
              obtain ⟨_, ew⟩ := asExpr_good rX.ok hae
              have b1 : Block (hd :: tl) (w.val εF) := ew ▸ rX.block
              have b2 : Block (hd :: tl) ((ω : O) ^ f.repr) := smallG_sound hsm'
              have hEq := hasRankRaw_unique b1.rank b2.rank
              have hlt : (ω : O) ^ f.repr < coreBound := by
                simpa [cnfVal] using none_small (Good.one f).sorted
              exact not_le_of_gt hlt (hEq ▸ w.val_ge_coreBound epsilon_jump)
        unfold uatom
        simp only [UCand.isTop, decide_true, Bool.true_eq_false, and_false, ↓reduceIte,
          UCand.step, hne, unl_placed_drop]
        change ((((treeG n (hd :: tl)).bind asExpr).bind fun w =>
            if fineB k w = true then some [(some w, 0)] else none).orElse
            fun _ => (smallG n (hd :: tl)).map fun f => [(none, f)]) = some [(none, f)]
        rw [htr_none, hsm']; rfl
    have his : (uword n cs D k (fuel + 1) b j (Product.placed (lifted epsStep k) X j)).isSome = true := by
      rw [uword]
      exact isSome_orElse_left (isSome_findSome?_of_mem hx (by rw [ha]; rfl))
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨seg, _, atj, _, pass, _, gc, _, _⟩ := uatom_sound hk hD (hcs _ hx) ha
    change uword n cs D k (fuel + 1) b j (Product.placed (lifted epsStep k) X j) = some [(none, f)]
    rw [hc', uword_eq_of_isSome hk hD hcs hAt atj pass gc hc']
  | @smLow s X n0 f ht hs hsm =>
    intro hf hsin fuel j hfuel hAt
    rcases fuel with _ | fuel
    · omega
    obtain ⟨x, hx, hxs, hxt⟩ := uatom_of_step hstages ht hs (by cases s <;> exact hsin)
    have hsm' : smallG n X = some f := hf.2 f hsm
    have hca_ex : ∃ ca, uatom n D k false x j (Product.placed s.step X j) = some ca ∧ ca = [] := by
      rcases X with _ | ⟨hd, tl⟩
      · refine ⟨[], ?_, rfl⟩
        unfold uatom
        simp [hxt, hxs, Product.placed, relabel]
      · have hne : Product.placed s.step (hd :: tl) j ≠ s.step j :=
          placed_ne_step s.step (hd :: tl) j (Nat.succ_pos _)
        have his_atom : (uatom n D k false x j (Product.placed s.step (hd :: tl) j)).isSome = true := by
          unfold uatom
          simp only [Bool.false_eq_true, false_and, ↓reduceIte, hxs, hne, unl_placed_drop, hxt]
          exact isSome_orElse_right (by rw [hsm']; rfl)
        obtain ⟨ca, hca⟩ := Option.isSome_iff_exists.mp his_atom
        refine ⟨ca, hca, ?_⟩
        unfold uatom at hca
        simp only [Bool.false_eq_true, false_and, ↓reduceIte, hxs, hne, unl_placed_drop, hxt] at hca
        rcases orElse_split hca with h1 | h1
        · obtain ⟨w, _, h1⟩ := Option.bind_eq_some_iff.mp h1
          split at h1
          · exact (Option.some.inj h1).symm
          · cases h1
        · obtain ⟨_, _, h1⟩ := Option.map_eq_some_iff.mp h1
          exact h1.symm
    obtain ⟨ca, hca, rfl⟩ := hca_ex
    have his : (uword n cs D k (fuel + 1) false j (Product.placed s.step X j)).isSome = true := by
      rw [uword]
      exact isSome_orElse_left (isSome_findSome?_of_mem hx (by rw [hca]; rfl))
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨seg, _, atj, _, pass, _, gc, _, _⟩ := uatom_sound hk hD (hcs _ hx) hca
    change uword n cs D k (fuel + 1) false j (Product.placed s.step X j) = some []
    rw [hc', uword_eq_of_isSome hk hD hcs hAt atj pass gc hc']
  | @cat b a b' ca cb ha hb iha ihb =>
    intro hf hsin fuel j hfuel hAt
    rcases fuel with _ | fuel
    · omega
    have hlen_a := a.len_pos j
    have hlen_b := b'.len_pos (j + (a.den j).length)
    have hS : UWord.den (.cat a b') j = a.den j ++ b'.den (j + (a.den j).length) := rfl
    have hlen_S : (UWord.den (.cat a b') j).length =
        (a.den j).length + (b'.den (j + (a.den j).length)).length := by
      rw [hS, List.length_append]
    have hfa : (a.den j).length < fuel := by omega
    have hfb : (b'.den (j + (a.den j).length)).length < fuel := by omega
    have hua : uword n cs D k fuel false j (a.den j) = some ca :=
      iha hf.1 hsin.1 hfa hAt
    obtain ⟨segA, _, atA, _, passA, _, goodA, _, _⟩ := uword_sound hk hD hcs fuel false j _ ca hua
    obtain ⟨V, α, r, bV, lV, sV, mV⟩ := hAt
    obtain ⟨r', blk', m', _⟩ := passA.move bV lV mV
    rw [sV, atA] at blk'
    have hAtB : ∃ V' α' r', Block V' r' ∧ 0 < V'.length ∧ slot V' = j + (a.den j).length ∧
        Mid (stage εF k) D.rank α' r' :=
      ⟨V ++ a.den j, α + cnfVal εF ca, r', blk', by rw [List.length_append]; omega,
        by rw [slot_add, sV], m'⟩
    have hub : uword n cs D k fuel b (j + (a.den j).length) (b'.den (j + (a.den j).length)) = some cb :=
      ihb hf.2 hsin.2 hfb hAtB
    obtain ⟨segB, _, atB, _, passB, _, goodB, _, _⟩ := uword_sound hk hD hcs fuel b _ _ cb hub
    have hm_mem : (a.den j).length ∈ List.range (UWord.den (.cat a b') j).length :=
      List.mem_range.mpr (by omega)
    have htake : (UWord.den (.cat a b') j).take (a.den j).length = a.den j := by
      rw [hS]; exact List.take_left
    have hdrop : (UWord.den (.cat a b') j).drop (a.den j).length = b'.den (j + (a.den j).length) := by
      rw [hS]; exact List.drop_left
    have his : (uword n cs D k (fuel + 1) b j (UWord.den (.cat a b') j)).isSome = true := by
      rw [uword]
      refine isSome_orElse_right (isSome_orElse_right (isSome_findSome?_of_mem hm_mem ?_))
      rw [htake, hua, Option.bind_some, hdrop, hub]
      rfl
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp his
    have htwo : two segA segB j = UWord.den (.cat a b') j := by
      rw [two, atA, atB, hS]
    have hv : cnfVal εF (cnfAdd ca cb) = cnfVal εF ca + cnfVal εF cb := goodA.val_add goodB
    rw [hc', uword_eq_of_isSome hk hD hcs ⟨V, α, r, bV, lV, sV, mV⟩ htwo (hv ▸ passA.two passB)
      (goodA.add goodB) hc']
  | @cap b a ca ha hne iha =>
    intro hf hsin fuel j hfuel hAt
    rcases fuel with _ | fuel
    · omega
    have hS : UWord.den (.cap a) j = a.den j ++ [nodeRow j (j + (a.den j).length)] := rfl
    have hfa : (a.den j).length < fuel := by
      rw [hS, List.length_append] at hfuel; simp at hfuel; omega
    have hua : uword n cs D k fuel false j (a.den j) = some ca := iha hf hsin hfa hAt
    obtain ⟨segA, _, atA, _, passA, _, goodA, _, _⟩ := uword_sound hk hD hcs fuel false j _ ca hua
    have hdropL : (UWord.den (.cap a) j).dropLast = a.den j := by
      rw [hS]; exact List.dropLast_concat
    have hne_b : ca.isEmpty = false := by cases ca with | nil => exact absurd rfl hne | cons _ _ => rfl
    have hsh : (ushut (uword n cs D k fuel) j (UWord.den (.cap a) j)).isSome = true := by
      unfold ushut
      dsimp only []
      rw [hdropL]
      refine isSome_orElse_left ?_
      rw [if_pos hS, hua, Option.bind_some, hne_b]
      rfl
    have his : (uword n cs D k (fuel + 1) b j (UWord.den (.cap a) j)).isSome = true := by
      rw [uword]; exact isSome_orElse_right (isSome_orElse_left hsh)
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp his
    have jk := support epsilon_jump k
    have eD := desc_rank_eps D
    have hpos : 0 < cnfVal εF ca := cnfVal_pos_of_ne hne
    have hv : cnfVal εF (cnfMulPow ca nOne) = cnfVal εF ca * ω := by
      rw [(cnfMulPow_spec goodA.sorted nOne).2, nOne_repr, opow_one]
    have hpass : Pass (stage εF k) D.rank (capStep segA) (cnfVal εF (cnfMulPow ca nOne)) :=
      (hv ▸ Pass.cap_exact jk eD passA hpos).pass jk eD passA.seg.cap (hv ▸ mul_pos hpos omega0_pos)
    have hcap : capStep segA j = UWord.den (.cap a) j := by rw [capStep, atA, hS]
    rw [hc', uword_eq_of_isSome hk hD hcs hAt hcap hpass (goodA.mul nOne) hc']
  | @inn b a ca ha hne iha =>
    intro hf hsin fuel j hfuel hAt
    rcases fuel with _ | fuel
    · omega
    have hS : UWord.den (.inn a) j =
        (a.den j ++ [nodeRow j (j + (a.den j).length)]) ++
        [nodeRow (j + (a.den j).length) (j + (a.den j).length + 1)] := rfl
    have hT : (UWord.den (.inn a) j).dropLast = a.den j ++ [nodeRow j (j + (a.den j).length)] := by
      rw [hS]; exact List.dropLast_concat
    have hW : (UWord.den (.inn a) j).dropLast.dropLast = a.den j := by
      rw [hT]; exact List.dropLast_concat
    have hfa : (a.den j).length < fuel := by
      rw [hS, List.length_append, List.length_append] at hfuel; simp at hfuel; omega
    have hua : uword n cs D k fuel false j (a.den j) = some ca := iha hf hsin hfa hAt
    obtain ⟨segA, _, atA, _, passA, _, goodA, _, _⟩ := uword_sound hk hD hcs fuel false j _ ca hua
    have hne_b : ca.isEmpty = false := by cases ca with | nil => exact absurd rfl hne | cons _ _ => rfl
    have hS_T : UWord.den (.inn a) j =
        (UWord.den (.inn a) j).dropLast ++ [nodeRow (j + (a.den j).length) (j + (a.den j).length + 1)] := by
      rw [hT]; exact hS
    have hsh : (ushut (uword n cs D k fuel) j (UWord.den (.inn a) j)).isSome = true := by
      unfold ushut
      dsimp only []
      refine isSome_orElse_right ?_
      rw [hW, if_pos hT]
      refine isSome_orElse_left ?_
      rw [if_pos hS_T, hua, Option.bind_some, hne_b]
      rfl
    have his : (uword n cs D k (fuel + 1) b j (UWord.den (.inn a) j)).isSome = true := by
      rw [uword]; exact isSome_orElse_right (isSome_orElse_left hsh)
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp his
    have jk := support epsilon_jump k
    have eD := desc_rank_eps D
    have hpos : 0 < cnfVal εF ca := cnfVal_pos_of_ne hne
    have hv : cnfVal εF (cnfMulPow ca omegaNote) = cnfVal εF ca * (ω : O) ^ (ω : O) := by
      rw [(cnfMulPow_spec goodA.sorted omegaNote).2, omegaNote_repr]
    have hpass : Pass (stage εF k) D.rank (innStep segA) (cnfVal εF (cnfMulPow ca omegaNote)) :=
      (hv ▸ innStep_exact jk eD passA hpos).pass jk eD (segment_inn passA.seg)
        (hv ▸ mul_pos hpos (opow_pos _ omega0_pos))
    have hinn : innStep segA j = UWord.den (.inn a) j := by rw [innStep, capStep, atA, hS]
    rw [hc', uword_eq_of_isSome hk hD hcs hAt hinn hpass (goodA.mul omegaNote) hc']
  | @ptr b a b' ca cb ha hb hne iha ihb =>
    intro hf hsin fuel j hfuel hAt
    rcases fuel with _ | fuel
    · omega
    have hW_eq : two a.den b'.den j = a.den j ++ b'.den (j + (a.den j).length) := rfl
    have hS : UWord.den (.ptr a b') j =
        (two a.den b'.den j ++ [nodeRow j (j + (two a.den b'.den j).length)]) ++
        [nodeRow (j + (a.den j).length) (j + (two a.den b'.den j).length + 1)] := rfl
    have hT : (UWord.den (.ptr a b') j).dropLast =
        two a.den b'.den j ++ [nodeRow j (j + (two a.den b'.den j).length)] := by
      rw [hS]; exact List.dropLast_concat
    have hW : (UWord.den (.ptr a b') j).dropLast.dropLast = two a.den b'.den j := by
      rw [hT]; exact List.dropLast_concat
    have hlen_a := a.len_pos j
    have hlen_b := b'.len_pos (j + (a.den j).length)
    have hlen_W : (two a.den b'.den j).length =
        (a.den j).length + (b'.den (j + (a.den j).length)).length := by
      rw [hW_eq, List.length_append]
    have hfa : (a.den j).length < fuel := by
      rw [hS, List.length_append, List.length_append] at hfuel; simp at hfuel; omega
    have hfb : (b'.den (j + (a.den j).length)).length < fuel := by
      rw [hS, List.length_append, List.length_append] at hfuel; simp at hfuel; omega
    have hua : uword n cs D k fuel false j (a.den j) = some ca := iha hf.1 hsin.1 hfa hAt
    obtain ⟨segA, _, atA, movA, passA, _, goodA, _, _⟩ := uword_sound hk hD hcs fuel false j _ ca hua
    obtain ⟨V, α, r, bV, lV, sV, mV⟩ := hAt
    obtain ⟨r', blk', m', _⟩ := passA.move bV lV mV
    rw [sV, atA] at blk'
    have hAtB : ∃ V' α' r', Block V' r' ∧ 0 < V'.length ∧ slot V' = j + (a.den j).length ∧
        Mid (stage εF k) D.rank α' r' :=
      ⟨V ++ a.den j, α + cnfVal εF ca, r', blk', by rw [List.length_append]; omega,
        by rw [slot_add, sV], m'⟩
    have hub : uword n cs D k fuel false (j + (a.den j).length) (b'.den (j + (a.den j).length)) = some cb :=
      ihb hf.2 hsin.2 hfb hAtB
    obtain ⟨segB, _, atB, movB, passB, _, goodB, _, _⟩ := uword_sound hk hD hcs fuel false _ _ cb hub
    have hq_mem : (a.den j).length ∈ List.range (two a.den b'.den j).length :=
      List.mem_range.mpr (by omega)
    have htake : (two a.den b'.den j).take (a.den j).length = a.den j := by
      rw [hW_eq]; exact List.take_left
    have hdrop : (two a.den b'.den j).drop (a.den j).length = b'.den (j + (a.den j).length) := by
      rw [hW_eq]; exact List.drop_left
    have hne_b : (cnfAdd ca cb).isEmpty = false := by
      cases h1 : cnfAdd ca cb with | nil => exact absurd h1 hne | cons _ _ => rfl
    have hS_T : UWord.den (.ptr a b') j =
        (UWord.den (.ptr a b') j).dropLast ++
        [nodeRow (j + (a.den j).length) (j + (two a.den b'.den j).length + 1)] := by
      rw [hT]; exact hS
    have hsh : (ushut (uword n cs D k fuel) j (UWord.den (.ptr a b') j)).isSome = true := by
      unfold ushut
      dsimp only []
      refine isSome_orElse_right ?_
      rw [hW, if_pos hT]
      refine isSome_orElse_right (isSome_findSome?_of_mem hq_mem ?_)
      rw [if_pos hS_T, htake, hua, Option.bind_some, hdrop, hub, Option.bind_some, hne_b]
      rfl
    have his : (uword n cs D k (fuel + 1) b j (UWord.den (.ptr a b') j)).isSome = true := by
      rw [uword]; exact isSome_orElse_right (isSome_orElse_left hsh)
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp his
    have jk := support epsilon_jump k
    have eD := desc_rank_eps D
    have hvadd : cnfVal εF (cnfAdd ca cb) = cnfVal εF ca + cnfVal εF cb := goodA.val_add goodB
    have hpos : 0 < cnfVal εF ca + cnfVal εF cb := hvadd ▸ cnfVal_pos_of_ne hne
    have hv : cnfVal εF (cnfMulPow (cnfAdd ca cb) omegaNote) =
        (cnfVal εF ca + cnfVal εF cb) * (ω : O) ^ (ω : O) := by
      rw [(cnfMulPow_spec (goodA.add goodB).sorted omegaNote).2, omegaNote_repr, hvadd]
    have hpass : Pass (stage εF k) D.rank (ptrStep segA segB)
        (cnfVal εF (cnfMulPow (cnfAdd ca cb) omegaNote)) :=
      (hv ▸ ptrStep_exact jk eD passA passB hpos movA movB).pass jk eD
        (segment_ptr passA.seg passB.seg) (hv ▸ mul_pos hpos (opow_pos _ omega0_pos))
    have hptr : ptrStep segA segB j = UWord.den (.ptr a b') j := by
      rw [ptrStep, capStep, two, atA, atB, hS]; rfl
    rw [hc', uword_eq_of_isSome hk hD hcs ⟨V, α, r, bV, lV, sV, mV⟩ hptr hpass
      ((goodA.add goodB).mul omegaNote) hc']

/-- A syntactic uninscribed stage-`k` (`1 ≤ k`) row over a `TreeBase` base. -/
structure UninsRow where
  o : Op
  k : ℕ
  B : Tr
  w : UWord

def UninsRow.rows (r : UninsRow) : Pat := opRows r.o r.B.rows (r.w.den (slot r.B.rows))

def UninsRow.Valid (r : UninsRow) : Prop :=
  1 ≤ r.k ∧ ∃ D c V, r.B.desc = some D ∧ r.w.Ok D r.k (decide (r.o = .opn)) c ∧
    finishU r.o r.k D c = some V

/-- The extended base class: `TreeBase` plus uninscribed stage-`k` (`k ≥ 1`) rows. -/
def UninsBase (U : Pat) : Prop := TreeBase U ∨ ∃ r : UninsRow, r.rows = U ∧ r.Valid

theorem TreeBase.unins {U : Pat} (h : TreeBase U) : UninsBase U := .inl h

/-- **Completeness of `readU`**: `readU` settles on every tape in `UninsBase` with its
unique `UDesc`. -/
theorem UninsBase.found {U : Pat} (h : UninsBase U) :
    ∃ V, ReadsU U V ∧ ∃ N, ∀ n, N ≤ n → readU n U = some V := by
  rcases h with h | ⟨r, rfl, hk, D, c, V, hB, hw, hfin⟩
  · obtain ⟨D, rD, N, hf⟩ := h.found
    refine ⟨.base D, ⟨rD.block, rD.ok, rD.len⟩, N, fun n hn => ?_⟩
    unfold readU
    rw [hf n hn]; rfl
  · obtain ⟨N1, hN1⟩ := Tr.found_ev r.B (by rw [hB]; rfl)
    obtain ⟨N2, hN2⟩ := UWord.found_ev hw
    have rB : Gen.Reads r.B.rows D := r.B.reads hB
    have hSpos : 0 < (r.w.den (slot r.B.rows)).length := r.w.len_pos _
    have hc_ne : c ≠ [] := by
      unfold finishU at hfin
      obtain ⟨d, hd, hfin⟩ := Option.bind_eq_some_iff.mp hfin
      split at hfin
      · cases hfin
      next hd_ne =>
      have hd_ne' : d ≠ [] := by cases d <;> simp_all
      cases ho : r.o with
      | opn =>
        rw [ho] at hd
        change (if c.all (fun d => d.1.isSome || decide (0 < d.2)) = true then some c else none) = some d at hd
        split at hd
        · obtain rfl := Option.some.inj hd; exact hd_ne'
        · cases hd
      | cls =>
        rw [ho] at hd; obtain rfl := Option.some.inj hd
        intro h0; rw [h0] at hd_ne'; exact hd_ne' rfl
      | inn =>
        rw [ho] at hd; obtain rfl := Option.some.inj hd
        intro h0; rw [h0] at hd_ne'; exact hd_ne' rfl
    have hk_lt : r.k < (r.w.den (slot r.B.rows)).length := UWord.hasTop_len hw hc_ne (slot r.B.rows)
    have hM_mem : r.B.rows.length ∈ List.range r.rows.length := by
      apply List.mem_range.mpr
      cases ho : r.o <;> simp [UninsRow.rows, ho, opRows, closeAt] <;> omega
    have ho_mem : r.o ∈ [Op.opn, Op.cls, Op.inn] := by cases r.o <;> simp
    have hk_mem : r.k ∈ (List.range (r.w.den (slot r.B.rows)).length).map (· + 1) := by
      refine List.mem_map.mpr ⟨r.k - 1, List.mem_range.mpr (by omega), by omega⟩
    have hAt0 : ∃ V0 α0 r0, Block V0 r0 ∧ 0 < V0.length ∧ slot V0 = slot r.B.rows ∧
        Mid (stage εF r.k) D.rank α0 r0 :=
      ⟨r.B.rows, 0, D.rank, rB.block, rB.len, rfl,
        .start (support epsilon_jump r.k) (desc_rank_eps D)⟩
    have his_all : ∀ n, max N1 N2 ≤ n → (readU n r.rows).isSome = true := by
      intro n hn
      have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
      unfold readU
      refine isSome_orElse_right (isSome_findSome?_of_mem hM_mem (isSome_findSome?_of_mem ho_mem ?_))
      have hcut : cutOp r.o r.B.rows.length r.rows = some (r.w.den (slot r.B.rows)) :=
        cutOp_opRows r.o r.B.rows (r.w.den (slot r.B.rows))
      have htake : r.rows.take r.B.rows.length = r.B.rows := by
        cases ho : r.o <;> simp [UninsRow.rows, ho, opRows, closeAt, List.append_assoc]
      rw [hcut, Option.bind_some, htake, hN1 n hn1 D hB, Option.bind_some]
      refine isSome_findSome?_of_mem hk_mem ?_
      dsimp only []
      have hstages : ∀ i ≤ r.k, UCand.unins i ∈ ucands n D r.k (slot r.B.rows) (r.w.den (slot r.B.rows)) :=
        fun i hi => List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
      have hsin : r.w.StepsIn (ucands n D r.k (slot r.B.rows) (r.w.den (slot r.B.rows))) D r.k :=
        r.w.stepsIn_ucands [] [] (hN2 n hn2) (by simp)
      have huw := UWord.complete hk rB.ok (ucands_ok rB.ok) hstages hw (hN2 n hn2) hsin
        (Nat.lt_succ_self _) hAt0
      rw [huw, Option.bind_some, hfin]; rfl
    obtain ⟨V0, hV0⟩ := Option.isSome_iff_exists.mp (his_all (max N1 N2) le_rfl)
    have rV0 := readU_sound hV0
    refine ⟨V0, rV0, max N1 N2, fun n hn => ?_⟩
    obtain ⟨Vn, hVn⟩ := Option.isSome_iff_exists.mp (his_all n hn)
    rw [hVn, (readU_sound hVn).unique rV0]

/-! ### Exact Comparison Without Names (`cmpUT`) and Canonical Tapes (`canonU`) -/

/-- Exact comparison of two raw tapes in `UninsBase` without compiling walk names. -/
def cmpUT (n : ℕ) (P Q : Pat) : Option Ordering :=
  if P = stem ++ P.drop 3 ∧ Q = stem ++ Q.drop 3 then
    (readU n (P.drop 3)).bind fun U => (readU n (Q.drop 3)).map fun V => cmpU U V
  else none

/-- Soundness of `cmpUT`: every answer matches the exact ordinal comparison of the ranks. -/
theorem cmpUT_sound {n : ℕ} {P Q : Pat} {o : Ordering} (h : cmpUT n P Q = some o) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ o.Compares x y := by
  unfold cmpUT at h
  split at h
  swap
  · cases h
  next hPQ =>
  obtain ⟨U, hU, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.mp h
  have rU := readU_sound hU
  have rV := readU_sound hV
  refine ⟨U.rank, V.rank, ?_, ?_, cmpU_spec rU.ok rV.ok⟩
  · rw [hPQ.1]; exact rU.block.rank
  · rw [hPQ.2]; exact rV.block.rank

/-- Canonical tape computation on raw tapes in `UninsBase`. -/
def canonU (n : ℕ) (P : Pat) : Option Pat :=
  if P = stem ++ P.drop 3 then (readU n (P.drop 3)).map fun V => stem ++ tapeU V else none

theorem canonU_sound {n : ℕ} {P Q : Pat} (h : canonU n P = some Q) :
    ∃ x, HasRankRaw P x ∧ HasRankRaw Q x ∧ Valid Q := by
  unfold canonU at h
  split at h
  swap
  · cases h
  next c =>
  obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.mp h
  have r := readU_sound hV
  have t := tapeU_reads r.ok
  exact ⟨V.rank, by rw [c]; exact r.block.rank, t.block.rank, t.block.root.valid⟩

/-- **Two raw tapes have the same rank iff their `canonU` canonical tapes are identical.** -/
theorem canonU_iff {n m : ℕ} {P Q P' Q' : Pat} {x y : O}
    (h : canonU n P = some Q) (h' : canonU m P' = some Q')
    (hx : HasRankRaw P x) (hy : HasRankRaw P' y) : x = y ↔ Q = Q' := by
  unfold canonU at h h'
  split at h
  swap
  · cases h
  next c =>
  split at h'
  swap
  · cases h'
  next c' =>
  obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.mp h'
  have rU := readU_sound hU
  have rV := readU_sound hV
  rw [c] at hx; rw [c'] at hy
  rw [hasRankRaw_unique hx rU.block.rank, hasRankRaw_unique hy rV.block.rank,
    ← tapeU_inj rU.ok rV.ok]
  exact (List.append_right_inj _).symm

/-!
## Part 5: Joint Translator Clause (`uninsC`, `allU`, `WideU`, `nameZU`) & Strict Enlargement Witness
-/

open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some')

/-- The raw-tape class `UninsIn`: `stem ++ U` for `UninsBase U`. -/
def UninsIn (P : Pat) : Prop := ∃ U, P = stem ++ U ∧ UninsBase U

theorem TreeIn.unins {P : Pat} (h : TreeIn P) : UninsIn P := by
  obtain ⟨U, rfl, hU⟩ := h
  exact ⟨U, rfl, TreeBase.unins hU⟩

theorem canonU_settles {P : Pat} (h : UninsIn P) : ∃ Q N, ∀ n, N ≤ n → canonU n P = some Q := by
  obtain ⟨U, rfl, hU⟩ := h
  obtain ⟨V, _, N, hf⟩ := hU.found
  refine ⟨stem ++ tapeU V, N, fun n hn => ?_⟩
  have d : (stem ++ U).drop 3 = U := rfl
  rw [canonU, d, if_pos rfl, hf n hn]; rfl

theorem cmpUT_settles {P Q : Pat} {x y : O} (hP : UninsIn P) (hQ : UninsIn Q)
    (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    ∃ o N, o.Compares x y ∧ ∀ n, N ≤ n → cmpUT n P Q = some o := by
  obtain ⟨U, rfl, hU⟩ := hP
  obtain ⟨V, rfl, hV⟩ := hQ
  obtain ⟨DU, rU, N1, f1⟩ := hU.found
  obtain ⟨DV, rV, N2, f2⟩ := hV.found
  have hspec := cmpU_spec rU.ok rV.ok
  rw [hasRankRaw_unique hx rU.block.rank, hasRankRaw_unique hy rV.block.rank]
  refine ⟨cmpU DU DV, max N1 N2, hspec, fun n hn => ?_⟩
  have d1 : (stem ++ U).drop 3 = U := rfl
  have d2 : (stem ++ V).drop 3 = V := rfl
  rw [cmpUT, d1, d2, if_pos ⟨rfl, rfl⟩,
    f1 n (le_trans (le_max_left _ _) hn), Option.bind_some,
    f2 n (le_trans (le_max_right _ _) hn), Option.map_some]

/-- Joint translator clause naming every tape in `UninsIn`. -/
def uninsC (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem ++ P.drop 3 then (readU fuel (P.drop 3)).bind (nameUC fuel) else none

theorem uninsC_sound {fuel : ℕ} {P : Pat} {a : CutAddr} (h : uninsC fuel P = some a) :
    ∃ x, HasRankRaw P x ∧ denotesE epsStep a x := by
  unfold uninsC at h
  split at h
  swap
  · cases h
  next c =>
  obtain ⟨V, hV, h⟩ := Option.bind_eq_some_iff.mp h
  have r := readU_sound hV
  refine ⟨V.rank, ?_, nameUC_sound r.ok h⟩
  rw [c]; exact r.block.rank

theorem uninsC_settles {P : Pat} (h : UninsIn P) : Some' fun fuel => uninsC fuel P := by
  obtain ⟨U, rfl, hU⟩ := h
  obtain ⟨V, r, N, f⟩ := hU.found
  obtain ⟨M, b⟩ := nameUC_total r.ok
  refine ⟨max N M, fun fuel hf => ?_⟩
  have d : (stem ++ U).drop 3 = U := rfl
  dsimp only
  rw [uninsC, d, if_pos rfl, f fuel (by omega)]
  exact b fuel (by omega)

/-- Extended joint clause `allU`: `allZ` plus `uninsC`. -/
def allU : Joint.Clause := fun n P => (Joint.allZ n P).orElse fun _ => uninsC n P

theorem allU_sound : Joint.SoundOn Joint.Low allU := by
  intro P n i l h
  rcases orElse_split h with h | h
  · exact Joint.allZ_sound l h
  · exact uninsC_sound h

/-- Extended prime class `WideU`: `WideZ` plus `UninsIn`. -/
def WideU (P : Pat) : Prop := Joint.WideZ P ∨ UninsIn P

theorem WideZ.wideU {P : Pat} (h : Joint.WideZ P) : WideU P := .inl h

theorem allU_settles : Joint.SettlesOn (fun P => Valid P ∧ Joint.Low P ∧ WideU P) allU := by
  rintro P ⟨v, l, h | h⟩
  · obtain ⟨N, a⟩ := Joint.allZ_settles ⟨v, l, h⟩
    exact ⟨N, fun n hn => orElse_some' (a n hn)⟩
  · obtain ⟨N, a⟩ := uninsC_settles h
    exact ⟨N, fun n hn => orElse_some (a n hn)⟩

/-- Extended joint translator `nameZU` over `WideU`. -/
def nameZU : ℕ → Pat → Option CutAddr := Joint.nameJ allU

theorem nameZU_sound {f : ℕ} {P : Pat} {i : CutAddr} (l : Joint.Low P) (h : nameZU f P = some i) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  Joint.nameJ_sound Joint.low_closed allU_sound l h

/-- **Every target in `JointInput WideU` is named by `nameZU`.** -/
theorem nameZU_total {P : Pat} {x : O} (h : Joint.JointInput WideU P) (t : Target P x) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ i, nameZU fuel P = some i ∧ denotesE epsStep i x := by
  have low : Joint.Low P := ⟨x, t.2⟩
  obtain ⟨N, a⟩ := Joint.nameJ_halts Joint.low_closed allU_sound allU_settles
    (Joint.low_leaves h low) low
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨i, e⟩ := Option.isSome_iff_exists.mp (a n hn)
  obtain ⟨_, y, r, d⟩ := nameZU_sound low e
  exact ⟨i, e, hasRankRaw_unique t.2.1 r ▸ d⟩

/-- **The remaining frontier**: a valid ranked tape outside `JointInput WideU` has a prime
part outside `WideU` that reaches a transient call. -/
theorem translator_restU {P : Pat} (v : Valid P) (r : Ranked P) (h : ¬ Joint.JointInput WideU P) :
    ∃ Q, Joint.Part P Q ∧ Joint.Prime Q ∧ ¬ WideU Q ∧ ∃ R, Reaches Q R ∧ Raw.case R = .M := by
  by_contra c
  refine h (Joint.joint_of_primes v r fun Q p q => ?_)
  by_contra k
  refine c ⟨Q, p, q, k, ?_⟩
  by_contra m
  exact k (.inl (.inl (.inl (.inl (.inr (.inl fun R hR e => m ⟨R, hR, e⟩))))))

/-! ### Explicit Strict Enlargement Witness (`uninsWitness k`) -/

/-- Explicit family of raw uninscribed stage-`k` (`k ≥ 1`) closing tapes over `Src.seed`. -/
def uninsWitness (k : ℕ) : Pat :=
  stem ++ opRows .cls (Src.im4 epsStep .seed) (lifted epsStep k (slot (Src.im4 epsStep .seed)))

theorem uninsWitness_in {k : ℕ} (hk : 1 ≤ k) : UninsIn (uninsWitness k) := by
  refine ⟨opRows .cls (Src.im4 epsStep .seed) (lifted epsStep k (slot (Src.im4 epsStep .seed))),
    rfl, .inr ⟨⟨.cls, k, .src .seed, .one (.top k)⟩, rfl, hk, ?_⟩⟩
  refine ⟨pureD (Mixed.Normal.form Src.seed.term), [(none, 0)], .unins k [(none, nOne)], rfl, .oneTop hk, ?_⟩
  have hD_eq : pureD (Mixed.Normal.form Src.seed.term) = .idx [(some .seed, 0)] := rfl
  have hpos : (0 : NONote) < nOne := by decide
  rw [hD_eq]
  simp only [finishU, opAmt, cnfMulPow, hpos, ↓reduceIte, zero_add]
  rfl

theorem uninsWitness_rank {k : ℕ} (hk : 1 ≤ k) :
    HasRankRaw (uninsWitness k) (UDesc.unins k [(none, nOne)]).rank ∧
      (UDesc.unins k [(none, nOne)]).Ok := by
  have rSeed : Gen.Reads (Src.im4 epsStep .seed) (pureD (form Src.seed.term)) :=
    (Tr.src .seed).reads rfl
  have jk := support epsilon_jump k
  have eD := desc_rank_eps (pureD (form Src.seed.term))
  have hact : ∀ {F' : O → O}, Advances (lifted epsStep k) F' →
      Segment (lifted epsStep k) ∧ Acts (lifted epsStep k) F' 1 :=
    fun a => ⟨a.toSegment, fun _ _ hV l => a.step hV l⟩
  have hpass : Pass (stage εF k) (pureD (form Src.seed.term)).rank (lifted epsStep k) 1 :=
    (top_exact jk eD zero_lt_one hact).pass jk eD jk.toSegment zero_lt_one
  have hblk : Block (opRows .cls (Src.im4 epsStep .seed) (lifted epsStep k (slot (Src.im4 epsStep .seed))))
      (stage εF k (offset (stage εF k) (pureD (form Src.seed.term)).rank + ω)) := by
    simpa [opAdd, one_mul] using
      hpass.rank (o := .cls) jk eD zero_lt_one rSeed.block rSeed.len (by decide) (by simp [opAdd])
  have gd : Good [(none, nOne)] := Good.one nOne
  have fd : Digs (Fine k) [(none, nOne)] := fun _ _ hm _ ow => by
    obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp hm); cases ow
  have pd : Pos [(none, nOne)] := fun e hm => by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm); rw [nOne_repr]; exact zero_lt_one
  have hv : cnfVal εF [(none, nOne)] = ω := by simp [cnfVal, nOne_repr]
  rw [← hv] at hblk
  have hD_eq : pureD (form Src.seed.term) = .idx [(some .seed, 0)] := rfl
  rw [hD_eq] at hblk
  have hOkSeed : (Gen.Desc.idx [(some .seed, 0)]).Ok := hD_eq ▸ rSeed.ok
  obtain ⟨hrank, gJ, fJ, pJ, neJ⟩ :=
    unins_rank_law hk hOkSeed gd fd pd (List.cons_ne_nil _ _)
  obtain ⟨hok, hval⟩ := uninsNorm_spec hk gJ fJ pJ neJ
  have hJeq : cnfAdd (idxDU k (Gen.Desc.idx [(some .seed, 0)])) [(none, nOne)] = [(none, nOne)] := rfl
  have hUeq : uninsNorm k (cnfAdd (idxDU k (Gen.Desc.idx [(some .seed, 0)])) [(none, nOne)]) =
      UDesc.unins k [(none, nOne)] := rfl
  rw [hUeq] at hok hval
  rw [hrank, ← hval] at hblk
  exact ⟨hblk.rank, hok⟩

/-- **`uninsWitness k` (`k ≥ 1`) is NOT in `TreeIn`**: strict enlargement of `TreeIn`. -/
theorem uninsWitness_not_treeIn {k : ℕ} (hk : 1 ≤ k) : ¬ TreeIn (uninsWitness k) := by
  intro hT
  obtain ⟨U, hEq, hTB⟩ := hT
  obtain ⟨D, rD, _, _⟩ := hTB.found
  obtain ⟨hVrk, hVok⟩ := uninsWitness_rank hk
  have hDrk : HasRankRaw (uninsWitness k) D.rank := by rw [hEq]; exact rD.block.rank
  have hEqRk : (UDesc.base D).rank = (UDesc.unins k [(none, nOne)]).rank :=
    hasRankRaw_unique hDrk hVrk
  exact UDesc.noConfusion (UDesc.unique (U := .base D) (V := .unins k [(none, nOne)]) rD.ok hVok hEqRk)

/-- **`uninsWitness k` (`k ≥ 1`) is named by `uninsC`** (the new clause of `allU` / `nameZU`)
with its exact rank. -/
theorem uninsWitness_named {k : ℕ} (hk : 1 ≤ k) :
    ∃ x N, HasRankRaw (uninsWitness k) x ∧
      ∀ fuel, N ≤ fuel → ∃ i, uninsC fuel (uninsWitness k) = some i ∧ denotesE epsStep i x := by
  obtain ⟨hVrk, _⟩ := uninsWitness_rank hk
  obtain ⟨N, hN⟩ := uninsC_settles (uninsWitness_in hk)
  refine ⟨(UDesc.unins k [(none, nOne)]).rank, N, hVrk, fun fuel hf => ?_⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hN fuel hf)
  obtain ⟨y, hy, hd⟩ := uninsC_sound hi
  exact ⟨i, hi, hasRankRaw_unique hVrk hy ▸ hd⟩

end LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader

/-! ## Axiom Audit -/
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.nameUC_sound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.nameUC_total
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.tapeU_reads
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.tapeU_inj
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.describedU_iff
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.readU_sound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.UninsBase.found
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.cmpUT_sound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.cmpUT_settles
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.canonU_sound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.canonU_settles
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.canonU_iff
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.nameZU_sound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.nameZU_total
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.translator_restU
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.uninsWitness_in
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.uninsWitness_not_treeIn
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader.uninsWitness_named
