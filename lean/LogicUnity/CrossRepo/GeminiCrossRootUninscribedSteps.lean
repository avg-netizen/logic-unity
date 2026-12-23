import LogicUnity.CrossRepo.RoadCrossRootTreeSyn
import LogicUnity.CrossRepo.RoadCrossRootGenName

/-!
# CROSS-ROOT: Uninscribed steps of stage `k ≥ 1` (`lifted epsStep k`, function `stage εF k`)

This module establishes:
1. **Exact obstruction in `Expr` / `Desc`**: Every `y ∈ Set.range (stage εF k)` (`k ≥ 1`) with
   `coreBound < y` and `y < stage εF k y` (in particular `y = stageAfter k ω`) avoids
   `Expr.val εF` for all well-formed `Expr` and avoids `Desc.rank` for all `D.Ok`.
2. **Index extraction and exact rank law**: `idxU` / `idxDU` compute `offset (stageAfter k) D.rank`
   up to `± 1`, yielding the exact rank law for `stage εF k` over described bases `D = .idx c`
   (and the absorbed law for `D = .low f` with a large fine increment).
3. **Extended canonical descriptions `UDesc` and exact comparator `cmpU`**: Adding normalized
   uninscribed descriptions `.unins k J` yields canonical uniqueness (`UDesc.unique`) and an
   exact computable comparator (`cmpU_spec`).
4. **Constructive walk-name compiler `uninsName` / `nameU`**: Every `.unins k J` is
   constructively named in `denotesE epsStep` with zero `Far` gap.
5. **Mixed words and closing rows**: `low_pass` absorption between `lifted epsStep k` and lower/higher
   inscribed or uninscribed steps, `unins_word_row`, and a concrete end-to-end witness.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps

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

/-! ## Part 1: `stageAfter` and the exact obstruction in `Expr` / `Desc` -/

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

/-- Every value of `stage εF k` (`k ≥ 1`) is fixed by `εF`. -/
theorem stage_eps_fixed {k : ℕ} (hk : 1 ≤ k) (x : O) : ε_ (stage εF k x) = stage εF k x :=
  (stage_large_mem epsilon_jump (n₁ := 0) (n₂ := k) hk ⟨x, rfl⟩).1

/-- Every value of `stage εF k` (`k ≥ 1`) fixes `stage εF j` for `j < k`. -/
theorem stage_fixes_lower {j k : ℕ} (hjk : j < k) (x : O) :
    stage εF j (stage εF k x) = stage εF k x :=
  (stage_large_mem epsilon_jump hjk ⟨x, rfl⟩).1

/-- For any normal ε-valued function `G`, `offset G p < G (offset G p)`. -/
theorem offset_lt_apply {G : O → O} (hn : IsNormal G) (he : EpsilonRange G) (p : O) :
    offset G p < G (offset G p) := by
  by_contra h
  have hle : G (offset G p) ≤ offset G p := not_lt.mp h
  have hfix : G (offset G p) = offset G p := le_antisymm hle hn.strictMono.le_apply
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

/-- For `k ≥ 1` and any `0 < δ < ceilingAt (stage εF (k - 1))`, `stageAfter k δ` is NOT a
fixed point of `stage εF k`. -/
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
        rcases c with _ | ⟨⟨_ | u, e⟩, t⟩
        · exact absurd hce (ne_of_lt ((Expr.val_pos g .seed).trans hy_core))
        · exact absurd hce (ne_of_lt ((none_small hc).trans hy_core))
        · have hu_ne : u.val εF ≠ y := ih u (by simp [Expr.wt, cnfWt] at hw; omega) hca.1
          rcases lt_trichotomy (u.val εF) y with hlt | hu_eq | hgt
          · have hexp : u.val εF + e.repr + 1 < y :=
              hy_add (hy_add hlt ((nonote_repr_lt_coreBound e).trans hy_core))
                (strong.trans hy_core)
            have hltc := cnfVal_lt_opow_succ εF hc (α := optExp εF (some u) e) le_rfl
            have hlt2 : cnfVal εF ((some u, e) :: t) < y :=
              hltc.trans (((isNormal_opow one_lt_omega0).strictMono hexp).trans_eq hy_eps)
            exact absurd hce (ne_of_lt hlt2)
          · exact hu_ne hu_eq
          · have hge : u.val εF ≤ cnfVal εF ((some u, e) :: t) := by
              have h1 : u.val εF ≤ (ω : O) ^ optExp εF (some u) e := by
                conv_lhs => rw [← Expr.val_eps g u]
                exact opow_le_opow_right omega0_pos le_self_add
              exact h1.trans (mem_le List.mem_cons_self)
            exact absurd hce (ne_of_gt (hgt.trans_le hge))

/-- **Exact obstruction in `Desc`**: For every `k ≥ 1`, no valid description `D : Desc` (`D.Ok`)
has rank equal to any non-fixed point `y ∈ Set.range (stage εF k)` strictly above `coreBound`. -/
theorem desc_avoids_nonfixed {k : ℕ} (hk : 1 ≤ k) {y : O}
    (hy_mem : y ∈ Set.range (stage εF k)) (hy_core : coreBound < y)
    (hy_nfix : y < stage εF k y) {D : GDesc} (ok : D.Ok) :
    D.rank ≠ y := by
  have g := epsilon_jump
  have jk := support g k
  have hy_eps : (ω : O) ^ y = y := by
    obtain ⟨t, rfl⟩ := hy_mem
    exact jk.eps t
  have hy_efix : ε_ y = y := by
    obtain ⟨t, rfl⟩ := hy_mem
    exact stage_eps_fixed hk t
  cases D with
  | low f => exact ne_of_lt ((low_lt_core f).trans hy_core)
  | idx c =>
    obtain ⟨gc, _, w, f, t, rfl⟩ := ok
    intro heq
    have hc_eq : cnfVal εF ((some w, f) :: t) = y :=
      g.normal.strictMono.injective (heq.trans hy_efix.symm)
    obtain ⟨u, hu⟩ := single_of_eps gc hy_eps hy_core.le hc_eq
    rw [hu, digit_val] at hc_eq
    have wu : u.WF εF := by
      have hs := gc.sorted
      rw [hu] at hs
      exact hs.1.1
    exact expr_avoids_nonfixed hy_mem hy_core hy_nfix u.wt u le_rfl wu hc_eq

/-- Concrete instance: `stageAfter k ω` avoids every `D : Desc` with `D.Ok`. -/
theorem desc_avoids_stageAfter_omega {k : ℕ} (hk : 1 ≤ k) {D : GDesc} (ok : D.Ok) :
    D.rank ≠ stageAfter k ω := by
  have hω : (ω : O) < ceilingAt (stage εF (k - 1)) := by
    have h1 := nonote_repr_lt_coreBound omegaNote
    rw [omegaNote_repr] at h1
    exact h1.trans (by rw [← stageAfter_zero k hk]; exact stageAfter_gt_core k 0)
  exact desc_avoids_nonfixed hk (stageAfter_mem k ω) (stageAfter_gt_core k ω)
    (stageAfter_not_fixed hk omega0_pos hω) ok

/-! ## Part 2: Index extraction `idxU` / `idxDU` and the exact rank law for `stage εF k` -/

/-- Extract the index sum (up to `± 1`) of `w.val εF` in `stageAfter k`. -/
def idxU (k : ℕ) : ℕ → Expr → Cnf
  | 0, _ => []
  | _ + 1, .seed => []
  | n + 1, .move i u v s =>
    if k ≤ i then [(some (.move i u v s), 0)]
    else idxU k n (topE u v s)

/-- Extract the index sum (up to `± 1`) of `D.rank` in `stageAfter k`. -/
def idxDU (k : ℕ) : GDesc → Cnf
  | .idx ((some w, _) :: _) => idxU k w.wt w
  | _ => []

/-- For `k ≥ 1`, `offset (stageAfter k)` depends only on the leading expression of a sorted sum. -/
theorem offset_leadU {k : ℕ} (hk : 1 ≤ k) {w : Expr} {f : NONote} {t : Cnf}
    (ss : cnfSorted εF ((some w, f) :: t)) :
    offset (stageAfter k) (ε_ (cnfVal εF ((some w, f) :: t))) =
      offset (stageAfter k) (w.val εF) := by
  have g := epsilon_jump
  refine offset_congr fun c => ?_
  have fx : ε_ (stageAfter k c) = stageAfter k c := stage_eps_fixed hk _
  have cs : coreBound ≤ stageAfter k c := (stageAfter_gt_core k c).le
  have es : (ω : O) ^ stageAfter k c = stageAfter k c := stageAfter_eps k c
  rw [← le_sum_iff g ss es cs]
  conv_lhs => rw [← fx]
  exact g.normal.strictMono.le_iff_le

/-- `offset (stage εF k) z = offset (stage εF k) coreBound + offset (stageAfter k) z`
whenever `coreBound ≤ z`. -/
theorem offset_stage_eq_add {k : ℕ} {z : O} (hz : coreBound ≤ z) :
    offset (stage εF k) z = offset (stage εF k) coreBound + offset (stageAfter k) z := by
  have j := support epsilon_jump k
  have nS := stageAfter_normal k
  have hle : offset (stage εF k) coreBound ≤ offset (stage εF k) z :=
    (offset_spec j.normal coreBound).2 (hz.trans_lt (offset_spec j.normal z).1)
  refine le_antisymm ?_ ?_
  · exact (offset_spec j.normal z).2 (offset_spec nS z).1
  · have hsub : offset (stageAfter k) z ≤ offset (stage εF k) z - offset (stage εF k) coreBound :=
      (offset_spec nS z).2 (by
        change z < stage εF k (offset (stage εF k) coreBound +
          (offset (stage εF k) z - offset (stage εF k) coreBound))
        rw [Ordinal.add_sub_cancel_of_le hle]
        exact (offset_spec j.normal z).1)
    calc offset (stage εF k) coreBound + offset (stageAfter k) z
        ≤ offset (stage εF k) coreBound + (offset (stage εF k) z - offset (stage εF k) coreBound) :=
          add_le_add le_rfl hsub
      _ = offset (stage εF k) z := Ordinal.add_sub_cancel_of_le hle

/-- If `z` is a fixed point of `stage εF k` with `coreBound < z`, then `stageAfter k z = z`. -/
theorem stageAfter_fixed_of_stage_fixed {k : ℕ} {z : O} (hcz : coreBound < z)
    (hfix : stage εF k z = z) : stageAfter k z = z := by
  have j := support epsilon_jump k
  have h0 : offset (stage εF k) coreBound < z := by
    have hle : offset (stage εF k) coreBound ≤ z :=
      (offset_spec j.normal coreBound).2 (hcz.trans_eq hfix.symm)
    rcases hle.eq_or_lt with heq | hlt
    · exact absurd (heq ▸ hfix) (ne_of_gt (offset_lt_apply j.normal j.eps coreBound))
    · exact hlt
  have heps : (ω : O) ^ z = z := hfix ▸ j.eps z
  unfold stageAfter
  have habs : offset (stage εF k) coreBound + z = z := by
    have h := add_omega0_opow (show offset (stage εF k) coreBound < (ω : O) ^ z by rwa [heps])
    rwa [heps] at h
  rw [habs, hfix]

/-- Specification of `idxU`: computes `offset (stageAfter k) (w.val εF)` up to `± 1`. -/
theorem idxU_spec {k : ℕ} :
    ∀ (n : ℕ) (w : Expr), w.wt ≤ n → Clean εF w → w.WF εF → Fine 0 w →
      IdxK k εF (stageAfter k) (idxU k n w) (w.val εF) := by
  have g := epsilon_jump
  have jk := support g k
  have nS := stageAfter_normal k
  intro n
  induction n with
  | zero =>
    intro w hw
    cases w <;> simp [Expr.wt] at hw
  | succ n ih =>
    intro w hw cl wf pw
    cases w with
    | seed =>
      rw [idxU]
      refine .nil ?_
      change offset (stageAfter k) coreBound ≤ 1
      rw [offset_zero nS (stageAfter_gt_core k 0)]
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
        exact IdxK.self g wf' cl' ⟨hki, pu, pv, ps⟩ (offset_fixed nS hSA)
      · rw [if_neg hki]
        have hik : i < k := Nat.lt_of_not_ge hki
        have ji := support g i
        have hdat := head_data g i u v s
        have top : ∀ c, _ := fun c => topE_spec (i := i) (j := i) g wu wv ss
          (stageAfter_eps k c) (stageAfter_gt_core k c).le cs cu cv pu pv ps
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
            have hd : Diag (u.val εF) (stage εF i) (stageAfter k c) = stageAfter k c :=
              (stage_large_mem g hik (stageAfter_mem k c)).2 _ (not_le.mp hu)
            have hmem := (diag_eq_self_iff (u.val εF) ji.normal (ji.eps.pos 0)
              (zero_le.trans_lt (not_le.mp hv))).mp hd
            have hfix : level (u.val εF) (stage εF i) (v.val εF) (stageAfter k c) = stageAfter k c :=
              (sec_fix (u.val εF) ji.normal (ji.eps.pos 0) (not_le.mp hv) hmem).1
            exact .inr (.inr ((point_le_head ji.normal ji.eps hfix (not_le.mp hu)
              (stageAfter_eps k c) _).mp h))
          · rintro (h | h | h)
            · exact h.trans hdat.1.le
            · exact h.trans pr.coeff.le
            · exact h.trans pr.last.le
        obtain ⟨t1, t2, t3, _, t5⟩ := top 0
        exact (ih (topE u v s) (by omega) t2 t1 (t3.lower (Nat.zero_le _))).move (offset_congr key)

theorem idxDU_spec {k : ℕ} (hk : 1 ≤ k) {c : Cnf} (ok : (Gen.Desc.idx c).Ok) :
    IdxK k εF (stageAfter k) (idxDU k (.idx c)) (Gen.Desc.idx c).rank := by
  obtain ⟨gc, _, w, f, t, rfl⟩ := ok
  have r := idxU_spec (k := k) w.wt w le_rfl gc.clean.1 gc.sorted.1.1
    (gc.fine _ _ List.mem_cons_self w rfl)
  exact r.move (offset_leadU hk gc.sorted)

/-- **Exact rank law for uninscribed stage `k ≥ 1` over any described base `D = .idx c` (`D.Ok`)**
and any good fine increment `d` (`cnfVal εF d ≥ ω`). -/
theorem unins_rank_law {k : ℕ} (hk : 1 ≤ k) {c d : Cnf} (ok : (Gen.Desc.idx c).Ok)
    (gd : Good d) (fd : Digs (Fine k) d) (pd : Pos d) (nd : d ≠ []) :
    let J := cnfAdd (idxDU k (.idx c)) d
    stage εF k (offset (stage εF k) (Gen.Desc.idx c).rank + cnfVal εF d) =
        stageAfter k (cnfVal εF J) ∧
      Good J ∧ Digs (Fine k) J ∧ Pos J ∧ J ≠ [] := by
  have g := epsilon_jump
  have ix := idxDU_spec hk ok
  have fI : Digs (Fine k) (idxDU k (.idx c)) := digs_of_fine _ ix.print
  have gI : Good (idxDU k (.idx c)) := ⟨ix.sorted, ix.clean, fun o e m w ow =>
    (fI o e m w ow).lower (Nat.zero_le _)⟩
  have pI : Pos (idxDU k (.idx c)) := none_pos_of_fine _ ix.print
  have om := omega_le_sum pd nd
  have vJ := gI.val_add gd
  have ne : cnfAdd (idxDU k (.idx c)) d ≠ [] := fun h => by
    rw [h] at vJ
    have : (0 : O) = _ + _ := vJ
    exact absurd (this ▸ om.trans le_add_self) (not_le.mpr omega0_pos)
  refine ⟨?_, gI.add gd, fI.add fd, pI.add pd, ne⟩
  have hc : coreBound ≤ (Gen.Desc.idx c).rank := idx_ge ok.2.2
  rw [offset_stage_eq_add hc, add_assoc, absorb_one ix.lo ix.hi om, ← vJ]
  rfl

/-- **Absorbed rank law for a low base `D = .low f`** when the increment `d` leads with a
stage-`≥ k` expression `w ≠ .seed`. -/
theorem unins_rank_law_low {k : ℕ} {f f' : NONote} {w : Expr} {t : Cnf}
    (hw_ge : coreBound < w.val εF) :
    stage εF k (offset (stage εF k) (Gen.Desc.low f).rank + cnfVal εF ((some w, f') :: t)) =
      stageAfter k (cnfVal εF ((some w, f') :: t)) := by
  have g := epsilon_jump
  have jk := support g k
  have hoff_low : offset (stage εF k) (Gen.Desc.low f).rank < coreBound := by
    have h1 : offset (stage εF k) (Gen.Desc.low f).rank ≤ (Gen.Desc.low f).rank + 1 := by
      refine (offset_spec jk.normal _).2 ?_
      exact (lt_add_one _).trans_le jk.normal.strictMono.le_apply
    have h2 : (Gen.Desc.low f).rank + 1 < coreBound :=
      Expr.val_add_principal g .seed (low_lt_core f) strong
    exact h1.trans_lt h2
  have hoff_core : offset (stage εF k) coreBound < w.val εF := by
    have h1 : offset (stage εF k) coreBound ≤ coreBound + 1 := by
      refine (offset_spec jk.normal _).2 ?_
      exact (lt_add_one _).trans_le jk.normal.strictMono.le_apply
    exact h1.trans_lt (Expr.val_add_principal g w hw_ge (strong.trans hw_ge))
  have hlead_ge : w.val εF ≤ (ω : O) ^ optExp εF (some w) f' := by
    conv_lhs => rw [← Expr.val_eps g w]
    exact opow_le_opow_right omega0_pos le_self_add
  have habs1 : offset (stage εF k) (Gen.Desc.low f).rank + cnfVal εF ((some w, f') :: t) =
      cnfVal εF ((some w, f') :: t) := by
    rw [cnfVal_cons, ← add_assoc,
      add_omega0_opow ((hoff_low.trans hw_ge).trans_le hlead_ge)]
  have habs2 : offset (stage εF k) coreBound + cnfVal εF ((some w, f') :: t) =
      cnfVal εF ((some w, f') :: t) := by
    rw [cnfVal_cons, ← add_assoc, add_omega0_opow (hoff_core.trans_le hlead_ge)]
  unfold stageAfter
  rw [habs1, habs2]

/-! ## Part 3: Extended canonical descriptions `UDesc` and exact computable comparator `cmpU` -/

/-- Detects when a single-digit sum `[(some (.move i u v s), 0)]` with `k ≤ i` is already a
fixed point of `stage εF k` (so `stageAfter k (cnfVal εF J) = w.val εF`). -/
def isFixedSingle (k : ℕ) : Cnf → Option Expr
  | [(some (.move i u v s), f)] =>
    if f.1 = 0 ∧ k ≤ i then some (.move i u v s) else none
  | _ => none

/-- Extended descriptions: either a standard `Gen.Desc`, or a normalized uninscribed stage-`k`
description (`k ≥ 1`). -/
inductive UDesc
  | base (D : GDesc)
  | unins (k : ℕ) (J : Cnf)

/-- Smart constructor normalizing fixed-point singletons back into `.base (pureD w)`. -/
def uninsU (k : ℕ) (J : Cnf) : UDesc :=
  match isFixedSingle k J with
  | some w => .base (pureD w)
  | none => .unins k J

noncomputable def UDesc.rank : UDesc → O
  | .base D => D.rank
  | .unins k J => stageAfter k (cnfVal εF J)

def UDesc.Ok : UDesc → Prop
  | .base D => D.Ok
  | .unins k J =>
      1 ≤ k ∧ Good J ∧ Digs (Fine k) J ∧ Pos J ∧ J ≠ [] ∧ isFixedSingle k J = none

theorem move_stage_fixed {k i : ℕ} (hki : k ≤ i) (u v : Expr) (s : Cnf) :
    stage εF k (Expr.val εF (.move i u v s)) = Expr.val εF (.move i u v s) := by
  have g := epsilon_jump
  have ji := support g i
  have jk := support g k
  have hdat := head_data g i u v s
  have hfixi : stage εF i (headVal εF i u v s) = headVal εF i u v s :=
    base_fix_of_sec (u.val εF) ji.normal (ji.eps.pos 0) (v.val_pos g) hdat.2
  exact le_antisymm ((stage_mono g hki _).trans_eq hfixi) jk.normal.strictMono.le_apply

theorem move_gt_core (i : ℕ) (u v : Expr) (s : Cnf) :
    coreBound < Expr.val εF (.move i u v s) :=
  (u.val_ge_coreBound epsilon_jump).trans_lt (head_data epsilon_jump i u v s).1

theorem uninsU_spec {k : ℕ} (hk : 1 ≤ k) {J : Cnf}
    (gJ : Good J) (fJ : Digs (Fine k) J) (pJ : Pos J) (ne : J ≠ []) :
    (uninsU k J).Ok ∧ (uninsU k J).rank = stageAfter k (cnfVal εF J) := by
  unfold uninsU
  cases h : isFixedSingle k J with
  | none => exact ⟨⟨hk, gJ, fJ, pJ, ne, h⟩, rfl⟩
  | some w =>
    unfold isFixedSingle at h
    split at h
    · next i u v s f =>
      split at h
      · next hf =>
        obtain ⟨hf0, hki⟩ := hf
        obtain rfl := Option.some.inj h
        obtain rfl : f = 0 := Subtype.ext hf0
        have gw : GoodE (.move i u v s) :=
          ⟨gJ.sorted.1.1, gJ.clean.1, gJ.fine _ _ List.mem_cons_self _ rfl⟩
        refine ⟨pureD_ok gw, ?_⟩
        change (pureD (.move i u v s)).rank = stageAfter k (cnfVal εF [(some (.move i u v s), 0)])
        rw [pureD_rank, digit_val,
          stageAfter_fixed_of_stage_fixed (move_gt_core i u v s) (move_stage_fixed hki u v s)]
      · cases h
    · cases h

/-- Every normalized `.unins k J` has a rank that is NOT a fixed point of `stage εF k`. -/
theorem stageAfter_cnf_nfix {k : ℕ} {J : Cnf} (ok : (UDesc.unins k J).Ok) :
    stageAfter k (cnfVal εF J) < stage εF k (stageAfter k (cnfVal εF J)) := by
  obtain ⟨hk, gJ, fJ, pJ, ne, hnf⟩ := ok
  have g := epsilon_jump
  have jk := support g k
  have hpos : 0 < cnfVal εF J := omega0_pos.trans_le (omega_le_sum pJ ne)
  rcases J with _ | ⟨⟨_ | w, f⟩, t⟩
  · exact absurd rfl ne
  · have hlt : cnfVal εF ((none, f) :: t) < ceilingAt (stage εF (k - 1)) :=
      (none_small gJ.sorted).trans (by rw [← stageAfter_zero k hk]; exact stageAfter_gt_core k 0)
    exact stageAfter_not_fixed hk hpos hlt
  · cases w with
    | seed =>
      have hC_gt : coreBound < ceilingAt (stage εF (k - 1)) := by
        rw [← stageAfter_zero k hk]; exact stageAfter_gt_core k 0
      have hC_eps : (ω : O) ^ ceilingAt (stage εF (k - 1)) = ceilingAt (stage εF (k - 1)) := by
        rw [← stageAfter_zero k hk]; exact stageAfter_eps k 0
      have hlt : cnfVal εF ((some .seed, f) :: t) < ceilingAt (stage εF (k - 1)) := by
        by_contra h
        have hle := (le_sum_iff g gJ.sorted hC_eps hC_gt.le).mp (not_lt.mp h)
        exact hC_gt.not_ge hle
      exact stageAfter_not_fixed hk hpos hlt
    | move i u v s =>
      have hfw : Fine k (.move i u v s) := fJ _ _ List.mem_cons_self _ rfl
      have hki : k ≤ i := hfw.1
      have hw_gt : coreBound < Expr.val εF (.move i u v s) := move_gt_core i u v s
      have hoff : offset (stage εF k) coreBound < Expr.val εF (.move i u v s) := by
        have h1 : offset (stage εF k) coreBound ≤ coreBound + 1 :=
          (offset_spec jk.normal _).2 ((lt_add_one _).trans_le jk.normal.strictMono.le_apply)
        exact h1.trans_lt (Expr.val_add_principal g (.move i u v s) hw_gt (strong.trans hw_gt))
      have hlead : Expr.val εF (.move i u v s) ≤ (ω : O) ^ optExp εF (some (.move i u v s)) f := by
        conv_lhs => rw [← Expr.val_eps g (.move i u v s)]
        exact opow_le_opow_right omega0_pos le_self_add
      have habs : offset (stage εF k) coreBound + cnfVal εF ((some (.move i u v s), f) :: t) =
          cnfVal εF ((some (.move i u v s), f) :: t) := by
        rw [cnfVal_cons, ← add_assoc, add_omega0_opow (hoff.trans_le hlead)]
      unfold stageAfter
      rw [habs]
      refine jk.normal.strictMono (lt_of_le_of_ne jk.normal.strictMono.le_apply fun hfix => ?_)
      have heps : (ω : O) ^ cnfVal εF ((some (.move i u v s), f) :: t) =
          cnfVal εF ((some (.move i u v s), f) :: t) := by
        rw [hfix]; exact jk.eps _
      have hcore : coreBound ≤ cnfVal εF ((some (.move i u v s), f) :: t) :=
        hw_gt.le.trans (hlead.trans (mem_le List.mem_cons_self))
      obtain ⟨w', hw'⟩ := single_of_eps gJ heps hcore rfl
      cases hw'
      simp [isFixedSingle, hki] at hnf
      exact hnf rfl

/-- Compare `.unins k J` against `.base D` by comparing `J` with `idxDU k D`. -/
def cmpUninsBase (k : ℕ) (J : Cnf) (D : GDesc) : Ordering :=
  let I := idxDU k D
  cmpCnfFuel (cnfWt J + cnfWt I + 1) J I

/-- Exact computable comparator for all extended descriptions `UDesc`. -/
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

theorem cmpUninsBase_spec {k : ℕ} {J : Cnf} {D : GDesc}
    (okU : (UDesc.unins k J).Ok) (okD : D.Ok) :
    (cmpUninsBase k J D).Compares (stageAfter k (cnfVal εF J)) D.rank := by
  have hnfix := stageAfter_cnf_nfix okU
  obtain ⟨hk, gJ, fJ, pJ, ne, hnf⟩ := okU
  have hne : D.rank ≠ stageAfter k (cnfVal εF J) :=
    desc_avoids_nonfixed hk (stageAfter_mem k _) (stageAfter_gt_core k _) hnfix okD
  cases D with
  | low f =>
    unfold cmpUninsBase idxDU
    rcases J with _ | ⟨hd, t⟩
    · exact absurd rfl ne
    · exact (low_lt_core f).trans (stageAfter_gt_core k _)
  | idx c =>
    have ix := idxDU_spec hk okD
    have hcmp := (cmpFuel_correct epsilon_jump (cnfWt J + cnfWt (idxDU k (.idx c)) + 1)).2.2
      J (idxDU k (.idx c)) gJ.sorted ix.sorted (Nat.lt_succ_self _)
    unfold cmpUninsBase
    cases heq : cmpCnfFuel (cnfWt J + cnfWt (idxDU k (.idx c)) + 1) J (idxDU k (.idx c)) with
    | lt =>
      rw [heq] at hcmp
      have hlt_off : cnfVal εF J < offset (stageAfter k) (Gen.Desc.idx c).rank :=
        lt_of_lt_of_le hcmp ix.lo
      have hle : stageAfter k (cnfVal εF J) ≤ (Gen.Desc.idx c).rank := by
        by_contra h
        exact hlt_off.not_ge ((offset_spec (stageAfter_normal k) _).2 (not_le.mp h))
      exact lt_of_le_of_ne hle hne.symm
    | gt =>
      rw [heq] at hcmp
      have hge_off : offset (stageAfter k) (Gen.Desc.idx c).rank ≤ cnfVal εF J :=
        ix.hi.trans (Order.add_one_le_of_lt hcmp)
      exact lt_of_lt_of_le (offset_spec (stageAfter_normal k) _).1
        ((stageAfter_normal k).monotone hge_off)
    | eq =>
      rw [heq] at hcmp
      have hval : cnfVal εF J = cnfVal εF (idxDU k (.idx c)) := hcmp
      -- `idxDU k (.idx c)` is either `[]` or `[(some (.move i u v s), 0)]` with `k ≤ i`
      have hI_shape : ∀ (n : ℕ) (w : Expr),
          idxU k n w = [] ∨ ∃ i u v s, k ≤ i ∧ idxU k n w = [(some (.move i u v s), 0)] := by
        intro n
        induction n with
        | zero => intro w; exact .inl rfl
        | succ n ih =>
          intro w
          cases w with
          | seed => exact .inl rfl
          | move i u v s =>
            rw [idxU]
            split_ifs with hki
            · exact .inr ⟨i, u, v, s, hki, rfl⟩
            · exact ih (topE u v s)
      obtain ⟨_, _, w, f, t, rfl⟩ := okD
      rcases hI_shape w.wt w with hnil | ⟨i, u, v, s, hki, hsing⟩
      · change cnfVal εF J = cnfVal εF (idxU k w.wt w) at hval
        rw [hnil] at hval
        have hpos : 0 < cnfVal εF J := omega0_pos.trans_le (omega_le_sum pJ ne)
        exact absurd hval (ne_of_gt hpos)
      · change cnfVal εF J = cnfVal εF (idxU k w.wt w) at hval
        rw [hsing, digit_val] at hval
        have heps := Expr.val_eps epsilon_jump (.move i u v s)
        have hcore := (move_gt_core i u v s).le
        obtain ⟨w', hw'⟩ := single_of_eps gJ heps hcore hval
        have hwf1 : w'.WF εF := by
          have hs := gJ.sorted; rw [hw'] at hs; exact hs.1.1
        have hcl1 : Clean εF w' := by
          have hc := gJ.clean; rw [hw'] at hc; exact hc.1
        have hwf2 : (Expr.move i u v s).WF εF := by
          have hs := ix.sorted; change cnfSorted εF (idxU k w.wt w) at hs
          rw [hsing] at hs; exact hs.1.1
        have hcl2 : Clean εF (.move i u v s) := by
          have hc := ix.clean; change CleanSum εF (idxU k w.wt w) at hc
          rw [hsing] at hc; exact hc.1
        have hveq : w'.val εF = (Expr.move i u v s).val εF := by
          rw [← digit_val w', ← hw', hval]
        obtain rfl := unique epsilon_jump hcl1 hcl2 hveq
        rw [hw'] at hnf
        simp [isFixedSingle, hki] at hnf
        exact absurd rfl hnf

/-- **Exact computable comparison for all `UDesc`.** -/
theorem cmpU_spec {U V : UDesc} (hU : U.Ok) (hV : V.Ok) :
    (cmpU U V).Compares U.rank V.rank := by
  cases U with
  | base D =>
    cases V with
    | base E => exact cmpG_spec hU hV
    | unins k J => exact compares_swap (cmpUninsBase_spec hV hU)
  | unins k₁ J₁ =>
    cases V with
    | base D => exact cmpUninsBase_spec hU hV
    | unins k₂ J₂ =>
      dsimp only [cmpU]
      split_ifs with hlt₁ hlt₂
      · -- k₁ < k₂
        have hy_fix : stage εF k₁ (stageAfter k₂ (cnfVal εF J₂)) = stageAfter k₂ (cnfVal εF J₂) :=
          stage_fixes_lower hlt₁ _
        have hy_SA : stageAfter k₁ (stageAfter k₂ (cnfVal εF J₂)) = stageAfter k₂ (cnfVal εF J₂) :=
          stageAfter_fixed_of_stage_fixed (stageAfter_gt_core k₂ _) hy_fix
        have hy_eps : (ω : O) ^ stageAfter k₂ (cnfVal εF J₂) = stageAfter k₂ (cnfVal εF J₂) :=
          stageAfter_eps k₂ _
        have hy_core : coreBound < stageAfter k₂ (cnfVal εF J₂) := stageAfter_gt_core k₂ _
        have hnfix₂ := stageAfter_cnf_nfix hV
        rcases J₁ with _ | ⟨⟨_ | w, f⟩, t⟩
        · exact absurd rfl hU.2.2.2.2.1
        · have hlt : cnfVal εF ((none, f) :: t) < stageAfter k₂ (cnfVal εF J₂) :=
            (none_small hU.2.1.sorted).trans hy_core
          exact ((stageAfter_normal k₁).strictMono hlt).trans_eq hy_SA
        · have gw : GoodE w :=
            ⟨hU.2.1.sorted.1.1, hU.2.1.clean.1, hU.2.1.fine _ _ List.mem_cons_self w rfl⟩
          have hcmp := compares_swap (cmpUninsBase_spec hV (pureD_ok gw))
          rw [pureD_rank] at hcmp
          dsimp only []
          cases heq : (cmpUninsBase k₂ J₂ (pureD w)).swap with
          | lt =>
            rw [heq] at hcmp
            have hlt : cnfVal εF ((some w, f) :: t) < stageAfter k₂ (cnfVal εF J₂) := by
              by_contra h
              exact hcmp.not_ge ((le_sum_iff epsilon_jump hU.2.1.sorted hy_eps hy_core.le).mp (not_lt.mp h))
            exact ((stageAfter_normal k₁).strictMono hlt).trans_eq hy_SA
          | eq =>
            rw [heq] at hcmp
            exact absurd hcmp (expr_avoids_nonfixed (stageAfter_mem k₂ _) hy_core hnfix₂ w.wt w le_rfl gw.wf)
          | gt =>
            rw [heq] at hcmp
            have hgt : stageAfter k₂ (cnfVal εF J₂) < cnfVal εF ((some w, f) :: t) :=
              lt_of_lt_of_le hcmp ((le_sum_iff epsilon_jump hU.2.1.sorted
                (Expr.val_eps epsilon_jump w) (w.val_ge_coreBound epsilon_jump)).mpr le_rfl)
            change stageAfter k₂ (cnfVal εF J₂) < stageAfter k₁ (cnfVal εF ((some w, f) :: t))
            rw [← hy_SA]
            exact (stageAfter_normal k₁).strictMono hgt
      · -- k₂ < k₁
        have hy_fix : stage εF k₂ (stageAfter k₁ (cnfVal εF J₁)) = stageAfter k₁ (cnfVal εF J₁) :=
          stage_fixes_lower hlt₂ _
        have hy_SA : stageAfter k₂ (stageAfter k₁ (cnfVal εF J₁)) = stageAfter k₁ (cnfVal εF J₁) :=
          stageAfter_fixed_of_stage_fixed (stageAfter_gt_core k₁ _) hy_fix
        have hy_eps : (ω : O) ^ stageAfter k₁ (cnfVal εF J₁) = stageAfter k₁ (cnfVal εF J₁) :=
          stageAfter_eps k₁ _
        have hy_core : coreBound < stageAfter k₁ (cnfVal εF J₁) := stageAfter_gt_core k₁ _
        have hnfix₁ := stageAfter_cnf_nfix hU
        rcases J₂ with _ | ⟨⟨_ | w, f⟩, t⟩
        · exact absurd rfl hV.2.2.2.2.1
        · have hlt : cnfVal εF ((none, f) :: t) < stageAfter k₁ (cnfVal εF J₁) :=
            (none_small hV.2.1.sorted).trans hy_core
          exact ((stageAfter_normal k₂).strictMono hlt).trans_eq hy_SA
        · have gw : GoodE w :=
            ⟨hV.2.1.sorted.1.1, hV.2.1.clean.1, hV.2.1.fine _ _ List.mem_cons_self w rfl⟩
          have hcmp := cmpUninsBase_spec hU (pureD_ok gw)
          rw [pureD_rank] at hcmp
          dsimp only []
          cases heq : cmpUninsBase k₁ J₁ (pureD w) with
          | gt =>
            rw [heq] at hcmp
            have hlt : cnfVal εF ((some w, f) :: t) < stageAfter k₁ (cnfVal εF J₁) := by
              by_contra h
              exact hcmp.not_ge ((le_sum_iff epsilon_jump hV.2.1.sorted hy_eps hy_core.le).mp (not_lt.mp h))
            exact ((stageAfter_normal k₂).strictMono hlt).trans_eq hy_SA
          | eq =>
            rw [heq] at hcmp
            exact absurd hcmp.symm (expr_avoids_nonfixed (stageAfter_mem k₁ _) hy_core hnfix₁ w.wt w le_rfl gw.wf)
          | lt =>
            rw [heq] at hcmp
            have hgt : stageAfter k₁ (cnfVal εF J₁) < cnfVal εF ((some w, f) :: t) :=
              lt_of_lt_of_le hcmp ((le_sum_iff epsilon_jump hV.2.1.sorted
                (Expr.val_eps epsilon_jump w) (w.val_ge_coreBound epsilon_jump)).mpr le_rfl)
            change stageAfter k₁ (cnfVal εF J₁) < stageAfter k₂ (cnfVal εF ((some w, f) :: t))
            rw [← hy_SA]
            exact (stageAfter_normal k₂).strictMono hgt
      · -- k₁ = k₂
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

/-! ## Part 4: Constructive walk-name compiler `uninsName` / `nameU` -/

theorem lifted_add (T : ℕ → Pat) (k m : ℕ) : lifted (lifted T k) m = lifted T (k + m) := by
  unfold lifted
  rw [← Function.iterate_add_apply, Nat.add_comm]

/-- `writeF_spareAt` generalized to any stage `k ≤ i` for `w = .move i u v s`. -/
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

/-- Constructive walk-name trial for `stageAfter k (cnfVal εF J)`. -/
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

/-- **Soundness and halting of `uninsName`**: constructively produces a `denotesC` walk name
for `stageAfter k (cnfVal εF J)` for every `k` and fine good `J`. -/
theorem uninsName_hits {k : ℕ} {J : Cnf}
    (gJ : Good J) (fJ : Digs (Fine k) J) (pJ : Pos J) (ne : J ≠ []) :
    ∃ m, Hits (uninsName k J) m ∧
      denotesC epsStep (max k (lastSum J), m) (stageAfter k (cnfVal εF J)) := by
  have g := epsilon_jump
  have jk := support g k
  set N := max k (lastSum J)
  have hB : Block (ceilingRows epsStep N) (ceilingAt (stage εF N)) :=
    ceiling_block (support g N)
  obtain ⟨c, hc, wc⟩ := (writeF_aux g N (cnfWt J + 1)).2 0 J (Nat.lt_succ_self _)
    (le_max_right k _) (gJ.fineSum pJ) gJ.clean gJ.sorted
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
  rcases J with _ | ⟨⟨_ | w, f⟩, t⟩
  · exact absurd rfl ne
  · -- J = (none, f) :: t
    have sp : Spare (ceilingRows epsStep N) (upgrade (lifted epsStep k)) factorRows
        (tailF (stage εF k) coreBound 0) := by
      rw [tail_zero]
      exact (root_spare g (le_max_left k _)).shorten (upgrade_large (lifted epsStep k) (slot factorRows))
    obtain ⟨Y, hY, sy⟩ := spend_totalR hB (tail_adv jk core_power) htail_eps sp wc.cost
      (fun r hr _ => (none_small gJ.sorted).trans (by rw [tail_zero] at hr; exact hr))
    rw [htail_val] at sy
    obtain ⟨ms, q, z⟩ := atRootR_hits g (sy.here jk.toSegment)
    obtain ⟨_, _, y, e, m, _⟩ := nameCut_sound g z
    rw [hasRankRaw_unique e sy.block.rank] at m
    exact ⟨ms, hc.next (hY.next q), m⟩
  · cases w with
    | seed =>
      have sp : Spare (ceilingRows epsStep N) (upgrade (lifted epsStep k)) factorRows
          (tailF (stage εF k) coreBound 0) := by
        rw [tail_zero]
        exact (root_spare g (le_max_left k _)).shorten (upgrade_large (lifted epsStep k) (slot factorRows))
      obtain ⟨Y, hY, sy⟩ := spend_totalR hB (tail_adv jk core_power) htail_eps sp wc.cost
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
      obtain ⟨_, _, y, e, m, _⟩ := nameCut_sound g z
      rw [hasRankRaw_unique e sy.block.rank] at m
      exact ⟨ms, hc.next (hY.next q), m⟩
    | move i u v s =>
      set w := Expr.move i u v s
      have hfw : Fine k w := fJ _ _ List.mem_cons_self w rfl
      have hki : k ≤ i := hfw.1
      have lw : lastStage w ≤ N := (le_max_left _ _).trans (le_max_right k _)
      obtain ⟨r, hr, sp⟩ := writeF_spareAtK g hki
        (gJ.fine _ _ List.mem_cons_self w rfl) gJ.clean.1 lw
      have hw_gt : coreBound < w.val εF := move_gt_core i u v s
      have hw_fix : stage εF k (w.val εF) = w.val εF := move_stage_fixed hki u v s
      have hwc : w.val εF ≤ cnfVal εF ((some w, f) :: t) :=
        (le_sum_iff g gJ.sorted (Expr.val_eps g w) (w.val_ge_coreBound g)).mpr le_rfl
      obtain ⟨Y, hY, sy⟩ := spend_fixedR hB jk.advances jk.eps sp wc.cost hw_fix hwc
        (fun r' lt fx => by
          have es : (ω : O) ^ r' = r' := by
            have := jk.eps r'
            rwa [fx] at this
          refine lt_of_not_ge fun h => ?_
          exact absurd ((le_sum_iff g gJ.sorted es ((w.val_ge_coreBound g).trans lt.le)).mp h)
            (not_le.mpr lt))
      have habs : stage εF k (cnfVal εF ((some w, f) :: t)) =
          stageAfter k (cnfVal εF ((some w, f) :: t)) := by
        have hoff : offset (stage εF k) coreBound < w.val εF := by
          have h1 : offset (stage εF k) coreBound ≤ coreBound + 1 :=
            (offset_spec jk.normal _).2 ((lt_add_one _).trans_le jk.normal.strictMono.le_apply)
          exact h1.trans_lt (Expr.val_add_principal g w hw_gt (strong.trans hw_gt))
        have hlead : w.val εF ≤ (ω : O) ^ optExp εF (some w) f := by
          conv_lhs => rw [← Expr.val_eps g w]
          exact opow_le_opow_right omega0_pos le_self_add
        unfold stageAfter
        rw [cnfVal_cons, ← add_assoc, add_omega0_opow (hoff.trans_le hlead)]
      rw [habs] at sy
      obtain ⟨ms, q, z⟩ := atRootR_hits g (sy.here jk.toSegment)
      obtain ⟨_, _, y, e, m, _⟩ := nameCut_sound g z
      rw [hasRankRaw_unique e sy.block.rank] at m
      exact ⟨ms, hr.next (hc.next (hY.next q)), m⟩

/-- Executable walk-name compiler for all `UDesc`. -/
def nameU (fuel : ℕ) : UDesc → Option CutAddr
  | .base D => nameG fuel D
  | .unins k J => ((uninsName k J).run fuel).map fun m => toE (max k (lastSum J), m)

theorem nameU_sound {fuel : ℕ} {U : UDesc} {a : CutAddr} (ok : U.Ok)
    (h : nameU fuel U = some a) : denotesE epsStep a U.rank := by
  cases U with
  | base D => exact nameG_sound ok h
  | unins k J =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨m', hit, d⟩ := uninsName_hits ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1
    obtain rfl := trial_value hit hm
    exact denotesE_of d

theorem nameU_total {U : UDesc} (ok : U.Ok) (far : Far U.rank) :
    Some' fun fuel => nameU fuel U := by
  cases U with
  | base D => exact nameG_total ok far
  | unins k J =>
    obtain ⟨m, ⟨N, hit⟩, _⟩ := uninsName_hits ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1
    refine ⟨N, fun fuel hf => ?_⟩
    change (((uninsName k J).run fuel).map _).isSome = true
    rw [(uninsName k J).stays hf hit]
    rfl

theorem nameU_total_unins {k : ℕ} {J : Cnf} (ok : (UDesc.unins k J).Ok) :
    Some' fun fuel => nameU fuel (.unins k J) :=
  nameU_total ok (.inr (stageAfter_gt_core k _).le)

/-! ## Part 5: Mixed words, absorption, closing rows, and concrete witness -/

/-- Every point of an inscribed step of stage `i ≥ k` fixes `stage εF k`. -/
theorem unins_fixed_by_higher_ins {k i : ℕ} (hki : k ≤ i) {a b p : O} (hb : 0 < b)
    (hp : p ∈ Set.range (level a (stage εF i) b)) : stage εF k p = p := by
  have g := epsilon_jump
  have ji := support g i
  have jk := support g k
  have hfixi : stage εF i p = p := base_fix_of_sec a ji.normal (ji.eps.pos 0) hb hp
  exact le_antisymm ((stage_mono g hki p).trans_eq hfixi) jk.normal.strictMono.le_apply

/-- Every point of a higher uninscribed step `stage εF m` (`k < m`) fixes `stage εF k`. -/
theorem unins_fixed_by_higher_unins {k m : ℕ} (hkm : k < m) {p : O}
    (hp : p ∈ Set.range (stage εF m)) : stage εF k p = p :=
  (stage_large_mem epsilon_jump hkm hp).1

/-- Every point `p` of `stage εF k` fixes every lower inscribed step `level a (stage εF i) b`
with `i < k` and `a, b < p`. -/
theorem lower_ins_fixed_by_unins {i k : ℕ} (hik : i < k) {a b p : O}
    (hp : p ∈ Set.range (stage εF k)) (hap : a < p) (hbp : b < p) :
    level a (stage εF i) b p = p := by
  have ji := support epsilon_jump i
  have hd : Diag a (stage εF i) p = p := (stage_large_mem epsilon_jump hik hp).2 a hap
  have hmem := (diag_eq_self_iff a ji.normal (ji.eps.pos 0) (zero_le.trans_lt hbp)).mp hd
  exact (sec_fix a ji.normal (ji.eps.pos 0) hbp hmem).1

/-- **General row theorem for uninscribed stage `k ≥ 1`**: any open or closing row over a
described base `U` (`Reads U (.idx c)`) and a passing word `S` in `stage εF k` with fine good
increment `d` is a `Block` of rank `(uninsU k (cnfAdd (idxDU k (.idx c)) d)).rank`. -/
theorem unins_word_row {k : ℕ} (hk : 1 ≤ k) {o : Op} {U : Pat} {S : ℕ → Pat}
    {c d_word d : Cnf} {b : Bool} (hU : Reads U (.idx c))
    (hw : WordOK (stage εF k) (Gen.Desc.idx c).rank S d_word b)
    (no : o = .opn → b = true) (ne : d_word.isEmpty ≠ true)
    (hd : opAmt o d_word = some d) (fd : Digs (Fine k) d) :
    let J := cnfAdd (idxDU k (.idx c)) d
    Block (opRows o U (S (slot U))) (uninsU k J).rank ∧ (uninsU k J).Ok := by
  have jk := support epsilon_jump k
  have pc := val_pos_ne ne
  obtain ⟨gd, pd, nd, vd⟩ := opAmt_spec hd hw.good pc
  have om := omega_le_sum pd nd
  have hrow : Block (opRows o U (S (slot U)))
      (stage εF k (offset (stage εF k) (Gen.Desc.idx c).rank + cnfVal εF d)) := by
    by_cases ho : o = .opn
    · subst ho
      have hb := hw.exact (no rfl) hU.block hU.len (.start jk (Gen.Desc.idx c).rank_eps)
      rw [zero_add] at hb
      have q : tailF (stage εF k) (Gen.Desc.idx c).rank (cnfVal εF d) =
          stage εF k (offset (stage εF k) (Gen.Desc.idx c).rank + cnfVal εF d) :=
        pre_absorb _ _ (Ordinal.one_add_of_omega0_le om)
      rw [← q, vd]
      exact hb
    · rw [vd]
      exact hw.pass.rank jk (Gen.Desc.idx c).rank_eps pc hU.block hU.len ho (vd ▸ om)
  obtain ⟨hr, gJ, fJ, pJ, neJ⟩ := unins_rank_law hk hU.ok gd fd pd nd
  obtain ⟨okU, rU⟩ := uninsU_spec hk gJ fJ pJ neJ
  refine ⟨?_, okU⟩
  rw [rU, ← hr]
  exact hrow

/-- **Concrete end-to-end witness**: for every `k ≥ 1`, closing one uninscribed step
`lifted epsStep k` over `factorRows` yields a valid `Block` of rank `stageAfter k ω` that
avoids every `D : Gen.Desc` (`D.Ok`) yet is constructively named by `nameU`. -/
theorem unins_closing_witness {k : ℕ} (hk : 1 ≤ k) :
    Block (opRows .cls factorRows (lifted epsStep k (slot factorRows))) (stageAfter k ω) ∧
      (∀ D : GDesc, D.Ok → D.rank ≠ stageAfter k ω) ∧
      (∃ N, ∀ fuel, N ≤ fuel → ∃ a, nameU fuel (uninsU k [(none, nOne)]) = some a ∧
        denotesE epsStep a (stageAfter k ω)) := by
  have g := epsilon_jump
  have jk := support g k
  have hU : Reads factorRows (pureD .seed) :=
    ⟨by rw [pureD_rank]; exact factor_block, pureD_ok ⟨trivial, trivial, trivial⟩, by decide⟩
  obtain ⟨gc, pc, sp⟩ := Wrd.spec .one (by rw [Wrd.inc])
  have h1 := ok_letter (z := (pureD .seed).rank) jk pc sp
  rw [Wrd.den] at h1
  have hw : WordOK (stage εF k) (pureD .seed).rank (lifted epsStep k) [(none, 0)] true :=
    ⟨gc, h1.1 _ le_rfl (pureD .seed).rank_eps, fun _ => h1.2 _ le_rfl (pureD .seed).rank_eps⟩
  have hd : opAmt .cls [(none, 0)] = some [(none, nOne)] := by
    rfl
  have fd : Digs (Fine k) [(none, nOne)] := by
    intro o e m w ow
    obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    cases ow
  have hidx : idxDU k (Gen.Desc.idx [(some .seed, 0)]) = [] := rfl
  have hadd : cnfAdd [] [(none, nOne)] = [(none, nOne)] := rfl
  have hval : cnfVal εF [(none, nOne)] = ω := by
    change (ω : O) ^ nOne.repr + 0 = ω
    rw [nOne_repr, opow_one, add_zero]
  obtain ⟨hblk, hok⟩ := unins_word_row hk (o := .cls) hU hw (fun h => by cases h) (by decide) hd fd
  rw [hidx, hadd] at hblk hok
  have hrank : (uninsU k [(none, nOne)]).rank = stageAfter k ω := by
    change stageAfter k (cnfVal εF [(none, nOne)]) = stageAfter k ω
    rw [hval]
  rw [hrank] at hblk
  refine ⟨hblk, fun D ok => desc_avoids_stageAfter_omega hk ok, ?_⟩
  obtain ⟨N, hN⟩ := nameU_total_unins (k := k) (J := [(none, nOne)]) hok
  refine ⟨N, fun fuel hf => ?_⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hN fuel hf)
  have hd_a := nameU_sound hok ha
  rw [hrank] at hd_a
  exact ⟨a, ha, hd_a⟩

end LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps

#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.expr_avoids_nonfixed
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.desc_avoids_nonfixed
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.desc_avoids_stageAfter_omega
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.idxU_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.unins_rank_law
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.unins_rank_law_low
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.cmpU_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.UDesc.unique
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.uninsName_hits
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.nameU_sound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.nameU_total_unins
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.unins_fixed_by_higher_ins
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.unins_fixed_by_higher_unins
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.lower_ins_fixed_by_unins
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.unins_word_row
#print axioms LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps.unins_closing_witness

