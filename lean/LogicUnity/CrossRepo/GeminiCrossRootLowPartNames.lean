import LogicUnity.CrossRepo.GeminiCrossRootNonExprParts
import LogicUnity.CrossRepo.GeminiCrossRootLowPartTerms

/-!
# CROSS-ROOT (Item #9a, `low-part-names`): Constructive Walk Names for Closings and Words with Low Parts

Resolves item #9 (sub-item `low-part-names`, `2026-12-22-2035-claude-opus56-low-part-names.md`) of
`lanes/main/BLOCKED-OPUS56.md`:

1. **Unrestricted base selection (`choose_specR_any`)**: using `core_diag` from
   `GeminiCrossRootLowPartTerms`, `factorRows` satisfies `Origin` for every `(a, b)` regardless of
   whether `a < coreBound`. Hence `chooseBaseR` works whenever `coreBound < y`, removing the
   `coreBound ≤ Dp.rank` restriction of `GeminiCrossRootNonExprParts.partName_hits` and proving
   `witnessLowPos_named` (`Dp = ε_0 < C ≤ Dq = C`).
2. **Both-low-parts index extraction & rank law (`idxBothLowD_spec`, `bothLow_rank_law`,
   `bothLow_word_row`)**: handles inscribed steps `inscribe (atBlock P) Q (lifted epsStep k)` where
   *both* `Dp.rank < coreBound` and `Dq.rank < coreBound` over any described base `D` with
   `coreBound ≤ D.rank`.
3. **Nested low-part description compiler (`LDesc`, `lowBlock_hits`, `nameL_sound`, `nameL_total`)**:
   inductive grammar closed under arbitrary nesting of low-part closings above `coreBound`,
   compiling every valid `L : LDesc` to a `Here`-block with `History` and a constructive `CutAddr`
   in `denotesE epsStep` with unconditional `Some'` totality (zero `Far` gap).
4. **Unified closing-row & open-step naming (`lowPart_closing_named`, `openStep_named`)** and
   **concrete witnesses** (`witnessLowPos_named`, `witnessBothLow_block`, `witnessBothLow_outside`,
   `witnessBothLow_named`, `witnessNestedLow_named`).
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootLowPartNames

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
open LogicUnity.CrossRepo.GeminiCrossRootNonExprParts
open LogicUnity.CrossRepo.GeminiCrossRootLowPartTerms (core_stage core_diag core_point)
open scoped Ordinal

private abbrev O := Ordinal.{0}
private abbrev GDesc := Gen.Desc
local notation "εF" => (fun a : O => ε_ a)

/-! ## Section 1: Unrestricted `choose_specR_any` and full `PDesc` naming -/

/-- `chooseBaseR` works for arbitrary `(a, b)` (including `a < coreBound`) whenever
`coreBound < y`, because `core_diag` supplies `Diag a (stage εF i) coreBound = coreBound`
for `from_axis` at `factorRows`. -/
theorem choose_specR_any {E V W : Pat} {r₀ a b y : O} {i : ℕ} {log₁ : List Line}
    (h : Block E r₀) (v : Here E V a) (w : Here E W b)
    (root : Spare E (largeRows (lifted epsStep i)) factorRows coreBound)
    (ltCore : coreBound < y) (u : beforeMove E epsStep εF log₁ y) :
    ∃ U z, Hits (chooseBaseR i V W log₁) U ∧
      Origin E (lifted epsStep i) (stage εF i) U V W z a b ∧
      coreBound ≤ z ∧ z < y ∧ dominates E epsStep εF i a b z log₁ := by
  have g := epsilon_jump
  induction log₁ with
  | nil =>
    exact ⟨factorRows, coreBound, ret_hits _,
      from_axis h (support g i) v w root (fun r => core_diag i r),
      le_rfl, ltCore, by simp [dominates]⟩
  | cons r rs ih =>
    obtain ⟨U, z, k, p, s, j, m⟩ := ih (fun e t => u _ (List.mem_cons_of_mem _ t))
    obtain ⟨l, q, t, f, b₀⟩ := u r List.mem_cons_self
    obtain ⟨d, w₁, o⟩ := earlier_exactR h v w f i
    rw [chooseBaseR]
    cases d with
    | false =>
      refine ⟨U, z, k.next (w₁.next (ret_hits _)), p, s, j, m.extend f le_rfl ?_⟩
      intro ha; cases o.mpr ha
    | true =>
      rcases lt_or_ge z t with n | n
      · refine ⟨_, _, k.next (w₁.next ?_), f.origin g h v w (o.mp rfl), s.trans n.le, b₀,
          m.extend f n.le (fun _ => le_rfl)⟩
        exact (lessC_yes h p.here (f.here g) n).next (ret_hits _)
      · refine ⟨_, _, k.next (w₁.next ?_), p, s, j, m.extend f le_rfl (fun _ => n)⟩
        exact (lessC_no h p.here (f.here g) n).next (ret_hits _)

/-- Every `PDesc.part` with `Ok` has rank strictly above `coreBound` (whether `coreBound ≤ Dp.rank`
or `coreBound ≤ Dq.rank`). -/
theorem part_gt_core {k : ℕ} {Dp Dq : GDesc} {J : Cnf}
    (okP : (PDesc.part k Dp Dq J).Ok) : coreBound < (PDesc.part k Dp Dq J).rank := by
  have ⟨_, _, hg, _, _, _, pJ, nJ, _⟩ := okP
  rcases hg with hp | hq
  · exact hp.trans_lt (PDesc.part_pos_lt k Dp Dq J)
  · exact hq.trans_lt (PDesc.part_coeff_lt pJ nJ)

/-- **Constructive walk-name compilation for EVERY `PDesc.part`** (removes `coreBound ≤ Dp.rank`
from `GeminiCrossRootNonExprParts.partName_hits`). -/
theorem partName_hits_any {k : ℕ} {Dp Dq : GDesc} {J : Cnf}
    (okP : (PDesc.part k Dp Dq J).Ok)
    (fp : FineDesc k Dp) (fq : FineDesc k Dq) :
    ∃ m, Hits (partName k Dp Dq J) m ∧
      denotesC epsStep (partStage k Dp Dq J, m) (PDesc.part k Dp Dq J).rank := by
  have g := epsilon_jump
  have ⟨hp, hq, _, _, gJ, fJ, pJ, nJ, hltJ⟩ := okP
  set n := partStage k Dp Dq J
  have hk : k ≤ n := le_max_left _ _
  have lp : lastDesc Dp ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have lq : lastDesc Dq ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have lJ : lastSum J ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨rp, hrp, hpHere, hpHist⟩ := descBlock_hits hp fp lp
  obtain ⟨rq, hrq, hqHere, hqHist⟩ := descBlock_hits hq fq lq
  obtain ⟨rJ, hrJ, wsJ⟩ := (writeF_aux g n (cnfWt J + 1)).2 k J (Nat.lt_succ_self _) lJ
    fJ gJ.clean gJ.sorted
  have hB : Block (ceilingRows epsStep n) (ceilingAt (stage εF n)) := ceiling_block (support g n)
  have hposLt : Dp.rank < (PDesc.part k Dp Dq J).rank := PDesc.part_pos_lt k Dp Dq J
  have hcoeffLt : Dq.rank < (PDesc.part k Dp Dq J).rank := PDesc.part_coeff_lt pJ nJ
  have hbm : beforeMove (ceilingRows epsStep n) epsStep εF (rp.2 ++ rq.2 ++ rJ.2)
      (PDesc.part k Dp Dq J).rank :=
    ((hpHist.earlier hposLt).merge (hqHist.earlier hcoeffLt)).merge (wsJ.past.earlier hltJ)
  obtain ⟨U, z, hU, hOrig, hzCore, hzLt, hDom⟩ :=
    choose_specR_any hB hpHere hqHere (root_spare g hk) (part_gt_core okP) hbm
  have hBounds := hpHist.bounds g hqHist wsJ.past hzCore hDom (desc_rank_pos Dq)
  obtain ⟨Y, hY, hSpare⟩ := run_moveR hB (support g k) hpHere hqHere hOrig wsJ.cost hBounds
    wsJ.sz (desc_rank_gt_one Dq) hcoeffLt hzLt
  obtain ⟨ms, hms, hCut⟩ :=
    atRootR_hits g (hSpare.here (linked_level hpHere.block hqHere.block (support g k)).toSegment)
  obtain ⟨_, _, _, he, hm, _⟩ := nameCut_sound g hCut
  rw [hasRankRaw_unique he hSpare.block.rank] at hm
  exact ⟨ms, hrp.next (hrq.next (hrJ.next (hU.next (hY.next hms)))), hm⟩

/-- Full nameability predicate on `PDesc` without `coreBound ≤ Dp.rank`. -/
def NameableFull : PDesc → Prop
  | .base D => D.Ok
  | .part k Dp Dq J => (PDesc.part k Dp Dq J).Ok ∧ FineDesc k Dp ∧ FineDesc k Dq

theorem nameP_sound_full {P : PDesc} {fuel : ℕ} {i : CutAddr}
    (hN : NameableFull P) (h : nameP fuel P = some i) : denotesE epsStep i P.rank := by
  cases P with
  | base D => exact nameP_sound hN h
  | part k Dp Dq J =>
    obtain ⟨okP, fp, fq⟩ := hN
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨m', hit, d⟩ := partName_hits_any okP fp fq
    obtain rfl := trial_value hit hm
    exact denotesE_of d

theorem nameP_total_full {P : PDesc} (hN : NameableFull P) :
    RoadCrossRoot.Compose.Some' fun fuel => nameP fuel P := by
  cases P with
  | base D => exact nameP_total hN
  | part k Dp Dq J =>
    obtain ⟨okP, fp, fq⟩ := hN
    obtain ⟨m, ⟨N, hit⟩, _⟩ := partName_hits_any okP fp fq
    refine ⟨N, fun fuel hf => ?_⟩
    change (((partName k Dp Dq J).run fuel).map _).isSome = true
    rw [(partName k Dp Dq J).stays hf hit]
    rfl

/-- **Closes the open witness `witnessLowPos` from `GeminiCrossRootNonExprParts`**
(`Dp = .low 0 < C`, `Dq = pureD .seed = C`, `k = 0`). -/
theorem witnessLowPos_named :
    RoadCrossRoot.Compose.Some' fun fuel => nameP fuel witnessLowPos :=
  nameP_total_full ⟨witnessLowPos_ok, fineDesc_zero witnessLowPos_ok.1,
    fineDesc_zero witnessLowPos_ok.2.1⟩


/-! ## Section 2: Both-low-parts index extraction & rank law (`Dp < C` and `Dq < C`) -/

/-- Both position `Dp` and coefficient `Dq` have rank strictly below `coreBound`. -/
def BothLow (Dp Dq : GDesc) : Prop := Dp.rank < coreBound ∧ Dq.rank < coreBound

/-- When both `a < coreBound` and `b < coreBound`, `coreBound` is a fixed point of
`sectionAfter (stage εF k) a b`. -/
theorem core_section_fixed (k : ℕ) {a b : O} (ha : a < coreBound) (hb : b < coreBound) :
    sectionAfter (stage εF k) a b coreBound = coreBound := by
  have j := support epsilon_jump k
  exact ((sectionAfter_cmp_of_diag j.normal j.eps ha (core_diag k ha) (b := b)
    (c := coreBound)).2.2 hb).2.1 rfl

/-- When both `a, b < coreBound`, `offset (sectionAfter (stage εF k) a b)` on ordinals `≥ coreBound`
depends only on comparisons against `sectionAfter ... c` for `c ≥ coreBound`. -/
theorem offset_congr_ge_core {k : ℕ} {a b z₁ z₂ : O} (ha : a < coreBound) (hb : b < coreBound)
    (hz₁ : coreBound ≤ z₁) (hz₂ : coreBound ≤ z₂)
    (h : ∀ c, coreBound ≤ c →
      (sectionAfter (stage εF k) a b c ≤ z₁ ↔ sectionAfter (stage εF k) a b c ≤ z₂)) :
    offset (sectionAfter (stage εF k) a b) z₁ = offset (sectionAfter (stage εF k) a b) z₂ := by
  refine offset_congr fun c => ?_
  rcases lt_or_ge c coreBound with hc | hc
  · have hlt : sectionAfter (stage εF k) a b c < coreBound := core_point k ha hb hc
    exact ⟨fun _ => hlt.le.trans hz₂, fun _ => hlt.le.trans hz₁⟩
  · exact h c hc

/-- Lead-term invariance of `offset (sectionAfter (stage εF k) a b)` for `BothLow` parts. -/
theorem offset_lead_bothLow {k : ℕ} {a b : O} {w : Expr} {f : NONote} {t : Cnf}
    (ha : a < coreBound) (hb : b < coreBound) (hb0 : 0 < b)
    (ss : cnfSorted εF ((some w, f) :: t)) :
    offset (sectionAfter (stage εF k) a b) (ε_ (cnfVal εF ((some w, f) :: t))) =
      offset (sectionAfter (stage εF k) a b) (w.val εF) := by
  have g := epsilon_jump
  have j := support g k
  have hw : coreBound ≤ w.val εF := w.val_ge_coreBound g
  have hlead : coreBound ≤ ε_ (cnfVal εF ((some w, f) :: t)) :=
    hw.trans ((le_sum_iff g ss (Expr.val_eps g w) hw).mpr le_rfl |>.trans
      g.normal.strictMono.le_apply)
  refine offset_congr_ge_core ha hb hlead hw fun c hc => ?_
  have cs : coreBound ≤ sectionAfter (stage εF k) a b c := by
    rw [← core_section_fixed k ha hb]
    exact (section_normal j.normal j.eps a b).strictMono.monotone hc
  have fx : ε_ (sectionAfter (stage εF k) a b c) = sectionAfter (stage εF k) a b c :=
    section_fixedS (k := k) (a := a) hb0 c
  have es : (ω : O) ^ (sectionAfter (stage εF k) a b c) = sectionAfter (stage εF k) a b c :=
    j.eps.atLevel j.normal _ _ _
  rw [← le_sum_iff g ss es cs]
  conv_lhs => rw [← fx]
  exact g.normal.strictMono.le_iff_le

/-- Index extraction for `Expr` relative to `sectionAfter (stage εF k) a b` when both `a, b < C`. -/
def idxBothLow (k : ℕ) : ℕ → Expr → Cnf
  | 0, _ => []
  | _ + 1, .seed => [(some .seed, 0)]
  | n + 1, .move i u v s =>
    if k ≤ i then [(some (.move i u v s), 0)]
    else idxBothLow k n (topE u v s)

theorem idxBothLow_spec {k : ℕ} {a b : O} (ha : a < coreBound) (hb : b < coreBound) (hb0 : 0 < b) :
    ∀ n w, w.wt ≤ n → Clean εF w → w.WF εF → Fine 0 w →
      IdxK k εF (sectionAfter (stage εF k) a b) (idxBothLow k n w) (w.val εF) ∧
      coreBound ≤ cnfVal εF (idxBothLow k n w) := by
  have g := epsilon_jump
  have j := support g k
  have hn := j.normal
  have he := j.eps
  have nS := section_normal hn he a b
  have Seps : ∀ c, (ω : O) ^ (sectionAfter (stage εF k) a b c) = sectionAfter (stage εF k) a b c :=
    fun c => he.atLevel hn _ _ _
  have Smem : ∀ c, sectionAfter (stage εF k) a b c ∈ Set.range (level a (stage εF k) b) :=
    fun c => ⟨_, rfl⟩
  intro n
  induction n with
  | zero => intro w hw; exact absurd hw (by cases w <;> simp [Expr.wt])
  | succ n ih =>
    intro w hw cl wf pf
    cases w with
    | seed =>
      have hfix : sectionAfter (stage εF k) a b coreBound = coreBound := core_section_fixed k ha hb
      refine ⟨?_, ?_⟩
      · change IdxK k εF (sectionAfter (stage εF k) a b) [(some .seed, 0)] coreBound
        exact IdxK.self g wf cl pf (offset_fixed nS hfix)
      · simp only [idxBothLow, cnfVal, Expr.val, add_zero]
        exact le_self_add.trans (Ordinal.right_le_opow _ one_lt_omega0)
    | move i u v s =>
      rw [idxBothLow]
      have ⟨pr, cu, cv, cs, ss⟩ := cl
      have ⟨_, pu, pv, ps⟩ := pf
      have ⟨wu, wv, _⟩ := wf
      have hdat := head_data g i u v s
      have hwGe : coreBound ≤ headVal εF i u v s := Expr.val_ge_coreBound g (.move i u v s)
      have az : a < headVal εF i u v s := ha.trans_le hwGe
      have bz : b < headVal εF i u v s := hb.trans_le hwGe
      by_cases hki : k ≤ i
      · rw [if_pos hki]
        have hd : Diag a (stage εF k) (headVal εF i u v s) = headVal εF i u v s := by
          rcases hki.lt_or_eq with hlt | rfl
          · have ji := support g i
            have fx := base_fix_of_sec (u.val εF) ji.normal (ji.eps.pos 0) (v.val_pos g) hdat.2
            exact (stage_large_mem g hlt ⟨_, fx⟩).2 _ az
          · have y := sec_fix (u.val εF) hn (he.pos 0) (v.val_pos g) hdat.2
            rw [sec_zero_coef] at y
            exact y.2 _ (ha.trans_le (u.val_ge_coreBound g))
        refine ⟨IdxK.self g wf cl ⟨hki, pu, pv, ps⟩ ((diag_index hn he (b := b) az hd).1 bz), ?_⟩
        simp only [cnfVal, Expr.val, add_zero]
        exact (hwGe.trans le_self_add).trans (Ordinal.right_le_opow _ one_lt_omega0)
      · rw [if_neg hki]
        have hik : i < k := not_le.mp hki
        have low : i < k ∨ (i = k ∧ u.val εF < a) ∨ (i = k ∧ u.val εF = a ∧ v.val εF < b) :=
          .inl hik
        have top : ∀ c, coreBound ≤ c → _ := fun c hc => by
          have hSc : coreBound ≤ sectionAfter (stage εF k) a b c := by
            rw [← core_section_fixed k ha hb]
            exact nS.strictMono.monotone hc
          exact topE_spec (i := i) (j := i) g wu wv ss (Seps c) hSc cs cu cv pu pv ps
        have ji := support g i
        have htopGe : coreBound ≤ (topE u v s).val εF := (topE u v s).val_ge_coreBound g
        have key : offset (sectionAfter (stage εF k) a b) (headVal εF i u v s) =
            offset (sectionAfter (stage εF k) a b) ((topE u v s).val εF) := by
          refine offset_congr_ge_core ha hb hwGe htopGe fun c hc => ?_
          rw [(top c hc).2.2.2.1]
          constructor
          · intro h
            by_cases hu : sectionAfter (stage εF k) a b c ≤ u.val εF
            · exact .inl hu
            by_cases hv : sectionAfter (stage εF k) a b c ≤ v.val εF
            · exact .inr (.inl hv)
            exact .inr (.inr ((point_le_head ji.normal ji.eps
              (lower_fixed g hb0 (Smem c) low (not_le.mp hu) (not_le.mp hv)) (not_le.mp hu)
              (Seps c) _).mp h))
          · rintro (h | h | h)
            · exact h.trans hdat.1.le
            · exact h.trans pr.coeff.le
            · exact h.trans pr.last.le
        obtain ⟨t1, t2, t3, _, t5⟩ := top coreBound le_rfl
        have ⟨hI, hGe⟩ := ih (topE u v s) (by omega) t2 t1 (t3.lower (Nat.zero_le _))
        exact ⟨hI.move key, hGe⟩

/-- Index of a described base `D` (`coreBound ≤ D.rank`) relative to a `BothLow` step. -/
def idxBothLowD (k : ℕ) : GDesc → Cnf
  | .idx ((some w, _) :: _) => idxBothLow k w.wt w
  | _ => [(some .seed, 0)]

theorem idxBothLowD_spec {k : ℕ} {Dp Dq D : GDesc}
    (hbl : BothLow Dp Dq) (ok : D.Ok) (hC : coreBound ≤ D.rank) :
    IdxK k εF (sectionAfter (stage εF k) Dp.rank Dq.rank) (idxBothLowD k D) D.rank ∧
    coreBound ≤ cnfVal εF (idxBothLowD k D) := by
  cases D with
  | low f => exact absurd hC (not_le.mpr (low_lt_core f))
  | idx c =>
    obtain ⟨gc, _, w, f, t, rfl⟩ := ok
    have ⟨r, hGe⟩ := idxBothLow_spec (k := k) hbl.1 hbl.2 (desc_rank_pos Dq) w.wt w le_rfl
      gc.clean.1 gc.sorted.1.1 (gc.fine _ _ List.mem_cons_self w rfl)
    exact ⟨r.move (offset_lead_bothLow hbl.1 hbl.2 (desc_rank_pos Dq) gc.sorted), hGe⟩

/-- **Exact rank law for `BothLow` inscribed steps over any described base `≥ C`.** -/
theorem bothLow_rank_law {k : ℕ} {Dp Dq D : GDesc} {d : Cnf}
    (hbl : BothLow Dp Dq) (ok : D.Ok) (hC : coreBound ≤ D.rank)
    (gd : Good d) (fd : Digs (Fine k) d) (pd : Pos d) (nd : d ≠ []) :
    let J := cnfAdd (idxBothLowD k D) d
    level Dp.rank (stage εF k) Dq.rank
        (offset (level Dp.rank (stage εF k) Dq.rank) D.rank + cnfVal εF d) =
      sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) ∧
    Good J ∧ FineSum k J ∧ Pos J ∧ J ≠ [] ∧
    coreBound < cnfVal εF J ∧
    coreBound < sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) := by
  have j := support epsilon_jump k
  obtain ⟨ix, hGe⟩ := idxBothLowD_spec (k := k) hbl ok hC
  have fI : Digs (Fine k) (idxBothLowD k D) := digs_of_fine _ ix.print
  have gI : Good (idxBothLowD k D) := ⟨ix.sorted, ix.clean, fun o e m w ow =>
    (fI o e m w ow).lower (Nat.zero_le _)⟩
  have pI : Pos (idxBothLowD k D) := none_pos_of_fine _ ix.print
  have om := omega_le_sum pd nd
  have vJ := gI.val_add gd
  have hGtC : coreBound < cnfVal εF (cnfAdd (idxBothLowD k D) d) := by
    rw [vJ]
    exact lt_of_le_of_lt hGe (lt_add_of_pos_right _ (omega0_pos.trans_le om))
  have ne : cnfAdd (idxBothLowD k D) d ≠ [] := fun h => by
    rw [h] at vJ
    have : (0 : O) = _ + _ := vJ
    exact absurd (this ▸ om.trans le_add_self) (not_le.mpr omega0_pos)
  have pJ := pI.add pd
  have hSecGt : coreBound < sectionAfter (stage εF k) Dp.rank Dq.rank
      (cnfVal εF (cnfAdd (idxBothLowD k D) d)) := by
    rw [← core_section_fixed k hbl.1 hbl.2]
    exact (section_normal j.normal j.eps Dp.rank Dq.rank).strictMono hGtC
  refine ⟨?_, gI.add gd, fineSum_of (fI.add fd) pJ, pJ, ne, hGtC, hSecGt⟩
  rw [rank_via_section j.normal j.eps (desc_rank_pos Dq) _ om, absorb_one ix.lo ix.hi om, ← vJ]

/-- **Block rank theorem for words and closing/interior rows with `BothLow` parts** over any
described base `≥ C`. -/
theorem bothLow_word_row {k : ℕ} {U P Q : Pat} {D Dp Dq : GDesc} {c : Cnf} {o : Op}
    (rU : Reads U D) (hC : coreBound ≤ D.rank) (rP : Reads P Dp) (rQ : Reads Q Dq)
    (hbl : BothLow Dp Dq) {e : Wrd} (he : e.inc = some c) (fc : Digs (Fine k) c)
    (ho : o ≠ .opn) :
    ∃ d, opAmt o c = some d ∧
      Block (opRows o U (e.den (inscribe (atBlock P) Q (lifted epsStep k)) (slot U)))
        (sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF (cnfAdd (idxBothLowD k D) d))) ∧
      Good (cnfAdd (idxBothLowD k D) d) ∧ FineSum k (cnfAdd (idxBothLowD k D) d) ∧
      Pos (cnfAdd (idxBothLowD k D) d) ∧ cnfAdd (idxBothLowD k D) d ≠ [] ∧
      coreBound < sectionAfter (stage εF k) Dp.rank Dq.rank
        (cnfVal εF (cnfAdd (idxBothLowD k D) d)) := by
  obtain ⟨gc, pc, sp⟩ := Wrd.spec e he
  obtain ⟨d, hd⟩ : ∃ d, opAmt o c = some d := by
    cases o with
    | opn => exact absurd rfl ho
    | cls => exact ⟨_, rfl⟩
    | inn => exact ⟨_, rfl⟩
  obtain ⟨gd, pd, nd, vd⟩ := opAmt_spec hd gc pc
  have fd : Digs (Fine k) d := by
    obtain ⟨t, ht, rfl⟩ := amount_op ho hd
    rcases c with _ | ⟨⟨q, f⟩, l⟩
    · exact fc
    · rw [show cnfMulPow ((q, f) :: l) t = [(q, f + t)] from if_pos ht]
      intro q' f' m w ow
      obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      exact fc _ f List.mem_cons_self w ow
  have jl := linked_level rP.block rQ.block (support epsilon_jump k)
  have bl := jump_op jl rU.block D.rank_eps rU.len o
    (S := e.den (inscribe (atBlock P) Q (lifted epsStep k))) sp pc (vd ▸ omega_le_sum pd nd)
  obtain ⟨hr, gJ, fJ, pJ, nJ, _, hSecGt⟩ := bothLow_rank_law hbl rU.ok hC gd fd pd nd
  rw [← vd, hr] at bl
  exact ⟨d, hd, bl, gJ, fJ, pJ, nJ, hSecGt⟩

/-- For every ordinal `x`, `x + ω` is never an epsilon number, hence strictly below
`sectionAfter (stage εF k) a b (x + ω)`. -/
theorem add_omega_lt_section (k : ℕ) (a b x : O) :
    x + ω < sectionAfter (stage εF k) a b (x + ω) := by
  have j := support epsilon_jump k
  have nS := section_normal j.normal j.eps a b
  refine lt_of_le_of_ne (nS.strictMono.le_apply) fun h => ?_
  have heps : (ω : O) ^ (x + ω) = x + ω := by
    have := j.eps.atLevel j.normal a b (offset (level a (stage εF k) b) a + (x + ω))
    change (ω : O) ^ (sectionAfter (stage εF k) a b (x + ω)) =
      sectionAfter (stage εF k) a b (x + ω) at this
    rwa [← h] at this
  have hP : IsPrincipal (· + ·) (x + ω) := by
    rw [← heps]; exact isPrincipal_add_omega0_opow _
  have hlt1 : x < x + ω := lt_add_of_pos_right x omega0_pos
  have hlt2 : ω < x + ω := by
    have hle : ω ≤ x + ω := le_add_self
    refine lt_of_le_of_ne hle fun hEq => ?_
    have h1 : (ω : O) ^ (1 : O) < (ω : O) ^ (ω : O) :=
      (Ordinal.isNormal_opow one_lt_omega0).strictMono one_lt_omega0
    rw [Ordinal.opow_one] at h1
    rw [← hEq] at heps
    rw [heps] at h1
    exact lt_irrefl _ h1
  exact (hP hlt1 hlt2).ne rfl


/-! ## Section 3: Nested low-part descriptor (`LDesc`) and unified walk-name compiler -/

/-- Nested descriptor extending `GDesc` with arbitrary-depth inscribed steps `LDesc.part k Dp Dq J`
whose position `Dp` and/or coefficient `Dq` may have rank `< coreBound`, `≥ coreBound`, or
themselves be nested `.part` descriptors, as long as the resulting rank exceeds `coreBound`. -/
inductive LDesc where
  | base (D : GDesc)
  | part (k : ℕ) (Dp Dq : LDesc) (J : Cnf)

/-- Ordinal rank denoted by an `LDesc`. -/
noncomputable def LDesc.rank : LDesc → O
  | .base D => D.rank
  | .part k Dp Dq J => sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J)

/-- Minimum ceiling stage needed to compile an `LDesc`. -/
def LDesc.last : LDesc → ℕ
  | .base D => lastDesc D
  | .part k Dp Dq J => max k (max Dp.last (max Dq.last (lastSum J)))

/-- Stage-compatibility predicate for `LDesc` at stage `k` (mirrors `Fine` on `Expr`). -/
def LFine : ℕ → LDesc → Prop
  | k, .base D => FineDesc k D
  | k, .part j _ _ _ => k ≤ j

theorem lfine_zero {L : LDesc} (ok : match L with | .base D => D.Ok | .part _ _ _ _ => True) :
    LFine 0 L := by
  cases L with
  | base D => exact fineDesc_zero ok
  | part j _ _ _ => exact Nat.zero_le j

/-- Well-formedness predicate for `LDesc`: every `.part` has well-formed stage-compatible parts,
a valid positive non-empty increment `J`, `cnfVal εF J < rank`, and `coreBound < rank`. -/
def LDesc.Ok : LDesc → Prop
  | .base D => D.Ok
  | .part k Dp Dq J =>
      Dp.Ok ∧ Dq.Ok ∧ LFine k Dp ∧ LFine k Dq ∧
      Good J ∧ FineSum k J ∧ Pos J ∧ J ≠ [] ∧
      cnfVal εF J < sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) ∧
      coreBound < sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J)

theorem LDesc.part_pos_lt (k : ℕ) (Dp Dq : LDesc) (J : Cnf) :
    Dp.rank < (LDesc.part k Dp Dq J).rank :=
  section_gt (support epsilon_jump k).normal (support epsilon_jump k).eps _ _ _

theorem LDesc.part_coeff_lt {k : ℕ} {Dp Dq : LDesc} {J : Cnf} (pJ : Pos J) (nJ : J ≠ []) :
    Dq.rank < (LDesc.part k Dp Dq J).rank := by
  have jk := support epsilon_jump k
  have b0 : Dq.rank ≤ sectionAfter (stage εF k) Dp.rank Dq.rank 0 :=
    reach_coeff jk.normal jk.eps ((section_tail jk.normal jk.eps _ _ _).mp ⟨0, rfl⟩).2
  have h0 : 0 < cnfVal εF J := omega0_pos.trans_le (omega_le_sum pJ nJ)
  exact b0.trans_lt ((section_normal jk.normal jk.eps _ _).strictMono h0)

theorem LDesc.rank_gt_one {L : LDesc} (ok : L.Ok) : (1 : O) < L.rank := by
  cases L with
  | base D => exact desc_rank_gt_one D
  | part k Dp Dq J =>
    have h1C : (1 : O) < coreBound := (desc_rank_gt_one (.low 0)).trans (low_lt_core 0)
    exact h1C.trans ok.2.2.2.2.2.2.2.2.2

theorem LDesc.rank_pos {L : LDesc} (ok : L.Ok) : (0 : O) < L.rank :=
  zero_lt_one.trans (L.rank_gt_one ok)

/-- Recursive trial compiling any `LDesc` to a block and move history inside `ceilingRows`. -/
def lowBlock : LDesc → Trial Result
  | .base D => descBlock D
  | .part j Dp Dq J =>
      (lowBlock Dp).thenDo fun rp =>
      (lowBlock Dq).thenDo fun rq =>
      (writeFS epsStep J).thenDo fun rJ =>
      (chooseBaseR j rp.1 rq.1 (rp.2 ++ rq.2 ++ rJ.2)).thenDo fun U =>
      (runMoveR (lifted epsStep j) U rp.1 rq.1 rJ.1).thenDo fun Y =>
      ret (Y, ⟨j, rp.1, rq.1, Y⟩ :: (rp.2 ++ rq.2 ++ rJ.2))

/-- **Inductive block compilation theorem for `LDesc`.** -/
theorem lowBlock_hits {n k : ℕ} {L : LDesc}
    (ok : L.Ok) (fL : LFine k L) (hle : L.last ≤ n) :
    ∃ r, Hits (lowBlock L) r ∧
      Here (ceilingRows epsStep n) r.1 L.rank ∧
      History (ceilingRows epsStep n) epsStep εF k r.2 L.rank := by
  induction L generalizing k with
  | base D =>
    exact descBlock_hits ok fL hle
  | part j Dp Dq J ihp ihq =>
    have g := epsilon_jump
    obtain ⟨okp, okq, fp, fq, gJ, fJ, pJ, nJ, hltJ, hGtC⟩ := ok
    have hkj : k ≤ j := fL
    have hj : j ≤ n := (le_max_left _ _).trans hle
    have lp : Dp.last ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hle
    have lq : Dq.last ≤ n :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hle
    have lJ : lastSum J ≤ n :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hle
    obtain ⟨rp, hrp, hpHere, hpHist⟩ := ihp okp fp lp
    obtain ⟨rq, hrq, hqHere, hqHist⟩ := ihq okq fq lq
    obtain ⟨rJ, hrJ, wsJ⟩ := (writeF_aux g n (cnfWt J + 1)).2 j J (Nat.lt_succ_self _) lJ
      fJ gJ.clean gJ.sorted
    have hB : Block (ceilingRows epsStep n) (ceilingAt (stage εF n)) := ceiling_block (support g n)
    have hposLt : Dp.rank < (LDesc.part j Dp Dq J).rank := LDesc.part_pos_lt j Dp Dq J
    have hcoeffLt : Dq.rank < (LDesc.part j Dp Dq J).rank := LDesc.part_coeff_lt pJ nJ
    have hbm : beforeMove (ceilingRows epsStep n) epsStep εF (rp.2 ++ rq.2 ++ rJ.2)
        (LDesc.part j Dp Dq J).rank :=
      ((hpHist.earlier hposLt).merge (hqHist.earlier hcoeffLt)).merge (wsJ.past.earlier hltJ)
    obtain ⟨U, z, hU, hOrig, hzCore, hzLt, hDom⟩ :=
      choose_specR_any hB hpHere hqHere (root_spare g hj) hGtC hbm
    have hBounds := hpHist.bounds g hqHist wsJ.past hzCore hDom (Dq.rank_pos okq)
    obtain ⟨Y, hY, hSpare⟩ := run_moveR hB (support g j) hpHere hqHere hOrig wsJ.cost hBounds
      wsJ.sz (Dq.rank_gt_one okq) hcoeffLt hzLt
    let entry : Line := ⟨j, rp.1, rq.1, Y⟩
    have hLog : Logged (ceilingRows epsStep n) epsStep εF entry Dp.rank Dq.rank
        (sectionAfter (stage εF j) Dp.rank Dq.rank (cnfVal εF J)) :=
      ⟨hpHere, hqHere, hSpare, ⟨_, rfl⟩, Dq.rank_pos okq, hposLt, hcoeffLt⟩
    have hHist := History.move g hpHist hqHist wsJ.past hLog hltJ
    exact ⟨(Y, entry :: (rp.2 ++ rq.2 ++ rJ.2)),
      hrp.next (hrq.next (hrJ.next (hU.next (hY.next (ret_hits _))))),
      hSpare.here (linked_level hpHere.block hqHere.block (support g j)).toSegment,
      hHist.weaken hkj⟩

/-- Walk-name trial for any `LDesc`. -/
def lowName (L : LDesc) : Trial (List Step) :=
  (lowBlock L).thenDo fun r => atRootR epsStep L.last r.1

/-- Fuel-indexed walk-name compiler for `LDesc` (zero `Far` gap). -/
def nameL (fuel : ℕ) (L : LDesc) : Option CutAddr :=
  ((lowName L).run fuel).map fun m => toE (L.last, m)

theorem lowName_hits {L : LDesc} (ok : L.Ok) :
    ∃ m, Hits (lowName L) m ∧ denotesC epsStep (L.last, m) L.rank := by
  have g := epsilon_jump
  have f0 : LFine 0 L := by
    cases L with
    | base D => exact fineDesc_zero ok
    | part j _ _ _ => exact Nat.zero_le j
  obtain ⟨r, hr, hHere, _⟩ := lowBlock_hits ok f0 le_rfl
  obtain ⟨ms, hms, hCut⟩ := atRootR_hits g hHere
  obtain ⟨_, _, _, he, hm, _⟩ := nameCut_sound g hCut
  rw [hasRankRaw_unique he hHere.block.rank] at hm
  exact ⟨ms, hr.next hms, hm⟩

/-- **Soundness of `nameL`:** every returned `CutAddr` denotes `L.rank` under `denotesE epsStep`. -/
theorem nameL_sound {L : LDesc} {fuel : ℕ} {i : CutAddr}
    (ok : L.Ok) (h : nameL fuel L = some i) : denotesE epsStep i L.rank := by
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨m', hit, d⟩ := lowName_hits ok
  obtain rfl := trial_value hit hm
  exact denotesE_of d

/-- **Totality of `nameL`:** succeeds for all sufficiently large fuel (zero `Far` gap). -/
theorem nameL_total {L : LDesc} (ok : L.Ok) :
    RoadCrossRoot.Compose.Some' fun fuel => nameL fuel L := by
  obtain ⟨m, ⟨N, hit⟩, _⟩ := lowName_hits ok
  refine ⟨N, fun fuel hf => ?_⟩
  change (((lowName L).run fuel).map _).isSome = true
  rw [(lowName L).stays hf hit]
  rfl

private theorem good_seed' : GoodE .seed := ⟨trivial, trivial, trivial⟩

private theorem good_omega_cnf' : Gen.Good [(none, nOne)] := by
  refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
  intro o f h w hw
  have := (Prod.mk.inj (List.mem_singleton.mp h)).1
  rw [this] at hw; cases hw

private theorem pos_omega_cnf' : Pos [(none, nOne)] := by
  intro e h
  obtain rfl := (Prod.mk.inj (List.mem_singleton.mp h)).2
  rw [nOne_repr]; exact zero_lt_one

private theorem fine_omega_cnf' (k : ℕ) : FineSum k [(none, nOne)] :=
  fineSum_of (fun _ _ h _ hw => by
    have := (Prod.mk.inj (List.mem_singleton.mp h)).1
    rw [this] at hw; cases hw) pos_omega_cnf'

private theorem omega_cnf_val' : cnfVal εF [(none, nOne)] = ω := by
  simp [cnfVal, nOne_repr]

/-- **Unified closing-row walk-name theorem for arbitrary `GDesc` parts (`Dp < C`, `Dq < C`,
both `< C`, or `≥ C`) over any described base `U` with `coreBound ≤ D.rank`.** -/
theorem lowPart_closing_named {k : ℕ} {U P Q : Pat} {D Dp Dq : GDesc}
    (rU : Gen.Reads U D) (hC : coreBound ≤ D.rank)
    (rP : Gen.Reads P Dp) (rQ : Gen.Reads Q Dq)
    (fp : FineDesc k Dp) (fq : FineDesc k Dq) :
    ∃ L : LDesc, L.Ok ∧
      Block (opRows .cls U (Wrd.one.den (inscribe (atBlock P) Q (lifted epsStep k)) (slot U)))
        L.rank ∧
      (∀ fuel i, nameL fuel L = some i → denotesE epsStep i L.rank) ∧
      RoadCrossRoot.Compose.Some' (fun fuel => nameL fuel L) := by
  have fc1 : Digs (Fine k) [(none, 0)] := fun _ _ m _ ow => by
    simp at m; exact absurd m.1 (by simp [ow])
  by_cases hge : PartsGeCore Dp Dq
  · obtain ⟨d, hd, bl, gJ, fJ, pJ, nJ⟩ :=
      nonExpr_word_row (k := k) (o := .cls) rU rP rQ hge (e := Wrd.one) rfl fc1 (by decide)
    have hd' : d = [(none, nOne)] := by simp [opAmt, cnfMulPow, nOne] at hd; exact hd.symm
    subst hd'
    have hJlt : cnfVal εF (cnfAdd (idxDP k Dp Dq D) [(none, nOne)]) <
        sectionAfter (stage εF k) Dp.rank Dq.rank
          (cnfVal εF (cnfAdd (idxDP k Dp Dq D) [(none, nOne)])) := by
      have gI : Good (idxDP k Dp Dq D) := by
        have ix := idxDP_spec (k := k) rP.ok rQ.ok hge rU.ok
        exact ⟨ix.sorted, ix.clean, fun o e m w ow =>
          (digs_of_fine _ ix.print o e m w ow).lower (Nat.zero_le _)⟩
      rw [gI.val_add good_omega_cnf', omega_cnf_val']
      exact add_omega_lt_section k Dp.rank Dq.rank _
    have hGtC : coreBound <
        sectionAfter (stage εF k) Dp.rank Dq.rank
          (cnfVal εF (cnfAdd (idxDP k Dp Dq D) [(none, nOne)])) := by
      rcases hge with hpC | hqC
      · exact hpC.trans_lt (LDesc.part_pos_lt k (.base Dp) (.base Dq) _)
      · exact hqC.trans_lt (LDesc.part_coeff_lt (Dp := .base Dp) (Dq := .base Dq) pJ nJ)
    let L : LDesc := .part k (.base Dp) (.base Dq) (cnfAdd (idxDP k Dp Dq D) [(none, nOne)])
    have okL : L.Ok := ⟨rP.ok, rQ.ok, fp, fq, gJ, fJ, pJ, nJ, hJlt, hGtC⟩
    exact ⟨L, okL, bl, fun _ _ h => nameL_sound okL h, nameL_total okL⟩
  · have hbl : BothLow Dp Dq := by
      unfold PartsGeCore at hge
      push Not at hge
      exact hge
    obtain ⟨d, hd, bl, gJ, fJ, pJ, nJ, hGtC⟩ :=
      bothLow_word_row (k := k) (o := .cls) rU hC rP rQ hbl (e := Wrd.one) rfl fc1 (by decide)
    have hd' : d = [(none, nOne)] := by simp [opAmt, cnfMulPow, nOne] at hd; exact hd.symm
    subst hd'
    have hJlt : cnfVal εF (cnfAdd (idxBothLowD k D) [(none, nOne)]) <
        sectionAfter (stage εF k) Dp.rank Dq.rank
          (cnfVal εF (cnfAdd (idxBothLowD k D) [(none, nOne)])) := by
      have gI : Good (idxBothLowD k D) := by
        have ix := (idxBothLowD_spec (k := k) hbl rU.ok hC).1
        exact ⟨ix.sorted, ix.clean, fun o e m w ow =>
          (digs_of_fine _ ix.print o e m w ow).lower (Nat.zero_le _)⟩
      rw [gI.val_add good_omega_cnf', omega_cnf_val']
      exact add_omega_lt_section k Dp.rank Dq.rank _
    let L : LDesc := .part k (.base Dp) (.base Dq) (cnfAdd (idxBothLowD k D) [(none, nOne)])
    have okL : L.Ok := ⟨rP.ok, rQ.ok, fp, fq, gJ, fJ, pJ, nJ, hJlt, hGtC⟩
    exact ⟨L, okL, bl, fun _ _ h => nameL_sound okL h, nameL_total okL⟩


/-! ## Section 4: Concrete Witnesses (Both-Low Closing & Nested Low-Part Closing) -/

/-- Concrete both-low witness: `k = 0`, `Dp = .low 0 < C`, `Dq = .low 0 < C`,
`J = [(some .seed, 0), (none, nOne)]` (rank = `sectionAfter (stage εF 0) (ε_ 0) (ε_ 0) (C + ω)`).
This is the exact closing row of `inscribe (atBlock (tape 0)) (tape 0) (lifted epsStep 0)`
over `factorRows` (rank `C`). -/
def witnessBothLow : LDesc :=
  .part 0 (.base (.low 0)) (.base (.low 0)) [(some .seed, 0), (none, nOne)]

private theorem factor_reads : Gen.Reads factorRows (pureD .seed) :=
  ⟨by rw [pureD_rank, Expr.val]; exact factor_block, pureD_ok good_seed', by decide⟩

private theorem tape0_reads : Gen.Reads (DotCrossRootGapCompile.tape 0) (.low 0) :=
  ⟨by simpa [Gen.Desc.rank] using (DotCrossRootGapCompile.tape_ok 0).1, trivial, by decide⟩

private theorem seed_plus_omega_val :
    cnfVal εF [(some .seed, 0), (none, nOne)] = coreBound + ω := by
  have h1 : cnfVal εF [(some .seed, 0)] = coreBound := digit_val .seed
  have h2 : cnfVal εF [(none, nOne)] = ω := omega_cnf_val'
  simp only [cnfVal, add_zero] at h1 h2 ⊢
  rw [h1, h2]

theorem witnessBothLow_ok : witnessBothLow.Ok := by
  have hC : coreBound ≤ (pureD .seed).rank := by rw [pureD_rank, Expr.val]
  have hbl : BothLow (.low 0) (.low 0) := ⟨low_lt_core 0, low_lt_core 0⟩
  have h1 := bothLow_rank_law (k := 0) hbl (pureD_ok good_seed') hC
    good_omega_cnf' (fun _ _ m _ ow => by simp at m; exact absurd m.1 (by simp [ow]))
    pos_omega_cnf' (by simp)
  have hJ : cnfAdd (idxBothLowD 0 (pureD .seed)) [(none, nOne)] =
      [(some .seed, 0), (none, nOne)] := rfl
  rw [hJ] at h1
  obtain ⟨_, gJ, fJ, pJ, nJ, _, hGtC⟩ := h1
  have hJlt : cnfVal εF [(some .seed, 0), (none, nOne)] <
      sectionAfter (stage εF 0) (Gen.Desc.rank (.low 0)) (Gen.Desc.rank (.low 0))
        (cnfVal εF [(some .seed, 0), (none, nOne)]) := by
    rw [seed_plus_omega_val]
    exact add_omega_lt_section 0 _ _ coreBound
  exact ⟨trivial, trivial, fineDesc_zero (D := .low 0) trivial, fineDesc_zero (D := .low 0) trivial,
    gJ, fJ, pJ, nJ, hJlt, hGtC⟩

/-- `witnessBothLow` is the exact block rank of the closing row of
`inscribe (atBlock (tape 0)) (tape 0) (lifted epsStep 0)` over `factorRows`. -/
theorem witnessBothLow_block :
    Block (opRows .cls factorRows
        (Wrd.one.den (inscribe (atBlock (DotCrossRootGapCompile.tape 0))
          (DotCrossRootGapCompile.tape 0) (lifted epsStep 0)) (slot factorRows)))
      witnessBothLow.rank := by
  have hC : coreBound ≤ (pureD .seed).rank := by rw [pureD_rank, Expr.val]
  have hbl : BothLow (.low 0) (.low 0) := ⟨low_lt_core 0, low_lt_core 0⟩
  have fc1 : Digs (Fine 0) [(none, 0)] := fun _ _ m _ ow => by
    simp at m; exact absurd m.1 (by simp [ow])
  obtain ⟨d, hd, bl, _, _, _, _, _⟩ :=
    bothLow_word_row (k := 0) (o := .cls) factor_reads hC tape0_reads tape0_reads hbl
      (e := Wrd.one) rfl fc1 (by decide)
  have hd' : d = [(none, nOne)] := by simp [opAmt, cnfMulPow, nOne] at hd; exact hd.symm
  subst hd'
  have hJ : cnfAdd (idxBothLowD 0 (pureD .seed)) [(none, nOne)] =
      [(some .seed, 0), (none, nOne)] := rfl
  rw [hJ] at bl
  exact bl

/-- The closing row for `witnessBothLow` lies strictly outside the `Gen.Reads` / `Gen.Desc`
image (`small_parts_outside`). -/
theorem witnessBothLow_outside :
    ¬ ∃ E : GDesc, Gen.Reads
      (opRows .cls factorRows
        (Wrd.one.den (inscribe (atBlock (DotCrossRootGapCompile.tape 0))
          (DotCrossRootGapCompile.tape 0) (lifted epsStep 0)) (slot factorRows)))
      E :=
  small_parts_outside factor_reads (by rw [pureD_rank, Expr.val])
    tape0_reads.block tape0_reads.block (e := Wrd.one) rfl (by decide) (Or.inl (low_lt_core 0))

/-- `witnessBothLow` is constructively named by `nameL` with zero `Far` gap. -/
theorem witnessBothLow_named :
    RoadCrossRoot.Compose.Some' fun fuel => nameL fuel witnessBothLow :=
  nameL_total witnessBothLow_ok

/-- Concrete **nested** low-part witness: position `.low 0 < C`, coefficient `witnessBothLow > C`,
increment `[(none, nOne)]` (`ω`), strictly outside `PDesc` (depth 2). -/
def witnessNestedLow : LDesc :=
  .part 0 (.base (.low 0)) witnessBothLow [(none, nOne)]

theorem witnessNestedLow_ok : witnessNestedLow.Ok := by
  have hGtC : coreBound < witnessNestedLow.rank :=
    witnessBothLow_ok.2.2.2.2.2.2.2.2.2.trans
      (LDesc.part_coeff_lt (k := 0) (Dp := .base (.low 0)) (Dq := witnessBothLow)
        pos_omega_cnf' (by simp))
  have hJlt : cnfVal εF [(none, nOne)] < witnessNestedLow.rank := by
    change cnfVal εF [(none, nOne)] <
      sectionAfter (stage εF 0) (Gen.Desc.low 0).rank witnessBothLow.rank (cnfVal εF [(none, nOne)])
    rw [omega_cnf_val', show (ω : O) = 0 + ω from (zero_add ω).symm]
    exact add_omega_lt_section 0 _ _ 0
  exact ⟨trivial, witnessBothLow_ok, fineDesc_zero (D := .low 0) trivial, Nat.zero_le 0,
    good_omega_cnf', fine_omega_cnf' 0, pos_omega_cnf', by simp, hJlt, hGtC⟩

/-- `witnessNestedLow` is constructively named by `nameL` with zero `Far` gap. -/
theorem witnessNestedLow_named :
    RoadCrossRoot.Compose.Some' fun fuel => nameL fuel witnessNestedLow :=
  nameL_total witnessNestedLow_ok

end LogicUnity.CrossRepo.GeminiCrossRootLowPartNames

#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.choose_specR_any
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.partName_hits_any
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.nameP_sound_full
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.nameP_total_full
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.witnessLowPos_named
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.bothLow_rank_law
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.bothLow_word_row
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.lowBlock_hits
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.nameL_sound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.nameL_total
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.lowPart_closing_named
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.witnessBothLow_ok
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.witnessBothLow_block
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.witnessBothLow_outside
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.witnessBothLow_named
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.witnessNestedLow_ok
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowPartNames.witnessNestedLow_named
