import LogicUnity.CrossRepo.RoadCrossRootGenIff
import LogicUnity.CrossRepo.RoadCrossRootGenName
import LogicUnity.CrossRepo.DotCrossRootGapAll

/-!
# CROSS-ROOT: closings with non-expression described parts

Extends `Gen.Desc` to closings and smallest interior rows over inscribed steps
`inscribe (atBlock P) Q (lifted epsStep k)` whose position `P` or coefficient `Q` is a described
block (`Gen.Desc`) that is not a `Fine k` expression (including parts of rank `< C` ruled out by
`small_parts_outside` and non-expression parts `≥ C` ruled out by `describable_iff`).

Main results:
* `idxP_spec`, `idxDP_spec`: index extraction for `sectionAfter (stage εF k) Dp.rank Dq.rank`
  whenever `Dp.Ok`, `Dq.Ok`, and `coreBound ≤ Dp.rank ∨ coreBound ≤ Dq.rank`.
* `nonExpr_rank_law`, `nonExpr_word_row`: exact rank law and `Block` theorem for words and
  closing/interior rows in such inscribed steps over any described base.
* `PDesc`, `partP_spec`, `PDesc.part_moved`, `PDesc.part_ne_base`: extended canonical descriptions
  strictly disjoint from `Gen.Desc`.
* `cmpP_spec`, `PDesc.unique`: computable exact comparator and canonical uniqueness across `PDesc`.
* `partName_hits`, `nameP_sound`, `nameP_total_base`, `nameP_total_part`: constructive walk-name
  compilation in `denotesE epsStep` with no `Far` gap.
* `witness_low_coeff`, `witness_nonexpr_idx`, `witness_low_pos`: concrete witnesses outside
  `Gen.Desc`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootNonExprParts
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
open LogicUnity.CrossRepo.DotCrossRootGapCompile (tape tape_ok)
open scoped Ordinal
private abbrev O := Ordinal.{0}
private abbrev GDesc := Gen.Desc

local notation "εF" => (fun a : O => ε_ a)

variable {a b s x y z r : O} {i j k m n fuel : ℕ} {u v w : Expr} {c d I J : Cnf}
variable {f g : NONote} {o : Op} {D E Dp Dq : GDesc} {U P Q : Pat}

/-! ## Section 1: Helpers and `sectionAfter` bounds for `Desc` parts -/

/-- Whether a description is below `coreBound`. -/
def isLowD : GDesc → Bool
  | .low _ => true
  | .idx _ => false

/-- At least one of the two parts has rank `≥ coreBound`. -/
def PartsGeCore (Dp Dq : GDesc) : Prop := coreBound ≤ Dp.rank ∨ coreBound ≤ Dq.rank

def partsGeCoreB (Dp Dq : GDesc) : Bool := !(isLowD Dp && isLowD Dq)

theorem partsGeCoreB_iff (hp : Dp.Ok) (hq : Dq.Ok) :
    partsGeCoreB Dp Dq = true ↔ PartsGeCore Dp Dq := by
  cases Dp with
  | low f =>
    cases Dq with
    | low g =>
      simp only [partsGeCoreB, isLowD, Bool.and_self, Bool.not_true, PartsGeCore,
        Bool.false_eq_true, false_iff, not_or, not_le]
      exact ⟨low_lt_core f, low_lt_core g⟩
    | idx c =>
      simp only [partsGeCoreB, isLowD, Bool.and_false, Bool.not_false, PartsGeCore, true_iff]
      exact .inr (idx_ge hq.2.2)
  | idx c =>
    simp only [partsGeCoreB, isLowD, Bool.false_and, Bool.not_false, PartsGeCore, true_iff]
    exact .inl (idx_ge hp.2.2)

theorem desc_rank_gt_one (D : GDesc) : (1 : O) < D.rank :=
  one_lt_omega0.trans_le (epsilon_ge D.rank_eps)

theorem desc_rank_pos (D : GDesc) : (0 : O) < D.rank :=
  zero_lt_one.trans (desc_rank_gt_one D)

theorem section_ge_core (hg : PartsGeCore Dp Dq) (c : O) :
    coreBound ≤ sectionAfter (stage εF k) Dp.rank Dq.rank c := by
  have jk := support epsilon_jump k
  rcases hg with hp | hq
  · exact hp.trans (section_gt jk.normal jk.eps Dp.rank Dq.rank c).le
  · exact hq.trans (reach_coeff jk.normal jk.eps
      ((section_tail jk.normal jk.eps Dp.rank Dq.rank _).mp ⟨c, rfl⟩).2)

/-- Decidable check that `D` is the description of a `Fine k` expression. -/
def isFineExprB (k : ℕ) (D : GDesc) : Bool :=
  match asExpr D with
  | some w => fineB k w
  | none => false

theorem isFineExprB_iff (ok : D.Ok) :
    isFineExprB k D = true ↔ ∃ w, GoodE w ∧ Fine k w ∧ w.val εF = D.rank := by
  unfold isFineExprB
  constructor
  · intro h
    cases ha : asExpr D with
    | none => rw [ha] at h; cases h
    | some w =>
      rw [ha] at h
      obtain ⟨gw, ew⟩ := ok.expr ha
      exact ⟨w, gw, fineB_spec h gw.fine, ew.symm⟩
  · rintro ⟨w, gw, fw, ew⟩
    have hD : D = pureD w := Gen.Desc.unique ok (pureD_ok gw) (ew.symm.trans (pureD_rank w).symm)
    subst hD
    have ha : asExpr (pureD w) = some w := by
      change (if (0 : NONote).1 = 0 then some w else none) = some w
      rfl
    rw [ha]
    cases w with
    | seed => rfl
    | move j u v s => exact decide_eq_true fw.1

theorem cmpG_lt_iff (hp : D.Ok) (hq : E.Ok) : cmpG D E = .lt ↔ D.rank < E.rank := by
  have h := cmpG_spec hp hq
  cases hc : cmpG D E with
  | lt => rw [hc] at h; exact ⟨fun _ => h, fun _ => rfl⟩
  | eq => rw [hc] at h; exact ⟨(fun q => by cases q), fun q => absurd h q.ne⟩
  | gt => rw [hc] at h; exact ⟨(fun q => by cases q), fun q => absurd q (not_lt.mpr h.le)⟩

theorem cmpG_eq_iff (hp : D.Ok) (hq : E.Ok) : cmpG D E = .eq ↔ D.rank = E.rank := by
  have h := cmpG_spec hp hq
  cases hc : cmpG D E with
  | lt => rw [hc] at h; exact ⟨(fun q => by cases q), fun q => absurd q h.ne⟩
  | eq => rw [hc] at h; exact ⟨fun _ => h, fun _ => rfl⟩
  | gt => rw [hc] at h; exact ⟨(fun q => by cases q), fun q => absurd q h.ne'⟩

theorem cmpG_gt_iff (hp : D.Ok) (hq : E.Ok) : cmpG D E = .gt ↔ E.rank < D.rank := by
  have h := cmpG_spec hp hq
  cases hc : cmpG D E with
  | lt => rw [hc] at h; exact ⟨(fun q => by cases q), fun q => absurd q (not_lt.mpr h.le)⟩
  | eq => rw [hc] at h; exact ⟨(fun q => by cases q), fun q => absurd h.symm q.ne⟩
  | gt => rw [hc] at h; exact ⟨fun _ => h, fun _ => rfl⟩

/-! ## Section 2: Index extraction and exact rank law for arbitrary `Desc` parts -/

/-- Index of an expression `w` relative to `sectionAfter (stage εF k) Dp.rank Dq.rank`. -/
def idxP (k : ℕ) (Dp Dq : GDesc) : ℕ → Expr → Cnf
  | 0, _ => []
  | _ + 1, .seed => []
  | n + 1, .move i u v s =>
    if cmpG (pureD (.move i u v s)) Dp = .gt then
      if k < i ∨ (i = k ∧ cmpG Dp (pureD u) = .lt) then
        if cmpG Dq (pureD (.move i u v s)) = .lt then [(some (.move i u v s), 0)] else []
      else if i = k ∧ cmpG (pureD u) Dp = .eq ∧ cmpG (pureD v) Dq = .eq then s
      else if i = k ∧ cmpG (pureD u) Dp = .eq ∧ cmpG (pureD v) Dq = .gt then
        [(some (.move i u v s), 0)]
      else idxP k Dp Dq n (topE u v s)
    else []

theorem idxP_spec (hp : Dp.Ok) (hq : Dq.Ok) (hg : PartsGeCore Dp Dq) :
    ∀ (n : ℕ) (w : Expr), w.wt ≤ n → Clean εF w → w.WF εF → Fine 0 w →
      IdxK k εF (sectionAfter (stage εF k) Dp.rank Dq.rank) (idxP k Dp Dq n w) (w.val εF) := by
  have g := epsilon_jump
  have jk := support g k
  have hn := jk.normal
  have he := jk.eps
  have nS := section_normal hn he Dp.rank Dq.rank
  have b0 : 0 < Dq.rank := desc_rank_pos Dq
  have Sgt : ∀ c, Dp.rank < sectionAfter (stage εF k) Dp.rank Dq.rank c :=
    section_gt hn he _ _
  have Smem : ∀ c, sectionAfter (stage εF k) Dp.rank Dq.rank c ∈
      Set.range (level Dp.rank (stage εF k) Dq.rank) :=
    fun c => ((section_tail hn he _ _ _).mp ⟨c, rfl⟩).2
  have Seps : ∀ c, (ω : O) ^ (sectionAfter (stage εF k) Dp.rank Dq.rank c) =
      sectionAfter (stage εF k) Dp.rank Dq.rank c := fun c => he.atLevel hn _ _ _
  have below : ∀ {z : O}, z ≤ Dp.rank →
      IdxK k εF (sectionAfter (stage εF k) Dp.rank Dq.rank) [] z := by
    intro z h
    refine .nil ?_
    rw [offset_zero nS (h.trans_lt (Sgt 0))]
    exact zero_le
  intro n
  induction n with
  | zero =>
    intro w h
    cases w with
    | seed => simp [Expr.wt] at h
    | move i u v s => rw [Expr.wt] at h; omega
  | succ n ih =>
    intro w hw cl wf pw
    cases w with
    | seed =>
      rw [idxP]
      refine .nil ?_
      have hC : coreBound ≤ sectionAfter (stage εF k) Dp.rank Dq.rank 0 := section_ge_core hg 0
      rcases hC.lt_or_eq with hlt | heq
      · rw [Expr.val, offset_zero nS hlt]; exact zero_le
      · rw [Expr.val, heq, offset_point nS, zero_add]
    | move i u v s =>
      have cl' := cl
      have wf' := wf
      have pw' := pw
      have gw' : GoodE (.move i u v s) := ⟨wf', cl', pw'⟩
      have okW : (pureD (.move i u v s)).Ok := pureD_ok gw'
      obtain ⟨pr, cu, cv, cs, ss⟩ := cl
      obtain ⟨wu, wv, _, _⟩ := wf
      obtain ⟨_, pu, pv, ps⟩ := pw
      have gu : GoodE u := ⟨wu, cu, pu.lower (Nat.zero_le _)⟩
      have gv : GoodE v := ⟨wv, cv, pv.lower (Nat.zero_le _)⟩
      have okU : (pureD u).Ok := pureD_ok gu
      have okV : (pureD v).Ok := pureD_ok gv
      rw [idxP]
      by_cases gt : cmpG (pureD (.move i u v s)) Dp = .gt
      swap
      · rw [if_neg gt]
        have hle : (Expr.move i u v s).val εF ≤ Dp.rank := by
          rw [← pureD_rank]
          exact not_lt.mp fun q => gt ((cmpG_gt_iff okW hp).mpr q)
        exact below hle
      rw [if_pos gt]
      have az : Dp.rank < headVal εF i u v s := by
        simpa [pureD_rank] using (cmpG_gt_iff okW hp).mp gt
      have hdat := head_data g i u v s
      by_cases dg : k < i ∨ (i = k ∧ cmpG Dp (pureD u) = .lt)
      · rw [if_pos dg]
        have ki : k ≤ i := dg.elim le_of_lt fun h => h.1.ge
        have hd : Diag Dp.rank (stage εF k) (headVal εF i u v s) = headVal εF i u v s := by
          rcases dg with h | ⟨rfl, h⟩
          · have ji := support g i
            have fx := base_fix_of_sec (u.val εF) ji.normal (ji.eps.pos 0) (v.val_pos g) hdat.2
            exact (stage_large_mem g h ⟨_, fx⟩).2 _ az
          · have y := sec_fix (u.val εF) hn (he.pos 0) (v.val_pos g) hdat.2
            rw [sec_zero_coef] at y
            have hlt : Dp.rank < u.val εF := by simpa [pureD_rank] using (cmpG_lt_iff hp okU).mp h
            exact y.2 _ hlt
        obtain ⟨d1, d2, d3⟩ := diag_index hn he (b := Dq.rank) az hd
        by_cases bz : cmpG Dq (pureD (.move i u v s)) = .lt
        · rw [if_pos bz]
          have hlt : Dq.rank < headVal εF i u v s := by
            simpa [pureD_rank] using (cmpG_lt_iff hq okW).mp bz
          exact IdxK.self g wf' cl' ⟨ki, pu, pv, ps⟩ (d1 hlt)
        · rw [if_neg bz]
          refine .nil ?_
          have hge : headVal εF i u v s ≤ Dq.rank := by
            have : (pureD (.move i u v s)).rank ≤ Dq.rank :=
              not_lt.mp fun q => bz ((cmpG_lt_iff hq okW).mpr q)
            simpa [pureD_rank] using this
          rcases hge.eq_or_lt with e | l
          · rw [d2 e.symm]
          · rw [d3 l]; exact zero_le_one
      rw [if_neg dg]
      have ik : i ≤ k := not_lt.mp fun h => dg (.inl h)
      by_cases eq : i = k ∧ cmpG (pureD u) Dp = .eq ∧ cmpG (pureD v) Dq = .eq
      · rw [if_pos eq]
        obtain ⟨rfl, ea, eb⟩ := eq
        have eA : u.val εF = Dp.rank := by simpa [pureD_rank] using (cmpG_eq_iff okU hp).mp ea
        have eB : v.val εF = Dq.rank := by simpa [pureD_rank] using (cmpG_eq_iff okV hq).mp eb
        have zz : Expr.val εF (.move i u v s) =
            sectionAfter (stage εF i) Dp.rank Dq.rank (cnfVal εF s) := by
          change sectionAfter (stage εF i) (u.val εF) (v.val εF) _ = _
          rw [eA, eB]
        exact ⟨ss, ps, cs, by rw [zz, offset_point nS]; exact le_self_add,
          by rw [zz, offset_point nS]⟩
      rw [if_neg eq]
      by_cases la : i = k ∧ cmpG (pureD u) Dp = .eq ∧ cmpG (pureD v) Dq = .gt
      · rw [if_pos la]
        obtain ⟨rfl, ea, eb⟩ := la
        have eA : u.val εF = Dp.rank := by simpa [pureD_rank] using (cmpG_eq_iff okU hp).mp ea
        have bz : Dq.rank < v.val εF := by simpa [pureD_rank] using (cmpG_gt_iff okV hq).mp eb
        have mem := hdat.2
        rw [eA] at mem
        have fixed := spoint_same hn he bz mem
        have Sz : sectionAfter (stage εF i) Dp.rank Dq.rank (headVal εF i u v s) =
            headVal εF i u v s := by
          change level Dp.rank (stage εF i) Dq.rank
            (offset (level Dp.rank (stage εF i) Dq.rank) Dp.rank + headVal εF i u v s) = _
          rw [offset_absorb (level_normal hn he _ _) az (Expr.val_eps g (.move i u v s))]
          exact fixed
        exact IdxK.self g wf' cl' ⟨le_rfl, pu, pv, ps⟩ (offset_fixed nS Sz)
      rw [if_neg la]
      have low : i < k ∨ (i = k ∧ u.val εF < Dp.rank) ∨
          (i = k ∧ u.val εF = Dp.rank ∧ v.val εF < Dq.rank) := by
        rcases ik.lt_or_eq with h | h
        · exact .inl h
        right
        have ale : u.val εF ≤ Dp.rank := by
          rw [← pureD_rank]
          exact not_lt.mp fun q => dg (.inr ⟨h, (cmpG_lt_iff hp okU).mpr q⟩)
        rcases ale.lt_or_eq with q | q
        · exact .inl ⟨h, q⟩
        right
        have ea : cmpG (pureD u) Dp = .eq := (cmpG_eq_iff okU hp).mpr (by simpa [pureD_rank] using q)
        have ble : v.val εF ≤ Dq.rank := by
          rw [← pureD_rank]
          exact not_lt.mp fun q' => la ⟨h, ea, (cmpG_gt_iff okV hq).mpr q'⟩
        refine ⟨h, q, lt_of_le_of_ne ble fun e => ?_⟩
        exact eq ⟨h, ea, (cmpG_eq_iff okV hq).mpr (by simpa [pureD_rank] using e)⟩
      have top : ∀ c, _ := fun c => topE_spec (i := i) (j := i) g wu wv ss (Seps c)
        (section_ge_core hg c) cs cu cv pu pv ps
      have ji := support g i
      have key : ∀ c, sectionAfter (stage εF k) Dp.rank Dq.rank c ≤ headVal εF i u v s ↔
          sectionAfter (stage εF k) Dp.rank Dq.rank c ≤ (topE u v s).val εF := by
        intro c
        rw [(top c).2.2.2.1]
        constructor
        · intro h
          by_cases hu : sectionAfter (stage εF k) Dp.rank Dq.rank c ≤ u.val εF
          · exact .inl hu
          by_cases hv : sectionAfter (stage εF k) Dp.rank Dq.rank c ≤ v.val εF
          · exact .inr (.inl hv)
          exact .inr (.inr ((point_le_head ji.normal ji.eps
            (lower_fixed g b0 (Smem c) low (not_le.mp hu) (not_le.mp hv)) (not_le.mp hu)
            (Seps c) _).mp h))
        · rintro (h | h | h)
          · exact h.trans hdat.1.le
          · exact h.trans pr.coeff.le
          · exact h.trans pr.last.le
      obtain ⟨t1, t2, t3, _, t5⟩ := top 0
      exact (ih (topE u v s) (by omega) t2 t1 (t3.lower (Nat.zero_le _))).move (offset_congr key)

/-- Index of a description `D` relative to `sectionAfter (stage εF k) Dp.rank Dq.rank`. -/
def idxDP (k : ℕ) (Dp Dq : GDesc) : GDesc → Cnf
  | .idx ((some w, _) :: _) => idxP k Dp Dq w.wt w
  | _ => []

theorem offset_leadP (hg : PartsGeCore Dp Dq) {t : Cnf}
    (ss : cnfSorted εF ((some w, f) :: t)) :
    offset (sectionAfter (stage εF k) Dp.rank Dq.rank) (ε_ (cnfVal εF ((some w, f) :: t))) =
      offset (sectionAfter (stage εF k) Dp.rank Dq.rank) (w.val εF) := by
  have g := epsilon_jump
  have j := support epsilon_jump k
  refine offset_congr fun c => ?_
  have fx := section_fixedS (k := k) (a := Dp.rank) (desc_rank_pos Dq) c
  have cs : coreBound ≤ sectionAfter (stage εF k) Dp.rank Dq.rank c := section_ge_core hg c
  have es : (ω : O) ^ (sectionAfter (stage εF k) Dp.rank Dq.rank c) =
      sectionAfter (stage εF k) Dp.rank Dq.rank c := j.eps.atLevel j.normal _ _ _
  rw [← le_sum_iff g ss es cs]
  conv_lhs => rw [← fx]
  exact g.normal.strictMono.le_iff_le

theorem idxDP_spec (hp : Dp.Ok) (hq : Dq.Ok) (hg : PartsGeCore Dp Dq) (ok : D.Ok) :
    IdxK k εF (sectionAfter (stage εF k) Dp.rank Dq.rank) (idxDP k Dp Dq D) D.rank := by
  have j := support epsilon_jump k
  cases D with
  | low f =>
    refine .nil ?_
    have lt : ε_ f.repr < sectionAfter (stage εF k) Dp.rank Dq.rank 0 :=
      (low_lt_core f).trans_le (section_ge_core hg 0)
    rw [Gen.Desc.rank, offset_zero (section_normal j.normal j.eps _ _) lt]
    exact zero_le
  | idx c =>
    obtain ⟨gc, _, w, f, t, rfl⟩ := ok
    have r := idxP_spec (k := k) hp hq hg w.wt w le_rfl gc.clean.1 gc.sorted.1.1
      (gc.fine _ _ List.mem_cons_self w rfl)
    exact r.move (offset_leadP hg gc.sorted)

/-- **Exact rank law for inscribed steps with arbitrary `Desc` parts (`PartsGeCore`).** -/
theorem nonExpr_rank_law (hp : Dp.Ok) (hq : Dq.Ok) (hg : PartsGeCore Dp Dq) (ok : D.Ok)
    (gd : Good d) (fd : Digs (Fine k) d) (pd : Pos d) (nd : d ≠ []) :
    let J := cnfAdd (idxDP k Dp Dq D) d
    level Dp.rank (stage εF k) Dq.rank
        (offset (level Dp.rank (stage εF k) Dq.rank) D.rank + cnfVal εF d) =
      sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) ∧
    Good J ∧ FineSum k J ∧ Pos J ∧ J ≠ [] := by
  have j := support epsilon_jump k
  have ix := idxDP_spec (k := k) hp hq hg ok
  have fI : Digs (Fine k) (idxDP k Dp Dq D) := digs_of_fine _ ix.print
  have gI : Good (idxDP k Dp Dq D) := ⟨ix.sorted, ix.clean, fun o e m w ow =>
    (fI o e m w ow).lower (Nat.zero_le _)⟩
  have pI : Pos (idxDP k Dp Dq D) := none_pos_of_fine _ ix.print
  have om := omega_le_sum pd nd
  have vJ := gI.val_add gd
  have ne : cnfAdd (idxDP k Dp Dq D) d ≠ [] := fun h => by
    rw [h] at vJ
    have : (0 : O) = _ + _ := vJ
    exact absurd (this ▸ om.trans le_add_self) (not_le.mpr omega0_pos)
  have pJ := pI.add pd
  refine ⟨?_, gI.add gd, fineSum_of (fI.add fd) pJ, pJ, ne⟩
  rw [rank_via_section j.normal j.eps (desc_rank_pos Dq) _ om, absorb_one ix.lo ix.hi om, ← vJ]

/-- **Block rank theorem for words and closing/interior rows with arbitrary `Desc` parts.** -/
theorem nonExpr_word_row (rU : Reads U D) (rP : Reads P Dp) (rQ : Reads Q Dq)
    (hg : PartsGeCore Dp Dq) {e : Wrd} (he : e.inc = some c) (fc : Digs (Fine k) c)
    (ho : o ≠ .opn) :
    ∃ d, opAmt o c = some d ∧
      Block (opRows o U (e.den (inscribe (atBlock P) Q (lifted epsStep k)) (slot U)))
        (sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF (cnfAdd (idxDP k Dp Dq D) d))) ∧
      Good (cnfAdd (idxDP k Dp Dq D) d) ∧ FineSum k (cnfAdd (idxDP k Dp Dq D) d) ∧
      Pos (cnfAdd (idxDP k Dp Dq D) d) ∧ cnfAdd (idxDP k Dp Dq D) d ≠ [] := by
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
  obtain ⟨hr, gJ, fJ, pJ, nJ⟩ := nonExpr_rank_law rP.ok rQ.ok hg rU.ok gd fd pd nd
  rw [← vd, hr] at bl
  exact ⟨d, hd, bl, gJ, fJ, pJ, nJ⟩

/-! ## Section 3: Extended canonical descriptions `PDesc`, smart constructor, and disjointness -/

/-- Extended descriptions: either a `Gen.Desc` or a non-expression inscribed-step section value. -/
inductive PDesc : Type
  | base (D : GDesc)
  | part (k : ℕ) (Dp Dq : GDesc) (J : Cnf)

/-- The ordinal rank denoted by a `PDesc`. -/
noncomputable def PDesc.rank : PDesc → O
  | .base D => D.rank
  | .part k Dp Dq J => sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J)

/-- Lexicographic strict order on `(stage, pos, coeff)` triples. -/
def lexLt (k₁ : ℕ) (a₁ b₁ : O) (k₂ : ℕ) (a₂ b₂ : O) : Prop :=
  k₁ < k₂ ∨ (k₁ = k₂ ∧ a₁ < a₂) ∨ (k₁ = k₂ ∧ a₁ = a₂ ∧ b₁ < b₂)

def lexCmp (k₁ : ℕ) (Dp₁ Dq₁ : GDesc) (k₂ : ℕ) (Dp₂ Dq₂ : GDesc) : Ordering :=
  match compare k₁ k₂ with
  | .eq =>
    match cmpG Dp₁ Dp₂ with
    | .eq => cmpG Dq₁ Dq₂
    | o => o
  | o => o

theorem lexCmp_lt_iff (hp₁ : Dp₁.Ok) (hq₁ : Dq₁.Ok) (hp₂ : Dp₂.Ok) (hq₂ : Dq₂.Ok) :
    lexCmp k₁ Dp₁ Dq₁ k₂ Dp₂ Dq₂ = .lt ↔ lexLt k₁ Dp₁.rank Dq₁.rank k₂ Dp₂.rank Dq₂.rank := by
  unfold lexCmp lexLt
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · have hc : compare k₁ k₂ = .lt := compare_lt_iff_lt.mpr h
    rw [hc]; exact ⟨fun _ => .inl h, fun _ => rfl⟩
  · have hc : compare k₁ k₁ = .eq := compare_eq_iff_eq.mpr rfl
    rw [hc]
    cases hp : cmpG Dp₁ Dp₂ with
    | lt =>
      have hlt := (cmpG_lt_iff hp₁ hp₂).mp hp
      exact ⟨fun _ => .inr (.inl ⟨rfl, hlt⟩), fun _ => rfl⟩
    | eq =>
      have heq := (cmpG_eq_iff hp₁ hp₂).mp hp
      rw [cmpG_lt_iff hq₁ hq₂]
      constructor
      · intro hq; exact .inr (.inr ⟨rfl, heq, hq⟩)
      · rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩)
        · exact absurd h (lt_irrefl _)
        · exact absurd heq h.ne
        · exact h
    | gt =>
      have hgt := (cmpG_gt_iff hp₁ hp₂).mp hp
      constructor
      · intro q; cases q
      · rintro (h | ⟨_, h⟩ | ⟨_, h, _⟩)
        · exact absurd h (lt_irrefl _)
        · exact absurd h (not_lt.mpr hgt.le)
        · exact absurd h hgt.ne'
  · have hc : compare k₁ k₂ = .gt := compare_gt_iff_gt.mpr h
    rw [hc]
    constructor
    · intro q; cases q
    · rintro (h' | ⟨rfl, _⟩ | ⟨rfl, _, _⟩)
      · exact absurd h' (not_lt.mpr h.le)
      · exact absurd h (lt_irrefl _)
      · exact absurd h (lt_irrefl _)

theorem lexCmp_eq_iff (hp₁ : Dp₁.Ok) (hq₁ : Dq₁.Ok) (hp₂ : Dp₂.Ok) (hq₂ : Dq₂.Ok) :
    lexCmp k₁ Dp₁ Dq₁ k₂ Dp₂ Dq₂ = .eq ↔ k₁ = k₂ ∧ Dp₁ = Dp₂ ∧ Dq₁ = Dq₂ := by
  unfold lexCmp
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h]
    exact ⟨(fun q => by cases q), fun ⟨e, _, _⟩ => absurd e h.ne⟩
  · rw [compare_eq_iff_eq.mpr rfl]
    cases hp : cmpG Dp₁ Dp₂ with
    | lt =>
      have hlt := (cmpG_lt_iff hp₁ hp₂).mp hp
      exact ⟨(fun q => by cases q), fun ⟨_, e, _⟩ => absurd (congrArg Gen.Desc.rank e) hlt.ne⟩
    | eq =>
      have heq := Gen.Desc.unique hp₁ hp₂ ((cmpG_eq_iff hp₁ hp₂).mp hp)
      subst heq
      rw [cmpG_eq_iff hq₁ hq₂]
      exact ⟨fun h => ⟨rfl, rfl, Gen.Desc.unique hq₁ hq₂ h⟩,
        fun ⟨_, _, e⟩ => congrArg Gen.Desc.rank e⟩
    | gt =>
      have hgt := (cmpG_gt_iff hp₁ hp₂).mp hp
      exact ⟨(fun q => by cases q), fun ⟨_, e, _⟩ => absurd (congrArg Gen.Desc.rank e) hgt.ne'⟩
  · rw [compare_gt_iff_gt.mpr h]
    exact ⟨(fun q => by cases q), fun ⟨e, _, _⟩ => absurd e h.ne'⟩

theorem lexCmp_gt_iff (hp₁ : Dp₁.Ok) (hq₁ : Dq₁.Ok) (hp₂ : Dp₂.Ok) (hq₂ : Dq₂.Ok) :
    lexCmp k₁ Dp₁ Dq₁ k₂ Dp₂ Dq₂ = .gt ↔ lexLt k₂ Dp₂.rank Dq₂.rank k₁ Dp₁.rank Dq₁.rank := by
  unfold lexCmp lexLt
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h]
    constructor
    · intro q; cases q
    · rintro (h' | ⟨rfl, _⟩ | ⟨rfl, _, _⟩)
      · exact absurd h' (not_lt.mpr h.le)
      · exact absurd h (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
  · rw [compare_eq_iff_eq.mpr rfl]
    cases hp : cmpG Dp₁ Dp₂ with
    | lt =>
      have hlt := (cmpG_lt_iff hp₁ hp₂).mp hp
      constructor
      · intro q; cases q
      · rintro (h | ⟨_, h⟩ | ⟨_, h, _⟩)
        · exact absurd h (lt_irrefl _)
        · exact absurd h (not_lt.mpr hlt.le)
        · exact absurd h hlt.ne'
    | eq =>
      have heq := (cmpG_eq_iff hp₁ hp₂).mp hp
      rw [cmpG_gt_iff hq₁ hq₂]
      constructor
      · intro hq; exact .inr (.inr ⟨rfl, heq.symm, hq⟩)
      · rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩)
        · exact absurd h (lt_irrefl _)
        · exact absurd heq.symm h.ne
        · exact h
    | gt =>
      have hgt := (cmpG_gt_iff hp₁ hp₂).mp hp
      exact ⟨fun _ => .inr (.inl ⟨rfl, hgt⟩), fun _ => rfl⟩
  · rw [compare_gt_iff_gt.mpr h]
    exact ⟨fun _ => .inl h, fun _ => rfl⟩

/-- Decidable check whether `w` is a fixed point of `sectionAfter (stage εF k) Dp.rank Dq.rank`,
assuming `¬ (isFineExprB k Dp ∧ isFineExprB k Dq)`. -/
def isFixedByPartB (k : ℕ) (Dp Dq : GDesc) : Expr → Bool
  | .seed => false
  | .move i u v s =>
    decide (cmpG Dp (pureD (.move i u v s)) = .lt) &&
    decide (cmpG Dq (pureD (.move i u v s)) = .lt) &&
    decide (lexCmp k Dp Dq i (pureD u) (pureD v) = .lt)

theorem section_eq_self_of_fixed (hp : Dp.Ok) (hq : Dq.Ok) (gw : GoodE w)
    (h : isFixedByPartB k Dp Dq w = true) :
    sectionAfter (stage εF k) Dp.rank Dq.rank (w.val εF) = w.val εF := by
  have g := epsilon_jump
  have jk := support g k
  cases w with
  | seed => simp [isFixedByPartB] at h
  | move i u v s =>
    simp only [isFixedByPartB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hap, hbq⟩, hlex⟩ := h
    have okW : (pureD (.move i u v s)).Ok := pureD_ok gw
    obtain ⟨pr, cu, cv, cs, ss⟩ := gw.clean
    obtain ⟨wu, wv, _, _⟩ := gw.wf
    obtain ⟨_, pu, pv, ps⟩ := gw.fine
    have gu : GoodE u := ⟨wu, cu, pu.lower (Nat.zero_le _)⟩
    have gv : GoodE v := ⟨wv, cv, pv.lower (Nat.zero_le _)⟩
    have okU : (pureD u).Ok := pureD_ok gu
    have okV : (pureD v).Ok := pureD_ok gv
    have az : Dp.rank < (Expr.move i u v s).val εF := by
      simpa [pureD_rank] using (cmpG_lt_iff hp okW).mp hap
    have bz : Dq.rank < (Expr.move i u v s).val εF := by
      simpa [pureD_rank] using (cmpG_lt_iff hq okW).mp hbq
    have hlt := (lexCmp_lt_iff hp hq okU okV).mp hlex
    simp only [lexLt, pureD_rank] at hlt
    have hdat := head_data g i u v s
    have hfix : level Dp.rank (stage εF k) Dq.rank (headVal εF i u v s) = headVal εF i u v s :=
      lower_fixed g (v.val_pos g) hdat.2 hlt az bz
    change level Dp.rank (stage εF k) Dq.rank
      (offset (level Dp.rank (stage εF k) Dq.rank) Dp.rank + headVal εF i u v s) = _
    rw [offset_absorb (level_normal jk.normal jk.eps _ _) az (Expr.val_eps g (.move i u v s))]
    exact hfix

theorem fixed_of_section_eq_self (hp : Dp.Ok) (hq : Dq.Ok) (hg : PartsGeCore Dp Dq)
    (hne : ¬ (isFineExprB k Dp = true ∧ isFineExprB k Dq = true)) (gw : GoodE w)
    (heq : sectionAfter (stage εF k) Dp.rank Dq.rank (w.val εF) = w.val εF) :
    isFixedByPartB k Dp Dq w = true := by
  have g := epsilon_jump
  have jk := support g k
  have nS := section_normal jk.normal jk.eps Dp.rank Dq.rank
  have az : Dp.rank < w.val εF := heq ▸ section_gt jk.normal jk.eps _ _ _
  have bz : Dq.rank < w.val εF := by
    have b0 : Dq.rank ≤ sectionAfter (stage εF k) Dp.rank Dq.rank 0 :=
      reach_coeff jk.normal jk.eps ((section_tail jk.normal jk.eps _ _ _).mp ⟨0, rfl⟩).2
    exact b0.trans_lt (heq ▸ nS.strictMono (w.val_pos g))
  cases w with
  | seed =>
    rw [Expr.val] at az bz
    rcases hg with h1 | h2
    · exact absurd (h1.trans_lt az) (lt_irrefl _)
    · exact absurd (h2.trans_lt bz) (lt_irrefl _)
  | move i u v s =>
    have okW : (pureD (.move i u v s)).Ok := pureD_ok gw
    obtain ⟨pr, cu, cv, cs, ss⟩ := gw.clean
    obtain ⟨wu, wv, _, _⟩ := gw.wf
    obtain ⟨_, pu, pv, ps⟩ := gw.fine
    have gu : GoodE u := ⟨wu, cu, pu.lower (Nat.zero_le _)⟩
    have gv : GoodE v := ⟨wv, cv, pv.lower (Nat.zero_le _)⟩
    have okU : (pureD u).Ok := pureD_ok gu
    have okV : (pureD v).Ok := pureD_ok gv
    simp only [isFixedByPartB, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨(cmpG_lt_iff hp okW).mpr (by simpa [pureD_rank] using az),
      (cmpG_lt_iff hq okW).mpr (by simpa [pureD_rank] using bz)⟩, ?_⟩
    rw [lexCmp_lt_iff hp hq okU okV]
    have mem : (Expr.move i u v s).val εF ∈ Set.range (level Dp.rank (stage εF k) Dq.rank) :=
      ((section_tail jk.normal jk.eps _ _ _).mp ⟨_, heq⟩).2
    have hdat := head_data g i u v s
    have mv := head_moved gw.clean
    cases hlc : lexCmp k Dp Dq i (pureD u) (pureD v) with
    | lt => exact (lexCmp_lt_iff hp hq okU okV).mp hlc
    | eq =>
      obtain ⟨rfl, eU, eV⟩ := (lexCmp_eq_iff hp hq okU okV).mp hlc
      exfalso; apply hne
      refine ⟨(isFineExprB_iff hp).mpr ⟨u, gu, pu, by rw [eU, pureD_rank]⟩,
        (isFineExprB_iff hq).mpr ⟨v, gv, pv, by rw [eV, pureD_rank]⟩⟩
    | gt =>
      have hgt := (lexCmp_gt_iff hp hq okU okV).mp hlc
      simp only [lexLt, pureD_rank] at hgt
      exact absurd (lower_fixed g (desc_rank_pos Dq) mem hgt hdat.1 pr.coeff) mv

/-- Well-formedness of an extended description `PDesc`. -/
def PDesc.Ok : PDesc → Prop
  | .base D => D.Ok
  | .part k Dp Dq J =>
    Dp.Ok ∧ Dq.Ok ∧ PartsGeCore Dp Dq ∧
    ¬ (isFineExprB k Dp = true ∧ isFineExprB k Dq = true) ∧
    Good J ∧ FineSum k J ∧ Pos J ∧ J ≠ [] ∧
    cnfVal εF J < sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J)

/-- Smart constructor for `PDesc` from `(k, Dp, Dq, J)`. -/
def partP (k : ℕ) (Dp Dq : GDesc) (J : Cnf) : PDesc :=
  if isFineExprB k Dp && isFineExprB k Dq then
    match asExpr Dp, asExpr Dq with
    | some u, some v => .base (pureD (headS k u v J))
    | _, _ => .part k Dp Dq J
  else
    match J with
    | [(some w, f)] =>
      if f.1 = 0 ∧ isFixedByPartB k Dp Dq w then .base (pureD w)
      else .part k Dp Dq [(some w, f)]
    | J => .part k Dp Dq J

theorem partP_spec (hp : Dp.Ok) (hq : Dq.Ok) (hg : PartsGeCore Dp Dq)
    (gJ : Good J) (fJ : FineSum k J) (pJ : Pos J) (nJ : J ≠ []) :
    (partP k Dp Dq J).Ok ∧
    (partP k Dp Dq J).rank = sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) := by
  have g := epsilon_jump
  have jk := support g k
  have nS := section_normal jk.normal jk.eps Dp.rank Dq.rank
  unfold partP
  by_cases hf : isFineExprB k Dp = true ∧ isFineExprB k Dq = true
  · rw [if_pos (by simp [hf])]
    obtain ⟨u, gu, fu, eu⟩ := (isFineExprB_iff hp).mp hf.1
    obtain ⟨v, gv, fv, ev⟩ := (isFineExprB_iff hq).mp hf.2
    have hDp : Dp = pureD u := Gen.Desc.unique hp (pureD_ok gu) (eu.symm.trans (pureD_rank u).symm)
    have hDq : Dq = pureD v := Gen.Desc.unique hq (pureD_ok gv) (ev.symm.trans (pureD_rank v).symm)
    have haU : asExpr Dp = some u := by rw [hDp]; change (if (0 : NONote).1 = 0 then some u else none) = _; rfl
    have haV : asExpr Dq = some v := by rw [hDq]; change (if (0 : NONote).1 = 0 then some v else none) = _; rfl
    rw [haU, haV]
    obtain ⟨ge, ve⟩ := headS_spec gu gv fu fv gJ fJ pJ nJ
    refine ⟨pureD_ok ge, ?_⟩
    change (pureD (headS k u v J)).rank = _
    rw [pureD_rank, ve]
    change sectionAfter (stage εF k) (u.val εF) (v.val εF) (cnfVal εF J) = _
    rw [eu, ev]
  · rw [if_neg (by intro h; simp only [Bool.and_eq_true] at h; exact hf h)]
    have le_sec : cnfVal εF J ≤ sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) :=
      nS.strictMono.le_apply
    have hnot : ∀ hne : cnfVal εF J ≠ sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J),
        (PDesc.part k Dp Dq J).Ok ∧
        (PDesc.part k Dp Dq J).rank = sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) :=
      fun hne => ⟨⟨hp, hq, hg, hf, gJ, fJ, pJ, nJ, lt_of_le_of_ne le_sec hne⟩, rfl⟩
    have hsingle : ∀ (e : cnfVal εF J = sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J)),
        ∃ w, J = [(some w, 0)] ∧ GoodE w ∧ isFixedByPartB k Dp Dq w = true := by
      intro e
      have es : (ω : O) ^ (sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J)) =
          sectionAfter (stage εF k) Dp.rank Dq.rank (cnfVal εF J) := jk.eps.atLevel jk.normal _ _ _
      obtain ⟨w, rfl⟩ := single_of_eps gJ es (section_ge_core hg _) e
      have gw : GoodE w := ⟨gJ.sorted.1.1, gJ.clean.1, gJ.fine _ _ List.mem_cons_self w rfl⟩
      have vw : cnfVal εF [(some w, 0)] = w.val εF := digit_val w
      rw [vw] at e
      exact ⟨w, rfl, gw, fixed_of_section_eq_self hp hq hg hf gw e.symm⟩
    rcases J with _ | ⟨⟨_ | w, f⟩, _ | ⟨d, t⟩⟩
    · exact absurd rfl nJ
    · exact hnot fun e => by obtain ⟨_, h, _, _⟩ := hsingle e; cases h
    · exact hnot fun e => by obtain ⟨_, h, _, _⟩ := hsingle e; cases h
    · dsimp only
      by_cases hc : f.1 = 0 ∧ isFixedByPartB k Dp Dq w = true
      · rw [if_pos hc]
        obtain ⟨hf0, hfx⟩ := hc
        have hf' : f = 0 := Subtype.ext hf0
        subst hf'
        have gw : GoodE w := ⟨gJ.sorted.1.1, gJ.clean.1, gJ.fine _ _ List.mem_cons_self w rfl⟩
        refine ⟨pureD_ok gw, ?_⟩
        change (pureD w).rank = _
        rw [pureD_rank, digit_val, section_eq_self_of_fixed hp hq gw hfx]
      · rw [if_neg hc]
        exact hnot fun e => by
          obtain ⟨w', heq, _, hfx⟩ := hsingle e
          obtain ⟨hw', rfl⟩ := Prod.mk.inj (List.cons.inj heq).1
          cases hw'
          exact hc ⟨rfl, hfx⟩
    · exact hnot fun e => by obtain ⟨_, h, _, _⟩ := hsingle e; cases h

theorem PDesc.rank_eps (P : PDesc) : (ω : O) ^ P.rank = P.rank := by
  cases P with
  | base D => exact D.rank_eps
  | part k Dp Dq J =>
    have jk := support epsilon_jump k
    exact jk.eps.atLevel jk.normal _ _ _

theorem PDesc.part_fixed_eps (k : ℕ) (Dp Dq : GDesc) (J : Cnf) :
    ε_ (PDesc.part k Dp Dq J).rank = (PDesc.part k Dp Dq J).rank :=
  section_fixedS (k := k) (a := Dp.rank) (desc_rank_pos Dq) _

theorem PDesc.part_pos_lt (k : ℕ) (Dp Dq : GDesc) (J : Cnf) :
    Dp.rank < (PDesc.part k Dp Dq J).rank :=
  section_gt (support epsilon_jump k).normal (support epsilon_jump k).eps _ _ _

theorem PDesc.part_coeff_lt (pJ : Pos J) (nJ : J ≠ []) :
    Dq.rank < (PDesc.part k Dp Dq J).rank := by
  have jk := support epsilon_jump k
  have b0 : Dq.rank ≤ sectionAfter (stage εF k) Dp.rank Dq.rank 0 :=
    reach_coeff jk.normal jk.eps ((section_tail jk.normal jk.eps _ _ _).mp ⟨0, rfl⟩).2
  have h0 : 0 < cnfVal εF J := omega0_pos.trans_le (omega_le_sum pJ nJ)
  exact b0.trans_lt ((section_normal jk.normal jk.eps _ _).strictMono h0)

/-- **Every normalized `.part` is moved by its own `level` function.** -/
theorem PDesc.part_moved (ok : (PDesc.part k Dp Dq J).Ok) :
    level Dp.rank (stage εF k) Dq.rank (PDesc.part k Dp Dq J).rank ≠
      (PDesc.part k Dp Dq J).rank := by
  obtain ⟨_, _, _, _, _, _, _, _, hlt⟩ := ok
  intro h
  have jk := support epsilon_jump k
  have nL := level_normal jk.normal jk.eps Dp.rank Dq.rank
  set s := (PDesc.part k Dp Dq J).rank with hs
  have as : Dp.rank < s := PDesc.part_pos_lt k Dp Dq J
  have es : (ω : O) ^ s = s := PDesc.rank_eps (.part k Dp Dq J)
  have pp := isPrincipal_add_omega0_opow s
  rw [es] at pp
  have e : level Dp.rank (stage εF k) Dq.rank
      (offset (level Dp.rank (stage εF k) Dq.rank) Dp.rank + cnfVal εF J) = s := rfl
  have q := nL.strictMono.injective (e.trans h.symm)
  have ol : offset (level Dp.rank (stage εF k) Dq.rank) Dp.rank ≤ Dp.rank + 1 :=
    (offset_spec nL _).2 ((lt_add_one _).trans_le nL.strictMono.le_apply)
  have one : (1 : O) < s := one_lt_omega0.trans_le (epsilon_ge es)
  exact absurd q (pp (ol.trans_lt (pp as one)) hlt).ne

/-- **Strict disjointness:** no normalized `.part` has the rank of any `Gen.Desc`. -/
theorem PDesc.part_ne_base (okP : (PDesc.part k Dp Dq J).Ok) (okD : D.Ok) :
    (PDesc.part k Dp Dq J).rank ≠ D.rank := by
  have g := epsilon_jump
  have jk := support g k
  have ⟨hp, hq, hg, hne, _, _, pJ, nJ, _⟩ := okP
  intro heq
  set s := (PDesc.part k Dp Dq J).rank with hs
  have cs : coreBound ≤ s := section_ge_core hg _
  have es : (ω : O) ^ s = s := PDesc.rank_eps (.part k Dp Dq J)
  have fx : ε_ s = s := PDesc.part_fixed_eps k Dp Dq J
  have as : Dp.rank < s := PDesc.part_pos_lt k Dp Dq J
  have bs : Dq.rank < s := PDesc.part_coeff_lt pJ nJ
  obtain ⟨w, gw, vw⟩ : ∃ w, GoodE w ∧ w.val εF = s := by
    cases D with
    | low f => exact absurd (heq ▸ low_lt_core f : s < coreBound) (not_lt.mpr cs)
    | idx c =>
      obtain ⟨gc, _, _⟩ := okD
      have e : cnfVal εF c = s := g.normal.strictMono.injective (fx.symm ▸ heq.symm)
      obtain ⟨w, rfl⟩ := single_of_eps gc es cs e
      exact ⟨w, ⟨gc.sorted.1.1, gc.clean.1, gc.fine _ _ List.mem_cons_self w rfl⟩,
        by rw [← digit_val]; exact e⟩
  cases w with
  | seed =>
    rw [Expr.val] at vw
    rcases hg with h1 | h2
    · exact absurd (h1.trans_lt (vw ▸ as)) (lt_irrefl _)
    · exact absurd (h2.trans_lt (vw ▸ bs)) (lt_irrefl _)
  | move i u v t =>
    have hw : headVal εF i u v t = s := vw
    have dat := head_data g i u v t
    rw [hw] at dat
    have mvW := head_moved gw.clean
    rw [hw] at mvW
    have mvP := PDesc.part_moved okP
    rw [← hs] at mvP
    have memP : s ∈ Set.range (level Dp.rank (stage εF k) Dq.rank) :=
      ((section_tail jk.normal jk.eps _ _ _).mp ⟨_, rfl⟩).2
    obtain ⟨pr, cu, cv, _, _⟩ := gw.clean
    obtain ⟨wu, wv, _, _⟩ := gw.wf
    obtain ⟨_, fu, fv, _⟩ := gw.fine
    have vs : v.val εF < s := hw ▸ pr.coeff
    have up : ¬ lexLt k Dp.rank Dq.rank i (u.val εF) (v.val εF) :=
      fun q => mvP (lower_fixed g (v.val_pos g) dat.2 q as bs)
    have dn : ¬ lexLt i (u.val εF) (v.val εF) k Dp.rank Dq.rank :=
      fun q => mvW (lower_fixed g (desc_rank_pos Dq) memP q dat.1 vs)
    have ki : k = i := by
      rcases lt_trichotomy k i with q | q | q
      · exact absurd (.inl q) up
      · exact q
      · exact absurd (.inl q) dn
    subst ki
    have ea : Dp.rank = u.val εF := by
      rcases lt_trichotomy Dp.rank (u.val εF) with q | q | q
      · exact absurd (.inr (.inl ⟨rfl, q⟩)) up
      · exact q
      · exact absurd (.inr (.inl ⟨rfl, q⟩)) dn
    have eb : Dq.rank = v.val εF := by
      rcases lt_trichotomy Dq.rank (v.val εF) with q | q | q
      · exact absurd (.inr (.inr ⟨rfl, ea, q⟩)) up
      · exact q
      · exact absurd (.inr (.inr ⟨rfl, ea.symm, q⟩)) dn
    apply hne
    exact ⟨(isFineExprB_iff hp).mpr ⟨u, ⟨wu, cu, fu.lower (Nat.zero_le _)⟩, fu, ea.symm⟩,
      (isFineExprB_iff hq).mpr ⟨v, ⟨wv, cv, fv.lower (Nat.zero_le _)⟩, fv, eb.symm⟩⟩

/-! ## Section 4: Computable exact comparison `cmpP` and canonical uniqueness -/

/-- Compare `(PDesc.part k Dp Dq J).rank` against `w.val εF` (strict: never returns `.eq`). -/
def cmpPartExpr (k : ℕ) (Dp Dq : GDesc) (J : Cnf) (w : Expr) : Ordering :=
  match w with
  | .seed => .gt
  | .move i u v s =>
    let w := Expr.move i u v s
    if cmpG (pureD w) Dp != .gt then .gt
    else if cmpG (pureD w) Dq != .gt then .gt
    else
      match lexCmp k Dp Dq i (pureD u) (pureD v) with
      | .lt => cmpCnfFuel (cnfWt J + w.wt + 2) J [(some w, 0)]
      | .eq => .lt -- unreachable when ok
      | .gt =>
        if cmpPartExpr k Dp Dq J u != .gt then .lt
        else if cmpPartExpr k Dp Dq J v != .gt then .lt
        else
          match s with
          | (some w', _) :: _ => if cmpPartExpr k Dp Dq J w' = .gt then .gt else .lt
          | _ => .gt
termination_by w.wt
decreasing_by
  · simp [Expr.wt]; omega
  · simp [Expr.wt]; omega
  · simp [Expr.wt, cnfWt]; omega

theorem cmpPartExpr_spec (okP : (PDesc.part k Dp Dq J).Ok) (w : Expr) (gw : GoodE w) :
    (cmpPartExpr k Dp Dq J w).Compares (PDesc.part k Dp Dq J).rank (w.val εF) := by
  have g := epsilon_jump
  have jk := support g k
  have ⟨hp, hq, hg, hne, gJ, fJ, pJ, nJ, hltJ⟩ := okP
  set P := PDesc.part k Dp Dq J with hP
  have as : Dp.rank < P.rank := PDesc.part_pos_lt k Dp Dq J
  have bs : Dq.rank < P.rank := PDesc.part_coeff_lt pJ nJ
  have cs : coreBound ≤ P.rank := section_ge_core hg _
  have es : (ω : O) ^ P.rank = P.rank := PDesc.rank_eps P
  have memP : P.rank ∈ Set.range (level Dp.rank (stage εF k) Dq.rank) :=
    ((section_tail jk.normal jk.eps _ _ _).mp ⟨_, rfl⟩).2
  match w with
  | .seed =>
    unfold cmpPartExpr
    rw [Expr.val]
    rcases hg with h1 | h2
    · exact h1.trans_lt as
    · exact h2.trans_lt bs
  | .move i u v s =>
    have okW : (pureD (.move i u v s)).Ok := pureD_ok gw
    obtain ⟨pr, cu, cv, cs', ss⟩ := gw.clean
    obtain ⟨wu, wv, _, _⟩ := gw.wf
    obtain ⟨_, pu, pv, ps⟩ := gw.fine
    have gu : GoodE u := ⟨wu, cu, pu.lower (Nat.zero_le _)⟩
    have gv : GoodE v := ⟨wv, cv, pv.lower (Nat.zero_le _)⟩
    have okU : (pureD u).Ok := pureD_ok gu
    have okV : (pureD v).Ok := pureD_ok gv
    unfold cmpPartExpr
    by_cases h1 : (cmpG (pureD (.move i u v s)) Dp != .gt) = true
    · rw [if_pos h1]
      have hle : (Expr.move i u v s).val εF ≤ Dp.rank := by
        rw [← pureD_rank]
        exact not_lt.mp fun q => by
          have : cmpG (pureD (.move i u v s)) Dp = .gt := (cmpG_gt_iff okW hp).mpr q
          simp [this] at h1
      exact hle.trans_lt as
    rw [if_neg h1]
    have aw : Dp.rank < (Expr.move i u v s).val εF := by
      have hgt : cmpG (pureD (.move i u v s)) Dp = .gt := by simpa using h1
      simpa [pureD_rank] using (cmpG_gt_iff okW hp).mp hgt
    by_cases h2 : (cmpG (pureD (.move i u v s)) Dq != .gt) = true
    · rw [if_pos h2]
      have hle : (Expr.move i u v s).val εF ≤ Dq.rank := by
        rw [← pureD_rank]
        exact not_lt.mp fun q => by
          have : cmpG (pureD (.move i u v s)) Dq = .gt := (cmpG_gt_iff okW hq).mpr q
          simp [this] at h2
      exact hle.trans_lt bs
    rw [if_neg h2]
    have bw : Dq.rank < (Expr.move i u v s).val εF := by
      have hgt : cmpG (pureD (.move i u v s)) Dq = .gt := by simpa using h2
      simpa [pureD_rank] using (cmpG_gt_iff okW hq).mp hgt
    cases hlc : lexCmp k Dp Dq i (pureD u) (pureD v) with
    | lt =>
      have hfx : isFixedByPartB k Dp Dq (.move i u v s) = true := by
        simp only [isFixedByPartB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨(cmpG_lt_iff hp okW).mpr (by simpa [pureD_rank] using aw),
          (cmpG_lt_iff hq okW).mpr (by simpa [pureD_rank] using bw)⟩, hlc⟩
      have hsec := section_eq_self_of_fixed hp hq gw hfx
      have hcmp := (cmpFuel_correct g (cnfWt J + (Expr.move i u v s).wt + 2)).2.2 J
        [(some (.move i u v s), 0)] gJ.sorted ⟨⟨gw.wf, trivial⟩, trivial⟩
        (by simp [cnfWt]; omega)
      rw [digit_val] at hcmp
      have nS := section_normal jk.normal jk.eps Dp.rank Dq.rank
      cases hc : cmpCnfFuel (cnfWt J + (Expr.move i u v s).wt + 2) J [(some (.move i u v s), 0)] with
      | lt =>
        rw [hc] at hcmp
        exact (nS.strictMono hcmp).trans_eq hsec
      | eq =>
        rw [hc] at hcmp
        exact absurd ((congrArg (sectionAfter (stage εF k) Dp.rank Dq.rank) hcmp |>.trans hsec).trans
          (pureD_rank _).symm) (PDesc.part_ne_base okP okW)
      | gt =>
        rw [hc] at hcmp
        exact hsec.symm.trans_lt (nS.strictMono hcmp)
    | eq =>
      obtain ⟨rfl, eU, eV⟩ := (lexCmp_eq_iff hp hq okU okV).mp hlc
      exfalso; apply hne
      exact ⟨(isFineExprB_iff hp).mpr ⟨u, gu, pu, by rw [eU, pureD_rank]⟩,
        (isFineExprB_iff hq).mpr ⟨v, gv, pv, by rw [eV, pureD_rank]⟩⟩
    | gt =>
      have hgt := (lexCmp_gt_iff hp hq okU okV).mp hlc
      simp only [lexLt, pureD_rank] at hgt
      have hdat := head_data g i u v s
      have huSpec := cmpPartExpr_spec okP u gu
      have hvSpec := cmpPartExpr_spec okP v gv
      by_cases hu : (cmpPartExpr k Dp Dq J u != .gt) = true
      · rw [if_pos hu]
        have hle : P.rank ≤ u.val εF := by
          cases hc : cmpPartExpr k Dp Dq J u with
          | lt => rw [hc] at huSpec; exact huSpec.le
          | eq => rw [hc] at huSpec; exact huSpec.le
          | gt => simp [hc] at hu
        exact hle.trans_lt hdat.1
      rw [if_neg hu]
      have huLt : u.val εF < P.rank := by
        have : cmpPartExpr k Dp Dq J u = .gt := by simpa using hu
        rw [this] at huSpec; exact huSpec
      by_cases hv : (cmpPartExpr k Dp Dq J v != .gt) = true
      · rw [if_pos hv]
        have hle : P.rank ≤ v.val εF := by
          cases hc : cmpPartExpr k Dp Dq J v with
          | lt => rw [hc] at hvSpec; exact hvSpec.le
          | eq => rw [hc] at hvSpec; exact hvSpec.le
          | gt => simp [hc] at hv
        exact hle.trans_lt pr.coeff
      rw [if_neg hv]
      have hvLt : v.val εF < P.rank := by
        have : cmpPartExpr k Dp Dq J v = .gt := by simpa using hv
        rw [this] at hvSpec; exact hvSpec
      have ji := support g i
      have hfix : level (u.val εF) (stage εF i) (v.val εF) P.rank = P.rank :=
        lower_fixed g (desc_rank_pos Dq) memP hgt huLt hvLt
      have hsec : sectionAfter (stage εF i) (u.val εF) (v.val εF) P.rank = P.rank := by
        change level (u.val εF) (stage εF i) (v.val εF)
          (offset (level (u.val εF) (stage εF i) (v.val εF)) (u.val εF) + P.rank) = _
        rw [offset_absorb (level_normal ji.normal ji.eps _ _) huLt es]
        exact hfix
      have nSi := section_normal ji.normal ji.eps (u.val εF) (v.val εF)
      have hlt_of : cnfVal εF s < P.rank → (Expr.move i u v s).val εF < P.rank := fun h =>
        (nSi.strictMono h).trans_eq hsec
      rcases s with _ | ⟨⟨_ | w', f'⟩, t⟩
      · exact hlt_of ((Expr.val_pos g .seed).trans_le cs)
      · exact hlt_of ((none_small ss).trans_le cs)
      · have gw' : GoodE w' := ⟨ss.1.1, cs'.1,
          (digs_of_fine _ ps _ _ List.mem_cons_self w' rfl).lower (Nat.zero_le _)⟩
        have hw'Spec := cmpPartExpr_spec okP w' gw'
        dsimp only
        by_cases hw' : cmpPartExpr k Dp Dq J w' = .gt
        · rw [if_pos hw']
          rw [hw'] at hw'Spec
          have hsLt : cnfVal εF ((some w', f') :: t) < P.rank :=
            lt_of_not_ge fun h => not_le.mpr hw'Spec ((le_sum_iff g ss es cs).mp h)
          exact hlt_of hsLt
        · rw [if_neg hw']
          have hle : P.rank ≤ w'.val εF := by
            cases hc : cmpPartExpr k Dp Dq J w' with
            | lt => rw [hc] at hw'Spec; exact hw'Spec.le
            | eq => rw [hc] at hw'Spec; exact hw'Spec.le
            | gt => exact absurd hc hw'
          have hleS : P.rank ≤ cnfVal εF ((some w', f') :: t) :=
            (le_sum_iff g ss es cs).mpr hle
          exact hleS.trans_lt pr.last

/-- Compare a `.part` against a `.base D`. -/
def cmpPartBase (k : ℕ) (Dp Dq : GDesc) (J : Cnf) : GDesc → Ordering
  | .low _ => .gt
  | .idx ((some w, _) :: _) => cmpPartExpr k Dp Dq J w
  | .idx _ => .gt

theorem cmpPartBase_spec (okP : (PDesc.part k Dp Dq J).Ok) (okD : D.Ok) :
    (cmpPartBase k Dp Dq J D).Compares (PDesc.part k Dp Dq J).rank D.rank := by
  have g := epsilon_jump
  set P := PDesc.part k Dp Dq J with hP
  have cs : coreBound ≤ P.rank := section_ge_core okP.2.2.1 _
  have es : (ω : O) ^ P.rank = P.rank := PDesc.rank_eps P
  have fx : ε_ P.rank = P.rank := PDesc.part_fixed_eps k Dp Dq J
  cases D with
  | low f => exact (low_lt_core f).trans_le cs
  | idx c =>
    obtain ⟨gc, _, w, f, t, rfl⟩ := okD
    have gw : GoodE w := ⟨gc.sorted.1.1, gc.clean.1, gc.fine _ _ List.mem_cons_self w rfl⟩
    have hw := cmpPartExpr_spec okP w gw
    rw [cmpPartBase]
    cases hc : cmpPartExpr k Dp Dq J w with
    | lt =>
      rw [hc] at hw
      have hlt : P.rank < cnfVal εF ((some w, f) :: t) :=
        hw.trans_le ((le_sum_iff g gc.sorted (Expr.val_eps g w) (w.val_ge_coreBound g)).mpr le_rfl)
      change P.rank < ε_ (cnfVal εF ((some w, f) :: t))
      rw [← fx]
      exact g.normal.strictMono hlt
    | eq =>
      rw [hc] at hw
      exact absurd (hw.trans (pureD_rank w).symm) (PDesc.part_ne_base okP (pureD_ok gw))
    | gt =>
      rw [hc] at hw
      have hlt : cnfVal εF ((some w, f) :: t) < P.rank :=
        lt_of_not_ge fun h => not_le.mpr hw ((le_sum_iff g gc.sorted es cs).mp h)
      change ε_ (cnfVal εF ((some w, f) :: t)) < P.rank
      rw [← fx]
      exact g.normal.strictMono hlt

/-- Compare a `.part` against a `.part` when the first has strictly smaller `(k, Dp, Dq)`. -/
def cmpPartLt (_k₁ : ℕ) (Dp₁ Dq₁ : GDesc) (J₁ : Cnf) (k₂ : ℕ) (Dp₂ Dq₂ : GDesc) (J₂ : Cnf) :
    Ordering :=
  if cmpPartBase k₂ Dp₂ Dq₂ J₂ Dp₁ != .gt then .gt
  else if cmpPartBase k₂ Dp₂ Dq₂ J₂ Dq₁ != .gt then .gt
  else
    match J₁ with
    | (some w, _) :: _ => if cmpPartExpr k₂ Dp₂ Dq₂ J₂ w = .gt then .lt else .gt
    | _ => .lt

private theorem cmpPartLt_ne_eq {k₁ k₂ : ℕ} {Dp₁ Dq₁ Dp₂ Dq₂ : GDesc} {J₁ J₂ : Cnf} :
    cmpPartLt k₁ Dp₁ Dq₁ J₁ k₂ Dp₂ Dq₂ J₂ ≠ .eq := by
  unfold cmpPartLt
  split_ifs <;> try decide
  cases J₁ with
  | nil => simp
  | cons hd tl =>
    rcases hd with ⟨_ | w, f⟩
    · simp
    · dsimp only; split_ifs <;> decide

theorem cmpPartLt_spec (ok₁ : (PDesc.part k₁ Dp₁ Dq₁ J₁).Ok) (ok₂ : (PDesc.part k₂ Dp₂ Dq₂ J₂).Ok)
    (hlex : lexLt k₁ Dp₁.rank Dq₁.rank k₂ Dp₂.rank Dq₂.rank) :
    (cmpPartLt k₁ Dp₁ Dq₁ J₁ k₂ Dp₂ Dq₂ J₂).Compares
      (PDesc.part k₁ Dp₁ Dq₁ J₁).rank (PDesc.part k₂ Dp₂ Dq₂ J₂).rank := by
  have g := epsilon_jump
  have j₁ := support g k₁
  have j₂ := support g k₂
  have ⟨hp₁, hq₁, _, _, gJ₁, _, pJ₁, nJ₁, _⟩ := ok₁
  have ⟨hp₂, hq₂, hg₂, _, _, _, _, _, _⟩ := ok₂
  set P₁ := PDesc.part k₁ Dp₁ Dq₁ J₁
  set P₂ := PDesc.part k₂ Dp₂ Dq₂ J₂
  have cs₂ : coreBound ≤ P₂.rank := section_ge_core hg₂ _
  have es₂ : (ω : O) ^ P₂.rank = P₂.rank := PDesc.rank_eps P₂
  have mem₂ : P₂.rank ∈ Set.range (level Dp₂.rank (stage εF k₂) Dq₂.rank) :=
    ((section_tail j₂.normal j₂.eps _ _ _).mp ⟨_, rfl⟩).2
  unfold cmpPartLt
  have hDp := cmpPartBase_spec ok₂ hp₁
  have hDq := cmpPartBase_spec ok₂ hq₁
  by_cases h1 : (cmpPartBase k₂ Dp₂ Dq₂ J₂ Dp₁ != .gt) = true
  · rw [if_pos h1]
    have hle : P₂.rank ≤ Dp₁.rank := by
      cases hc : cmpPartBase k₂ Dp₂ Dq₂ J₂ Dp₁ with
      | lt => rw [hc] at hDp; exact hDp.le
      | eq => rw [hc] at hDp; exact hDp.le
      | gt => simp [hc] at h1
    exact hle.trans_lt (PDesc.part_pos_lt k₁ Dp₁ Dq₁ J₁)
  rw [if_neg h1]
  have hpLt : Dp₁.rank < P₂.rank := by
    have : cmpPartBase k₂ Dp₂ Dq₂ J₂ Dp₁ = .gt := by simpa using h1
    rw [this] at hDp; exact hDp
  by_cases h2 : (cmpPartBase k₂ Dp₂ Dq₂ J₂ Dq₁ != .gt) = true
  · rw [if_pos h2]
    have hle : P₂.rank ≤ Dq₁.rank := by
      cases hc : cmpPartBase k₂ Dp₂ Dq₂ J₂ Dq₁ with
      | lt => rw [hc] at hDq; exact hDq.le
      | eq => rw [hc] at hDq; exact hDq.le
      | gt => simp [hc] at h2
    exact hle.trans_lt (PDesc.part_coeff_lt pJ₁ nJ₁)
  rw [if_neg h2]
  have hqLt : Dq₁.rank < P₂.rank := by
    have : cmpPartBase k₂ Dp₂ Dq₂ J₂ Dq₁ = .gt := by simpa using h2
    rw [this] at hDq; exact hDq
  have hfix : level Dp₁.rank (stage εF k₁) Dq₁.rank P₂.rank = P₂.rank :=
    lower_fixed g (desc_rank_pos Dq₂) mem₂ hlex hpLt hqLt
  have hsec : sectionAfter (stage εF k₁) Dp₁.rank Dq₁.rank P₂.rank = P₂.rank := by
    change level Dp₁.rank (stage εF k₁) Dq₁.rank
      (offset (level Dp₁.rank (stage εF k₁) Dq₁.rank) Dp₁.rank + P₂.rank) = _
    rw [offset_absorb (level_normal j₁.normal j₁.eps _ _) hpLt es₂]
    exact hfix
  have nS₁ := section_normal j₁.normal j₁.eps Dp₁.rank Dq₁.rank
  have hlt_of : cnfVal εF J₁ < P₂.rank → P₁.rank < P₂.rank := fun h =>
    (nS₁.strictMono h).trans_eq hsec
  rcases J₁ with _ | ⟨⟨_ | w, f⟩, t⟩
  · exact absurd rfl nJ₁
  · exact hlt_of ((none_small gJ₁.sorted).trans_le cs₂)
  · have gw : GoodE w := ⟨gJ₁.sorted.1.1, gJ₁.clean.1, gJ₁.fine _ _ List.mem_cons_self w rfl⟩
    have hwSpec := cmpPartExpr_spec ok₂ w gw
    dsimp only
    by_cases hw : cmpPartExpr k₂ Dp₂ Dq₂ J₂ w = .gt
    · rw [if_pos hw]
      rw [hw] at hwSpec
      exact hlt_of (lt_of_not_ge fun h => not_le.mpr hwSpec ((le_sum_iff g gJ₁.sorted es₂ cs₂).mp h))
    · rw [if_neg hw]
      have hlt : P₂.rank < w.val εF := by
        cases hc : cmpPartExpr k₂ Dp₂ Dq₂ J₂ w with
        | lt => rw [hc] at hwSpec; exact hwSpec
        | eq =>
          rw [hc] at hwSpec
          exact absurd (hwSpec.trans (pureD_rank w).symm) (PDesc.part_ne_base ok₂ (pureD_ok gw))
        | gt => exact absurd hc hw
      have hltJ : P₂.rank < cnfVal εF ((some w, f) :: t) :=
        hlt.trans_le ((le_sum_iff g gJ₁.sorted (Expr.val_eps g w) (w.val_ge_coreBound g)).mpr le_rfl)
      exact hsec.symm.trans_lt (nS₁.strictMono hltJ)

/-- **Computable exact comparator on `PDesc`.** -/
def cmpP : PDesc → PDesc → Ordering
  | .base D, .base E => cmpG D E
  | .part k Dp Dq J, .base D => cmpPartBase k Dp Dq J D
  | .base D, .part k Dp Dq J => (cmpPartBase k Dp Dq J D).swap
  | .part k₁ Dp₁ Dq₁ J₁, .part k₂ Dp₂ Dq₂ J₂ =>
    match lexCmp k₁ Dp₁ Dq₁ k₂ Dp₂ Dq₂ with
    | .lt => cmpPartLt k₁ Dp₁ Dq₁ J₁ k₂ Dp₂ Dq₂ J₂
    | .eq => cmpCnfFuel (cnfWt J₁ + cnfWt J₂ + 1) J₁ J₂
    | .gt => (cmpPartLt k₂ Dp₂ Dq₂ J₂ k₁ Dp₁ Dq₁ J₁).swap

/-- **Exactness of `cmpP` on all well-formed `PDesc`s.** -/
theorem cmpP_spec {A B : PDesc} (hA : A.Ok) (hB : B.Ok) :
    (cmpP A B).Compares A.rank B.rank := by
  cases A with
  | base D =>
    cases B with
    | base E => exact cmpG_spec hA hB
    | part k Dp Dq J => exact compares_swap (cmpPartBase_spec hB hA)
  | part k₁ Dp₁ Dq₁ J₁ =>
    cases B with
    | base D => exact cmpPartBase_spec hA hB
    | part k₂ Dp₂ Dq₂ J₂ =>
      rw [cmpP]
      cases hlc : lexCmp k₁ Dp₁ Dq₁ k₂ Dp₂ Dq₂ with
      | lt => exact cmpPartLt_spec hA hB ((lexCmp_lt_iff hA.1 hA.2.1 hB.1 hB.2.1).mp hlc)
      | eq =>
        obtain ⟨rfl, rfl, rfl⟩ := (lexCmp_eq_iff hA.1 hA.2.1 hB.1 hB.2.1).mp hlc
        have hcmp := (cmpFuel_correct epsilon_jump (cnfWt J₁ + cnfWt J₂ + 1)).2.2 J₁ J₂
          hA.2.2.2.2.1.sorted hB.2.2.2.2.1.sorted (Nat.lt_succ_self _)
        have j₁ := support epsilon_jump k₁
        have nS := section_normal j₁.normal j₁.eps Dp₁.rank Dq₁.rank
        cases hc : cmpCnfFuel (cnfWt J₁ + cnfWt J₂ + 1) J₁ J₂ with
        | lt => rw [hc] at hcmp; exact nS.strictMono hcmp
        | eq => rw [hc] at hcmp; exact congrArg (sectionAfter (stage εF k₁) Dp₁.rank Dq₁.rank) hcmp
        | gt => rw [hc] at hcmp; exact nS.strictMono hcmp
      | gt => exact compares_swap (cmpPartLt_spec hB hA
          ((lexCmp_gt_iff hA.1 hA.2.1 hB.1 hB.2.1).mp hlc))

/-- **Canonical uniqueness:** equal ranks imply identical `PDesc`s. -/
theorem PDesc.unique {A B : PDesc} (hA : A.Ok) (hB : B.Ok) (heq : A.rank = B.rank) : A = B := by
  cases A with
  | base D =>
    cases B with
    | base E => exact congrArg PDesc.base (Gen.Desc.unique hA hB heq)
    | part k Dp Dq J => exact absurd heq.symm (PDesc.part_ne_base hB hA)
  | part k₁ Dp₁ Dq₁ J₁ =>
    cases B with
    | base D => exact absurd heq (PDesc.part_ne_base hA hB)
    | part k₂ Dp₂ Dq₂ J₂ =>
      have hcmp := cmpP_spec hA hB
      have heqC : cmpP (.part k₁ Dp₁ Dq₁ J₁) (.part k₂ Dp₂ Dq₂ J₂) = .eq := by
        cases hc : cmpP (.part k₁ Dp₁ Dq₁ J₁) (.part k₂ Dp₂ Dq₂ J₂) with
        | lt => rw [hc] at hcmp; exact absurd heq hcmp.ne
        | eq => rfl
        | gt => rw [hc] at hcmp; exact absurd heq hcmp.ne'
      rw [cmpP] at heqC
      cases hlc : lexCmp k₁ Dp₁ Dq₁ k₂ Dp₂ Dq₂ with
      | lt =>
        rw [hlc] at heqC
        exact absurd heqC cmpPartLt_ne_eq
      | gt =>
        rw [hlc] at heqC
        have : cmpPartLt k₂ Dp₂ Dq₂ J₂ k₁ Dp₁ Dq₁ J₁ = .eq := by
          cases hc : cmpPartLt k₂ Dp₂ Dq₂ J₂ k₁ Dp₁ Dq₁ J₁ <;> simp [hc] at heqC ⊢
        exact absurd this cmpPartLt_ne_eq
      | eq =>
        obtain ⟨rfl, rfl, rfl⟩ := (lexCmp_eq_iff hA.1 hA.2.1 hB.1 hB.2.1).mp hlc
        have j₁ := support epsilon_jump k₁
        have nS := section_normal j₁.normal j₁.eps Dp₁.rank Dq₁.rank
        have hJ : cnfVal εF J₁ = cnfVal εF J₂ := nS.strictMono.injective heq
        have eJ : J₁ = J₂ := (unique_pair epsilon_jump (cnfWt J₁ + 1)).2 J₁ J₂
          (Nat.lt_succ_self _) hA.2.2.2.2.1.clean hB.2.2.2.2.1.clean
          hA.2.2.2.2.1.sorted hB.2.2.2.2.1.sorted hJ
        rw [eJ]

/-! ## Section 5: Constructive walk-name compilation for `PDesc` (no `Far` gap) -/

/-- `FineDesc k D` holds when every expression digit of `D` is `k`-fine.
Automatically true for every low epsilon number and for every `D.Ok` at `k = 0`. -/
def FineDesc (k : ℕ) : GDesc → Prop
  | .low _ => True
  | .idx c => FineSum k c

theorem fineDesc_zero {D : GDesc} (ok : D.Ok) : FineDesc 0 D := by
  cases D with
  | low _ => trivial
  | idx c => exact ok.1.fineSum ok.2.1

/-- Highest stage appearing in a `Gen.Desc`. -/
def lastDesc : GDesc → ℕ
  | .low _ => 0
  | .idx c => lastSum c

/-- Every `DotCrossRootGapCompile.tape f` is `Here` in `ceilingRows epsStep n` for all `n`. -/
theorem tape_here (f : NONote) (n : ℕ) :
    Here (ceilingRows epsStep n) (DotCrossRootGapCompile.tape f) (ε_ f.repr) :=
  ⟨(DotCrossRootGapCompile.tape_ok f).1,
    .pre (List.prefix_append ..) (DotCrossRootGapCompile.tape_ok f).2⟩

/-- Every `Barrier (stage εF j) a b t` with `0 < t` is a fixed point of `ε_`. -/
private theorem eps_fixed_of_barrier {j : ℕ} {a b t : O}
    (hb : Barrier (stage εF j) a b t) (ht0 : 0 < t) : ε_ t = t := by
  have g := epsilon_jump
  have jj := support g j
  have h0 : sectionAfter (stage εF j) 0 0 t = t :=
    hb.fixed 0 0 ht0 ht0 zero_le (fun _ => zero_le)
  change level 0 (stage εF j) 0 (offset (level 0 (stage εF j) 0) 0 + t) = t at h0
  rw [offset_absorb (level_normal jj.normal jj.eps 0 0) ht0 hb.eps] at h0
  have hfx : stage εF j t = t := by
    change TransfiniteVeblenCodeSem.Sec 0 (stage εF j) 0 t = t at h0
    rwa [sec_zero_coef] at h0
  exact le_antisymm ((stage_mono g (Nat.zero_le j) t).trans_eq hfx) g.normal.strictMono.le_apply

/-- `History` lifts across `ε_` without adding any log entries. -/
theorem history_eps {E : Pat} {k : ℕ} {log : List Line} {x : O}
    (p : History E epsStep εF k log x) : History E epsStep εF k log (ε_ x) := by
  refine ⟨fun r hr => ?_, fun {j a b z t} hj hz hzt hb hd => ?_⟩
  · obtain ⟨u, v, y, hlog, hle⟩ := p.bounded r hr
    exact ⟨u, v, y, hlog, hle.trans epsilon_jump.normal.strictMono.le_apply⟩
  · have ht0 : (0 : O) < t :=
      lt_trans (lt_of_lt_of_le ((epsilon_jump.eps.pos 0).trans (low_lt_core 0)) hz) hzt
    have hxt : x < t := p.closed hj hz hzt hb hd
    rw [← eps_fixed_of_barrier hb ht0]
    exact epsilon_jump.normal.strictMono hxt

/-- Construct a `Here`-block and its `History` log for any `Gen.Desc`. -/
def descBlock : GDesc → Trial Result
  | .low f => ret (DotCrossRootGapCompile.tape f, [])
  | .idx ((some w, f) :: t) =>
    let c := (some w, f) :: t
    (writeF epsStep w).thenDo fun r =>
    (writeFS epsStep c).thenDo fun s =>
    ((debitR r.1 s.1).thenDo fun e => spendR epsStep r.1 (e.getD [])).thenDo fun Y =>
    ret (Y, s.2)
  | .idx _ => Trial.fail _

theorem descBlock_hits {n k : ℕ} {D : GDesc} (ok : D.Ok) (fD : FineDesc k D)
    (ln : lastDesc D ≤ n) :
    ∃ r, Hits (descBlock D) r ∧
      Here (ceilingRows epsStep n) r.1 D.rank ∧
      History (ceilingRows epsStep n) epsStep εF k r.2 D.rank := by
  cases D with
  | low f =>
    exact ⟨(DotCrossRootGapCompile.tape f, []), ret_hits _, tape_here f n,
      History.empty (low_lt_core f).le⟩
  | idx c =>
    have g := epsilon_jump
    obtain ⟨gc, _, w, f, t, rfl⟩ := ok
    set cs := (some w, f) :: t
    have lw : lastStage w ≤ n := (le_max_left _ _).trans ln
    obtain ⟨r, hr, sp⟩ := writeF_spareAt g (gc.fine _ _ List.mem_cons_self w rfl) gc.clean.1 lw
    obtain ⟨s, hs, ws⟩ := (writeF_aux g n (cnfWt cs + 1)).2 k cs (Nat.lt_succ_self _) ln
      fD gc.clean gc.sorted
    have hB : Block (ceilingRows epsStep n) (ceilingAt (stage εF n)) :=
      ceiling_block (support g n)
    have wc : w.val εF ≤ cnfVal εF cs :=
      (le_sum_iff g gc.sorted (Expr.val_eps g w) (w.val_ge_coreBound g)).mpr le_rfl
    obtain ⟨Y, hY, sy⟩ := spend_fixedR hB g.advances g.eps sp ws.cost (expr_fixed w) wc
      (fun x lt fx => by
        have fx : ε_ x = x := fx
        have es : (ω : O) ^ x = x := by
          have h : (ω : O) ^ (ε_ x) = ε_ x := eps_range x
          rwa [fx] at h
        refine lt_of_not_ge fun h => ?_
        exact absurd ((le_sum_iff g gc.sorted es ((w.val_ge_coreBound g).trans lt.le)).mp h)
          (not_le.mpr lt))
    exact ⟨(Y, s.2), hr.next (hs.next (hY.next (ret_hits _))),
      sy.here g.toSegment, history_eps ws.past⟩

/-- Root ceiling stage sufficient to compile a `.part k Dp Dq J`. -/
def partStage (k : ℕ) (Dp Dq : GDesc) (J : Cnf) : ℕ :=
  max k (max (lastDesc Dp) (max (lastDesc Dq) (lastSum J)))

/-- Constructive walk-name trial for a non-expression-part closing `.part k Dp Dq J`. -/
def partName (k : ℕ) (Dp Dq : GDesc) (J : Cnf) : Trial (List Step) :=
  let n := partStage k Dp Dq J
  (descBlock Dp).thenDo fun rp =>
  (descBlock Dq).thenDo fun rq =>
  (writeFS epsStep J).thenDo fun rJ =>
    let log := rp.2 ++ rq.2 ++ rJ.2
    (chooseBaseR k rp.1 rq.1 log).thenDo fun U =>
    (runMoveR (lifted epsStep k) U rp.1 rq.1 rJ.1).thenDo fun Y =>
    atRootR epsStep n Y

/-- **Constructive walk-name compilation for non-expression-part closings** (zero `Far` gap). -/
theorem partName_hits {k : ℕ} {Dp Dq : GDesc} {J : Cnf}
    (okP : (PDesc.part k Dp Dq J).Ok)
    (hpCore : coreBound ≤ Dp.rank)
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
    choose_specR hB g hpHere hqHere (root_spare g hk) hpCore hposLt hbm
  have hBounds := hpHist.bounds g hqHist wsJ.past hzCore hDom (desc_rank_pos Dq)
  obtain ⟨Y, hY, hSpare⟩ := run_moveR hB (support g k) hpHere hqHere hOrig wsJ.cost hBounds
    wsJ.sz (desc_rank_gt_one Dq) hcoeffLt hzLt
  obtain ⟨ms, hms, hCut⟩ :=
    atRootR_hits g (hSpare.here (linked_level hpHere.block hqHere.block (support g k)).toSegment)
  obtain ⟨_, _, _, he, hm, _⟩ := nameCut_sound g hCut
  rw [hasRankRaw_unique he hSpare.block.rank] at hm
  exact ⟨ms, hrp.next (hrq.next (hrJ.next (hU.next (hY.next hms)))), hm⟩

/-- Predicate for `PDesc`s supported by the constructive walk compiler `nameP`. -/
def PDesc.Nameable : PDesc → Prop
  | .base D => D.Ok
  | .part k Dp Dq J =>
    (PDesc.part k Dp Dq J).Ok ∧ coreBound ≤ Dp.rank ∧ FineDesc k Dp ∧ FineDesc k Dq

/-- Constructive walk-name compiler for `PDesc` (no `Far` hypothesis). -/
def nameP (fuel : ℕ) : PDesc → Option CutAddr
  | .base (.low f) => DotCrossRootGapCompile.name fuel f
  | .base (.idx ((some w, f) :: t)) =>
    ((idxName epsStep w ((some w, f) :: t)).run fuel).map fun m =>
      toE (lastSum ((some w, f) :: t), m)
  | .base (.idx _) => none
  | .part k Dp Dq J =>
    ((partName k Dp Dq J).run fuel).map fun m =>
      toE (partStage k Dp Dq J, m)

/-- **Soundness of `nameP`.** -/
theorem nameP_sound {P : PDesc} {fuel : ℕ} {i : CutAddr}
    (hN : P.Nameable) (h : nameP fuel P = some i) : denotesE epsStep i P.rank := by
  cases P with
  | base D =>
    cases D with
    | low f => exact DotCrossRootGapCompile.name_sound h
    | idx c =>
      obtain ⟨gc, pc, w, f, t, rfl⟩ := hN
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨m', hit, d⟩ := idxName_hits gc pc
      obtain rfl := trial_value hit hm
      exact denotesE_of d
  | part k Dp Dq J =>
    obtain ⟨okP, hpCore, fp, fq⟩ := hN
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨m', hit, d⟩ := partName_hits okP hpCore fp fq
    obtain rfl := trial_value hit hm
    exact denotesE_of d

/-- **Unconditional totality of `nameP` on all `PDesc.Nameable`** (zero `Far` gap). -/
theorem nameP_total {P : PDesc} (hN : P.Nameable) :
    RoadCrossRoot.Compose.Some' fun fuel => nameP fuel P := by
  cases P with
  | base D =>
    cases D with
    | low f => exact DotCrossRootGapCompile.name_total f
    | idx c =>
      obtain ⟨gc, pc, w, f, t, rfl⟩ := hN
      obtain ⟨m, ⟨N, hit⟩, _⟩ := idxName_hits gc pc
      refine ⟨N, fun fuel hf => ?_⟩
      change (((idxName epsStep w ((some w, f) :: t)).run fuel).map _).isSome = true
      rw [(idxName epsStep w ((some w, f) :: t)).stays hf hit]
      rfl
  | part k Dp Dq J =>
    obtain ⟨okP, hpCore, fp, fq⟩ := hN
    obtain ⟨m, ⟨N, hit⟩, _⟩ := partName_hits okP hpCore fp fq
    refine ⟨N, fun fuel hf => ?_⟩
    change (((partName k Dp Dq J).run fuel).map _).isSome = true
    rw [(partName k Dp Dq J).stays hf hit]
    rfl

/-- Unconditional totality for every `Gen.Desc` (eliminates `Far` from `nameG_total`). -/
theorem nameP_total_base {D : GDesc} (ok : D.Ok) :
    RoadCrossRoot.Compose.Some' fun fuel => nameP fuel (.base D) :=
  nameP_total ok

/-- Unconditional totality for every stage-0 `.part` with `coreBound ≤ Dp.rank`. -/
theorem nameP_total_part_zero {Dp Dq : GDesc} {J : Cnf}
    (okP : (PDesc.part 0 Dp Dq J).Ok) (hpCore : coreBound ≤ Dp.rank) :
    RoadCrossRoot.Compose.Some' fun fuel => nameP fuel (.part 0 Dp Dq J) :=
  nameP_total ⟨okP, hpCore, fineDesc_zero okP.1, fineDesc_zero okP.2.1⟩

/-! ## Section 6: Concrete witnesses outside `Gen.Desc` -/

private theorem good_seed : GoodE .seed := ⟨trivial, trivial, trivial⟩

private theorem oneNote_pos : (0 : O) < nOne.repr := by
  rw [nOne_repr]; exact zero_lt_one

private theorem good_omega_cnf : Gen.Good [(none, nOne)] := by
  refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
  intro o f h w hw
  have := (Prod.mk.inj (List.mem_singleton.mp h)).1
  cases this ▸ hw

private theorem pos_omega_cnf : Pos [(none, nOne)] := by
  intro e h
  have := (Prod.mk.inj (List.mem_singleton.mp h)).2
  subst this
  exact oneNote_pos

private theorem fine_omega_cnf (k : ℕ) : FineSum k [(none, nOne)] :=
  ⟨oneNote_pos, trivial⟩

private theorem omega_cnf_val : cnfVal εF [(none, nOne)] = ω := by
  simp [cnfVal, nOne_repr]

/-- **Witness 1 (low-epsilon coefficient):** `P = factorRows` (`rank = C`),
`Q = tape 0` (`rank = ε_0 < C`), `k = 0`, `J = [(none, nOne)]` (`val = ω`).
Strictly outside `Gen.Desc`, described by `PDesc.part`, and constructively named by `nameP`. -/
def witnessLowCoeff : PDesc :=
  PDesc.part 0 (pureD .seed) (.low 0) [(none, nOne)]

theorem witnessLowCoeff_ok : witnessLowCoeff.Ok := by
  refine ⟨pureD_ok good_seed, trivial, Or.inl (by rw [pureD_rank, Expr.val]), ?_,
    good_omega_cnf, fine_omega_cnf 0, pos_omega_cnf, by simp, ?_⟩
  · rintro ⟨_, h2⟩; simp [isFineExprB, asExpr] at h2
  · rw [omega_cnf_val]
    have hc : coreBound ≤ sectionAfter (stage εF 0) (pureD .seed).rank (Gen.Desc.low 0).rank ω :=
      section_ge_core (Or.inl (by rw [pureD_rank, Expr.val])) ω
    have hw : (ω : O) < coreBound := by
      have h := nonote_repr_lt_coreBound omegaNote
      rwa [omegaNote_repr] at h
    exact hw.trans_le hc

theorem witnessLowCoeff_outside {D : GDesc} (okD : D.Ok) :
    witnessLowCoeff.rank ≠ D.rank :=
  PDesc.part_ne_base witnessLowCoeff_ok okD

theorem witnessLowCoeff_named :
    RoadCrossRoot.Compose.Some' fun fuel => nameP fuel witnessLowCoeff :=
  nameP_total_part_zero witnessLowCoeff_ok (by rw [pureD_rank, Expr.val])

theorem witnessLowCoeff_block :
    Block (opRows .cls factorRows
      (Wrd.one.den (inscribe (atBlock factorRows) (DotCrossRootGapCompile.tape 0) (lifted epsStep 0))
        (slot factorRows))) witnessLowCoeff.rank := by
  have rF : Gen.Reads factorRows (pureD .seed) :=
    ⟨by rw [pureD_rank, Expr.val]; exact factor_block, pureD_ok good_seed, by decide⟩
  have hlenQ : 0 < (DotCrossRootGapCompile.tape 0).length := by decide
  have rQ : Gen.Reads (DotCrossRootGapCompile.tape 0) (.low 0) :=
    ⟨(DotCrossRootGapCompile.tape_ok 0).1, trivial, hlenQ⟩
  have hg : PartsGeCore (pureD .seed) (.low 0) := Or.inl (by rw [pureD_rank, Expr.val])
  have ⟨d, hd, hbl, _, _, _, _⟩ :=
    nonExpr_word_row (k := 0) (o := .cls) rF rF rQ hg (e := .one) rfl
      (fun _ _ h w hw => by cases h with | head => cases hw | tail _ h => cases h) (by decide)
  have hd_eq : d = [(none, nOne)] := by
    have : opAmt .cls [(none, 0)] = some [(none, nOne)] := by
      simp [opAmt, cnfMulPow, nOne]; rfl
    exact Option.some.inj (hd.symm.trans this)
  have hidx : idxDP 0 (pureD .seed) (.low 0) (pureD .seed) = [] := by decide
  have hadd : cnfAdd [] [(none, nOne)] = [(none, nOne)] := rfl
  simpa [witnessLowCoeff, PDesc.rank, hd_eq, hidx, hadd] using hbl

/-- **Witness 2 (non-expression `idx` coefficient above `coreBound`):**
`P = factorRows` (`rank = C`), `Q` of rank `ε_(C·ω) > C` (not an expression value),
`k = 0`, `J = [(none, nOne)]` (`val = ω`). Strictly outside `Gen.Desc` and constructively named. -/
def witnessNonExprIdx : PDesc :=
  PDesc.part 0 (pureD .seed) (.idx [(some .seed, nOne)]) [(none, nOne)]

theorem witnessNonExprIdx_ok : witnessNonExprIdx.Ok := by
  have hq : (Gen.Desc.idx [(some .seed, nOne)]).Ok :=
    ⟨good_seed.digit nOne, pos_digit .seed nOne, ⟨.seed, nOne, [], rfl⟩⟩
  refine ⟨pureD_ok good_seed, hq, Or.inl (by rw [pureD_rank, Expr.val]), ?_,
    good_omega_cnf, fine_omega_cnf 0, pos_omega_cnf, by simp, ?_⟩
  · rintro ⟨_, h2⟩
    have hne0 : nOne.1 ≠ 0 := by decide
    simp [isFineExprB, asExpr, hne0] at h2
  · rw [omega_cnf_val]
    have hc : coreBound ≤ sectionAfter (stage εF 0) (pureD .seed).rank
        (Gen.Desc.idx [(some .seed, nOne)]).rank ω :=
      section_ge_core (Or.inl (by rw [pureD_rank, Expr.val])) ω
    have hw : (ω : O) < coreBound := by
      have h := nonote_repr_lt_coreBound omegaNote
      rwa [omegaNote_repr] at h
    exact hw.trans_le hc

theorem witnessNonExprIdx_outside {D : GDesc} (okD : D.Ok) :
    witnessNonExprIdx.rank ≠ D.rank :=
  PDesc.part_ne_base witnessNonExprIdx_ok okD

theorem witnessNonExprIdx_named :
    RoadCrossRoot.Compose.Some' fun fuel => nameP fuel witnessNonExprIdx :=
  nameP_total_part_zero witnessNonExprIdx_ok (by rw [pureD_rank, Expr.val])

/-- **Witness 3 (low-epsilon position, `Dp < C ≤ Dq`):**
`P` of rank `ε_0 < C`, `Q` of rank `C`, `k = 0`, `J = [(none, nOne)]` (`val = ω`).
Strictly outside `Gen.Desc`, described by `PDesc.part`, and strictly ordered below Witness 1. -/
def witnessLowPos : PDesc :=
  PDesc.part 0 (.low 0) (pureD .seed) [(none, nOne)]

theorem witnessLowPos_ok : witnessLowPos.Ok := by
  refine ⟨trivial, pureD_ok good_seed, Or.inr (by rw [pureD_rank, Expr.val]), ?_,
    good_omega_cnf, fine_omega_cnf 0, pos_omega_cnf, by simp, ?_⟩
  · rintro ⟨h1, _⟩; simp [isFineExprB, asExpr] at h1
  · rw [omega_cnf_val]
    have hc : coreBound ≤ sectionAfter (stage εF 0) (Gen.Desc.low 0).rank (pureD .seed).rank ω :=
      section_ge_core (Or.inr (by rw [pureD_rank, Expr.val])) ω
    have hw : (ω : O) < coreBound := by
      have h := nonote_repr_lt_coreBound omegaNote
      rwa [omegaNote_repr] at h
    exact hw.trans_le hc

theorem witnessLowPos_outside {D : GDesc} (okD : D.Ok) :
    witnessLowPos.rank ≠ D.rank :=
  PDesc.part_ne_base witnessLowPos_ok okD

/-- **Concrete computable ordering across all three witnesses:**
`witnessLowPos.rank < witnessLowCoeff.rank < witnessNonExprIdx.rank`. -/
theorem witnesses_ordered :
    witnessLowPos.rank < witnessLowCoeff.rank ∧
    witnessLowCoeff.rank < witnessNonExprIdx.rank := by
  have h1 := cmpP_spec witnessLowPos_ok witnessLowCoeff_ok
  have h2 := cmpP_spec witnessLowCoeff_ok witnessNonExprIdx_ok
  have e1 : cmpP witnessLowPos witnessLowCoeff = .lt := by
    simp [cmpP, witnessLowPos, witnessLowCoeff, lexCmp, cmpG, cmpPartLt, cmpPartBase,
      cmpPartExpr, pureD]
  have e2 : cmpP witnessLowCoeff witnessNonExprIdx = .lt := by
    have hc : cmpCnfFuel (cnfWt [(some Expr.seed, 0)] + cnfWt [(some Expr.seed, 0)] + 1)
        [(some Expr.seed, 0)] [(some Expr.seed, 0)] = .eq := by decide
    simp [cmpP, witnessLowCoeff, witnessNonExprIdx, lexCmp, cmpG, cmpPartLt, cmpPartBase,
      cmpPartExpr, pureD, hc]
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

end LogicUnity.CrossRepo.GeminiCrossRootNonExprParts

#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.nonExpr_rank_law
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.nonExpr_word_row
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.partP_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.PDesc.part_ne_base
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.cmpP_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.PDesc.unique
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.partName_hits
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.nameP_sound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.nameP_total
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.witnessLowCoeff_block
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.witnessLowCoeff_outside
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.witnessLowCoeff_named
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.witnessNonExprIdx_outside
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.witnessNonExprIdx_named
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.witnessLowPos_outside
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNonExprParts.witnesses_ordered
