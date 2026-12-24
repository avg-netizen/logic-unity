import LogicUnity.CrossRepo.GeminiCrossRootRestDecide
import LogicUnity.CrossRepo.GeminiCrossRootRestDecide2

/-!
# CROSS-ROOT: Unconditional Decidability of `ClosingG`, `ExprG`, `IndexG`, `RestK`, and `OrdR`

Completes item #14 of `BLOCKED-OPUS56.md` (deciding `RestK` and `OrdR` on all valid ranked tapes),
building on `GeminiCrossRootRestDecide` and `GeminiCrossRootRestDecide2`.

* Section 1: Obstruction #2 — `t`-elimination for `gTwin`, `xTwin`, and `iTwin`.
* Section 2: Obstruction #1 — `limBase p m`, layer-exit lemma, and the upper bound
  `Reaches (family epsStep n) twin → mp ≤ m ∧ rank twin ≤ limRank a m`.
* Section 3: Regime 1 / 2 / 3 `k`-bounding and `M`-bounding.
* Section 4: Unconditional `DecidablePred ClosingG`, `DecidablePred ExprG`,
  `DecidablePred IndexG`, `DecidablePred RestK`, and `decOrdR_uncond`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootRestDecide3

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Joint (backOK back_split)
open LogicUnity.CrossRepo.GeminiCrossRootRestDecide
open LogicUnity.CrossRepo.GeminiCrossRootRestDecide2
open RawFrozenSuffixCopy RawIsolatedProduct
open BOGainMultiplication (stub)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## Section 1: Obstruction #2 — `t`-elimination -/

theorem gStep_pos (p q : Src) (j : ℕ) : 0 < (gStep p q j).length := by
  have h := gStep_len_ge p q j
  omega

/-- Every coefficient `b` satisfies `b ≤ level π εF b 0`. -/
theorem level_self_le_zero (π b : O) : b ≤ level π εF b 0 := by
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    refine le_of_forall_lt fun c hc => ?_
    have h1 : c ≤ level π εF c 0 := ih c hc
    have hpos : (0 : O) < level π εF b 0 := by
      have he : (ω : O) ^ level π εF b 0 = level π εF b 0 :=
        epsilon_jump.eps.atLevel epsilon_jump.normal π b 0
      rw [← he]
      exact Ordinal.opow_pos _ Ordinal.omega0_pos
    have h2 : level π εF c 0 < level π εF c (level π εF b 0) :=
      (level_normal epsilon_jump.normal epsilon_jump.eps π c).strictMono hpos
    have h3 : level π εF c (level π εF b 0) = level π εF b 0 :=
      level_smaller epsilon_jump.normal epsilon_jump.eps π hc 0
    exact h1.trans_lt (h2.trans_eq h3)

/-- Any `level a εF b (offset ... zB + δ)` with `0 < δ` is an epsilon number `≥ coreBound`
and strictly above `b` and `zB`. -/
theorem twin_rank_props (a b : O) (m k : ℕ) {δ : O} (hδ : 0 < δ) :
    let G := level a εF b
    let zB := rB εF a m k
    let x := G (offset G zB + δ)
    (ω : O) ^ x = x ∧ coreBound ≤ x ∧ b < x ∧ zB < x := by
  intro G zB x
  have nG : IsNormal G := level_normal epsilon_jump.normal epsilon_jump.eps a b
  have eG : (ω : O) ^ x = x := epsilon_jump.eps.atLevel epsilon_jump.normal a b _
  have hzB_lt : zB < x := by
    have h1 : zB < nextOf G zB := (next_spec nG zB).1.1
    have h2 : nextOf G zB = G (offset G zB) := (offset_next nG zB).symm
    have h3 : G (offset G zB) < G (offset G zB + δ) :=
      nG.strictMono (lt_add_of_pos_right _ hδ)
    exact h1.trans (h2 ▸ h3)
  have hcore : coreBound ≤ x := by
    have h0 : coreBound ≤ zr εF (m + 1) := zr_mono epsilon_jump (Nat.zero_le (m + 1))
    have h1 : zr εF (m + 1) ≤ zB := rB_ge epsilon_jump a m k
    exact (h0.trans h1).trans hzB_lt.le
  have hb_lt : b < x := by
    have h0 : b ≤ G 0 := level_self_le_zero a b
    have h1 : G 0 < G (offset G zB + δ) :=
      nG.strictMono ((zero_le (a := offset G zB)).trans_lt (lt_add_of_pos_right _ hδ))
    exact h0.trans_lt h1
  exact ⟨eG, hcore, hb_lt, hzB_lt⟩

theorem gTwin_composite_iff {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (m k : ℕ) :
    CompositeInput (gTwin p q m k) ↔ ∃ n, Reaches (family epsStep n) (gTwin p q m k) := by
  have hb := gTwin_block lp lq m k
  have hp := twin_rank_props (p.term.rank εF) (q.term.rank εF) m k Ordinal.omega0_pos
  exact compositeInput_block_iff hb hp.1 hp.2.1 (gTwin_case_limit p q m k)
    (gTwin_recognized_false p q m k)

theorem xTwin_composite_iff {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (m k h : ℕ) :
    CompositeInput (xTwin p q m k h) ↔ ∃ n, Reaches (family epsStep n) (xTwin p q m k h) := by
  have hb := xTwin_block lp lq m k h
  have hpos : (0 : O) < (ω : O) ^ (h + 1) := by
    rw [← Ordinal.opow_natCast]
    exact Ordinal.opow_pos _ Ordinal.omega0_pos
  have hp := twin_rank_props (p.term.rank εF) (q.term.rank εF) m k hpos
  have hstep := gStep_pos p q (slot (gBase p m k))
  exact compositeInput_block_iff hb hp.1 hp.2.1 (xTwin_case_limit p q m k h hstep)
    (xTwin_recognized_false p q m k h)

theorem iTwin_composite_iff {p q r : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (lr : r.lv4.isSome = true) (m k : ℕ) :
    CompositeInput (iTwin p q r m k) ↔ ∃ n, Reaches (family epsStep n) (iTwin p q r m k) := by
  have hb := iTwin_block lp lq lr m k
  have hpos : (0 : O) < r.term.rank εF * ω := mul_pos (src_pos lr) Ordinal.omega0_pos
  have hp := twin_rank_props (p.term.rank εF) (q.term.rank εF) m k hpos
  have hstep := gStep_pos p q (slot (gBase p m k))
  exact compositeInput_block_iff hb hp.1 hp.2.1 (iTwin_case_limit p q r m k hstep)
    (iTwin_recognized_false p q r m k)

/-- `Reaches (family epsStep n) (gTwin p q m k)` yields `CompositeInput` for `gBase` and every
finite sequence `gSeq p q m k t`. -/
theorem gTwin_reaches_sub {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    {m k n : ℕ} (hr : Reaches (family epsStep n) (gTwin p q m k)) :
    CompositeInput (stem ++ gBase p m k) ∧ ∀ t, CompositeInput (gSeq p q m k t) := by
  obtain ⟨hV, _⟩ := src_base lp
  obtain ⟨hW, _⟩ := src_base lq
  have hB : Block (gBase p m k) (rB εF (p.term.rank εF) m k) :=
    seqB_block epsilon_jump hV m k
  have hT : Block (closeAt (gBase p m k) (gStep p q (slot (gBase p m k)))) _ :=
    gTwin_block lp lq m k
  constructor
  · have hpre : stem ++ gBase p m k <+: gTwin p q m k := by
      unfold gTwin closingTape closeAt
      rw [← List.append_assoc, ← List.append_assoc]
      exact (List.prefix_append _ _).trans (List.prefix_append _ _)
    have hrB : Reaches (family epsStep n) (stem ++ gBase p m k) :=
      hr.trans (reach_pre hT.root hpre
        (by rw [List.length_append, show stem.length = 3 from rfl]; omega))
    exact .old (Covered.path hrB)
  · intro t
    have hstep1 : Block (gBase p m k ++ gStep p q (slot (gBase p m k))) _ :=
      (linked_level hV hW epsilon_jump).step hB (rB_eps epsilon_jump _ m k) (seqB_len _ _ m k)
    have hchild := close_child hstep1 (gStep_pos p q (slot (gBase p m k))) t
    have hr1 : Reaches (family epsStep n)
        (stem ++ Product.sequence (gBase p m k) (gStep p q (slot (gBase p m k))) (2 ^ (t + 1))) :=
      hr.trans (Reaches.call ⟨t, hchild⟩)
    have hrt : Reaches (family epsStep n) (gSeq p q m k t) :=
      hr1.trans (reach_pre ((rootAt epsilon_jump n).1.reached hr1)
        ((List.prefix_append_right_inj stem).mpr
          (sequence_mono (Nat.lt_two_pow_self (n := t + 1)).le))
        (by unfold gSeq; rw [List.length_append, show stem.length = 3 from rfl]; omega))
    exact .old (Covered.path hrt)

/-- Normality of `G = level a εF b` eliminates `∃ t, z < rank (gSeq p q m k t)` in favor of
`z < rank (gTwin p q m k)`. -/
theorem exists_t_lt_gSeq_iff {a b z : O} (m k : ℕ) :
    (∃ t : ℕ, z < level a εF b (offset (level a εF b) (rB εF a m k) + t)) ↔
      z < level a εF b (offset (level a εF b) (rB εF a m k) + ω) := by
  set G := level a εF b
  set c := offset G (rB εF a m k)
  have nG : IsNormal G := level_normal epsilon_jump.normal epsilon_jump.eps a b
  constructor
  · rintro ⟨t, ht⟩
    exact ht.trans (nG.strictMono ((isNormal_add_right c).strictMono (Ordinal.natCast_lt_omega0 t)))
  · intro hz
    have hsup : G (c + ω) = ⨆ t : ℕ, G (c + t) := by
      have h1 : c + ω = ⨆ t : ℕ, (c + (t : O)) := by
        rw [← (isNormal_add_right c).map_iSup Ordinal.bddAbove_of_small,
          Ordinal.iSup_natCast]
      rw [h1, nG.map_iSup Ordinal.bddAbove_of_small]
    rw [hsup] at hz
    exact Ordinal.lt_iSup_iff.mp hz

/-- `CompositeInput (xTwin ...)` implies `CompositeInput (gTwin ...)` and hence `gBase`/`gSeq`. -/
theorem xTwin_implies_gTwin {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    {m k h : ℕ} (hc : CompositeInput (xTwin p q m k h)) :
    CompositeInput (gTwin p q m k) ∧ CompositeInput (stem ++ gBase p m k) ∧
      ∀ t, CompositeInput (gSeq p q m k t) := by
  obtain ⟨n, hr⟩ := (xTwin_composite_iff lp lq m k h).mp hc
  have hX := xTwin_block lp lq m k h
  have hpre : gTwin p q m k <+: xTwin p q m k h :=
    gTwin_prefix_xTwin p q m k h (gStep_pos p q (slot (gBase p m k)))
  have hrg : Reaches (family epsStep n) (gTwin p q m k) :=
    hr.trans (reach_pre hX.root hpre
      (by unfold gTwin closingTape; rw [List.length_append, show stem.length = 3 from rfl]; omega))
  exact ⟨.old (Covered.path hrg), gTwin_reaches_sub lp lq hrg⟩

/-- `CompositeInput (iTwin ...)` implies `CompositeInput (gTwin ...)` and hence `gBase`/`gSeq`. -/
theorem iTwin_implies_gTwin {p q r : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (lr : r.lv4.isSome = true) {m k : ℕ} (hc : CompositeInput (iTwin p q r m k)) :
    CompositeInput (gTwin p q m k) ∧ CompositeInput (stem ++ gBase p m k) ∧
      ∀ t, CompositeInput (gSeq p q m k t) := by
  obtain ⟨n, hr⟩ := (iTwin_composite_iff lp lq lr m k).mp hc
  have hI := iTwin_block lp lq lr m k
  have hpre : gTwin p q m k <+: iTwin p q r m k :=
    gTwin_prefix_iTwin p q r m k (gStep_pos p q (slot (gBase p m k)))
  have hrg : Reaches (family epsStep n) (gTwin p q m k) :=
    hr.trans (reach_pre hI.root hpre
      (by unfold gTwin closingTape; rw [List.length_append, show stem.length = 3 from rfl]; omega))
  exact ⟨.old (Covered.path hrg), gTwin_reaches_sub lp lq hrg⟩

/-! ## Section 2: Obstruction #1 — `limBase p m` and Layer-Exit Upper Bound -/

/-- The limit tape realizing `limRank (p.term.rank εF) m = ⨆ k, rB εF a m k`. -/
def limBase (p : Src) (m : ℕ) : Pat :=
  stem ++ closeAt (pb epsStep m)
    (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m)))

/-- The supremum of the reading-base ranks at position rank `a` and level `m`. -/
noncomputable def limRank (a : O) (m : ℕ) : O := ⨆ k : ℕ, rB εF a m k

theorem rB_mono (a : O) (m : ℕ) {j k : ℕ} (h : j ≤ k) : rB εF a m j ≤ rB εF a m k := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    simp only [rB]
    rw [Function.iterate_succ_apply']
    unfold sliding afterAt
    exact (next_spec (level_normal epsilon_jump.normal epsilon_jump.eps a _) _).1.1.le

theorem limRank_eq_pow (a : O) (m : ℕ) :
    (⨆ k : ℕ, rB εF a m (2 ^ (k + 1))) = limRank a m := by
  apply le_antisymm
  · exact ciSup_le fun k => le_ciSup Ordinal.bddAbove_of_small (2 ^ (k + 1))
  · exact ciSup_le fun k =>
      (rB_mono a m (Nat.le_trans (Nat.le_succ k) (Nat.lt_two_pow_self (n := k + 1)).le)).trans
        (le_ciSup Ordinal.bddAbove_of_small k)

theorem limBase_block {p : Src} (lp : p.lv4.isSome = true) (m : ℕ) :
    Block (closeAt (pb epsStep m)
      (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))))
      (limRank (p.term.rank εF) m) := by
  obtain ⟨hV, _⟩ := src_base lp
  have h := Block.close
    (hV.position.read epsilon_jump (pb_block epsilon_jump m) (zr_eps epsilon_jump (m + 1))
      (pb_len epsStep m))
    ((hV.position.toFrames.reader epsilon_jump.toSegment).pos (slot_gt (pb_len epsStep m)))
    (fun k => hV.position.copies epsilon_jump (pb_block epsilon_jump m)
      (zr_eps epsilon_jump (m + 1)) (pb_len epsStep m) (2 ^ (k + 1)))
  change Block _ (⨆ k : ℕ, rB εF (p.term.rank εF) m (2 ^ (k + 1))) at h
  rwa [limRank_eq_pow] at h

/-- `InPlace V X` implies `Reaches (stem ++ V) (stem ++ X)`. -/
theorem inPlace_reaches {V X : Pat} (d : InPlace V X) :
    ∀ {b : O}, Block V b → Reaches (stem ++ V) (stem ++ X) := by
  induction d with
  | refl _ => intro _ _; exact Reaches.refl _
  | @pre V W X pw _ ih =>
    intro _ k
    obtain ⟨Y, rfl⟩ := pw
    have r1 := reach_pre k.root ((List.prefix_append_right_inj stem).mpr (List.prefix_append W Y))
      (by rw [List.length_append, show stem.length = 3 from rfl]; omega)
    have rw := k.root.reached r1
    obtain ⟨c, rc⟩ := rw.ranked
    exact r1.trans (ih ⟨(Linked.cat.mp k.linked).1, rw, rc⟩)
  | @upper D W X t hi e _ ih =>
    intro _ k
    obtain ⟨_, s0, lk⟩ := lay_m (pivot := 0) (pb_block epsilon_jump 0) k hi e
    have r1 : Reaches (stem ++ (D ++ [t])) (stem ++ W) := Reaches.call ⟨0, s0⟩
    have rw := k.root.reached r1
    obtain ⟨c, rc⟩ := rw.ranked
    exact r1.trans (ih ⟨lk, rw, rc⟩)
  | @node D W X p m lo fit e _ ih =>
    intro _ k
    obtain ⟨_, kD, _⟩ := k.prefix
    obtain ⟨_, s0, lk⟩ := lay_e (pivot := 0) (pb_block epsilon_jump 0)
      kD.root.valid kD.linked lo fit e
    have r1 : Reaches (stem ++ (D ++ [nodeRow p (slot D)])) (stem ++ W) := Reaches.call ⟨m, s0⟩
    have rw := k.root.reached r1
    obtain ⟨c, rc⟩ := rw.ranked
    exact r1.trans (ih ⟨lk, rw, rc⟩)

/-- `limBase p m` is in place in `pb epsStep (m + 1)` whenever `p.lv4 = some mp` with `mp ≤ m`. -/
theorem limBase_inplace {p : Src} {mp m : ℕ} (hp : p.lv4 = some mp) (hm : mp ≤ m) :
    InPlace (pb epsStep (m + 1))
      (closeAt (pb epsStep m)
        (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m)))) := by
  have lp : p.lv4.isSome = true := by simp [hp]
  obtain ⟨hV, _, _, dV, _⟩ := Src.spec4 epsilon_jump p mp hp
  rw [pb_succ epsilon_jump]
  refine frames_inplace epsilon_jump (pb_block epsilon_jump m) (zr_eps epsilon_jump (m + 1))
    (pb_len epsStep m) hV (pb_keep epsilon_jump hm dV) ?_
  refine .pre ((List.prefix_append_right_inj _).mpr
    (extend_prefix (atBlock (Src.im4 epsStep p)) epsStep (Src.im4 epsStep p) (slot (pb epsStep m)))) ?_
  rw [extend_eq, cap_eq]
  exact .refl _

theorem limBase_composite {p : Src} {mp m : ℕ} (hp : p.lv4 = some mp) (hm : mp ≤ m) :
    CompositeInput (limBase p m) :=
  .old (Covered.path (reached_of_inplace epsilon_jump (m + 1) (limBase_inplace hp hm)))

/-- `limRank a m ≤ zr εF (m + 2)` whenever `p.lv4 = some mp` and `mp ≤ m`. -/
theorem limRank_le_zr {p : Src} {mp m : ℕ} (hp : p.lv4 = some mp) (hm : mp ≤ m) :
    limRank (p.term.rank εF) m ≤ zr εF (m + 2) := by
  have lp : p.lv4.isSome = true := by simp [hp]
  have hr := inPlace_reaches (limBase_inplace hp hm) (pb_block epsilon_jump (m + 1))
  obtain ⟨xs, hw⟩ := reach_walk hr
  obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk (pb_block epsilon_jump (m + 1)).rank hw
  have hreq := hasRankRaw_unique hrx (limBase_block lp m).rank
  exact hreq ▸ hxle

/-- Length-preserving / strictly-decreasing frozen-prefix lemma for `walk rawStep`. -/
theorem frozen_len {N B Q : Pat} {xs : List ℕ}
    (hN : Root N) (hB : B <+: N) (hw : walk rawStep N xs = some Q) :
    B <+: Q ∨ ∃ ys, ys.length ≤ xs.length ∧ (B ≠ N → ys.length < xs.length) ∧
      walk rawStep B ys = some Q := by
  induction xs generalizing N with
  | nil =>
    simp only [walk] at hw
    cases hw
    exact Or.inl hB
  | cons x xs ih =>
    simp only [walk] at hw
    cases hs : rawStep N x with
    | none => simp [hs] at hw
    | some N' =>
      simp only [hs] at hw
      by_cases hEq : B = N
      · subst hEq
        exact Or.inr ⟨x :: xs, le_rfl, fun h => (h rfl).elim, by simp [walk, hs, hw]⟩
      · have hlt : B.length < N.length := by
          rcases Nat.lt_or_ge B.length N.length with h | h
          · exact h
          · exact (hEq (hB.eq_of_length_le h)).elim
        have hBdrop : B <+: N.dropLast :=
          List.prefix_of_prefix_length_le hB (List.dropLast_prefix N)
            (by rw [List.length_dropLast]; omega)
        have hdrop : N.dropLast <+: N' :=
          RawStablePrefixAccess.stable_step_prefix hN.valid hN.stable ⟨x, hs⟩
        rcases ih (hN.child hs) (hBdrop.trans hdrop) hw with hpre | ⟨ys, hle, _, hwy⟩
        · exact Or.inl hpre
        · exact Or.inr ⟨ys, by simp; omega, fun _ => by simp; omega, hwy⟩

theorem seq_zero (U V : Pat) : Product.sequence U V 0 = U := by
  simp [Product.sequence, RawTransientClosure.copies]

theorem sh_zero_eq_id (c : ℕ) : sh c 0 = id := by
  funext x; unfold sh id; split_ifs <;> omega

theorem seq_one (U V : Pat) : Product.sequence U V 1 = U ++ V := by
  have hmap : mapRow (sh (slot U) 0) = id := by
    funext ⟨r, s⟩; simp [mapRow, sh_zero_eq_id]
  simp [Product.sequence, RawTransientClosure.copies, hmap]

/-- Every `Src.im4 T p` begins with `factorRows`. -/
theorem src_im4_factorRows (T : ℕ → Pat) (p : Src) : factorRows <+: Src.im4 T p := by
  cases p with
  | seed => exact List.prefix_refl _
  | mv p q =>
    simp only [Src.im4, img, seqB, pb]
    have h1 : factorRows <+: Product.sequence factorRows (movePosition T (slot factorRows))
        ((p.lv4.getD 0) + 1) := by
      rw [← seq_zero factorRows (movePosition T (slot factorRows))]
      exact sequence_mono (Nat.zero_le _)
    have h2 := sequence_mono
      (U := Product.sequence factorRows (movePosition T (slot factorRows)) ((p.lv4.getD 0) + 1))
      (V := Product.withReader (atBlock (Src.im4 T p)) T
        (slot (Product.sequence factorRows (movePosition T (slot factorRows)) ((p.lv4.getD 0) + 1))))
      (Nat.zero_le (Src.ht4 (Src.mv p q)))
    rw [seq_zero] at h2
    exact (h1.trans h2).trans (List.prefix_append _ _)

theorem factorRows_head : factorRows.head? = some (nodeRow 3 4) := rfl

/-- Position layer parameters over `pb epsStep m`. -/
def posPivot (m : ℕ) : ℕ :=
  slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))) - 3

def posA (m : ℕ) : Pat :=
  pb epsStep m ++ Product.attach (atBlock []) epsStep (slot (pb epsStep m))

theorem posPivot_pos (m : ℕ) : 0 < posPivot m := by
  unfold posPivot
  rw [slot_eq, List.length_append]
  have h := pb_len epsStep m
  omega

theorem posPivot_lt_posA (m : ℕ) : posPivot m < (posA m).length := by
  unfold posPivot posA
  have hlen : (pb epsStep m ++ Product.attach (atBlock []) epsStep (slot (pb epsStep m))).length =
      (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))).length + 2 := by
    rw [atBlock, extend_open, List.length_append]
    simp [Product.placed, arityPair, relabel]
  rw [slot_eq, hlen]
  omega

theorem posA_block (m : ℕ) : Block (posA m) (nextOf (firstLevel εF 1) (zr εF (m + 1))) :=
  (unit.position.atOne epsilon_jump).step (pb_block epsilon_jump m)
    (zr_eps epsilon_jump (m + 1)) (pb_len epsStep m)

theorem jump_mem_range {pivot d x : ℕ} (hpd : pivot ≤ d) :
    jump pivot d x < 3 ∨ jump pivot d x = 3 + pivot ∨ 4 + d ≤ jump pivot d x := by
  unfold jump
  by_cases hx3 : x = 3
  · rw [if_pos hx3, Nat.min_eq_left hpd]
    exact Or.inr (Or.inl rfl)
  · rw [if_neg hx3]
    unfold sh
    split_ifs with h4
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by omega))

theorem jump_injective {pivot d : ℕ} (hp : 0 < pivot) (hpd : pivot ≤ d) :
    Function.Injective (jump pivot d) := by
  intro x y h
  unfold jump at h
  by_cases hx : x = 3 <;> by_cases hy : y = 3
  · omega
  · rw [if_pos hx, if_neg hy, Nat.min_eq_left hpd] at h
    unfold sh at h; split_ifs at h <;> omega
  · rw [if_neg hx, if_pos hy, Nat.min_eq_left hpd] at h
    unfold sh at h; split_ifs at h <;> omega
  · rw [if_neg hx, if_neg hy] at h
    unfold sh at h; split_ifs at h <;> omega

theorem relabel_entry_not_in_band {pivot d : ℕ} (hpd : pivot ≤ d)
    {D : Pat} {r : Row × ℕ} (hr : r ∈ relabel pivot d D) {x : ℕ} (hx : x ∈ r.1) :
    ¬ (3 ≤ x ∧ x < 3 + pivot) := by
  obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  rcases jump_mem_range (x := y) hpd with h | h | h <;> omega

theorem mapRow_injective {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (mapRow f) := by
  intro ⟨r1, s1⟩ ⟨r2, s2⟩ h
  simp only [mapRow, Prod.mk.injEq] at h
  exact Prod.ext (List.map_injective_iff.mpr hf h.1) h.2

/-- If `lay (posPivot m) (posA m) V <+: twin` and the entry right after it contains a value in
`[3, 3 + posPivot m)`, then every `lay (posPivot m) (posA m) D <+: twin` satisfies `D <+: V`
and `lay (posPivot m) (posA m) D ≠ twin`. -/
theorem lay_prefix_sub {m : ℕ} {V D twin : Pat}
    (hV : lay (posPivot m) (posA m) V <+: twin)
    (hnext : ∃ r, twin[(lay (posPivot m) (posA m) V).length]? = some r ∧
      ∃ x ∈ r.1, 3 ≤ x ∧ x < 3 + posPivot m)
    (hD : lay (posPivot m) (posA m) D <+: twin) :
    D <+: V ∧ lay (posPivot m) (posA m) D ≠ twin := by
  have hp := posPivot_pos m
  have hpd := (posPivot_lt_posA m).le
  obtain ⟨r, hr_at, x, hx_mem, hx_lo, hx_hi⟩ := hnext
  have hlen_le : D.length ≤ V.length := by
    by_contra hgt
    push Not at hgt
    have hidx : (lay (posPivot m) (posA m) V).length < (lay (posPivot m) (posA m) D).length := by
      simp [lay_len]; omega
    have hget : twin[(lay (posPivot m) (posA m) V).length]? =
        (lay (posPivot m) (posA m) D)[(lay (posPivot m) (posA m) V).length]? := by
      obtain ⟨t, rfl⟩ := hD
      rw [List.getElem?_append_left hidx]
    rw [hr_at] at hget
    have hr_in : r ∈ relabel (posPivot m) (posA m).length D := by
      have hge : (stem ++ posA m).length ≤ (lay (posPivot m) (posA m) V).length := by
        rw [lay_len, List.length_append, show stem.length = 3 from rfl]; omega
      unfold lay at hget hge
      rw [List.getElem?_append_right hge] at hget
      exact List.mem_of_getElem? hget.symm
    exact relabel_entry_not_in_band hpd hr_in hx_mem ⟨hx_lo, hx_hi⟩
  have hlay_pre : lay (posPivot m) (posA m) D <+: lay (posPivot m) (posA m) V :=
    List.prefix_of_prefix_length_le hD hV (by simp [lay_len]; omega)
  have hrel_pre : relabel (posPivot m) (posA m).length D <+:
      relabel (posPivot m) (posA m).length V :=
    (List.prefix_append_right_inj (stem ++ posA m)).mp hlay_pre
  have hDV : D <+: V := by
    obtain ⟨t, ht⟩ := hrel_pre
    have htake : D = V.take D.length := by
      apply List.map_injective_iff.mpr (mapRow_injective (jump_injective hp hpd))
      rw [List.map_take]
      change relabel (posPivot m) (posA m).length D =
        (relabel (posPivot m) (posA m).length V).take D.length
      rw [← ht, List.take_left' (by simp [relabel])]
    rw [htake]
    exact List.take_prefix _ _
  have hne : lay (posPivot m) (posA m) D ≠ twin := by
    intro heq
    have hlt : (lay (posPivot m) (posA m) V).length < twin.length :=
      (List.getElem?_eq_some_iff.mp hr_at).1
    rw [← heq] at hlt
    simp [lay_len] at hlt
    omega
  exact ⟨hDV, hne⟩

/-- `gTwin p q m k` begins with `lay (posPivot m) (posA m) (Src.im4 epsStep p)` and its very next
entry contains a value in `[3, 3 + posPivot m)`. -/
theorem gTwin_lay_prefix (p q : Src) (m k : ℕ) :
    lay (posPivot m) (posA m) (Src.im4 epsStep p) <+: gTwin p q m k ∧
    ∃ r, (gTwin p q m k)[(lay (posPivot m) (posA m) (Src.im4 epsStep p)).length]? = some r ∧
      ∃ x ∈ r.1, 3 ≤ x ∧ x < 3 + posPivot m := by
  have hp := posPivot_pos m
  have hpos_eq : lay (posPivot m) (posA m) (Src.im4 epsStep p) =
      stem ++ (pb epsStep m ++ Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))) :=
    (pos_lay epsStep (pb epsStep m) (Src.im4 epsStep p)).symm
  cases k with
  | zero =>
    have hpre_inscribe : stem ++ (pb epsStep m ++ gStep p q (slot (pb epsStep m))) <+: gTwin p q m 0 := by
      unfold gTwin closingTape closeAt gBase seqB
      rw [seq_zero]
      rw [← List.append_assoc stem]
      exact List.prefix_append _ _
    have hcoef : stem ++ (pb epsStep m ++ gStep p q (slot (pb epsStep m))) =
        lay (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))) - 3)
          (pb epsStep m ++ Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m)))
          (Src.im4 epsStep q) := by
      unfold gStep
      exact coef_lay (atBlock (Src.im4 epsStep p)) epsStep (pb epsStep m) (Src.im4 epsStep q)
    have hlay_pre : lay (posPivot m) (posA m) (Src.im4 epsStep p) <+: gTwin p q m 0 := by
      rw [hpos_eq]
      have h1 : stem ++ (pb epsStep m ++ Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))) <+:
          stem ++ (pb epsStep m ++ gStep p q (slot (pb epsStep m))) := by
        rw [hcoef]; exact List.prefix_append _ _
      exact h1.trans hpre_inscribe
    refine ⟨hlay_pre, ?_⟩
    obtain ⟨tail, htail⟩ := src_im4_factorRows epsStep q
    have hq_cons : Src.im4 epsStep q = nodeRow 3 4 :: (factorRows.tail ++ tail) := by
      rw [← htail]; rfl
    set pw := slot (pb epsStep m ++ epsStep (slot (pb epsStep m))) - 3
    set bw := (pb epsStep m ++ Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))).length
    have hpw_lt_pos : pw < posPivot m := by
      have hpair_pos : 0 < (pairAt (slot (pb epsStep m))
          (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)).length :=
        pair_frame.pos _ _
      show slot (pb epsStep m ++ epsStep (slot (pb epsStep m))) - 3 <
        slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))) - 3
      simp only [slot_eq, List.length_append, Product.attach] at hpair_pos ⊢
      omega
    have hpw_le_bw : pw ≤ bw := by
      have h1 : posPivot m < (posA m).length := posPivot_lt_posA m
      have h2 : (posA m).length ≤ bw := by
        unfold posA bw
        rw [atBlock, atBlock, extend_open, extend_open]
        simp [Product.placed, relabel]
      omega
    refine ⟨mapRow (jump pw bw) (nodeRow 3 4), ?_, 3 + pw, ?_, by omega, by omega⟩
    · obtain ⟨rest, hrest⟩ := hpre_inscribe
      rw [← hrest, hcoef, hpos_eq]
      unfold lay
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_append_left (by simp [relabel, hq_cons])]
      simp [relabel, hq_cons, bw]
    · simp only [mapRow, nodeRow, List.mem_map]
      refine ⟨3, by simp, ?_⟩
      simp [jump, Nat.min_eq_left hpw_le_bw]
  | succ k =>
    have hseq1 : Product.sequence (pb epsStep m)
        (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))) 1 <+:
        gBase p m (k + 1) :=
      sequence_mono (Nat.succ_le_succ (Nat.zero_le k))
    have hbase_pre : stem ++ gBase p m (k + 1) <+: gTwin p q m (k + 1) := by
      unfold gTwin closingTape closeAt
      rw [← List.append_assoc, ← List.append_assoc]
      exact (List.prefix_append _ _).trans (List.prefix_append _ _)
    have hwr_pre : stem ++ (pb epsStep m ++
        Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))) <+:
        gTwin p q m (k + 1) := by
      have h1 : stem ++ Product.sequence (pb epsStep m)
          (Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))) 1 <+:
          stem ++ gBase p m (k + 1) :=
        (List.prefix_append_right_inj stem).mpr hseq1
      rw [seq_one] at h1
      exact h1.trans hbase_pre
    have hwr_eq : stem ++ (pb epsStep m ++
        Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))) =
        lay (posPivot m) (posA m) (Src.im4 epsStep p) ++
          [readAt (slot (pb epsStep m)) (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)
            (slot (pb epsStep m) + (Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))).length)] := by
      rw [hpos_eq]
      unfold Product.withReader
      simp only [List.append_assoc]
    have hlay_pre : lay (posPivot m) (posA m) (Src.im4 epsStep p) <+: gTwin p q m (k + 1) := by
      rw [hwr_eq] at hwr_pre
      exact (List.prefix_append _ _).trans hwr_pre
    refine ⟨hlay_pre, ?_⟩
    obtain ⟨rest, hrest⟩ := hwr_pre
    rw [← hrest, hwr_eq, List.append_assoc]
    refine ⟨readAt (slot (pb epsStep m)) (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)
      (slot (pb epsStep m) + (Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))).length),
      ?_, 3, by simp [readAt], le_rfl, by omega⟩
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

/-- `stem ++ pb epsStep (m + 1)` is never a prefix of any tape extending `gTwin p q m k`. -/
theorem not_pb_succ_prefix {p q : Src} {m k : ℕ} {twin : Pat}
    (hpre : gTwin p q m k <+: twin) :
    ¬ (stem ++ pb epsStep (m + 1) <+: twin) := by
  intro hpb
  have hlay : lay (posPivot m) (posA m) (Src.im4 epsStep p) <+: twin :=
    (gTwin_lay_prefix p q m k).1.trans hpre
  have hpb_eq : stem ++ pb epsStep (m + 1) =
      (stem ++ posA m) ++
        [readAt (slot (pb epsStep m))
          (slot (pb epsStep m) + (Product.attach pairAt epsStep (slot (pb epsStep m))).length)
          (slot (pb epsStep m) + (Product.attach (atBlock []) epsStep (slot (pb epsStep m))).length)] := by
    rw [pb_succ epsilon_jump]
    unfold movePosition posA
    simp only [List.append_assoc]
  have h1 : twin[(stem ++ posA m).length]? =
      some (readAt (slot (pb epsStep m))
        (slot (pb epsStep m) + (Product.attach pairAt epsStep (slot (pb epsStep m))).length)
        (slot (pb epsStep m) + (Product.attach (atBlock []) epsStep (slot (pb epsStep m))).length)) := by
    obtain ⟨rest, hrest⟩ := hpb
    rw [← hrest, hpb_eq, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  obtain ⟨tail, htail⟩ := src_im4_factorRows epsStep p
  have hp_cons : Src.im4 epsStep p = nodeRow 3 4 :: (factorRows.tail ++ tail) := by
    rw [← htail]; rfl
  have h2 : twin[(stem ++ posA m).length]? =
      some (mapRow (jump (posPivot m) (posA m).length) (nodeRow 3 4)) := by
    obtain ⟨rest, hrest⟩ := hlay
    rw [← hrest]
    unfold lay
    rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_append_left (by simp [relabel, hp_cons])]
    simp [relabel, hp_cons]
  rw [h1] at h2
  have heq := Option.some.inj h2
  have hmem : 3 ∈ (mapRow (jump (posPivot m) (posA m).length) (nodeRow 3 4)).1 := by
    rw [← heq]; simp [readAt]
  have hrin : mapRow (jump (posPivot m) (posA m).length) (nodeRow 3 4) ∈
      relabel (posPivot m) (posA m).length (Src.im4 epsStep p) := by
    simp [relabel, hp_cons]
  exact relabel_entry_not_in_band (posPivot_lt_posA m).le hrin hmem ⟨le_rfl, by
    have := posPivot_pos m; omega⟩

/-- `family epsStep 0` is never a prefix of any tape extending `gTwin p q m k`. -/
theorem not_family0_prefix {p q : Src} {m k : ℕ} {twin : Pat}
    (hpre : gTwin p q m k <+: twin) :
    ¬ (family epsStep 0 <+: twin) := by
  intro hf0
  have hf0_eq : family epsStep 0 =
      (stem ++ pb epsStep 0) ++ [nodeRow (slot factorRows) (slot (pb epsStep 0))] := by
    have eq : family epsStep 0 = stem ++ closeAt factorRows (movePosition epsStep (slot factorRows)) := by
      rw [← cap_eq]; rfl
    rw [eq]
    unfold closeAt pb
    rw [seq_one]
    simp [List.append_assoc]
  have h1 : twin[(stem ++ pb epsStep 0).length]? =
      some (nodeRow (slot factorRows) (slot (pb epsStep 0))) := by
    obtain ⟨rest, hrest⟩ := hf0
    rw [← hrest, hf0_eq, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hstub : (stem ++ pb epsStep 0) ++ [stub (slot (pb epsStep 0))] <+: twin := by
    cases m with
    | zero =>
      have hlay := (gTwin_lay_prefix p q 0 k).1.trans hpre
      have hA : stem ++ posA 0 <+: twin := (List.prefix_append _ _).trans hlay
      have hA_eq : stem ++ posA 0 =
          ((stem ++ pb epsStep 0) ++ [stub (slot (pb epsStep 0))]) ++
            ([nodeRow (slot (pb epsStep 0)) (slot (pb epsStep 0) + 1)] ++
              atBlock [] (slot (pb epsStep 0)) (slot (pb epsStep 0) + (epsStep (slot (pb epsStep 0))).length)) := by
        unfold posA Product.attach epsStep
        simp [List.append_assoc]
      rw [hA_eq] at hA
      exact (List.prefix_append _ _).trans hA
    | succ m =>
      have hpb1 : stem ++ pb epsStep 1 <+: twin := by
        have hm1 : pb epsStep 1 <+: pb epsStep (m + 1) := by
          unfold pb
          exact sequence_mono (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m)))
        have hpb_m : stem ++ pb epsStep (m + 1) <+: twin := by
          have hlay := (gTwin_lay_prefix p q (m + 1) k).1.trans hpre
          have hA : stem ++ posA (m + 1) <+: twin := (List.prefix_append _ _).trans hlay
          unfold posA at hA
          rw [← List.append_assoc] at hA
          exact (List.prefix_append _ _).trans hA
        exact ((List.prefix_append_right_inj stem).mpr hm1).trans hpb_m
      have hpb1_eq : stem ++ pb epsStep 1 =
          ((stem ++ pb epsStep 0) ++ [stub (slot (pb epsStep 0))]) ++
            ([nodeRow (slot (pb epsStep 0)) (slot (pb epsStep 0) + 1)] ++
              atBlock [] (slot (pb epsStep 0)) (slot (pb epsStep 0) + (epsStep (slot (pb epsStep 0))).length) ++
              [readAt (slot (pb epsStep 0))
                (slot (pb epsStep 0) + (Product.attach pairAt epsStep (slot (pb epsStep 0))).length)
                (slot (pb epsStep 0) + (Product.attach (atBlock []) epsStep (slot (pb epsStep 0))).length)]) := by
        rw [pb_succ epsilon_jump]
        unfold movePosition Product.attach epsStep
        simp [List.append_assoc]
      rw [hpb1_eq] at hpb1
      exact (List.prefix_append _ _).trans hpb1
  have h2 : twin[(stem ++ pb epsStep 0).length]? = some (stub (slot (pb epsStep 0))) := by
    obtain ⟨rest, hrest⟩ := hstub
    rw [← hrest, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  rw [h1] at h2
  have heq := Option.some.inj h2
  have hstep := congrArg Prod.snd heq
  have hsf : slot factorRows ≠ 0 := by rw [slot_eq]; omega
  simp [nodeRow, hsf, stub] at hstep

/-- `stem ++ closeAt (pb epsStep m) (Product.withReader (atBlock D') epsStep (slot (pb epsStep m)))`
is never a prefix of any tape extending `gTwin p q m k`. -/
theorem not_close_prefix {p q : Src} {m k : ℕ} {twin : Pat}
    (hpre : gTwin p q m k <+: twin) (D' : Pat) :
    ¬ (stem ++ closeAt (pb epsStep m)
      (Product.withReader (atBlock D') epsStep (slot (pb epsStep m))) <+: twin) := by
  intro hC
  have hlay_V := (gTwin_lay_prefix p q m k).1.trans hpre
  have hnext_V : ∃ r, twin[(lay (posPivot m) (posA m) (Src.im4 epsStep p)).length]? = some r ∧
      ∃ x ∈ r.1, 3 ≤ x ∧ x < 3 + posPivot m := by
    obtain ⟨r, hr, hband⟩ := (gTwin_lay_prefix p q m k).2
    obtain ⟨rest, rfl⟩ := hpre
    have hlt := (List.getElem?_eq_some_iff.mp hr).1
    exact ⟨r, by rw [List.getElem?_append_left hlt, hr], hband⟩
  have hC_eq : stem ++ closeAt (pb epsStep m)
      (Product.withReader (atBlock D') epsStep (slot (pb epsStep m))) =
      lay (posPivot m) (posA m) D' ++
        [readAt (slot (pb epsStep m)) (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)
          (slot (pb epsStep m) + (Product.attach (atBlock D') epsStep (slot (pb epsStep m))).length),
         nodeRow (slot (pb epsStep m))
          (slot (pb epsStep m ++ Product.withReader (atBlock D') epsStep (slot (pb epsStep m))))] := by
    unfold closeAt Product.withReader
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      List.append_assoc stem (pb epsStep m), pos_lay]
    simp only [List.append_assoc, List.singleton_append]
    rfl
  have hlay_D' : lay (posPivot m) (posA m) D' <+: twin := by
    rw [hC_eq] at hC
    exact (List.prefix_append _ _).trans hC
  have hD'V : D' <+: Src.im4 epsStep p := (lay_prefix_sub hlay_V hnext_V hlay_D').1
  rcases Nat.lt_or_eq_of_le hD'V.length_le with hlt | heq_len
  · -- `D'` is a proper prefix of `V`: `C` has `readAt` (`3 ∈ r.1`) where `lay V` has `relabel` (`3 ∉ r.1`).
    have h1 : twin[(lay (posPivot m) (posA m) D').length]? =
        some (readAt (slot (pb epsStep m))
          (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)
          (slot (pb epsStep m) + (Product.attach (atBlock D') epsStep (slot (pb epsStep m))).length)) := by
      obtain ⟨rest, hrest⟩ := hC
      rw [← hrest, hC_eq, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have hidx : (lay (posPivot m) (posA m) D').length <
        (lay (posPivot m) (posA m) (Src.im4 epsStep p)).length := by
      simp [lay_len]; omega
    have h2 : twin[(lay (posPivot m) (posA m) D').length]? =
        (lay (posPivot m) (posA m) (Src.im4 epsStep p))[(lay (posPivot m) (posA m) D').length]? := by
      obtain ⟨rest, hrest⟩ := hlay_V
      rw [← hrest, List.getElem?_append_left hidx]
    rw [h1] at h2
    have hr_in : readAt (slot (pb epsStep m))
        (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)
        (slot (pb epsStep m) + (Product.attach (atBlock D') epsStep (slot (pb epsStep m))).length) ∈
        relabel (posPivot m) (posA m).length (Src.im4 epsStep p) := by
      have hge : (stem ++ posA m).length ≤ (lay (posPivot m) (posA m) D').length := by
        rw [lay_len, List.length_append, show stem.length = 3 from rfl]; omega
      unfold lay at h2 hge
      rw [List.getElem?_append_right hge] at h2
      exact List.mem_of_getElem? h2.symm
    exact relabel_entry_not_in_band (posPivot_lt_posA m).le hr_in (by simp [readAt])
      ⟨le_rfl, by have := posPivot_pos m; omega⟩
  · -- `D' = V`.
    have hD'eq : D' = Src.im4 epsStep p := hD'V.eq_of_length heq_len
    subst hD'eq
    cases k with
    | zero =>
      -- At index `(lay pivot A V).length`, `C` has `readAt` (`3 ∈ r.1`), while `gTwin p q m 0` has `relabel pw bw (nodeRow 3 4)` (`3 ∉ r.1`).
      have h1 : twin[(lay (posPivot m) (posA m) (Src.im4 epsStep p)).length]? =
          some (readAt (slot (pb epsStep m))
            (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)
            (slot (pb epsStep m) + (Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))).length)) := by
        obtain ⟨rest, hrest⟩ := hC
        rw [← hrest, hC_eq, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      have hpre_inscribe : stem ++ (pb epsStep m ++ gStep p q (slot (pb epsStep m))) <+: twin := by
        have h0 : stem ++ (pb epsStep m ++ gStep p q (slot (pb epsStep m))) <+: gTwin p q m 0 := by
          unfold gTwin closingTape closeAt gBase seqB
          rw [seq_zero, ← List.append_assoc stem]
          exact List.prefix_append _ _
        exact h0.trans hpre
      have hcoef : stem ++ (pb epsStep m ++ gStep p q (slot (pb epsStep m))) =
          lay (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))) - 3)
            (pb epsStep m ++ Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m)))
            (Src.im4 epsStep q) := by
        unfold gStep
        exact coef_lay (atBlock (Src.im4 epsStep p)) epsStep (pb epsStep m) (Src.im4 epsStep q)
      have hpos_eq : lay (posPivot m) (posA m) (Src.im4 epsStep p) =
          stem ++ (pb epsStep m ++ Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))) :=
        (pos_lay epsStep (pb epsStep m) (Src.im4 epsStep p)).symm
      obtain ⟨tail, htail⟩ := src_im4_factorRows epsStep q
      have hq_cons : Src.im4 epsStep q = nodeRow 3 4 :: (factorRows.tail ++ tail) := by
        rw [← htail]; rfl
      set pw := slot (pb epsStep m ++ epsStep (slot (pb epsStep m))) - 3
      set bw := (pb epsStep m ++ Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))).length
      have hpw_pos : 0 < pw := by
        unfold pw; rw [slot_eq, List.length_append]; have := pb_len epsStep m; omega
      have hpw_le_bw : pw ≤ bw := by
        have hlt_pos : pw < posPivot m := by
          have hpair_pos : 0 < (pairAt (slot (pb epsStep m))
              (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)).length :=
            pair_frame.pos _ _
          show slot (pb epsStep m ++ epsStep (slot (pb epsStep m))) - 3 <
            slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))) - 3
          simp only [slot_eq, List.length_append, Product.attach] at hpair_pos ⊢
          omega
        have h1 : posPivot m < (posA m).length := posPivot_lt_posA m
        have h2 : (posA m).length ≤ bw := by
          unfold posA bw
          rw [atBlock, atBlock, extend_open, extend_open]
          simp [Product.placed, relabel]
        omega
      have h2 : twin[(lay (posPivot m) (posA m) (Src.im4 epsStep p)).length]? =
          some (mapRow (jump pw bw) (nodeRow 3 4)) := by
        obtain ⟨rest, hrest⟩ := hpre_inscribe
        rw [← hrest, hcoef, hpos_eq]
        unfold lay
        rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_append_left (by simp [relabel, hq_cons])]
        simp [relabel, hq_cons, bw]
      rw [h1] at h2
      have heq := Option.some.inj h2
      have hmem : 3 ∈ (mapRow (jump pw bw) (nodeRow 3 4)).1 := by rw [← heq]; simp [readAt]
      have hrin : mapRow (jump pw bw) (nodeRow 3 4) ∈ relabel pw bw (Src.im4 epsStep q) := by
        simp [relabel, hq_cons]
      exact relabel_entry_not_in_band hpw_le_bw hrin hmem ⟨le_rfl, by omega⟩
    | succ k =>
      -- At index `(stem ++ pb epsStep m ++ withReader ...).length`, `C` has `nodeRow` (`.2 = 3`),
      -- while `gTwin p q m (k + 1)` has `stub _` (or `liftAt _ _ (stub _)`), whose `.2 = 1 ≠ 3`.
      set WR := Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))
      have hC_eq2 : stem ++ closeAt (pb epsStep m) WR =
          (stem ++ (pb epsStep m ++ WR)) ++ [nodeRow (slot (pb epsStep m)) (slot (pb epsStep m ++ WR))] := by
        unfold closeAt
        simp [List.append_assoc]
      have h1 : twin[(stem ++ (pb epsStep m ++ WR)).length]? =
          some (nodeRow (slot (pb epsStep m)) (slot (pb epsStep m ++ WR))) := by
        obtain ⟨rest, hrest⟩ := hC
        rw [← hrest, hC_eq2, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      have h2 : ∃ r, twin[(stem ++ (pb epsStep m ++ WR)).length]? = some r ∧ r.2 = 1 := by
        cases k with
        | zero =>
          -- `k = 0` (`gBase p m 1 = pb epsStep m ++ WR`), next row is `stub (slot (pb epsStep m ++ WR))` from `gStep`.
          have hg1 : stem ++ (pb epsStep m ++ WR) ++
              [stub (slot (pb epsStep m ++ WR))] <+: twin := by
            have h0 : stem ++ (gBase p m 1 ++ gStep p q (slot (gBase p m 1))) <+: gTwin p q m 1 := by
              unfold gTwin closingTape closeAt
              rw [← List.append_assoc stem]
              exact List.prefix_append _ _
            have hgb1 : gBase p m 1 = pb epsStep m ++ WR := by
              unfold gBase seqB; exact seq_one _ _
            rw [hgb1] at h0
            have hgs : ∃ restG, gStep p q (slot (pb epsStep m ++ WR)) =
                stub (slot (pb epsStep m ++ WR)) :: restG :=
              ⟨[nodeRow (slot (pb epsStep m ++ WR)) (slot (pb epsStep m ++ WR) + 1)] ++
                writeAt (atBlock (Src.im4 epsStep p)) (Src.im4 epsStep q)
                  (slot (pb epsStep m ++ WR))
                  (slot (pb epsStep m ++ WR) + (epsStep (slot (pb epsStep m ++ WR))).length), rfl⟩
            obtain ⟨restG, hgs⟩ := hgs
            rw [hgs] at h0
            have h0' : (stem ++ (pb epsStep m ++ WR) ++ [stub (slot (pb epsStep m ++ WR))]) ++ restG <+:
                gTwin p q m 1 := by
              simpa [List.append_assoc] using h0
            exact ((List.prefix_append _ _).trans h0').trans hpre
          obtain ⟨rest, hrest⟩ := hg1
          refine ⟨stub (slot (pb epsStep m ++ WR)), ?_, rfl⟩
          rw [← hrest, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
        | succ k =>
          -- `k + 2 ≥ 2`: `gBase p m (k + 2)` has `Product.sequence (pb epsStep m) WR 2` as prefix,
          -- whose 2nd segment starts with `liftAt (slot (pb epsStep m)) WR.length (stub (slot (pb epsStep m)))`, with `.2 = 1`.
          have hseq2 : Product.sequence (pb epsStep m) WR 2 <+: gBase p m (k + 2) :=
            sequence_mono (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))
          have hbase_pre : stem ++ gBase p m (k + 2) <+: gTwin p q m (k + 2) := by
            unfold gTwin closingTape closeAt
            rw [← List.append_assoc, ← List.append_assoc]
            exact (List.prefix_append _ _).trans (List.prefix_append _ _)
          have h2pre : stem ++ Product.sequence (pb epsStep m) WR 2 <+: twin :=
            (((List.prefix_append_right_inj stem).mpr hseq2).trans hbase_pre).trans hpre
          have hseq2_eq : Product.sequence (pb epsStep m) WR 2 =
              (pb epsStep m ++ WR) ++ liftAt (slot (pb epsStep m)) WR.length WR := by
            have hmap : mapRow (sh (slot (pb epsStep m)) 0) = id := by
              funext ⟨r, s⟩; simp [mapRow, sh_zero_eq_id]
            simp [Product.sequence, RawTransientClosure.copies, liftAt, hmap, List.append_assoc]
          have hWR_cons : ∃ restWR, WR = stub (slot (pb epsStep m)) :: restWR :=
            ⟨[nodeRow (slot (pb epsStep m)) (slot (pb epsStep m) + 1)] ++
              atBlock (Src.im4 epsStep p) (slot (pb epsStep m))
                (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length) ++
              [readAt (slot (pb epsStep m))
                (slot (pb epsStep m) + (epsStep (slot (pb epsStep m))).length)
                (slot (pb epsStep m) + (Product.attach (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep m))).length)],
              by simp [WR, Product.withReader, Product.attach, epsStep]⟩
          obtain ⟨restWR, hWR_eq⟩ := hWR_cons
          obtain ⟨rest, hrest⟩ := h2pre
          refine ⟨mapRow (sh (slot (pb epsStep m)) WR.length) (stub (slot (pb epsStep m))), ?_, rfl⟩
          rw [← hrest, hseq2_eq, ← List.append_assoc stem (pb epsStep m ++ WR),
            List.append_assoc (stem ++ (pb epsStep m ++ WR)),
            List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_append_left (by rw [hWR_eq]; simp [liftAt])]
          rw [hWR_eq]
          simp [liftAt]
      obtain ⟨r, hr, hsnd⟩ := h2
      rw [h1] at hr
      have heq := Option.some.inj hr
      have hstep := congrArg Prod.snd heq
      have hsf : slot (pb epsStep m) ≠ 0 := by rw [slot_eq]; omega
      simp [nodeRow, hsf, hsnd] at hstep

/-- Every `Form.link` row in a `Valid` tape is `nodeRow p (slot D')` with `3 ≤ p < slot D'`. -/
theorem link_eq_nodeRow {D' : Pat} {w : Row} (hwlen : w.length = 3) (hwhigh : High w)
    (hrow : RowAt (slot D') ([0, 1, 2] ++ w, 3)) :
    ∃ p, 3 ≤ p ∧ p < slot D' ∧ ([0, 1, 2] ++ w, 3) = nodeRow p (slot D') := by
  rcases w with _ | ⟨p, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩
  · simp at hwlen
  · simp at hwlen
  · simp at hwlen
  · have hp3 : 3 ≤ p := hwhigh p (by simp)
    have hown : a = slot D' := by simpa [fromEnd] using hrow.own
    have hnext : b = slot D' + 1 := by simpa [fromEnd] using hrow.next
    have hinc := hrow.increasing
    unfold RawOrderedCopy.Increasing at hinc
    simp only [List.cons_append, List.nil_append] at hinc
    have hpa : p < a := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hinc
      exact hinc.2.2.2.1.1
    subst hown; subst hnext
    refine ⟨p, hp3, hpa, ?_⟩
    simp [nodeRow, show p ≠ 0 by omega]
  · simp at hwlen

/-- `limBase_block` generalized to any `Block D' d'`. -/
theorem limBase_block_gen {D' : Pat} {d' : O} (hD' : Block D' d') (m : ℕ) :
    Block (closeAt (pb epsStep m)
      (Product.withReader (atBlock D') epsStep (slot (pb epsStep m))))
      (limRank d' m) := by
  have h := Block.close
    (hD'.position.read epsilon_jump (pb_block epsilon_jump m) (zr_eps epsilon_jump (m + 1))
      (pb_len epsStep m))
    ((hD'.position.toFrames.reader epsilon_jump.toSegment).pos (slot_gt (pb_len epsStep m)))
    (fun k => hD'.position.copies epsilon_jump (pb_block epsilon_jump m)
      (zr_eps epsilon_jump (m + 1)) (pb_len epsStep m) (2 ^ (k + 1)))
  change Block _ (⨆ k : ℕ, rB εF d' m (2 ^ (k + 1))) at h
  rwa [limRank_eq_pow] at h

/-- At an initial node `D' ++ [nodeRow 3 (slot D')]` inside the position layer, EVERY child `i`
has `C := stem ++ closeAt (pb epsStep m) (withReader (atBlock D') epsStep (slot (pb epsStep m)))`
as a prefix. -/
theorem frame_step_any {m : ℕ} {D' : Pat} {d' : O} (hD' : Block D' d') (i : ℕ) :
    ∃ Q, rawStep (lay (posPivot m) (posA m) (D' ++ [nodeRow 3 (slot D')])) i = some Q ∧
      stem ++ closeAt (pb epsStep m)
        (Product.withReader (atBlock D') epsStep (slot (pb epsStep m))) <+: Q := by
  have hb := (hD'.position.atOne epsilon_jump).step (pb_block epsilon_jump m)
    (zr_eps epsilon_jump (m + 1)) (pb_len epsStep m)
  rw [atBlock, extend_open] at hb
  have len : 0 < (Product.placed (arityPair (slot (pb epsStep m))
      (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))))) D'
      (slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))))).length := by
    simp [Product.placed, arityPair]
  have st := close_child hb len i
  have hlay : lay (posPivot m) (posA m) (D' ++ [nodeRow 3 (slot D')]) =
      stem ++ closeAt (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m)))
        (Product.placed (arityPair (slot (pb epsStep m))
          (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))))) D'
          (slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))))) := by
    unfold posPivot posA
    rw [← pos_lay]
    unfold atBlock
    rw [extend_open, placed_first (arityPair (slot (pb epsStep m))
      (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))))) _ _ (by simp [arityPair])]
  rw [← hlay] at st
  refine ⟨_, st, ?_⟩
  have h2 : 2 ≤ 2 ^ (i + 1) := by
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega
  have hseq2 : stem ++ Product.sequence
      (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m)))
      (Product.placed (arityPair (slot (pb epsStep m))
        (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))))) D'
        (slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))))) 2 <+:
      stem ++ Product.sequence
      (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m)))
      (Product.placed (arityPair (slot (pb epsStep m))
        (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))))) D'
        (slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m)))))
      (2 ^ (i + 1)) :=
    (List.prefix_append_right_inj stem).mpr (sequence_mono h2)
  have hiter : Product.sequence
      (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m)))
      (Product.placed (arityPair (slot (pb epsStep m))
        (slot (pb epsStep m ++ epsStep (slot (pb epsStep m))))) D'
        (slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))))) 2 =
      pb epsStep m ++ Product.attach (extendBy D' (atBlock D')) epsStep (slot (pb epsStep m)) :=
    extend_iter pair_frame epsilon_jump.toSegment (pb_len epsStep m) D' 2
  have hpre : closeAt (pb epsStep m) (Product.withReader (atBlock D') epsStep (slot (pb epsStep m))) <+:
      pb epsStep m ++ Product.attach (extendBy D' (atBlock D')) epsStep (slot (pb epsStep m)) := by
    have hp := extend_prefix (atBlock D') epsStep D' (slot (pb epsStep m))
    rw [extend_eq] at hp
    rw [← cap_eq]
    exact (List.prefix_append_right_inj (pb epsStep m)).mpr hp
  have hpre' := (List.prefix_append_right_inj stem).mpr hpre
  rw [← hiter] at hpre'
  exact hpre'.trans hseq2

/-- Core Obstruction #1 induction: any walk from `lay (posPivot m) (posA m) D` to `twin`
(extending `gTwin p q m k`) either drops to `posA m` (`rank ≤ nextOf (firstLevel εF 1) (zr εF (m + 1))`)
or exits at some `D' <+: Src.im4 epsStep p` with `d' ≤ d` and `twin_r ≤ limRank d' m`. -/
theorem layer_exit {p q : Src} (m k : ℕ)
    {twin : Pat} {twin_r : O} (hr_twin : HasRankRaw twin twin_r)
    (hpre_g : gTwin p q m k <+: twin) :
    ∀ (len : ℕ) {D : Pat} {d : O} {ys : List ℕ},
      ys.length ≤ len →
      Block D d →
      Root (lay (posPivot m) (posA m) D) →
      walk rawStep (lay (posPivot m) (posA m) D) ys = some twin →
      twin_r ≤ nextOf (firstLevel εF 1) (zr εF (m + 1)) ∨
        ∃ D' : Pat, ∃ d' : O,
          Block D' d' ∧ D' <+: Src.im4 epsStep p ∧ d' ≤ d ∧ twin_r ≤ limRank d' m := by
  have hlay_V := (gTwin_lay_prefix p q m k).1.trans hpre_g
  have hnext_V : ∃ r, twin[(lay (posPivot m) (posA m) (Src.im4 epsStep p)).length]? = some r ∧
      ∃ x ∈ r.1, 3 ≤ x ∧ x < 3 + posPivot m := by
    obtain ⟨r, hr, hband⟩ := (gTwin_lay_prefix p q m k).2
    obtain ⟨rest, rfl⟩ := hpre_g
    have hlt := (List.getElem?_eq_some_iff.mp hr).1
    exact ⟨r, by rw [List.getElem?_append_left hlt, hr], hband⟩
  intro len
  induction len with
  | zero =>
    intro D d ys hlen _ _ hw
    have hys : ys = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hys
    simp only [walk, Option.some.injEq] at hw
    have hne := (lay_prefix_sub hlay_V hnext_V (show lay (posPivot m) (posA m) D <+: twin by rw [hw])).2
    exact (hne hw).elim
  | succ len ih =>
    intro D d ys hlen hD hroot hw
    cases ys with
    | nil =>
      simp only [walk, Option.some.injEq] at hw
      have hne := (lay_prefix_sub hlay_V hnext_V (show lay (posPivot m) (posA m) D <+: twin by rw [hw])).2
      exact (hne hw).elim
    | cons i ys' =>
      simp only [walk] at hw
      cases hs : rawStep (lay (posPivot m) (posA m) D) i with
      | none => simp [hs] at hw
      | some Q =>
        simp only [hs] at hw
        rcases List.eq_nil_or_concat D with rfl | ⟨D', t, rfl⟩
        · -- `D = []`: `lay (posPivot m) (posA m) [] = stem ++ posA m`.
          have hlay_nil : lay (posPivot m) (posA m) [] = stem ++ posA m := by
            simp [lay, relabel]
          have hw' : walk rawStep (stem ++ posA m) (i :: ys') = some twin := by
            simp [walk, ← hlay_nil, hs, hw]
          obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk (posA_block m).rank hw'
          have hreq := hasRankRaw_unique hrx hr_twin
          exact Or.inl (hreq ▸ hxle)
        · -- `D = D' ++ [t]`.
          rw [List.concat_eq_append] at hD hroot hs
          have hform : Form t := hD.linked t (by simp)
          cases hform with
          | upper hi =>
            obtain ⟨hcD, hcL, hsame⟩ := BOPath.Above.Product.upper_calls (pivot := posPivot m)
              (posA_block m) hD hi
            have hMQ : M (lay (posPivot m) (posA m) (D' ++ [t])) = some Q := by
              have h := hs
              simp only [rawStep, hcL] at h
              split_ifs at h
              exact h
            have hMD_ex : ∃ Q₀, M (stem ++ (D' ++ [t])) = some Q₀ := by
              cases hD.rank with
              | zero hc => rw [hcD] at hc; cases hc
              | del hc => rw [hcD] at hc; cases hc
              | succ hc => rw [hcD] at hc; cases hc
              | trans _ hM _ => exact ⟨_, hM⟩
              | lim _ _ hc _ _ => rw [hcD] at hc; cases hc
            obtain ⟨Q₀, hMD⟩ := hMD_ex
            obtain ⟨W, rfl, hML, hlkW⟩ := hsame Q₀ hMD
            rw [hML] at hMQ
            have hQeq : lay (posPivot m) (posA m) W = Q := Option.some.inj hMQ
            subst hQeq
            have hsD : rawStep (stem ++ (D' ++ [t])) 0 = some (stem ++ W) := by
              simp [rawStep, hcD, hMD]
            have hrootW := hD.root.child hsD
            obtain ⟨w, hrW⟩ := hrootW.ranked
            have hw_le : w ≤ d := by
              obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk hD.rank
                (show walk rawStep (stem ++ (D' ++ [t])) [0] = some (stem ++ W) by
                  simp [walk, hsD])
              exact (hasRankRaw_unique hrx hrW) ▸ hxle
            have hres := ih (show ys'.length ≤ len by simp at hlen; omega)
              ⟨hlkW, hrootW, hrW⟩ (hroot.child hs) hw
            rcases hres with hleft | ⟨D₁, d₁, hD₁, hD₁V, hd₁w, hlim⟩
            · exact Or.inl hleft
            · exact Or.inr ⟨D₁, d₁, hD₁, hD₁V, hd₁w.trans hw_le, hlim⟩
          | @link w hwlen hwhigh =>
            have hrow : RowAt (slot D') ([0, 1, 2] ++ w, 3) := by
              have hvalid := hD.root.valid
              have hlen_lt : (stem ++ D').length < (stem ++ (D' ++ [([0, 1, 2] ++ w, 3)])).length := by
                simp
              have hget := hvalid.rows (stem ++ D').length hlen_lt
              have hslot : (stem ++ D').length + 1 = slot D' := by
                rw [slot_eq, List.length_append, show stem.length = 3 from rfl]; omega
              rw [hslot] at hget
              have hat : (stem ++ (D' ++ [([0, 1, 2] ++ w, 3)]))[(stem ++ D').length] =
                  ([0, 1, 2] ++ w, 3) := by
                have hopt : (stem ++ (D' ++ [([0, 1, 2] ++ w, 3)]))[(stem ++ D').length]? =
                    some ([0, 1, 2] ++ w, 3) := by
                  rw [← List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
                rw [List.getElem?_eq_getElem hlen_lt] at hopt
                exact Option.some.inj hopt
              simpa [hat] using hget
            obtain ⟨p₀, hp3, hp_lt, ht_eq⟩ := link_eq_nodeRow hwlen hwhigh hrow
            rw [ht_eq] at hD hroot hs
            rcases Nat.eq_or_lt_of_le hp3 with rfl | hp4
            · -- Subcase `p₀ = 3`: exit via `frame_step_any` + two applications of `frozen_len`!
              obtain ⟨d', hD', hrD'⟩ := hD.prefix
              have hd'_le : d' ≤ d := by
                obtain ⟨zs, hwz⟩ := reach_walk hrD'
                obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk hD.rank hwz
                exact (hasRankRaw_unique hrx hD'.rank) ▸ hxle
              obtain ⟨Q', hs', hC_pre⟩ := frame_step_any (m := m) hD' i
              rw [hs] at hs'
              have hQeq : Q = Q' := Option.some.inj hs'
              subst hQeq
              have hQroot : Root Q := hroot.child hs
              rcases frozen_len hQroot hC_pre hw with hC_twin | ⟨zs, hzs_le, _, hwC⟩
              · exact (not_close_prefix hpre_g D' hC_twin).elim
              · have hlay_pre_C : lay (posPivot m) (posA m) D' <+:
                    stem ++ closeAt (pb epsStep m)
                      (Product.withReader (atBlock D') epsStep (slot (pb epsStep m))) := by
                  unfold closeAt Product.withReader
                  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
                    List.append_assoc stem (pb epsStep m), pos_lay]
                  exact (List.prefix_append _ _).trans (List.prefix_append _ _)
                have hlay_ne_C : lay (posPivot m) (posA m) D' ≠
                    stem ++ closeAt (pb epsStep m)
                      (Product.withReader (atBlock D') epsStep (slot (pb epsStep m))) := by
                  intro heq
                  have hlt : (lay (posPivot m) (posA m) D').length <
                      (stem ++ closeAt (pb epsStep m)
                        (Product.withReader (atBlock D') epsStep (slot (pb epsStep m)))).length := by
                    unfold posPivot posA closeAt Product.withReader
                    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
                      List.append_assoc stem (pb epsStep m), pos_lay]
                    simp
                  rw [heq] at hlt
                  exact lt_irrefl _ hlt
                have hCblock := limBase_block_gen hD' m
                rcases frozen_len hCblock.root hlay_pre_C hwC with hlay_twin | ⟨zs', hzs'_le, hzs'_lt, hwD'⟩
                · -- Exit! `lay pivot A D' <+: twin` gives `D' <+: V` and `walk C → twin` gives `twin_r ≤ limRank d' m`.
                  have hD'V := (lay_prefix_sub hlay_V hnext_V hlay_twin).1
                  obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk hCblock.rank hwC
                  have hreq := hasRankRaw_unique hrx hr_twin
                  exact Or.inr ⟨D', d', hD', hD'V, hd'_le, hreq ▸ hxle⟩
                · -- Still inside layer with strictly shorter walk `zs'.length < zs.length ≤ ys'.length ≤ len`!
                  have hrootD' : Root (lay (posPivot m) (posA m) D') := by
                    unfold posPivot posA
                    rw [← pos_lay]
                    exact ((hD'.position.atOne epsilon_jump).step (pb_block epsilon_jump m)
                      (zr_eps epsilon_jump (m + 1)) (pb_len epsStep m)).root
                  have hres := ih (show zs'.length ≤ len by
                    have hlt := hzs'_lt hlay_ne_C; simp at hlen; omega)
                    hD' hrootD' hwD'
                  rcases hres with hleft | ⟨D₁, d₁, hD₁, hD₁V, hd₁d', hlim⟩
                  · exact Or.inl hleft
                  · exact Or.inr ⟨D₁, d₁, hD₁, hD₁V, hd₁d'.trans hd'_le, hlim⟩
            · -- Subcase `4 ≤ p₀`: limit call transported identically by `later_calls` + `node_tags`!
              obtain ⟨d', hD', _⟩ := hD.prefix
              have hbig : 4 ≤ slot D' := by rw [slot_eq]; omega
              have hfit : p₀ < (stem ++ D').length + 1 := by
                rw [slot_eq] at hp_lt
                rw [List.length_append, show stem.length = 3 from rfl]; omega
              obtain ⟨hcD, hcL⟩ := node_tags (pivot := posPivot m) (U := posA m) (D := D')
                (p := p₀) (i := slot D') (by omega) hbig
              have hsame := BOPath.Above.Product.later_calls (pivot := posPivot m)
                (posA_block m) hD'.root.valid hD'.linked (by omega) hfit hbig (i + 1)
              have hEQ : E (lay (posPivot m) (posA m) (D' ++ [nodeRow p₀ (slot D')])) (i + 1) = some Q := by
                have hcL' : Raw.case (lay (posPivot m) (posA m) (D' ++ [nodeRow p₀ (slot D')])) = .limit := by
                  simpa [lay, List.append_assoc] using hcL
                simpa [rawStep, hcL'] using hs
              have hcD' : Raw.case (stem ++ (D' ++ [nodeRow p₀ (slot D')])) = .limit := by
                simpa [List.append_assoc] using hcD
              have hED_ex : ∃ Q₀, E (stem ++ (D' ++ [nodeRow p₀ (slot D')])) (i + 1) = some Q₀ := by
                cases hD.rank with
                | zero hc => rw [hcD'] at hc; cases hc
                | del hc => rw [hcD'] at hc; cases hc
                | succ hc => rw [hcD'] at hc; cases hc
                | trans hc _ _ => rw [hcD'] at hc; cases hc
                | lim _ _ _ hE _ => exact ⟨_, hE i⟩
              obtain ⟨Q₀, hED⟩ := hED_ex
              obtain ⟨W, rfl, hEL, hlkW⟩ := hsame Q₀ hED
              rw [hEL] at hEQ
              have hQeq : lay (posPivot m) (posA m) W = Q := Option.some.inj hEQ
              subst hQeq
              have hsD : rawStep (stem ++ (D' ++ [nodeRow p₀ (slot D')])) i = some (stem ++ W) := by
                simp [rawStep, hcD', hED]
              have hrootW := hD.root.child hsD
              obtain ⟨w, hrW⟩ := hrootW.ranked
              have hw_le : w ≤ d := by
                obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk hD.rank
                  (show walk rawStep (stem ++ (D' ++ [nodeRow p₀ (slot D')])) [i] = some (stem ++ W) by
                    simp [walk, hsD])
                exact (hasRankRaw_unique hrx hrW) ▸ hxle
              have hres := ih (show ys'.length ≤ len by simp at hlen; omega)
                ⟨hlkW, hrootW, hrW⟩ (hroot.child hs) hw
              rcases hres with hleft | ⟨D₁, d₁, hD₁, hD₁V, hd₁w, hlim⟩
              · exact Or.inl hleft
              · exact Or.inr ⟨D₁, d₁, hD₁, hD₁V, hd₁w.trans hw_le, hlim⟩

/-- If `d' < a`, then `limRank d' m ≤ nextOf (level a εF 1) (zr εF (m + 1))`. -/
theorem prior_limRank_le {d' a : O} (h : d' < a) (m : ℕ) :
    limRank d' m ≤ nextOf (level a εF 1) (zr εF (m + 1)) := by
  set y := nextOf (level a εF 1) (zr εF (m + 1))
  have sr := next_spec (level_normal epsilon_jump.normal epsilon_jump.eps a 1) (zr εF (m + 1))
  have eps : (ω : O) ^ y = y := next_eps epsilon_jump.normal epsilon_jump.eps a 1 (zr εF (m + 1))
  have mem : y ∈ Set.range (firstLevel εF a) :=
    thin epsilon_jump.normal epsilon_jump.eps le_rfl le_rfl zero_lt_one sr.1.2
  have hlt : ∀ k : ℕ, rB εF d' m k < y := by
    intro k
    induction k with
    | zero => exact sr.1.1
    | succ k ih =>
      simp only [rB]
      rw [Function.iterate_succ_apply']
      unfold sliding afterAt
      set x := rB εF d' m k
      have fixed : level d' εF x y = y :=
        prior_fixed epsilon_jump.normal epsilon_jump.eps (b := x) h mem ih
      have nx := level_normal epsilon_jump.normal epsilon_jump.eps d' x
      have hle : nextOf (level d' εF x) x ≤ level d' εF x (x + 1) :=
        (next_spec nx x).2 ⟨(lt_add_one x).trans_le nx.strictMono.le_apply, x + 1, rfl⟩
      exact hle.trans_lt ((nx.strictMono ((eps_limit eps).add_one_lt ih)).trans_eq fixed)
  exact ciSup_le fun k => (hlt k).le

/-- `nextOf (firstLevel εF 1) (zr εF (m + 1)) ≤ nextOf (level a εF 1) (zr εF (m + 1))` for `1 ≤ a`. -/
theorem firstLevel_next_le_level {a : O} (ha : 1 ≤ a) (m : ℕ) :
    nextOf (firstLevel εF 1) (zr εF (m + 1)) ≤ nextOf (level a εF 1) (zr εF (m + 1)) := by
  have sr := next_spec (level_normal epsilon_jump.normal epsilon_jump.eps a 1) (zr εF (m + 1))
  have n1 : IsNormal (firstLevel εF 1) := by
    simpa [firstLevel] using level_normal epsilon_jump.normal epsilon_jump.eps 1 1
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · exact le_rfl
  · have hmem : nextOf (level a εF 1) (zr εF (m + 1)) ∈ Set.range (firstLevel εF a) :=
      thin epsilon_jump.normal epsilon_jump.eps le_rfl le_rfl zero_lt_one sr.1.2
    have heps := next_eps epsilon_jump.normal epsilon_jump.eps a 1 (zr εF (m + 1))
    have hfix := prior_fixed epsilon_jump.normal epsilon_jump.eps (b := 1) ha_gt hmem
      (one_lt_omega0.trans_le (epsilon_ge heps))
    exact (next_spec n1 (zr εF (m + 1))).2 ⟨sr.1.1, _, hfix⟩

/-- `nextOf (level a εF 1) (zr εF (m + 1)) ≤ nextOf (level a εF b) zB` whenever `1 ≤ b` and
`zr εF (m + 1) ≤ zB`. -/
theorem next_level_one_le {a b zB : O} (hb : 1 ≤ b) (hz : zr εF (m + 1) ≤ zB) :
    nextOf (level a εF 1) (zr εF (m + 1)) ≤ nextOf (level a εF b) zB := by
  have n1 := level_normal epsilon_jump.normal epsilon_jump.eps a 1
  have nb := level_normal epsilon_jump.normal epsilon_jump.eps a b
  have sr := next_spec nb zB
  have hgt : zr εF (m + 1) < nextOf (level a εF b) zB := hz.trans_lt sr.1.1
  have hmem : nextOf (level a εF b) zB ∈ Set.range (level a εF 1) := by
    obtain ⟨u, hu⟩ := sr.1.2
    rcases eq_or_lt_of_le hb with rfl | hb_gt
    · exact ⟨u, hu⟩
    · exact ⟨nextOf (level a εF b) zB, hu ▸ level_smaller epsilon_jump.normal epsilon_jump.eps a hb_gt u⟩
  exact (next_spec n1 (zr εF (m + 1))).2 ⟨hgt, hmem⟩

/-- **Obstruction #1 Master Theorem**: if `Reaches (family epsStep n) twin` for any twin extending
`gTwin p q m k` with rank `twin_r = level a εF b (offset ... zB + δ)` (`δ > 0`), then
`a ≤ zr εF (m + 1)` (hence `mp ≤ m`) and `twin_r ≤ limRank a m`. -/
theorem twin_reaches_bound {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    {m k n : ℕ} {twin : Pat} {δ : O} (hδ : 0 < δ)
    (hpre_g : gTwin p q m k <+: twin)
    (hr_twin : HasRankRaw twin
      (level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF))
          (rB εF (p.term.rank εF) m k) + δ)))
    (hreach : Reaches (family epsStep n) twin) :
    p.term.rank εF ≤ zr εF (m + 1) ∧
    level (p.term.rank εF) εF (q.term.rank εF)
      (offset (level (p.term.rank εF) εF (q.term.rank εF))
        (rB εF (p.term.rank εF) m k) + δ) ≤ limRank (p.term.rank εF) m ∧
    level (p.term.rank εF) εF (q.term.rank εF)
      (offset (level (p.term.rank εF) εF (q.term.rank εF))
        (rB εF (p.term.rank εF) m k) + δ) ≤ zr εF (m + 2) := by
  set a := p.term.rank εF
  set b := q.term.rank εF
  set zB := rB εF a m k
  set twin_r := level a εF b (offset (level a εF b) zB + δ)
  have hprops := twin_rank_props a b m k hδ
  have hz_lt : zr εF (m + 1) < twin_r := (rB_ge epsilon_jump a m k).trans_lt hprops.2.2.2
  have hb1 : (1 : O) ≤ b := Order.one_le_iff_pos.mpr (src_pos lq)
  have ha1 : (1 : O) ≤ a := Order.one_le_iff_pos.mpr (src_pos lp)
  have hnext_lt : nextOf (level a εF 1) (zr εF (m + 1)) < twin_r := by
    have h1 := next_level_one_le (a := a) (m := m) hb1 (rB_ge epsilon_jump a m k)
    have h2 : nextOf (level a εF b) zB < twin_r := by
      rw [← offset_next (level_normal epsilon_jump.normal epsilon_jump.eps a b) zB]
      exact (level_normal epsilon_jump.normal epsilon_jump.eps a b).strictMono
        (lt_add_of_pos_right _ hδ)
    exact h1.trans_lt h2
  -- Step 1: descend from `family epsStep n` to `family epsStep 0`.
  obtain ⟨xs, hw⟩ := reach_walk hreach
  rcases frozen_len (rootAt epsilon_jump n).1 (ordered (Nat.zero_le n)) hw with hf0 | ⟨xs₀, _, _, hw0⟩
  · exact (not_family0_prefix hpre_g hf0).elim
  · -- Step 2: first step from `family epsStep 0` reaches `stem ++ pb epsStep (2 ^ (c + 1) - 1)`.
    cases xs₀ with
    | nil =>
      simp only [walk, Option.some.injEq] at hw0
      exact (not_family0_prefix hpre_g (hw0 ▸ List.prefix_refl _)).elim
    | cons c xs₁ =>
      simp only [walk] at hw0
      have hst0 : rawStep (family epsStep 0) c =
          some (stem ++ pb epsStep (2 ^ (c + 1) - 1)) := by
        have l : 0 < (movePosition epsStep (slot factorRows)).length :=
          (Segment.movePosition epsilon_jump.toSegment).pos (by rw [slot_eq]; decide)
        have st := close_child (bBlock epsilon_jump 0) l c
        have hl0 : lifted epsStep 0 = epsStep := by
          funext j; simp [lifted]
        rw [hl0] at st
        have eq : family epsStep 0 = stem ++ closeAt factorRows (movePosition epsStep (slot factorRows)) := by
          rw [← cap_eq]; rfl
        have hpow : 1 ≤ 2 ^ (c + 1) := Nat.one_le_two_pow
        have hpb : Product.sequence factorRows (movePosition epsStep (slot factorRows)) (2 ^ (c + 1)) =
            pb epsStep (2 ^ (c + 1) - 1) := by
          unfold pb; congr 1; omega
        rw [eq, st, hpb]
      rw [hst0] at hw0
      -- Step 3: `m + 1 ≤ 2 ^ (c + 1) - 1`, otherwise `twin_r ≤ zr εF (m + 1)`.
      have hm_le : m + 1 ≤ 2 ^ (c + 1) - 1 := by
        by_contra hlt
        push Not at hlt
        obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk
          (pb_block epsilon_jump (2 ^ (c + 1) - 1)).rank hw0
        have hreq := hasRankRaw_unique hrx hr_twin
        have hle_m : zr εF (2 ^ (c + 1) - 1 + 1) ≤ zr εF (m + 1) :=
          zr_mono epsilon_jump (by omega)
        exact absurd (hz_lt.trans_le ((hreq ▸ hxle).trans hle_m)) (lt_irrefl _)
      have hpb_pre : stem ++ pb epsStep (m + 1) <+: stem ++ pb epsStep (2 ^ (c + 1) - 1) :=
        (List.prefix_append_right_inj stem).mpr (sequence_mono (by omega))
      -- Step 4: descend from `pb (2^(c+1) - 1)` to `pb (m + 1)`.
      rcases frozen_len (pb_block epsilon_jump (2 ^ (c + 1) - 1)).root hpb_pre hw0 with hpb_twin | ⟨xs₂, _, _, hw2⟩
      · exact (not_pb_succ_prefix hpre_g hpb_twin).elim
      · -- Step 5: first step from `pb (m + 1)` is `self_step` (case `.M`), reaching `lay (posPivot m) (posA m) (pb epsStep m)`.
        cases xs₂ with
        | nil =>
          simp only [walk, Option.some.injEq] at hw2
          exact (not_pb_succ_prefix hpre_g (hw2 ▸ List.prefix_refl _)).elim
        | cons j ys =>
          simp only [walk] at hw2
          have hself0 : rawStep (stem ++ pb epsStep (m + 1)) 0 =
              some (lay (posPivot m) (posA m) (pb epsStep m)) := by
            rw [pb_succ epsilon_jump]
            have hs := self_step epsilon_jump (pb_block epsilon_jump m)
              (zr_eps epsilon_jump (m + 1)) (pb_len epsStep m)
            rwa [pos_lay] at hs
          have hcaseM : Raw.case (stem ++ pb epsStep (m + 1)) = .M := by
            rw [pb_succ epsilon_jump]
            have hhi : Upper (readAt (slot (pb epsStep m))
                (slot (pb epsStep m) + (Product.attach pairAt epsStep (slot (pb epsStep m))).length)
                (slot (pb epsStep m) + (Product.attach (atBlock []) epsStep (slot (pb epsStep m))).length)) := by
              have hp1 : slot (pb epsStep m) < slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))) := by
                rw [slot_add]; exact Nat.lt_add_of_pos_right ((pair_frame.attach epsilon_jump.toSegment).pos (slot_gt (pb_len epsStep m)))
              have hp2 : slot (pb epsStep m ++ Product.attach pairAt epsStep (slot (pb epsStep m))) <
                  slot (pb epsStep m ++ Product.attach (atBlock []) epsStep (slot (pb epsStep m))) := by
                rw [atBlock, extend_open, slot_add (_ ++ _)]
                exact Nat.lt_add_of_pos_right (by simp [Product.placed, arityPair])
              rw [slot_add] at hp1
              rw [slot_add, slot_add] at hp2
              exact readAt_upper (slot_gt (pb_len epsStep m)) hp1 hp2
            have heq : pb epsStep m ++ movePosition epsStep (slot (pb epsStep m)) =
                posA m ++ [readAt (slot (pb epsStep m))
                  (slot (pb epsStep m) + (Product.attach pairAt epsStep (slot (pb epsStep m))).length)
                  (slot (pb epsStep m) + (Product.attach (atBlock []) epsStep (slot (pb epsStep m))).length)] := by
              unfold movePosition posA; simp [List.append_assoc]
            have hb1 : Block (posA m ++ [readAt (slot (pb epsStep m))
                (slot (pb epsStep m) + (Product.attach pairAt epsStep (slot (pb epsStep m))).length)
                (slot (pb epsStep m) + (Product.attach (atBlock []) epsStep (slot (pb epsStep m))).length)])
                (zr εF (m + 2)) := by
              rw [← heq, ← pb_succ epsilon_jump]; exact pb_block epsilon_jump (m + 1)
            rw [heq]
            exact (BOPath.Above.Product.upper_calls (pivot := 0) (posA_block m) hb1 hhi).1
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · have htwin_zr : twin_r ≤ zr εF (m + 2) := by
              have hw2' : walk rawStep (stem ++ pb epsStep (m + 1)) (0 :: ys) = some twin := by
                simpa [walk] using hw2
              obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk (pb_block epsilon_jump (m + 1)).rank hw2'
              exact (hasRankRaw_unique hrx hr_twin) ▸ hxle
            rw [hself0] at hw2
            have hroot_lay : Root (lay (posPivot m) (posA m) (pb epsStep m)) :=
              (pb_block epsilon_jump (m + 1)).root.child hself0
            -- Step 6: apply `layer_exit`!
            rcases layer_exit m k hr_twin hpre_g ys.length le_rfl
                (pb_block epsilon_jump m) hroot_lay hw2 with hlow | ⟨D', d', hD', hD'V, hd'_le, htwin_lim⟩
            · exact absurd (hlow.trans (firstLevel_next_le_level ha1 m)) (not_le.mpr hnext_lt)
            · -- `D' <+: V` gives `d' ≤ a`, and `d' < a` is ruled out by `prior_limRank_le`, so `d' = a`!
              obtain ⟨hV, _⟩ := src_base lp
              have hd'_le_a : d' ≤ a := by
                have hpreV : stem ++ D' <+: stem ++ Src.im4 epsStep p :=
                  (List.prefix_append_right_inj stem).mpr hD'V
                have hrV := reach_pre hV.root hpreV (by rw [List.length_append, show stem.length = 3 from rfl]; omega)
                obtain ⟨zs, hwz⟩ := reach_walk hrV
                obtain ⟨x, hxle, hrx⟩ := DotConeDescent.rank_below_walk hV.rank hwz
                exact (hasRankRaw_unique hrx hD'.rank) ▸ hxle
              rcases lt_or_eq_of_le hd'_le_a with hd'_lt | rfl
              · exact absurd (htwin_lim.trans (prior_limRank_le hd'_lt m)) (not_le.mpr hnext_lt)
              · exact ⟨hd'_le, htwin_lim, htwin_zr⟩
          · simp [rawStep, hcaseM, show j ≠ 0 by omega] at hw2

/-! ## Section 3: Computable Ordinal Comparison & Bounding `(m, k)` -/

theorem rB_strictMono (a : O) (m : ℕ) {j k : ℕ} (h : j < k) : rB εF a m j < rB εF a m k := by
  have h1 : rB εF a m j < rB εF a m (j + 1) := by
    simp only [rB]
    rw [Function.iterate_succ_apply']
    unfold sliding afterAt
    exact (next_spec (level_normal epsilon_jump.normal epsilon_jump.eps a _) _).1.1
  exact h1.trans_le (rB_mono a m h)

theorem zr_strictMono {j k : ℕ} (h : j < k) : zr εF j < zr εF k := by
  have h1 : zr εF j < zr εF (j + 1) := by
    rw [zr_succ]
    exact (next_spec (level_normal epsilon_jump.normal epsilon_jump.eps (zr εF j) 1) (zr εF j)).1.1
  exact h1.trans_le (zr_mono epsilon_jump h)

theorem pb_composite (m : ℕ) : CompositeInput (stem ++ pb epsStep m) :=
  .old (Covered.path (reached_of_inplace epsilon_jump m (.refl _)))

theorem family0_composite : CompositeInput (family epsStep 0) :=
  .old (Covered.path (n := 0) Relation.ReflTransGen.refl)

theorem family0_rank : HasRankRaw (family epsStep 0) (⨆ M : ℕ, zr εF (M + 1)) := by
  have hl0 : lifted epsStep 0 = epsStep := by funext j; simp [lifted]
  have hpos : 0 < (movePosition epsStep (slot factorRows)).length :=
    (Segment.movePosition epsilon_jump.toSegment).pos (by rw [slot_eq]; decide)
  have h0 : Block (factorRows ++ movePosition epsStep (slot factorRows))
      (nextOf (firstLevel (PointerCover.Stack.stage εF 0) coreBound) coreBound) := by
    have := bBlock epsilon_jump 0
    simpa [bRows, hl0] using this
  have hseq : ∀ k : ℕ,
      Block (Product.sequence factorRows (movePosition epsStep (slot factorRows)) (2 ^ (k + 1)))
        (zr εF (2 ^ (k + 1))) := fun k => by
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hpb : Product.sequence factorRows (movePosition epsStep (slot factorRows)) (2 ^ (k + 1)) =
        pb epsStep (2 ^ (k + 1) - 1) := by unfold pb; congr 1; omega
    have hzr : zr εF (2 ^ (k + 1)) = zr εF (2 ^ (k + 1) - 1 + 1) := by congr 1; omega
    rw [hpb, hzr]
    exact pb_block epsilon_jump (2 ^ (k + 1) - 1)
  have hcl := Block.close h0 hpos hseq
  have heq : (⨆ k : ℕ, zr εF (2 ^ (k + 1))) = ⨆ M : ℕ, zr εF (M + 1) := by
    apply le_antisymm
    · exact ciSup_le fun k => by
        have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        have h1 : zr εF (2 ^ (k + 1)) = zr εF (2 ^ (k + 1) - 1 + 1) := by congr 1; omega
        rw [h1]; exact le_ciSup Ordinal.bddAbove_of_small (2 ^ (k + 1) - 1)
    · exact ciSup_le fun M =>
        (zr_mono epsilon_jump (Nat.lt_two_pow_self (n := M + 1)).le).trans
          (le_ciSup Ordinal.bddAbove_of_small M)
  rw [heq] at hcl
  have hfam : family epsStep 0 = stem ++ closeAt factorRows (movePosition epsStep (slot factorRows)) := by
    rw [← cap_eq]; rfl
  rw [hfam]
  exact hcl.rank

/-- Computably extract a valid `Calc.Address` denoting the rank of any `CompositeInput` tape via `Nat.find`. -/
def nameOf {P : Pat} (c : CompositeInput P) : Calc.Address :=
  have hex : ∃ n, (transFirst n P).isSome = true := by
    obtain ⟨n, i, hi⟩ := transFirst_domain.mpr c
    exact ⟨n, by simp [hi]⟩
  (transFirst (Nat.find hex) P).get (Nat.find_spec hex)

theorem nameOf_spec {P : Pat} {r : O} (c : CompositeInput P) (hr : HasRankRaw P r) :
    denotes epsStep (nameOf c) r := by
  have hex : ∃ n, (transFirst n P).isSome = true := by
    obtain ⟨n, i, hi⟩ := transFirst_domain.mpr c
    exact ⟨n, by simp [hi]⟩
  have hget : transFirst (Nat.find hex) P = some (nameOf c) := by
    unfold nameOf
    exact (Option.some_get (Nat.find_spec hex)).symm
  obtain ⟨_, _, r', hr', fd, _⟩ := transFirst_sound hget
  obtain rfl := hasRankRaw_unique hr hr'
  exact fd.1

theorem compositeInput_hasRank {P : Pat} (c : CompositeInput P) : ∃ r : O, HasRankRaw P r := by
  obtain ⟨n, i, hi⟩ := transFirst_domain.mpr c
  obtain ⟨_, _, r, hr, _, _⟩ := transFirst_sound hi
  exact ⟨r, hr⟩

theorem ltName_iff {P₁ P₂ : Pat} {r₁ r₂ : O}
    (c₁ : CompositeInput P₁) (c₂ : CompositeInput P₂)
    (h₁ : HasRankRaw P₁ r₁) (h₂ : HasRankRaw P₂ r₂) :
    ltName epsStep (nameOf c₁) (nameOf c₂) = true ↔ r₁ < r₂ :=
  comparison epsilon_jump (nameOf_spec c₁ h₁) (nameOf_spec c₂ h₂)

theorem leName_iff {P₁ P₂ : Pat} {r₁ r₂ : O}
    (c₁ : CompositeInput P₁) (c₂ : CompositeInput P₂)
    (h₁ : HasRankRaw P₁ r₁) (h₂ : HasRankRaw P₂ r₂) :
    ltName epsStep (nameOf c₂) (nameOf c₁) = false ↔ r₁ ≤ r₂ := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have ht := (ltName_iff c₂ c₁ h₂ h₁).mpr hlt
    rw [h] at ht; cases ht
  · intro hle
    cases h : ltName epsStep (nameOf c₂) (nameOf c₁) with
    | false => rfl
    | true => exact absurd ((ltName_iff c₂ c₁ h₂ h₁).mp h) (not_lt.mpr hle)

/-- Existence witness for `mBound`. -/
theorem mBound_ex {U : Pat} {z : O} (cU : CompositeInput (stem ++ U))
    (rz : HasRankRaw (stem ++ U) z) (hlt : z < ⨆ M : ℕ, zr εF (M + 1)) :
    ∃ M, ltName epsStep (nameOf cU) (nameOf (pb_composite M)) = true := by
  obtain ⟨M, hM⟩ := Ordinal.lt_iSup_iff.mp hlt
  exact ⟨M, (ltName_iff cU (pb_composite M) rz (pb_block epsilon_jump M).rank).mpr hM⟩

/-- Computable `M`-bound: given `z < ⨆ M, zr εF (M + 1)`, finds `M` with `z < zr εF (M + 1)`. -/
def mBound {U : Pat} {z : O} (cU : CompositeInput (stem ++ U))
    (rz : HasRankRaw (stem ++ U) z) (hlt : z < ⨆ M : ℕ, zr εF (M + 1)) : ℕ :=
  Nat.find (mBound_ex cU rz hlt)

theorem mBound_spec {U : Pat} {z : O} (cU : CompositeInput (stem ++ U))
    (rz : HasRankRaw (stem ++ U) z) (hlt : z < ⨆ M : ℕ, zr εF (M + 1)) :
    z < zr εF (mBound cU rz hlt + 1) :=
  (ltName_iff cU (pb_composite (mBound cU rz hlt)) rz
    (pb_block epsilon_jump (mBound cU rz hlt)).rank).mp (Nat.find_spec (mBound_ex cU rz hlt))

/-- Existence witness for `kBound`. -/
theorem kBound_ex {U : Pat} {z : O} (cU : CompositeInput (stem ++ U))
    (rz : HasRankRaw (stem ++ U) z) {p : Src} {mp m : ℕ}
    (hp : p.lv4 = some mp) (hm : mp ≤ m)
    (hlt : z < limRank (p.term.rank εF) m) :
    ∃ j, ltName epsStep (nameOf cU) (nameOf (goodBase_seq hp m j hm).2) = true := by
  obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hlt
  have lp : p.lv4.isSome = true := by simp [hp]
  obtain ⟨hV, _⟩ := src_base lp
  exact ⟨j, (ltName_iff cU (goodBase_seq hp m j hm).2 rz (seqB_block epsilon_jump hV m j).rank).mpr hj⟩

/-- Computable `K`-bound: given `mp ≤ m` and `z < limRank a m`, finds `K` with `z < rB εF a m K`. -/
def kBound {U : Pat} {z : O} (cU : CompositeInput (stem ++ U))
    (rz : HasRankRaw (stem ++ U) z) {p : Src} {mp m : ℕ}
    (hp : p.lv4 = some mp) (hm : mp ≤ m)
    (hlt : z < limRank (p.term.rank εF) m) : ℕ :=
  Nat.find (kBound_ex cU rz hp hm hlt)

theorem kBound_spec {U : Pat} {z : O} (cU : CompositeInput (stem ++ U))
    (rz : HasRankRaw (stem ++ U) z) {p : Src} {mp m : ℕ}
    (hp : p.lv4 = some mp) (hm : mp ≤ m)
    (hlt : z < limRank (p.term.rank εF) m) :
    z < rB εF (p.term.rank εF) m (kBound cU rz hp hm hlt) := by
  have lp : p.lv4.isSome = true := by simp [hp]
  obtain ⟨hV, _⟩ := src_base lp
  exact (ltName_iff cU (goodBase_seq hp m (kBound cU rz hp hm hlt) hm).2 rz
    (seqB_block epsilon_jump hV m (kBound cU rz hp hm hlt)).rank).mp
    (Nat.find_spec (kBound_ex cU rz hp hm hlt))

/-- **Master `(m, k)`-bounding theorem** (simultaneously covers `ClosingG`, `ExprG`, and `IndexG`). -/
theorem gtwin_mk_bound {U : Pat} {p q : Src} {mp m k : ℕ} {z zB gR : O}
    (hp : p.lv4 = some mp) (lq : q.lv4.isSome = true)
    (cU : CompositeInput (stem ++ U)) (rz : HasRankRaw (stem ++ U) z)
    (rb : HasRankRaw (stem ++ gBase p m k) zB)
    (cG : CompositeInput (gTwin p q m k)) (rg : HasRankRaw (gTwin p q m k) gR)
    (hzg : z < gR)
    (hlo : zB ≤ z ∨ (lvOK p q m k = true ∧ p.term.rank εF ≤ z)) :
    ∃ (hlt0 : z < ⨆ M : ℕ, zr εF (M + 1)),
      m ≤ max (mBound cU rz hlt0) mp ∧
      (m < mp → k = 0) ∧
      (∀ hm : mp ≤ m, ∃ (hltL : z < limRank (p.term.rank εF) m),
        k ≤ kBound cU rz hp hm hltL) := by
  have lp : p.lv4.isSome = true := by simp [hp]
  obtain ⟨n, hreach⟩ := (gTwin_composite_iff lp lq m k).mp cG
  have hG := gTwin_block lp lq m k
  obtain rfl := hasRankRaw_unique rg hG.rank
  obtain ⟨ha_le, hg_lim, hg_zr⟩ :=
    twin_reaches_bound lp lq Ordinal.omega0_pos (List.prefix_refl _) hG.rank hreach
  have hlt0 : z < ⨆ M : ℕ, zr εF (M + 1) :=
    hzg.trans_le (hg_zr.trans (le_ciSup Ordinal.bddAbove_of_small (m + 1)))
  have hm_le : m ≤ max (mBound cU rz hlt0) mp := by
    rcases level_m_bound lp rb (mBound_spec cU rz hlt0) hlo with hlt | ⟨_, hp'⟩
    · exact le_trans (Nat.le_of_lt_succ hlt) (le_max_left _ _)
    · rw [hp] at hp'; have hEq := Option.some.inj hp'; subst hEq; exact le_max_right _ _
  refine ⟨hlt0, hm_le, ?_, ?_⟩
  · -- When `m < mp`: `zr εF (m + 1) ≤ zr εF mp ≤ a ≤ zr εF (m + 1)`, so `a = zr εF (m + 1)`,
    -- forcing `k = 0` since `rB a m 1 ≥ zr εF (m + 2) ≥ gR > rB a m k`.
    intro hm_lt
    by_contra hk0
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    obtain ⟨_, hzr_mp, _, _, _⟩ := Src.spec4 epsilon_jump p mp hp
    have ha_ge : zr εF (m + 1) ≤ p.term.rank εF :=
      (zr_mono epsilon_jump hm_lt).trans hzr_mp
    have ha_eq : p.term.rank εF = zr εF (m + 1) := le_antisymm ha_le ha_ge
    obtain ⟨hV, _⟩ := src_base lp
    have hzB_eq : zB = rB εF (p.term.rank εF) m k :=
      hasRankRaw_unique rb (seqB_block epsilon_jump hV m k).rank
    have hprops := twin_rank_props (p.term.rank εF) (q.term.rank εF) m k Ordinal.omega0_pos
    have hrB1_lt : rB εF (p.term.rank εF) m 1 < zr εF (m + 2) :=
      ((rB_mono _ m hk1).trans_lt hprops.2.2.2).trans_le hg_zr
    have hzr2_le : zr εF (m + 2) ≤ rB εF (p.term.rank εF) m 1 := by
      rw [ha_eq, zr_succ]
      simp only [rB, Function.iterate_one]
      unfold sliding afterAt
      have h1_le : (1 : O) ≤ zr εF (m + 1) :=
        Order.one_le_iff_pos.mpr ((src_pos lp).trans_le ha_le)
      exact next_level_one_le (a := zr εF (m + 1)) (m := m) h1_le le_rfl
    exact not_lt.mpr hzr2_le hrB1_lt
  · -- When `mp ≤ m`: `z < gR ≤ limRank a m`, so `kBound` bounds `k`.
    intro hm
    have hltL : z < limRank (p.term.rank εF) m := hzg.trans_le hg_lim
    refine ⟨hltL, ?_⟩
    rcases hlo with hzB_le | ⟨hlv, _⟩
    · obtain ⟨hV, _⟩ := src_base lp
      have hzB_eq : zB = rB εF (p.term.rank εF) m k :=
        hasRankRaw_unique rb (seqB_block epsilon_jump hV m k).rank
      have hlt_k : rB εF (p.term.rank εF) m k < rB εF (p.term.rank εF) m (kBound cU rz hp hm hltL) :=
        (hzB_eq ▸ hzB_le).trans_lt (kBound_spec cU rz hp hm hltL)
      by_contra hnot
      push Not at hnot
      exact not_lt.mpr (rB_mono _ m hnot.le) hlt_k
    · rw [(lvOK_spec hlv).1]
      exact Nat.zero_le _

/-! ## Section 4: Unconditional Decidability of `ClosingG`, `ExprG`, `IndexG`, `RestK`, `OrdR` -/

/-- Shared inner `(m, k)` predicate for `ClosingG`, `ExprG`, and `IndexG` after `t`-elimination. -/
def ValidMK (U : Pat) (p q : Src) (m k : ℕ) (extra : Pat) : Prop :=
  CompositeInput (stem ++ gBase p m k) ∧
  CompositeInput (gTwin p q m k) ∧
  CompositeInput extra ∧
  ∃ z zB gR : O,
    HasRankRaw (stem ++ U) z ∧
    HasRankRaw (stem ++ gBase p m k) zB ∧
    HasRankRaw (gTwin p q m k) gR ∧
    z < gR ∧
    (zB ≤ z ∨ (lvOK p q m k = true ∧ p.term.rank εF ≤ z))

/-- `gSeq p q m k t` is a `Block` with rank `level a εF b (offset ... zB + t)`. -/
theorem gSeq_block {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (m k t : ℕ) :
    Block (Product.sequence (gBase p m k) (gStep p q (slot (gBase p m k))) (t + 1))
      (level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF))
          (rB εF (p.term.rank εF) m k) + t)) := by
  obtain ⟨hV, _⟩ := src_base lp
  obtain ⟨hW, _⟩ := src_base lq
  exact jump_seq (linked_level hV hW epsilon_jump) (seqB_block epsilon_jump hV m k)
    (rB_eps epsilon_jump _ m k) (seqB_len _ _ m k) t

/-- `CompositeInput (stem ++ U)` is decidable whenever `∃ n₀, goodBase U n₀ = true`. -/
def decCompositeInput_of_goodBase {U : Pat} (h : ∃ n₀, goodBase U n₀ = true) :
    Decidable (CompositeInput (stem ++ U)) :=
  if hrec : recognized epsStep (stem ++ U) = true then
    isTrue (.old (Covered.mixed hrec))
  else if hsrc : ∃ s ∈ srcsBySize U.length, s.lv4.isSome = true ∧ U = s.im4 epsStep then
    isTrue (by
      obtain ⟨s, _, hs, rfl⟩ := hsrc
      exact (goodBase_src hs).2)
  else
    have hch : Chained U := by
      rcases (exists_goodBase_iff U).mp h with h1 | h2 | h3
      · exact (hrec h1).elim
      · exact (hsrc h2).elim
      · exact h3
    have hvr : Valid (stem ++ U) ∧ Ranked (stem ++ U) := by
      obtain ⟨s, m, k, hs, rfl⟩ := hch
      have hr := (seqB_block epsilon_jump (src_base hs).1 m k).root
      exact ⟨hr.valid, hr.ranked⟩
    decCompositeInput hvr.1 hvr.2

/-- `ValidMK` is decidable for fixed `(U, p, q, m, k, extra)` given `CompositeInput (stem ++ U)`
and `Root extra`. -/
def decValidMK {U : Pat} (cU : CompositeInput (stem ++ U))
    {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (m k : ℕ) {extra : Pat} (hE : Root extra) : Decidable (ValidMK U p q m k extra) :=
  have hB_root : Root (stem ++ gBase p m k) := (seqB_block epsilon_jump (src_base lp).1 m k).root
  have hG_root : Root (gTwin p q m k) := (gTwin_block lp lq m k).root
  match decCompositeInput hB_root.valid hB_root.ranked,
        decCompositeInput hG_root.valid hG_root.ranked,
        decCompositeInput hE.valid hE.ranked with
  | isTrue cB, isTrue cG, isTrue cE =>
    if hcond :
        ltName epsStep (nameOf cU) (nameOf cG) = true ∧
        (ltName epsStep (nameOf cU) (nameOf cB) = false ∨
          (lvOK p q m k = true ∧
            ltName epsStep (nameOf cU) (nameOf (goodBase_src lp).2) = false)) then
      isTrue (by
        obtain ⟨z, rz⟩ := compositeInput_hasRank cU
        obtain ⟨hV, _⟩ := src_base lp
        have rb := (seqB_block epsilon_jump hV m k).rank
        have rg := (gTwin_block lp lq m k).rank
        refine ⟨cB, cG, cE, z, _, _, rz, rb, rg,
          (ltName_iff cU cG rz rg).mp hcond.1, ?_⟩
        rcases hcond.2 with h1 | ⟨hlv, h2⟩
        · exact Or.inl ((leName_iff cB cU rb rz).mp h1)
        · exact Or.inr ⟨hlv, (leName_iff (goodBase_src lp).2 cU hV.rank rz).mp h2⟩)
    else
      isFalse (by
        rintro ⟨_, _, _, z, zB, gR, rz, rb, rg, hzg, hlo⟩
        apply hcond
        refine ⟨(ltName_iff cU cG rz rg).mpr hzg, ?_⟩
        rcases hlo with h1 | ⟨hlv, h2⟩
        · exact Or.inl ((leName_iff cB cU rb rz).mpr h1)
        · obtain ⟨hV, _⟩ := src_base lp
          exact Or.inr ⟨hlv, (leName_iff (goodBase_src lp).2 cU hV.rank rz).mpr h2⟩)
  | isFalse hB, _, _ => isFalse fun h => hB h.1
  | _, isFalse hG, _ => isFalse fun h => hG h.2.1
  | _, _, isFalse hE => isFalse fun h => hE h.2.2.1

/-- `∃ k, ValidMK U p q m k (extra k)` is decidable for fixed `(U, p, q, m)`. -/
def decExistsK {U : Pat} (cU : CompositeInput (stem ++ U))
    {p q : Src} {mp : ℕ} (hp : p.lv4 = some mp) (lq : q.lv4.isSome = true)
    (m : ℕ) (extra : ℕ → Pat) (hE : ∀ k, Root (extra k)) :
    Decidable (∃ k, ValidMK U p q m k (extra k)) :=
  have lp : p.lv4.isSome = true := by simp [hp]
  if hlt : m < mp then
    match decValidMK cU lp lq m 0 (hE 0) with
    | isTrue h0 => isTrue ⟨0, h0⟩
    | isFalse h0 => isFalse (by
        rintro ⟨k, cB, cG, cE, z, zB, gR, rz, rb, rg, hzg, hlo⟩
        have ⟨_, _, hk0, _⟩ := gtwin_mk_bound hp lq cU rz rb cG rg hzg hlo
        have hkeq : k = 0 := hk0 hlt
        subst hkeq
        exact h0 ⟨cB, cG, cE, z, zB, gR, rz, rb, rg, hzg, hlo⟩)
  else
    have hm : mp ≤ m := Nat.le_of_not_lt hlt
    if hlim : ltName epsStep (nameOf cU) (nameOf (limBase_composite hp hm)) = true then
      have hex_k : ∃ j, ltName epsStep (nameOf cU) (nameOf (goodBase_seq hp m j hm).2) = true := by
        obtain ⟨z, rz⟩ := compositeInput_hasRank cU
        have hltL : z < limRank (p.term.rank εF) m :=
          (ltName_iff cU (limBase_composite hp hm) rz (limBase_block lp m).rank).mp hlim
        obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hltL
        obtain ⟨hV, _⟩ := src_base lp
        exact ⟨j, (ltName_iff cU (goodBase_seq hp m j hm).2 rz (seqB_block epsilon_jump hV m j).rank).mpr hj⟩
      let K := Nat.find hex_k
      haveI : ∀ k, Decidable (ValidMK U p q m k (extra k)) :=
        fun k => decValidMK cU lp lq m k (hE k)
      decidable_of_iff (∃ k < K + 1, ValidMK U p q m k (extra k)) (by
        constructor
        · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩
        · rintro ⟨k, cB, cG, cE, z, zB, gR, rz, rb, rg, hzg, hlo⟩
          refine ⟨k, ?_, cB, cG, cE, z, zB, gR, rz, rb, rg, hzg, hlo⟩
          have hK_lt : z < rB εF (p.term.rank εF) m K := by
            obtain ⟨hV, _⟩ := src_base lp
            exact (ltName_iff cU (goodBase_seq hp m K hm).2 rz
              (seqB_block epsilon_jump hV m K).rank).mp (Nat.find_spec hex_k)
          rcases hlo with hzB_le | ⟨hlv, _⟩
          · obtain ⟨hV, _⟩ := src_base lp
            have hzB_eq : zB = rB εF (p.term.rank εF) m k :=
              hasRankRaw_unique rb (seqB_block epsilon_jump hV m k).rank
            have hlt_k : rB εF (p.term.rank εF) m k < rB εF (p.term.rank εF) m K :=
              (hzB_eq ▸ hzB_le).trans_lt hK_lt
            by_contra hnot
            push Not at hnot
            exact not_lt.mpr (rB_mono _ m (by omega)) hlt_k
          · rw [(lvOK_spec hlv).1]; omega)
    else
      isFalse (by
        rintro ⟨k, cB, cG, cE, z, zB, gR, rz, rb, rg, hzg, hlo⟩
        have ⟨_, _, _, hlim_ex⟩ := gtwin_mk_bound hp lq cU rz rb cG rg hzg hlo
        obtain ⟨hltL, _⟩ := hlim_ex hm
        exact hlim ((ltName_iff cU (limBase_composite hp hm) rz (limBase_block lp m).rank).mpr hltL))

/-- `∃ m k, ValidMK U p q m k (extra m k)` is decidable for fixed `(U, p, q)`. -/
def decExistsMK {U : Pat} (cU : CompositeInput (stem ++ U))
    {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (extra : ℕ → ℕ → Pat) (hE : ∀ m k, Root (extra m k)) :
    Decidable (∃ m k, ValidMK U p q m k (extra m k)) :=
  match hp : p.lv4 with
  | none => by simp [hp] at lp
  | some mp =>
    if h0 : ltName epsStep (nameOf cU) (nameOf family0_composite) = true then
      have hex_m : ∃ M, ltName epsStep (nameOf cU) (nameOf (pb_composite M)) = true := by
        obtain ⟨z, rz⟩ := compositeInput_hasRank cU
        have hlt0 : z < ⨆ M : ℕ, zr εF (M + 1) :=
          (ltName_iff cU family0_composite rz family0_rank).mp h0
        obtain ⟨M, hM⟩ := Ordinal.lt_iSup_iff.mp hlt0
        exact ⟨M, (ltName_iff cU (pb_composite M) rz (pb_block epsilon_jump M).rank).mpr hM⟩
      let M₀ := Nat.find hex_m
      haveI : ∀ m, Decidable (∃ k, ValidMK U p q m k (extra m k)) :=
        fun m => decExistsK cU hp lq m (extra m) (hE m)
      decidable_of_iff (∃ m < max M₀ mp + 1, ∃ k, ValidMK U p q m k (extra m k)) (by
        constructor
        · rintro ⟨m, _, k, hmk⟩; exact ⟨m, k, hmk⟩
        · rintro ⟨m, k, cB, cG, cE, z, zB, gR, rz, rb, rg, hzg, hlo⟩
          refine ⟨m, ?_, k, cB, cG, cE, z, zB, gR, rz, rb, rg, hzg, hlo⟩
          have hM₀_lt : z < zr εF (M₀ + 1) :=
            (ltName_iff cU (pb_composite M₀) rz (pb_block epsilon_jump M₀).rank).mp
              (Nat.find_spec hex_m)
          rcases level_m_bound lp rb hM₀_lt hlo with hlt | ⟨_, hp'⟩
          · have : m ≤ M₀ := Nat.le_of_lt_succ hlt; omega
          · rw [hp] at hp'; have hEq := Option.some.inj hp'; subst hEq; omega)
    else
      isFalse (by
        rintro ⟨m, k, cB, cG, cE, z, zB, gR, rz, rb, rg, hzg, hlo⟩
        have ⟨hlt0, _, _, _⟩ := gtwin_mk_bound hp lq cU rz rb cG rg hzg hlo
        exact h0 ((ltName_iff cU family0_composite rz family0_rank).mpr hlt0))

/-! ### 4.1 Unconditional decidability of `ClosingG` -/

theorem closingG_iff (P : Pat) :
    ClosingG P ↔
      (∃ n₀, goodBase (baseOf P) n₀ = true) ∧
      CompositeInput (stem ++ baseOf P) ∧
      ∃ p ∈ srcsBySize P.length, ∃ q ∈ srcsBySize P.length,
        p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
        P = closingTape (baseOf P) (Src.im4 epsStep p) (Src.im4 epsStep q) ∧
        ∃ m k, ValidMK (baseOf P) p q m k (gTwin p q m k) := by
  constructor
  · rintro ⟨U, p, q, m, k, t, n₀, z, zB, y, lp, lq, eP, gb, cU, cB, cS, cT, rz, rb, ry, hi, lo⟩
    have hb : baseOf P = U := by rw [eP, baseOf_closing]
    rw [hb]
    have hplen : srcSize p + srcSize q ≤ P.length := by
      have h1 := gStep_len_ge p q (slot U)
      have h2 := srcSize_le_im4 p
      have h3 := srcSize_le_im4 q
      have h4 : P.length = (stem ++ closeAt U (gStep p q (slot U))).length := by
        rw [eP]; rfl
      simp only [List.length_append, closeAt_len] at h4
      omega
    have hS := gSeq_block lp lq m k t
    have hG := gTwin_block lp lq m k
    obtain rfl := hasRankRaw_unique ry hS.rank
    have hzg : z < level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF)) (rB εF (p.term.rank εF) m k) + ω) :=
      (exists_t_lt_gSeq_iff m k).mp ⟨t, hi⟩
    exact ⟨⟨n₀, gb⟩, cU, p, mem_srcsBySize (by omega), q, mem_srcsBySize (by omega),
      lp, lq, eP, m, k, cB, cT, cT, z, zB, _, rz, rb, hG.rank, hzg, lo⟩
  · rintro ⟨⟨n₀, gb⟩, cU, p, _, q, _, lp, lq, eP, m, k, cB, cG, _, z, zB, gR, rz, rb, rg, hzg, lo⟩
    have hG := gTwin_block lp lq m k
    obtain rfl := hasRankRaw_unique rg hG.rank
    obtain ⟨t, ht⟩ := (exists_t_lt_gSeq_iff m k).mpr hzg
    obtain ⟨n, hreach⟩ := (gTwin_composite_iff lp lq m k).mp cG
    have cS := (gTwin_reaches_sub lp lq hreach).2 t
    have hS := gSeq_block lp lq m k t
    exact ⟨baseOf P, p, q, m, k, t, n₀, z, zB, _, lp, lq, eP, gb, cU, cB, cS, cG,
      rz, rb, hS.rank, ht, lo⟩

/-- **`ClosingG` is unconditionally decidable.** -/
@[implicit_reducible]
def decClosingG : DecidablePred ClosingG := fun P =>
  @decidable_of_iff _ _ (closingG_iff P).symm (by
    haveI := decGoodBase (baseOf P)
    by_cases hgb : ∃ n₀, goodBase (baseOf P) n₀ = true
    · haveI := decCompositeInput_of_goodBase hgb
      by_cases cU : CompositeInput (stem ++ baseOf P)
      · haveI : ∀ p, ∀ q, Decidable
            (p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
              P = closingTape (baseOf P) (Src.im4 epsStep p) (Src.im4 epsStep q) ∧
              ∃ m k, ValidMK (baseOf P) p q m k (gTwin p q m k)) := fun p q =>
          if lp : p.lv4.isSome = true then
            if lq : q.lv4.isSome = true then
              if hP : P = closingTape (baseOf P) (Src.im4 epsStep p) (Src.im4 epsStep q) then
                match decExistsMK cU lp lq (fun m k => gTwin p q m k)
                    (fun m k => (gTwin_block lp lq m k).root) with
                | isTrue hmk => isTrue ⟨lp, lq, hP, hmk⟩
                | isFalse hmk => isFalse fun h => hmk h.2.2.2
              else isFalse fun h => hP h.2.2.1
            else isFalse fun h => lq h.2.1
          else isFalse fun h => lp h.1
        infer_instance
      · exact isFalse fun h => cU h.2.1
    · exact isFalse fun h => hgb h.1)

/-! ### 4.2 Unconditional decidability of `ExprG` -/

theorem exprG_iff (P : Pat) :
    ExprG P ↔
      (∃ n₀, goodBase (baseOf P) n₀ = true) ∧
      CompositeInput (stem ++ baseOf P) ∧
      ∃ p ∈ srcsBySize P.length, ∃ q ∈ srcsBySize P.length,
        ∃ e ∈ segBySz [()] P.length,
          p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
          P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P))) ∧
          ∃ m k, ValidMK (baseOf P) p q m k (xTwin p q m k e.ht) := by
  constructor
  · rintro ⟨U, p, q, m, k, t, n₀, e, z, zB, y, lp, lq, eP, gb, cU, cB, cS, cX, rz, rb, ry, hi, lo⟩
    have hb : baseOf P = U := by rw [eP, baseOf_close]
    rw [hb]
    have hplen : srcSize p + srcSize q ≤ P.length := by
      have h1 := segE_unit_gStep_len_ge p q (slot U) e
      have h2 := srcSize_le_im4 p
      have h3 := srcSize_le_im4 q
      have h4 : P.length = (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))).length :=
        congrArg List.length eP
      simp only [List.length_append, closeAt_len] at h4
      omega
    let e' := segNorm e
    have hden : e'.den (fun _ => gStep p q) (slot U) = e.den (fun _ => gStep p q) (slot U) :=
      congrFun (segNorm_den (fun _ => gStep p q) e) _
    have hht : e'.ht = e.ht := segNorm_ht e
    have he' : e' ∈ segBySz [()] P.length := by
      refine mem_segBySz_complete (segNorm_isNorm e) (segAtomsIn_unit e') ?_
      have h1 := segSz_le_den (A := fun _ : Unit => gStep p q)
        (fun _ j => gStep_pos p q j) e' (slot U)
      rw [hden] at h1
      have h4 : P.length = (stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))).length :=
        congrArg List.length eP
      simp only [List.length_append, closeAt_len] at h4
      omega
    have cG := (xTwin_implies_gTwin lp lq cX).1
    have hS := gSeq_block lp lq m k t
    have hG := gTwin_block lp lq m k
    obtain rfl := hasRankRaw_unique ry hS.rank
    have hzg : z < level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF)) (rB εF (p.term.rank εF) m k) + ω) :=
      (exists_t_lt_gSeq_iff m k).mp ⟨t, hi⟩
    exact ⟨⟨n₀, gb⟩, cU, p, mem_srcsBySize (by omega), q, mem_srcsBySize (by omega), e', he',
      lp, lq, by rw [hden]; exact eP, m, k, cB, cG, by rw [hht]; exact cX,
      z, zB, _, rz, rb, hG.rank, hzg, lo⟩
  · rintro ⟨⟨n₀, gb⟩, cU, p, _, q, _, e, _, lp, lq, eP, m, k, cB, cG, cX, z, zB, gR, rz, rb, rg, hzg, lo⟩
    have hG := gTwin_block lp lq m k
    obtain rfl := hasRankRaw_unique rg hG.rank
    obtain ⟨t, ht⟩ := (exists_t_lt_gSeq_iff m k).mpr hzg
    obtain ⟨n, hreach⟩ := (gTwin_composite_iff lp lq m k).mp cG
    have cS := (gTwin_reaches_sub lp lq hreach).2 t
    have hS := gSeq_block lp lq m k t
    exact ⟨baseOf P, p, q, m, k, t, n₀, e, z, zB, _, lp, lq, eP, gb, cU, cB, cS, cX,
      rz, rb, hS.rank, ht, lo⟩

/-- **`ExprG` is unconditionally decidable.** -/
@[implicit_reducible]
def decExprG : DecidablePred ExprG := fun P =>
  @decidable_of_iff _ _ (exprG_iff P).symm (by
    haveI := decGoodBase (baseOf P)
    by_cases hgb : ∃ n₀, goodBase (baseOf P) n₀ = true
    · haveI := decCompositeInput_of_goodBase hgb
      by_cases cU : CompositeInput (stem ++ baseOf P)
      · haveI : ∀ (p q : Src) (e : SegE Unit), Decidable
            (p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
              P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P))) ∧
              ∃ m k, ValidMK (baseOf P) p q m k (xTwin p q m k e.ht)) := fun p q e =>
          if lp : p.lv4.isSome = true then
            if lq : q.lv4.isSome = true then
              if hP : P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P))) then
                match decExistsMK cU lp lq (fun m k => xTwin p q m k e.ht)
                    (fun m k => (xTwin_block lp lq m k e.ht).root) with
                | isTrue hmk => isTrue ⟨lp, lq, hP, hmk⟩
                | isFalse hmk => isFalse fun h => hmk h.2.2.2
              else isFalse fun h => hP h.2.2.1
            else isFalse fun h => lq h.2.1
          else isFalse fun h => lp h.1
        infer_instance
      · exact isFalse fun h => cU h.2.1
    · exact isFalse fun h => hgb h.1)

/-! ### 4.3 Unconditional decidability of `IndexG` -/

theorem indexG_iff (P : Pat) :
    IndexG P ↔
      (∃ n₀, goodBase (baseOf P) n₀ = true) ∧
      CompositeInput (stem ++ baseOf P) ∧
      ∃ p ∈ srcsBySize P.length, ∃ q ∈ srcsBySize P.length, ∃ r ∈ srcsBySize P.length,
        p.lv4.isSome = true ∧ q.lv4.isSome = true ∧ r.lv4.isSome = true ∧
        P = stem ++ closeAt (baseOf P) (Product.placed (gStep p q) (Src.im4 epsStep r) (slot (baseOf P))) ∧
        ∃ m k, ValidMK (baseOf P) p q m k (iTwin p q r m k) := by
  constructor
  · rintro ⟨U, p, q, r, m, k, t, n₀, z, zB, y, lp, lq, lr, eP, gb, cU, cB, cS, cI, rz, rb, ry, hi, lo⟩
    have hb : baseOf P = U := by rw [eP, baseOf_close]
    rw [hb]
    have hplen : srcSize p + srcSize q + srcSize r ≤ P.length := by
      have h1 := gStep_len_ge p q (slot U)
      have h2 := placed_len_ge (gStep p q) (Src.im4 epsStep r) (slot U)
      have h3 := srcSize_le_im4 p
      have h4 := srcSize_le_im4 q
      have h5 := srcSize_le_im4 r
      have h6 : P.length = (stem ++ closeAt U (Product.placed (gStep p q) (Src.im4 epsStep r) (slot U))).length :=
        congrArg List.length eP
      simp only [List.length_append, closeAt_len] at h6
      omega
    have cG := (iTwin_implies_gTwin lp lq lr cI).1
    have hS := gSeq_block lp lq m k t
    have hG := gTwin_block lp lq m k
    obtain rfl := hasRankRaw_unique ry hS.rank
    have hzg : z < level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF)) (rB εF (p.term.rank εF) m k) + ω) :=
      (exists_t_lt_gSeq_iff m k).mp ⟨t, hi⟩
    exact ⟨⟨n₀, gb⟩, cU, p, mem_srcsBySize (by omega), q, mem_srcsBySize (by omega),
      r, mem_srcsBySize (by omega), lp, lq, lr, eP, m, k, cB, cG, cI,
      z, zB, _, rz, rb, hG.rank, hzg, lo⟩
  · rintro ⟨⟨n₀, gb⟩, cU, p, _, q, _, r, _, lp, lq, lr, eP, m, k, cB, cG, cI, z, zB, gR, rz, rb, rg, hzg, lo⟩
    have hG := gTwin_block lp lq m k
    obtain rfl := hasRankRaw_unique rg hG.rank
    obtain ⟨t, ht⟩ := (exists_t_lt_gSeq_iff m k).mpr hzg
    obtain ⟨n, hreach⟩ := (gTwin_composite_iff lp lq m k).mp cG
    have cS := (gTwin_reaches_sub lp lq hreach).2 t
    have hS := gSeq_block lp lq m k t
    exact ⟨baseOf P, p, q, r, m, k, t, n₀, z, zB, _, lp, lq, lr, eP, gb, cU, cB, cS, cI,
      rz, rb, hS.rank, ht, lo⟩

/-- **`IndexG` is unconditionally decidable.** -/
@[implicit_reducible]
def decIndexG : DecidablePred IndexG := fun P =>
  @decidable_of_iff _ _ (indexG_iff P).symm (by
    haveI := decGoodBase (baseOf P)
    by_cases hgb : ∃ n₀, goodBase (baseOf P) n₀ = true
    · haveI := decCompositeInput_of_goodBase hgb
      by_cases cU : CompositeInput (stem ++ baseOf P)
      · haveI : ∀ p q r, Decidable
            (p.lv4.isSome = true ∧ q.lv4.isSome = true ∧ r.lv4.isSome = true ∧
              P = stem ++ closeAt (baseOf P) (Product.placed (gStep p q) (Src.im4 epsStep r) (slot (baseOf P))) ∧
              ∃ m k, ValidMK (baseOf P) p q m k (iTwin p q r m k)) := fun p q r =>
          if lp : p.lv4.isSome = true then
            if lq : q.lv4.isSome = true then
              if lr : r.lv4.isSome = true then
                if hP : P = stem ++ closeAt (baseOf P) (Product.placed (gStep p q) (Src.im4 epsStep r) (slot (baseOf P))) then
                  match decExistsMK cU lp lq (fun m k => iTwin p q r m k)
                      (fun m k => (iTwin_block lp lq lr m k).root) with
                  | isTrue hmk => isTrue ⟨lp, lq, lr, hP, hmk⟩
                  | isFalse hmk => isFalse fun h => hmk h.2.2.2.2
                else isFalse fun h => hP h.2.2.2.1
              else isFalse fun h => lr h.2.2.1
            else isFalse fun h => lq h.2.1
          else isFalse fun h => lp h.1
        infer_instance
      · exact isFalse fun h => cU h.2.1
    · exact isFalse fun h => hgb h.1)

/-! ### 4.4 Main Theorems: Unconditional Decidability of `RestK` and `OrdR` -/

/-- **`RestK` is unconditionally decidable.** -/
@[implicit_reducible]
def decRestK : DecidablePred RestK :=
  decRestK_of decClosingG decExprG decIndexG

/-- **`OrdR P` is unconditionally decidable on every valid ranked tape `P`.** -/
@[implicit_reducible]
def decOrdR_uncond {P : Pat} (v : Valid P) (r : Ranked P) : Decidable (OrdR P) :=
  decOrdR_of decClosingG decExprG decIndexG v r

end LogicUnity.CrossRepo.GeminiCrossRootRestDecide3

#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.exists_t_lt_gSeq_iff
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.twin_reaches_bound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.gtwin_mk_bound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.decClosingG
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.decExprG
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.decIndexG
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.decRestK
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRestDecide3.decOrdR_uncond
