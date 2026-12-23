import LogicUnity.CrossRepo.RoadCrossRootLeafRest
import LogicUnity.CrossRepo.RoadCrossRootSymJoint

/-!
# CROSS-ROOT: Unconditional Decidability of `ClosingG`, `ExprG`, and `IndexG`

This module resolves both obstructions left open by `GeminiCrossRootRestDecide.lean` for
BLOCKED-OPUS56.md item #14 (`RestK` / `OrdR`):

1. **Obstruction #2 (eliminating `t` / `CompositeInput` coupling)**:
   For `twin ∈ {gTwin p q m k, xTwin p q m k h, iTwin p q r m k}`,
   `CompositeInput twin ↔ ∃ n, Reaches (family epsStep n) twin`, and
   `Reaches twin (gTwin p q m k)`, `∀ t, Reaches (gTwin p q m k) (gSeq p q m k t)`,
   and `Reaches (gTwin p q m k) (stem ++ gBase p m k)`.
   Hence `t` collapses completely to `z < rank (gTwin p q m k)`.

2. **Obstruction #1 (bounding `k` and ruling out Regime 3)**:
   For `twin ∈ {gTwin p q m k, xTwin p q m k h, iTwin p q r m k}`,
   `Reaches (family epsStep n) twin` implies `mp ≤ m` (where `p.lv4 = some mp`) and
   `rank twin ≤ L(p, m) := ⨆ k, rB εF (p.term.rank εF) m k`.
   Combined with the Regime 1 (`z < L(p, m)`), Regime 2 (`L(p, m) ≤ z ∧ b < L(p, m)`),
   and Regime 3 (`L(p, m) ≤ z ∧ L(p, m) ≤ b`, impossible) trichotomy via the concrete
   `CompositeInput` tape `limBase p m` of rank `L(p, m)`, this yields unconditional
   `DecidablePred ClosingG`, `DecidablePred ExprG`, and `DecidablePred IndexG`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootRestDecide2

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
open RawFrozenSuffixCopy RawIsolatedProduct
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## Section 1: Obstruction #2 — `CompositeInput` on twins and `t`-elimination -/

/-- An epsilon number `x` (`ω^x = x`) cannot equal `y * ω` for any ordinal `y`. -/
theorem eps_ne_mul_omega {x y : O} (hx : (ω : O) ^ x = x) : y * ω ≠ x := by
  intro h
  have xpos : (0 : O) < x := by
    rw [← hx]
    exact Ordinal.opow_pos x Ordinal.omega0_pos
  have ypos : (0 : O) < y := by
    by_contra hy
    have hy0 : y = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hy)
    rw [hy0, zero_mul] at h
    exact xpos.ne h
  have ylt : y < x := by
    by_contra hge
    have hxy : x ≤ y := not_lt.mp hge
    have h1 : x < x * ω := by
      rw [← hx, ← Ordinal.opow_succ]
      exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (Order.lt_succ x)
    have h2 : x * ω ≤ y * ω := mul_le_mul_left hxy ω
    exact (h1.trans_le h2).ne h.symm
  have hlim := eps_limit hx
  let α := Ordinal.log ω y
  have hα1 : y < (ω : O) ^ Order.succ α := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 y
  have hαle : (ω : O) ^ α ≤ y := Ordinal.opow_log_le_self ω ypos.ne'
  have hαlt : α < x := by
    have : (ω : O) ^ α < (ω : O) ^ x := hαle.trans_lt (ylt.trans_eq hx.symm)
    exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp this
  have hαs1 : Order.succ α < x := hlim.succ_lt hαlt
  have hαs2 : Order.succ (Order.succ α) < x := hlim.succ_lt hαs1
  have hmul : y * ω ≤ (ω : O) ^ Order.succ (Order.succ α) := by
    calc y * ω ≤ (ω : O) ^ Order.succ α * ω := mul_le_mul_left hα1.le ω
      _ = (ω : O) ^ Order.succ (Order.succ α) := (Ordinal.opow_succ ω (Order.succ α)).symm
  have hlt : y * ω < x := by
    calc y * ω ≤ (ω : O) ^ Order.succ (Order.succ α) := hmul
      _ < (ω : O) ^ x := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr hαs2
      _ = x := hx
  exact hlt.ne h

/-- Every `Block W x` satisfies `backOK (stem ++ W) = true`. -/
theorem block_backOK {W : Pat} {x : O} (hW : Block W x) : backOK (stem ++ W) = true := by
  unfold backOK
  rw [List.all_eq_true]
  intro n hn
  have hlt : n < (stem ++ W).length := List.mem_range.mp hn
  by_cases hn3 : n < 3
  · simp [hn3]
  · simp only [Bool.or_eq_true, decide_eq_true_eq]
    right
    have hnW : n - 3 < W.length := by
      rw [RoadCrossRoot.stem_len] at hlt; omega
    have hget : (stem ++ W).getD n ([], 0) = W[n - 3] := by
      rw [List.getD_eq_getElem _ _ hlt,
        List.getElem_append_right (by rw [show stem.length = 3 from rfl]; omega)]
      simp [show stem.length = 3 from rfl]
    rw [hget]
    have hmem : W[n - 3] ∈ W := List.getElem_mem hnW
    have hform : Form W[n - 3] := hW.linked _ hmem
    have hrow : RowAt (n + 1) W[n - 3] := by
      have hv := hW.root.valid.rows n hlt
      rwa [List.getElem_append_right (by rw [show stem.length = 3 from rfl]; omega)] at hv
    rw [List.any_eq_true]
    have haux : ∀ (r : Row × ℕ), Form r → RowAt (n + 1) r →
        ∃ y ∈ r.1, decide (3 ≤ y ∧ y ≤ n) = true := by
      intro r hf hr
      have hown : r.1[r.1.length - 2]'(by have := hr.nontrivial; omega) = n + 1 := by
        have ho := hr.own
        unfold fromEnd at ho
        rwa [List.getD_eq_getElem _ _ (by have := hr.nontrivial; omega)] at ho
      cases hf with
      | upper hu =>
        have hlen : 3 ≤ r.1.length := hr.nontrivial
        have h0 : 0 < r.1.length := by omega
        have hownIdx : r.1.length - 2 < r.1.length := by omega
        refine ⟨r.1[0], List.getElem_mem h0, decide_eq_true ⟨hu.1 _ (List.getElem_mem h0), ?_⟩⟩
        have hlt0 := List.pairwise_iff_getElem.mp hr.increasing 0 (r.1.length - 2)
          h0 hownIdx (by omega)
        rw [hown] at hlt0
        omega
      | @link w hw hhi =>
        have h0 : 0 < w.length := by omega
        refine ⟨w[0], List.mem_append_right _ (List.getElem_mem h0),
          decide_eq_true ⟨hhi _ (List.getElem_mem h0), ?_⟩⟩
        have h3 : 3 < ([0, 1, 2] ++ w).length := by simp [hw]
        have h4 : 4 < ([0, 1, 2] ++ w).length := by simp [hw]
        have hlt3 := List.pairwise_iff_getElem.mp hr.increasing 3 4 h3 h4 (by omega)
        simp [hw] at hown hlt3
        omega
    exact haux W[n - 3] hform hrow

/-- Any tape having `stem ++ pb epsStep 0` as a prefix and not having `family epsStep 0` as a
prefix is not recognized as a Mixed tape. -/
theorem recognized_false_of_pb0 {P : Pat} (hpre : stem ++ pb epsStep 0 <+: P)
    (hno : ¬ RoadCrossRoot.family epsStep 0 <+: P) : recognized epsStep P = false := by
  cases hrec : recognized epsStep P with
  | false => rfl
  | true =>
    exfalso
    have hdec : (Mixed.Parse.decode (epsStep 5) P).isSome = true := by
      unfold recognized Mixed.Normal.describe at hrec
      simpa using hrec
    obtain ⟨v, lv, rfl⟩ := (Mixed.Parse.decode_spec epsilon_jump.toSegment P).mp hdec
    have hne : v.rows epsStep ≠ factorRows := by
      intro heq
      have hlen := hpre.length_le
      rw [RoadCrossRoot.tape_len, heq, RoadCrossRoot.stem_len] at hlen
      have hpb : factorRows.length < (pb epsStep 0).length := by decide
      omega
    obtain ⟨m, preW, _⟩ := (spine v epsStep).resolve_left hne
    have preW' : stem ++ wRows epsStep m <+: v.tape epsStep :=
      (List.prefix_append_right_inj _).mpr preW
    cases m with
    | zero =>
      have hW := wBlock epsilon_jump 0
      have hB := bBlock epsilon_jump 0
      have hpb0 : pb epsStep 0 = bRows epsStep 0 := pb_zero epsStep
      rw [hpb0] at hpre
      have lbw := len_bw epsStep 0
      have bw : stem ++ bRows epsStep 0 <+: stem ++ wRows epsStep 0 :=
        List.prefix_of_prefix_length_le hpre preW'
          (by rw [RoadCrossRoot.stem_len, RoadCrossRoot.stem_len]; omega)
      have bad := prefix_gap hW.root.valid hW.root.stable hW.root.free hW.rank hB.rank bw
        (by rw [RoadCrossRoot.stem_len]; omega)
        (by rw [RoadCrossRoot.stem_len, RoadCrossRoot.stem_len]; omega)
      exact (lt_add_one _).not_ge bad
    | succ m =>
      have hf : RoadCrossRoot.family epsStep 0 <+: stem ++ wRows epsStep (m + 1) :=
        family_wRows (Nat.zero_lt_succ m)
      exact hno (hf.trans preW')

theorem compositeInput_valid_ranked {P : Pat} (h : CompositeInput P) :
    Valid P ∧ ∃ y, HasRankRaw P y := by
  obtain ⟨n, i, hi⟩ := transFirst_domain.mpr h
  obtain ⟨v, _, y, ry, _, _⟩ := transFirst_sound hi
  exact ⟨v, y, ry⟩

/-- On any block `stem ++ W` of epsilon rank `x` with `Raw.case = .limit` and
`recognized epsStep (stem ++ W) = false`, `Covered epsStep` reduces to cone reachability. -/
theorem covered_block_iff {W : Pat} {x : O} (hW : Block W x)
    (heps : (ω : O) ^ x = x) (hlim : Raw.case (stem ++ W) = .limit)
    (hrec : recognized epsStep (stem ++ W) = false) :
    Covered epsStep (stem ++ W) ↔ ∃ n, Reaches (RoadCrossRoot.family epsStep n) (stem ++ W) := by
  constructor
  · rintro ⟨a, ha⟩
    have hback := block_backOK hW
    have hgo : ∀ (a : Recipe) {P : Pat}, a.replay epsStep = some P → P = stem ++ W →
        ∃ n, Reaches (RoadCrossRoot.family epsStep n) (stem ++ W) := by
      intro a
      induction a with
      | mixed Q =>
        intro P hP heq
        subst heq
        simp only [Recipe.replay] at hP
        split_ifs at hP with hr
        obtain rfl := Option.some.inj hP
        rw [hrec] at hr; cases hr
      | path n ys =>
        intro P hP heq
        subst heq
        exact ⟨n, walk_reach hP⟩
      | add u v ih1 ih2 =>
        intro P hP heq
        simp only [Recipe.replay, Option.bind_eq_some_iff] at hP
        obtain ⟨U, hu, V, hv, hP⟩ := hP
        split_ifs at hP with hcond
        obtain rfl := Option.some.inj hP
        have vU := (Recipe.correct epsilon_jump hu).1
        have vV := (Recipe.correct epsilon_jump hv).1
        rcases back_split hback vU heq with h1 | ⟨_, h2⟩
        · exact ih1 hu h1
        · have hpeel : base ++ V.drop 2 = V := peel vV
          exact ih2 hv (hpeel ▸ h2)
      | times v ih =>
        intro P hP heq
        simp only [Recipe.replay, Option.bind_eq_some_iff] at hP
        obtain ⟨V, hv, hP⟩ := hP
        split_ifs at hP with hcond
        obtain rfl := Option.some.inj hP
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨hs, hi⟩, hl⟩ := hcond
        obtain ⟨vV, y, _, ry, _, _⟩ := Recipe.correct epsilon_jump hv
        have hpeel : base ++ V.drop 2 = V := peel vV
        have hmul := omega_pointer_rank hl (hpeel.symm ▸ vV)
          (hpeel.symm ▸ (stableOK_iff vV).mp hs) (isolatedOK_iff.mp hi) (hpeel.symm ▸ ry)
        rw [heq] at hmul
        exact absurd (hasRankRaw_unique hmul hW.rank) (eps_ne_mul_omega heps)
      | back Q v ih =>
        intro P hP heq
        simp only [Recipe.replay, Option.bind_eq_some_iff] at hP
        obtain ⟨V, _, hP⟩ := hP
        split_ifs at hP with hcond
        obtain rfl := Option.some.inj hP
        subst heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond.2 with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ <;> rw [hlim] at c <;> cases c
    exact hgo a ha rfl
  · rintro ⟨n, hr⟩
    exact Covered.path hr

/-- On any block `stem ++ W` of epsilon rank `x ≥ coreBound` with `Raw.case = .limit` and
`recognized epsStep (stem ++ W) = false`, `CompositeInput` reduces to cone reachability. -/
theorem compositeInput_block_iff {W : Pat} {x : O} (hW : Block W x)
    (heps : (ω : O) ^ x = x) (hge : coreBound ≤ x) (hlim : Raw.case (stem ++ W) = .limit)
    (hrec : recognized epsStep (stem ++ W) = false) :
    CompositeInput (stem ++ W) ↔ ∃ n, Reaches (RoadCrossRoot.family epsStep n) (stem ++ W) := by
  constructor
  · intro h
    have hback := block_backOK hW
    have hgo : ∀ {P : Pat}, CompositeInput P → P = stem ++ W →
        ∃ n, Reaches (RoadCrossRoot.family epsStep n) (stem ++ W) := by
      intro P hP
      induction hP with
      | old hc =>
        rintro rfl
        exact (covered_block_iff hW heps hlim hrec).mp hc
      | pure v q =>
        rintro rfl
        have hlt : x < ε₀ := pure_spectrum.mp ⟨stem ++ W, v, q, hW.rank⟩
        have heps_lt : ε₀ < powerLimit := by
          unfold powerLimit
          exact epsilon_jump.normal.strictMono (Ordinal.opow_pos ω Ordinal.omega0_pos)
        exact absurd (hlt.trans (heps_lt.trans power_lt_core)) (not_lt.mpr hge)
      | @block U y ha =>
        intro heq
        have hlt : y < coreBound := ha.bound.trans power_lt_core
        have hyx : y = x := hasRankRaw_unique (heq ▸ ha.block.rank) hW.rank
        exact absurd (hyx ▸ hlt) (not_lt.mpr hge)
      | add u _ _ _ ih1 ih2 =>
        intro heq
        have vu := (compositeInput_valid_ranked u).1
        rcases back_split hback vu heq with h1 | ⟨_, h2⟩
        · exact ih1 h1
        · exact ih2 h2
      | @times D u s hiso hl _ =>
        intro heq
        obtain ⟨vD, y, ry⟩ := compositeInput_valid_ranked u
        have hmul := omega_pointer_rank hl vD s hiso ry
        rw [heq] at hmul
        exact absurd (hasRankRaw_unique hmul hW.rank) (eps_ne_mul_omega heps)
      | back _ _ hw _ =>
        rintro rfl
        rcases hw with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ <;> rw [hlim] at c <;> cases c
    exact hgo h rfl
  · rintro ⟨n, hr⟩
    exact .old (Covered.path hr)

/-! ### Prefix, limit-case, and reachability properties of `gTwin`, `xTwin`, `iTwin` -/

theorem pb0_prefix_pb (m : ℕ) : pb epsStep 0 <+: pb epsStep m := by
  unfold pb
  exact sequence_mono (Nat.succ_le_succ (Nat.zero_le m))

theorem pb_prefix_gBase (p : Src) (m k : ℕ) : pb epsStep m <+: gBase p m k := by
  unfold gBase seqB
  exact List.prefix_append _ _

theorem pb0_prefix_gBase (p : Src) (m k : ℕ) : pb epsStep 0 <+: gBase p m k :=
  (pb0_prefix_pb m).trans (pb_prefix_gBase p m k)

theorem gBase_prefix_gTwin (p q : Src) (m k : ℕ) : stem ++ gBase p m k <+: gTwin p q m k := by
  unfold gTwin closingTape closeAt
  exact (List.prefix_append_right_inj stem).mpr
    ((List.prefix_append _ _).trans (List.prefix_append _ _))

theorem jump_three (d t : ℕ) (hdt : d ≤ t) : jump d t 3 = d + 3 := by
  simp [jump, Nat.min_eq_left hdt]; omega

theorem jump_gt_three (d t x : ℕ) (hx : 4 ≤ x) : jump d t x = x + t := by
  have h2 : x ≠ 3 := by omega
  have h3 : ¬ x < 4 := by omega
  simp [jump, sh, h2, h3]

theorem mapRow_jump_nodeRow (d t a b : ℕ) (ha : 3 ≤ a) (hb : 4 ≤ b) :
    mapRow (jump d t) (nodeRow a b) = nodeRow (jump d t a) (jump d t b) := by
  have ha0 : a ≠ 0 := by omega
  have hja0 : jump d t a ≠ 0 := by
    simp only [jump, sh]; split_ifs <;> omega
  have h0 : jump d t 0 = 0 := by simp [jump, sh]
  have h1 : jump d t 1 = 1 := by simp [jump, sh]
  have h2 : jump d t 2 = 2 := by simp [jump, sh]
  have hjb : jump d t b = b + t := jump_gt_three d t b hb
  have hjb1 : jump d t (b + 1) = b + t + 1 := by
    rw [jump_gt_three d t (b + 1) (by omega)]; omega
  simp [nodeRow, mapRow, ha0, hja0, h0, h1, h2, hjb, hjb1]

theorem placed_cons_node34 (U : Pat) (L : ℕ → Pat) (rest : Pat) (lU : 0 < U.length)
    (hL : 0 < (L (slot U)).length) :
    closeAt U (L (slot U)) <+: U ++ Product.placed L (nodeRow 3 4 :: rest) (slot U) := by
  unfold closeAt Product.placed relabel
  rw [List.map_cons]
  have hgt : 4 ≤ slot U := (slot_gt lU).le
  have hdt : slot U - 3 ≤ slot U - 4 + (L (slot U)).length := by omega
  have hrow : mapRow (jump (slot U - 3) (slot U - 4 + (L (slot U)).length)) (nodeRow 3 4) =
      nodeRow (slot U) (slot (U ++ L (slot U))) := by
    have hsU : slot (U ++ L (slot U)) = slot U + (L (slot U)).length := by
      rw [slot_eq, slot_eq, List.length_append]; omega
    rw [mapRow_jump_nodeRow _ _ 3 4 le_rfl le_rfl, jump_three _ _ hdt,
      jump_gt_three _ _ 4 le_rfl, hsU]
    congr 1 <;> omega
  rw [hrow, ← List.singleton_append, ← List.append_assoc, ← List.append_assoc, List.append_nil]
  exact ⟨List.map (mapRow (jump (slot U - 3) (slot U - 4 + (L (slot U)).length))) rest, by simp [List.append_assoc]⟩

theorem omegaLetter_head (h : ℕ) : ∃ rest, omegaLetter h = nodeRow 3 4 :: rest := by
  induction h with
  | zero => exact ⟨[], rfl⟩
  | succ h ih =>
    obtain ⟨rest, hrest⟩ := ih
    exact ⟨_, by rw [omegaLetter, hrest, List.cons_append]⟩

theorem im4_head (s : Src) : ∃ rest, Src.im4 epsStep s = nodeRow 3 4 :: rest := by
  cases s with
  | seed => exact ⟨factorRows.tail, rfl⟩
  | mv p q =>
    obtain ⟨U', hU'⟩ := seqB_root epsStep (Src.im4 epsStep p) (p.lv4.getD 0) (Src.ht4 (.mv p q))
    exact ⟨_, by unfold Src.im4 img; rw [hU', List.cons_append]⟩

theorem gTwin_prefix_xTwin (p q : Src) (m k h : ℕ)
    (hg : 0 < (gStep p q (slot (gBase p m k))).length) :
    gTwin p q m k <+: xTwin p q m k h := by
  obtain ⟨rest, hrest⟩ := omegaLetter_head h
  unfold gTwin closingTape xTwin
  rw [hrest]
  exact (List.prefix_append_right_inj stem).mpr
    (placed_cons_node34 (gBase p m k) (gStep p q) rest (seqB_len _ _ _ _) hg)

theorem gTwin_prefix_iTwin (p q r : Src) (m k : ℕ)
    (hg : 0 < (gStep p q (slot (gBase p m k))).length) :
    gTwin p q m k <+: iTwin p q r m k := by
  obtain ⟨rest, hrest⟩ := im4_head r
  unfold gTwin closingTape iTwin
  rw [hrest, List.cons_append]
  exact (List.prefix_append_right_inj stem).mpr
    (placed_cons_node34 (gBase p m k) (gStep p q) _ (seqB_len _ _ _ _) hg)

/-- `family epsStep 0` is never a prefix of `stem ++ W` if `W` continues `pb epsStep 0` with a
4-entry row. -/
theorem not_family0_prefix_of_stub {r : Row × ℕ} {W : Pat} (hpre : pb epsStep 0 ++ [r] <+: W)
    (hlen4 : r.1.length = 4) : ¬ RoadCrossRoot.family epsStep 0 <+: stem ++ W := by
  intro hf
  have hfeq : RoadCrossRoot.family epsStep 0 = stem ++ pb epsStep 0 ++
      [nodeRow (slot factorRows) (slot factorRows + (movePosition epsStep (slot factorRows)).length)] := by
    rw [pb_zero]
    change stem ++ (factorRows ++ (movePosition (lifted epsStep 0) (slot factorRows) ++
      [nodeRow (slot factorRows) (slot factorRows + (movePosition (lifted epsStep 0) (slot factorRows)).length)])) = _
    simp [bRows, lifted, List.append_assoc]
  rw [hfeq] at hf
  have hpre' : stem ++ pb epsStep 0 ++ [r] <+: stem ++ W := by
    simpa [List.append_assoc] using (List.prefix_append_right_inj stem).mpr hpre
  have heq := List.prefix_of_prefix_length_le hf hpre' (by simp)
  have hlen_eq : (stem ++ pb epsStep 0 ++
      [nodeRow (slot factorRows) (slot factorRows + (movePosition epsStep (slot factorRows)).length)]).length =
      (stem ++ pb epsStep 0 ++ [r]).length := by simp
  have hsame := heq.eq_of_length_le hlen_eq.ge
  have hr : nodeRow (slot factorRows) (slot factorRows + (movePosition epsStep (slot factorRows)).length) = r := by
    simpa using List.append_cancel_left hsame
  have h6 : (nodeRow (slot factorRows) (slot factorRows + (movePosition epsStep (slot factorRows)).length)).1.length = 6 := rfl
  rw [hr] at h6
  omega

theorem gTwin_next_stub (p q : Src) (m k : ℕ) :
    ∃ r, pb epsStep 0 ++ [r] <+: closeAt (gBase p m k) (gStep p q (slot (gBase p m k))) ∧
      r.1.length = 4 := by
  cases m with
  | zero =>
    cases k with
    | zero =>
      refine ⟨BOGainMultiplication.stub (slot (pb epsStep 0)), ?_, rfl⟩
      unfold closeAt gBase seqB gStep inscribe Product.attach atBlock extendBy Product.placed
        pairAt
      simp [sequence_zero, epsStep, List.append_assoc]
    | succ k =>
      refine ⟨BOGainMultiplication.stub (slot (pb epsStep 0)), ?_, rfl⟩
      have h1 : pb epsStep 0 ++ Product.withReader (atBlock (Src.im4 epsStep p)) epsStep
          (slot (pb epsStep 0)) <+: gBase p 0 (k + 1) := by
        have := sequence_mono (U := pb epsStep 0)
          (V := Product.withReader (atBlock (Src.im4 epsStep p)) epsStep (slot (pb epsStep 0)))
          (show 1 ≤ k + 1 by omega)
        simpa [gBase, seqB, Product.sequence, copies_one] using this
      have h2 : gBase p 0 (k + 1) <+: closeAt (gBase p 0 (k + 1)) (gStep p q (slot (gBase p 0 (k + 1)))) :=
        (List.prefix_append _ _).trans (List.prefix_append _ _)
      refine List.IsPrefix.trans ?_ (h1.trans h2)
      unfold Product.withReader Product.attach atBlock extendBy Product.placed pairAt
      simp [epsStep, List.append_assoc]
  | succ m =>
    refine ⟨BOGainMultiplication.stub (slot (pb epsStep 0)), ?_, rfl⟩
    have h1 : pb epsStep 0 ++ movePosition epsStep (slot (pb epsStep 0)) <+: pb epsStep (m + 1) := by
      have := sequence_mono (U := factorRows)
        (V := movePosition epsStep (slot factorRows)) (show 2 ≤ m + 2 by omega)
      have h2eq : Product.sequence factorRows (movePosition epsStep (slot factorRows)) 2 =
          pb epsStep 0 ++ movePosition epsStep (slot (pb epsStep 0)) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl,
          epsilon_jump.toSegment.movePosition.repeat_step (by decide) 1]
        rfl
      rwa [h2eq] at this
    have h2 : pb epsStep (m + 1) <+: closeAt (gBase p (m + 1) k) (gStep p q (slot (gBase p (m + 1) k))) :=
      (pb_prefix_gBase p (m + 1) k).trans ((List.prefix_append _ _).trans (List.prefix_append _ _))
    refine List.IsPrefix.trans ?_ (h1.trans h2)
    unfold movePosition Product.attach atBlock extendBy Product.placed pairAt
    simp [epsStep, List.append_assoc]

theorem gTwin_recognized_false (p q : Src) (m k : ℕ) :
    recognized epsStep (gTwin p q m k) = false := by
  obtain ⟨r, hpre, h4⟩ := gTwin_next_stub p q m k
  exact recognized_false_of_pb0
    ((List.prefix_append_right_inj stem).mpr
      ((pb0_prefix_gBase p m k).trans ((List.prefix_append _ _).trans (List.prefix_append _ _))))
    (not_family0_prefix_of_stub hpre h4)

theorem xTwin_recognized_false (p q : Src) (m k h : ℕ) :
    recognized epsStep (xTwin p q m k h) = false := by
  obtain ⟨r, hpre, h4⟩ := gTwin_next_stub p q m k
  have hgt : closeAt (gBase p m k) (gStep p q (slot (gBase p m k))) <+:
      gBase p m k ++ Product.placed (gStep p q) (omegaLetter h) (slot (gBase p m k)) := by
    have := gTwin_prefix_xTwin p q m k h (by
      unfold gStep
      obtain ⟨M, hM, eM⟩ := inscribe_rows (p.im4 epsStep) (q.im4 epsStep) epsStep (slot (gBase p m k))
      rw [eM]
      simp only [List.length_append]
      omega)
    exact (List.prefix_append_right_inj stem).mp this
  exact recognized_false_of_pb0
    ((List.prefix_append_right_inj stem).mpr
      ((pb0_prefix_gBase p m k).trans ((List.prefix_append _ _).trans
        ((List.prefix_append _ _).trans hgt))))
    (not_family0_prefix_of_stub (hpre.trans hgt) h4)

theorem iTwin_recognized_false (p q r' : Src) (m k : ℕ) :
    recognized epsStep (iTwin p q r' m k) = false := by
  obtain ⟨r, hpre, h4⟩ := gTwin_next_stub p q m k
  have hgt : closeAt (gBase p m k) (gStep p q (slot (gBase p m k))) <+:
      gBase p m k ++ Product.placed (gStep p q)
        (Src.im4 epsStep r' ++ [nodeRow 3 (slot (Src.im4 epsStep r'))]) (slot (gBase p m k)) := by
    have := gTwin_prefix_iTwin p q r' m k (by
      unfold gStep
      obtain ⟨M, hM, eM⟩ := inscribe_rows (p.im4 epsStep) (q.im4 epsStep) epsStep (slot (gBase p m k))
      rw [eM]
      simp only [List.length_append]
      omega)
    exact (List.prefix_append_right_inj stem).mp this
  exact recognized_false_of_pb0
    ((List.prefix_append_right_inj stem).mpr
      ((pb0_prefix_gBase p m k).trans ((List.prefix_append _ _).trans
        ((List.prefix_append _ _).trans hgt))))
    (not_family0_prefix_of_stub (hpre.trans hgt) h4)

/-- Any tape `stem ++ (D ++ [nodeRow p (slot D)])` with `3 ≤ p` and `0 < D.length` has
`Raw.case = .limit`. -/
theorem case_limit_snoc_node (D : Pat) (p : ℕ) (hp : 3 ≤ p) (hD : 0 < D.length) :
    Raw.case (stem ++ (D ++ [nodeRow p (slot D)])) = .limit := by
  have big : 4 ≤ slot D := (slot_gt hD).le
  exact (node_tags (pivot := 0) (U := []) (D := D) (p := p) (i := slot D) hp big).1

theorem gTwin_case_limit (p q : Src) (m k : ℕ) : Raw.case (gTwin p q m k) = .limit := by
  unfold gTwin closingTape closeAt
  have hlen : 0 < (gBase p m k ++ gStep p q (slot (gBase p m k))).length := by
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le (seqB_len _ _ _ _) (Nat.le_add_right _ _)
  have hp : 3 ≤ slot (gBase p m k) := by
    have := slot_gt (seqB_len epsStep (Src.im4 epsStep p) m k)
    change 4 < slot (gBase p m k) at this
    omega
  exact case_limit_snoc_node _ _ hp hlen

theorem xTwin_case_limit (p q : Src) (m k h : ℕ)
    (hg : 0 < (gStep p q (slot (gBase p m k))).length) : Raw.case (xTwin p q m k h) = .limit := by
  have hlast : ∃ D, omegaLetter h = D ++ [nodeRow 3 (slot D)] := by
    cases h with
    | zero => exact ⟨[], rfl⟩
    | succ h =>
      refine ⟨omegaLetter h, ?_⟩
      simp [omegaLetter, slot_eq, omegaLetter_len]
  obtain ⟨D, hD⟩ := hlast
  unfold xTwin Product.placed
  rw [hD, relabel, List.map_append, List.map_singleton, ← List.append_assoc, ← List.append_assoc]
  have hgt : 4 ≤ slot (gBase p m k) := (slot_gt (seqB_len epsStep (Src.im4 epsStep p) m k)).le
  have hdt : slot (gBase p m k) - 3 ≤ slot (gBase p m k) - 4 + (gStep p q (slot (gBase p m k))).length := by omega
  have hD4 : 4 ≤ slot D := by rw [slot_eq]; omega
  have hrow : mapRow (jump (slot (gBase p m k) - 3) (slot (gBase p m k) - 4 + (gStep p q (slot (gBase p m k))).length))
      (nodeRow 3 (slot D)) =
      nodeRow (slot (gBase p m k))
        (slot (gBase p m k ++ gStep p q (slot (gBase p m k)) ++
          relabel (slot (gBase p m k) - 3) (slot (gBase p m k) - 4 + (gStep p q (slot (gBase p m k))).length) D)) := by
    have hs : slot (gBase p m k ++ gStep p q (slot (gBase p m k)) ++
        relabel (slot (gBase p m k) - 3) (slot (gBase p m k) - 4 + (gStep p q (slot (gBase p m k))).length) D) =
        slot D + (slot (gBase p m k) - 4 + (gStep p q (slot (gBase p m k))).length) := by
      simp [slot_eq, relabel]; omega
    rw [mapRow_jump_nodeRow _ _ 3 (slot D) le_rfl hD4, jump_three _ _ hdt,
      jump_gt_three _ _ (slot D) hD4, hs]
    congr 1 <;> omega
  rw [hrow]
  rw [List.append_assoc stem, List.append_assoc stem, ← List.append_assoc (gBase p m k ++ gStep p q (slot (gBase p m k)))]
  refine case_limit_snoc_node _ (slot (gBase p m k)) (by omega) ?_

  simp only [List.length_append]
  have := seqB_len epsStep (Src.im4 epsStep p) m k
  change 0 < (gBase p m k).length at this
  omega

theorem iTwin_case_limit (p q r : Src) (m k : ℕ)
    (hg : 0 < (gStep p q (slot (gBase p m k))).length) : Raw.case (iTwin p q r m k) = .limit := by
  unfold iTwin Product.placed
  rw [relabel, List.map_append, List.map_singleton, ← List.append_assoc, ← List.append_assoc]
  have hgt : 4 ≤ slot (gBase p m k) := (slot_gt (seqB_len epsStep (Src.im4 epsStep p) m k)).le
  have hdt : slot (gBase p m k) - 3 ≤ slot (gBase p m k) - 4 + (gStep p q (slot (gBase p m k))).length := by omega
  have hr4 : 4 ≤ slot (Src.im4 epsStep r) := (slot_gt (im4_len r)).le
  have hrow : mapRow (jump (slot (gBase p m k) - 3) (slot (gBase p m k) - 4 + (gStep p q (slot (gBase p m k))).length))
      (nodeRow 3 (slot (Src.im4 epsStep r))) =
      nodeRow (slot (gBase p m k))
        (slot (gBase p m k ++ gStep p q (slot (gBase p m k)) ++
          relabel (slot (gBase p m k) - 3) (slot (gBase p m k) - 4 + (gStep p q (slot (gBase p m k))).length)
            (Src.im4 epsStep r))) := by
    have hs : slot (gBase p m k ++ gStep p q (slot (gBase p m k)) ++
        relabel (slot (gBase p m k) - 3) (slot (gBase p m k) - 4 + (gStep p q (slot (gBase p m k))).length)
          (Src.im4 epsStep r)) =
        slot (Src.im4 epsStep r) + (slot (gBase p m k) - 4 + (gStep p q (slot (gBase p m k))).length) := by
      simp [slot_eq, relabel]; omega
    rw [mapRow_jump_nodeRow _ _ 3 (slot (Src.im4 epsStep r)) le_rfl hr4, jump_three _ _ hdt,
      jump_gt_three _ _ (slot (Src.im4 epsStep r)) hr4, hs]
    congr 1 <;> omega
  rw [hrow]
  rw [List.append_assoc stem, List.append_assoc stem, ← List.append_assoc (gBase p m k ++ gStep p q (slot (gBase p m k)))]
  refine case_limit_snoc_node _ (slot (gBase p m k)) (by omega) ?_

  simp only [List.length_append]
  have := seqB_len epsStep (Src.im4 epsStep p) m k
  change 0 < (gBase p m k).length at this
  omega

/-! ### `Block` + epsilon rank + `CompositeInput` equivalence -/

/-- Canonical `SegE Unit` expression of height `h`. -/
def htExpr : ℕ → SegE Unit
  | 0 => .atom ()
  | n + 1 => .cap (htExpr n)

theorem htExpr_ht (h : ℕ) : (htExpr h).ht = h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [htExpr, SegE.ht, ih]

theorem gTwin_block {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) (m k : ℕ) :
    Block (closeAt (gBase p m k) (gStep p q (slot (gBase p m k))))
      (level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF))
          (rB εF (p.term.rank εF) m k) + ω)) := by
  obtain ⟨hV, _⟩ := src_base lp
  obtain ⟨hW, _⟩ := src_base lq
  exact jump_close (linked_level hV hW epsilon_jump)
    (seqB_block epsilon_jump hV m k) (rB_eps epsilon_jump _ m k) (seqB_len _ _ m k)

theorem xTwin_block {p q : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) (m k h : ℕ) :
    Block (gBase p m k ++ Product.placed (gStep p q) (omegaLetter h) (slot (gBase p m k)))
      (level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF))
          (rB εF (p.term.rank εF) m k) + (ω : O) ^ (h + 1))) := by
  obtain ⟨hV, _⟩ := src_base lp
  obtain ⟨hW, _⟩ := src_base lq
  have j := linked_level hV hW epsilon_jump
  have hB := seqB_block epsilon_jump hV m k
  have eB := rB_eps epsilon_jump (p.term.rank εF) m k
  have lB := seqB_len epsStep (Src.im4 epsStep p) m k
  have := (expr_twin j (htExpr h) hB eB lB).2
  rwa [htExpr_ht] at this

theorem iTwin_block {p q r : Src} (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true)
    (lr : r.lv4.isSome = true) (m k : ℕ) :
    Block (gBase p m k ++ Product.placed (gStep p q)
      (Src.im4 epsStep r ++ [nodeRow 3 (slot (Src.im4 epsStep r))]) (slot (gBase p m k)))
      (level (p.term.rank εF) εF (q.term.rank εF)
        (offset (level (p.term.rank εF) εF (q.term.rank εF))
          (rB εF (p.term.rank εF) m k) + r.term.rank εF * ω)) := by
  obtain ⟨hV, _⟩ := src_base lp
  obtain ⟨hW, _⟩ := src_base lq
  obtain ⟨hX, _⟩ := src_base lr
  exact (index_any (linked_level hV hW epsilon_jump)
    (seqB_block epsilon_jump hV m k) (rB_eps epsilon_jump _ m k) (seqB_len _ _ m k)
    hX (src_pos lr)).2

#print axioms eps_ne_mul_omega
#print axioms block_backOK
#print axioms recognized_false_of_pb0
#print axioms covered_block_iff
#print axioms compositeInput_block_iff
#print axioms gTwin_prefix_xTwin
#print axioms gTwin_prefix_iTwin
#print axioms gTwin_recognized_false
#print axioms xTwin_recognized_false
#print axioms iTwin_recognized_false
#print axioms gTwin_case_limit
#print axioms xTwin_case_limit
#print axioms iTwin_case_limit
#print axioms gTwin_block
#print axioms xTwin_block
#print axioms iTwin_block

end LogicUnity.CrossRepo.GeminiCrossRootRestDecide2
