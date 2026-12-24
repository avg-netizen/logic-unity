import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootBasesZeta

/-!
# CROSS-ROOT: Refutation of `CompareC` and `CompareA`, and a strictly larger sound comparison

This file resolves Item #17 of `BLOCKED-OPUS56.md` (`Open.CompareC` and `Open.CompareA`):
1. **Refutation of `Open.CompareA`** (`not_compareA`): `Wide.newA` (24 rows, in `OrdA`) has neither
   a term (`¬ HasT`, `¬ OrdW`) nor a `tabS`-name (`¬ HasN tabS`), so `Wide.cmpJ tabS` is silent on
   `(Wide.newA, Q)` for every `Q`. In addition, `(Wide.stubP, selfT 0)` is a mixed `OrdW`-vs-`OrdK`
   pair on which `Wide.cmpJ tabS` is silent for every budget.
2. **Refutation of `Open.CompareC`** (`not_compareC`): `badC := stem ++ product zetaRows (pb epsStep 0)`
   (19 rows) belongs to `OrdC` with rank `Calc.zr εF 1`, has neither a term (`¬ HasT`, `¬ OrdW`) nor
   a `tabS`-name (`¬ HasN tabS`, `¬ NamedC tabS`) because `zetaRows` has rank `deriv ε 0 ∈ (ε_(ε₀), coreBound)`
   outside `Cl tabS`, so `cmpC tabS` and `Wide.cmpJ tabS` are silent on `(badC, Q)` for every `Q`.
3. **A strictly larger sound comparison** (`cmpExt`): adds (a) a sound epsilon-absorption rule
   in block naming (`blkNmExt` / `nameExt`) using `expR_eps` and `mul_absorb`, and (b) a middle-tape
   bridge `cmpWToN` between `OrdW` (`valWF`) and named tapes (`nameExt`). `cmpExt` is sound on all
   ranked tapes (`cmpExt_spec`), extends `Wide.cmpJ tabS` and `cmpC tabS` (`cmpExt_extends_cmpJ`),
   and answers on `(badC, badC)`, `(badC, selfT 0)`, `(Wide.newA, Wide.newA)`, `(Wide.newA, selfT 0)`,
   `(badC, Wide.newA)`, and `(Wide.stubP, selfT 0)`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootCompareGap2
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
  (Some' AtomsOk Cl opR opR_sound opR_settles opR_only cl_gap cl_pos opens_eps
   zetaRows zeta_rank zeta_reached tower_succ tower_strict tower_sup
   childOf childOf_iff unLift expR expR_eps mul_absorb zetaWalk zetaWalk_rank zeta_order dBase dBase_jump
   lowT_iff)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer pathLeaf_sound)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc (stableOK isolatedOK firstSome firstSome_some firstSome_hits)
open LogicUnity.CrossRepo.RoadCrossRoot.Joint (JointInput compJ nameJ leafJ)
open LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.CrossRepo.RoadCrossRoot.Comp (hasT_iff_ordP Comparable cmpJ_where)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## 0. Bounds on `deriv ε 0` and non-closure in `tabS` -/

theorem core_denotes_dBase : denotesE dBase (0, [.cut 8]) coreBound := by
  refine ⟨stem ++ factorRows, ?_, factor_block.rank⟩
  decide +kernel

theorem zeta_lt_core : deriv (fun x : O => ε_ x) 0 < coreBound := by
  have h := cmpE_spec dBase_jump zetaWalk_rank core_denotes_dBase
  rw [zeta_order.1] at h
  exact h

theorem eps_e0_lt_zeta : ε_ (ε₀) < deriv (fun x : O => ε_ x) 0 := by
  have h2 : Compose.tower 2 = ε_ (ε₀) := by
    rw [tower_succ, tower_succ]
    change ε_ (ε_ 0) = ε_ (ε₀)
    rfl
  rw [← h2, ← tower_sup]
  exact (tower_strict (by decide : 2 < 3)).trans_le (Ordinal.le_iSup Compose.tower 3)

theorem zeta_pos : (0 : O) < deriv (fun x : O => ε_ x) 0 :=
  (epsilon_pos (ε₀)).trans eps_e0_lt_zeta

theorem zeta_not_cl : ¬ Cl tabS (deriv (fun x : O => ε_ x) 0) := by
  intro h
  have := (cl_gap epsilon_jump epsilon_jump opens_eps opens_eps zeta_lt_core).mp h
  exact eps_e0_lt_zeta.not_gt this

/-! ## 1. General non-naming lemmas above `coreBound` -/

/-- Decidable check that `P` does not match the `omegaName` clause of `compJ`. -/
def noOmega (P : Pat) : Bool :=
  let D := P.dropLast.drop 2
  !(decide (P = omegaPointer D) &&
    stableOK (base ++ D) &&
    isolatedOK D &&
    decide (0 < D.length))

/-- Decidable check that `P` does not match any `sumAt` split of `compJ`. -/
def noSum (P : Pat) : Bool :=
  (List.range P.length).all fun c =>
    let U := P.take c
    let D := unLift (c - 2) (P.drop c)
    !(decide (2 < c ∧ c < P.length) &&
      decide (P = inflate U D) &&
      stableOK U &&
      isolatedOK D)

/-- Decidable check that `U` is not a `ready` self-power and every product/power cut has left factor `F`. -/
def cutOnly (F U : Pat) : Bool :=
  !decide (U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast) &&
  (List.range U.length).all fun i =>
    !(decide (0 < i ∧ i < U.length) &&
      (decide (U = product (U.take i) (unlayer 0 i (U.drop i))) ||
       decide (U = layer 1 (U.take i) (unlayer 1 i (U.drop i))))) ||
    decide (U.take i = F)

/-- Any block named by `blkNm` belongs to `BlkC`. -/
theorem blkNm_toC {A : ℕ → Pat} {f : ℕ} (ok : AtomsOk epsStep A) :
    ∀ k {U i}, blkNm A f k U = some i → BlkC U
  | 0, _, _, h => by cases h
  | k + 1, U, i, h => by
    have ih := @blkNm_toC A f ok k
    unfold blkNm at h
    rcases Compose.Tm.orElse_cases h with h | h
    · rcases Compose.Tm.orElse_cases h with h | h
      · rcases Compose.Tm.orElse_cases h with h | h
        · unfold leafN at h
          split at h
          · next c => exact .leaf (leafCB_iff.mp c)
          · cases h
        · unfold selfA at h
          split at h
          · next q =>
            obtain ⟨a, ha, _⟩ := Option.bind_eq_some_iff.mp h
            rw [q.2]; exact .self (ih ha) q.1
          · cases h
      · obtain ⟨c, hc⟩ := firstSome_some h
        unfold cutA at hc
        split at hc
        · next q =>
          obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.mp hc
          obtain ⟨b, hb, _⟩ := Option.bind_eq_some_iff.mp hc
          rw [q.2, layer_mul]; exact .mul (ih ha) (ih hb)
        · cases hc
    · obtain ⟨c, hc⟩ := firstSome_some h
      unfold cutA at hc
      split at hc
      · next q =>
        obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.mp hc
        obtain ⟨b, hb, _⟩ := Option.bind_eq_some_iff.mp hc
        rw [q.2]; exact .pow (ih ha) (ih hb) (List.ne_nil_of_length_pos (by rw [List.length_take]; omega))
      · cases hc

/-- A block `U` with `HasRankRaw (stem ++ U) (Calc.zr εF 1)` that is not in the chain cone and whose
    only product/power cuts have left factor `F` cannot be named by `blkNm tabS` if `F` cannot be a
    left factor in `blkNm tabS`. -/
theorem blkNm_none_at_zr1 {F U : Pat} {f : ℕ}
    (r : HasRankRaw (stem ++ U) (Calc.zr εF 1))
    (p : (endF (tapeFuel (stem ++ U).length) (stem ++ U)).isSome = false)
    (hcut : cutOnly F U = true)
    (hF : ∀ k i x, blkNm tabS f k F = some i → Block F x → ¬ Cl tabS x) :
    ∀ k i, blkNm tabS f k U ≠ some i := by
  have o : ¬ OrdP (stem ++ U) := by
    refine index_outP (s := 0) (omega0_pos.trans omega_zr) ?_
    rw [add_zero, Calc.Gen.zr_eps]; exact r
  have p' : (endpointQ (tapeFuel (stem ++ U).length) (stem ++ U)).isSome = false := by
    rwa [endF_eq] at p
  have hl : leafCB U = false := by
    by_contra h
    rcases leafCB_iff.mp (Bool.eq_true_of_not_eq_false h) with t | t | t | t
    · exact o (.block (.tree t))
    · exact o (.block (.asm t))
    · exact (GapT.rank (P := stem ++ U) ⟨rfl, t⟩ r).not_gt core_lt_zr
    · have := pathK.mpr t.2
      rw [p'] at this; cases this
  unfold cutOnly at hcut
  obtain ⟨hs1, hs2⟩ := Bool.and_eq_true_iff.mp hcut
  intro k i h
  cases k with
  | zero => cases h
  | succ k =>
    unfold blkNm at h
    rcases Compose.Tm.orElse_cases h with h | h
    · rcases Compose.Tm.orElse_cases h with h | h
      · rcases Compose.Tm.orElse_cases h with h | h
        · unfold leafN at h
          rw [hl] at h; cases h
        · unfold selfA at h
          split at h
          · next q =>
            have : decide (U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast) = true := decide_eq_true q
            rw [this] at hs1; cases hs1
          · cases h
      · obtain ⟨c, hc⟩ := firstSome_some h
        unfold cutA at hc
        split at hc
        · next q =>
          have hm : c ∈ List.range U.length := List.mem_range.mpr q.1.2
          have ht := List.all_eq_true.mp hs2 c hm
          obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.mp hc
          obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.mp hc
          obtain ⟨m, hm', _⟩ := Option.bind_eq_some_iff.mp hc
          obtain ⟨x, bx, cx⟩ := blkNm_sound tabS_ok k ha
          obtain ⟨y, by_, cy⟩ := blkNm_sound tabS_ok k hb
          obtain ⟨hclx, _⟩ := opR_only tabS_ok epsilon_jump cx.1 cy.1 hm'
          rcases Bool.or_eq_true_iff.mp ht with ht | ht
          · have ht := (Bool.not_eq_true' _).mp ht
            have hq2 : U = product (U.take c) (unlayer 0 c (U.drop c)) := by
              simpa [layer_mul] using q.2
            have h1 : decide (0 < c ∧ c < U.length) = true := decide_eq_true q.1
            have h2 : decide (U = product (U.take c) (unlayer 0 c (U.drop c))) = true := decide_eq_true hq2
            rw [h1, h2] at ht; cases ht
          · have htake : U.take c = F := of_decide_eq_true ht
            rw [htake] at ha bx
            exact hF k a x ha bx hclx
        · cases hc
    · obtain ⟨c, hc⟩ := firstSome_some h
      unfold cutA at hc
      split at hc
      · next q =>
        have hm : c ∈ List.range U.length := List.mem_range.mpr q.1.2
        have ht := List.all_eq_true.mp hs2 c hm
        obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.mp hc
        obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.mp hc
        obtain ⟨m, hm', _⟩ := Option.bind_eq_some_iff.mp hc
        obtain ⟨x, bx, cx⟩ := blkNm_sound tabS_ok k ha
        obtain ⟨y, by_, cy⟩ := blkNm_sound tabS_ok k hb
        obtain ⟨hclx, _⟩ := opR_only tabS_ok epsilon_jump cx.1 cy.1 hm'
        rcases Bool.or_eq_true_iff.mp ht with ht | ht
        · have ht := (Bool.not_eq_true' _).mp ht
          have h1 : decide (0 < c ∧ c < U.length) = true := decide_eq_true q.1
          have h2 : decide (U = layer 1 (U.take c) (unlayer 1 c (U.drop c))) = true := decide_eq_true q.2
          rw [h1, h2] at ht; simp at ht
        · have htake : U.take c = F := of_decide_eq_true ht
          rw [htake] at ha bx
          exact hF k a x ha bx hclx
      · cases hc

/-- Single-step non-naming lemma for `compJ (clauseC tabS)` on any tape `P` with rank `> coreBound`
    outside `OrdP`, not in the chain cone, without `omega`/`sum` splits, and whose block suffix is
    not named by `blkNm tabS`. -/
theorem compJ_above_core_step {P : Pat} {rx : O} {fuel k : ℕ} {i : CutAddr}
    (r : HasRankRaw P rx)
    (hgt : coreBound < rx)
    (o : ¬ OrdP P)
    (p : (endF (tapeFuel P.length) P).isSome = false)
    (ho : noOmega P = true)
    (hs : noSum P = true)
    (hblk : ∀ f i', P = stem ++ P.drop 3 → blkNm tabS f P.length (P.drop 3) ≠ some i')
    (h : compJ (clauseC tabS) fuel (k + 1) P = some i) :
    ∃ Q j, childOf P = some Q ∧ compJ (clauseC tabS) fuel k Q = some j := by
  have p' : (endpointQ (tapeFuel P.length) P).isSome = false := by
    rwa [endF_eq] at p
  unfold compJ at h
  split at h
  swap; · cases h
  next hv =>
  have v : Valid P := valid_iff_syntax.mpr hv
  rcases Compose.Tm.orElse_cases h with h | h
  · rcases Compose.Tm.orElse_cases h with h | h
    · rcases Compose.Tm.orElse_cases h with h | h
      · rcases Compose.Tm.orElse_cases h with h | h
        · rcases Compose.Tm.orElse_cases h with h | h
          · -- pureName
            unfold Compose.pureName at h
            split at h
            · next hp => exact absurd (.clear v (pure_clear v hp)) o
            · cases h
          · -- blockName
            unfold Compose.blockName at h
            split at h
            · next e =>
              obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
              split at h
              · next hl =>
                have hr := Compose.Tm.expo_reads (fun h => pathLeaf_sound epsilon_jump fuel h) _ hA
                have rk := hr.2.rank
                rw [← e] at rk
                have heq := hasRankRaw_unique rk r
                have hlt : (ω : O) ^ Compose.Tm.val A < rx :=
                  (Calc.powerLimit_omega (lowT_iff.mp hl)).trans_le power_low
                    |>.trans eps_e0_lt_zeta |>.trans zeta_lt_core |>.trans hgt
                exact absurd heq hlt.ne
              · cases h
            · cases h
        · -- omegaName
          unfold Compose.omegaName at h
          dsimp only at h
          split at h
          · next hc =>
            unfold noOmega at ho
            dsimp only at ho
            have h1 : decide (P = omegaPointer (P.dropLast.drop 2)) = true := decide_eq_true hc.1
            have h4 : decide (0 < (P.dropLast.drop 2).length) = true := decide_eq_true hc.2.2.2
            rw [h1, hc.2.1, hc.2.2.1, h4] at ho
            cases ho
          · cases h
      · -- sumAt
        obtain ⟨c, hc⟩ := firstSome_some h
        unfold Compose.sumAt at hc
        dsimp only at hc
        split at hc
        · next hq =>
          have hm : c ∈ List.range P.length := List.mem_range.mpr hq.1.2
          have hno := List.all_eq_true.mp hs c hm
          dsimp only at hno
          have h1 : decide (2 < c ∧ c < P.length) = true := decide_eq_true hq.1
          have h2 : decide (P = inflate (P.take c) (unLift (c - 2) (P.drop c))) = true := decide_eq_true hq.2.1
          rw [h1, h2, hq.2.2.1, hq.2.2.2] at hno
          cases hno
        · cases hc
    · -- backName
      unfold Compose.backName at h
      obtain ⟨Q, hQ, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨j, hj, _⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨Q, j, hQ, hj⟩
  · -- leafJ
    unfold leafJ at h
    rcases Compose.Tm.orElse_cases h with h | h
    · unfold Compose.leafName at h
      rcases Compose.Tm.orElse_cases h with h | h
      · have hreach : ∃ n, Reaches (family epsStep n) P :=
          (endpointE_iff epsilon_jump).mp ⟨fuel, i, h⟩
        have := pathK.mpr hreach
        rw [p'] at this; cases this
      · obtain ⟨j, hj, _⟩ := Option.map_eq_some_iff.mp h
        unfold transMixedQ at hj
        obtain ⟨u, hu, _⟩ := Option.bind_eq_some_iff.mp hj
        have hrec : Calc.recognized epsStep P = true := by
          unfold Calc.recognized; rw [hu]; rfl
        obtain ⟨U, he, ht⟩ := mixed_tree hrec
        exact absurd (he ▸ .block (.tree ht)) o
    · obtain ⟨c, hc⟩ := firstSome_some h
      unfold clauseC at hc
      rcases Compose.Tm.orElse_cases hc with hc | hc
      · unfold clauseK at hc
        rcases Compose.Tm.orElse_cases hc with hc | hc
        · rcases Compose.Tm.orElse_cases hc with hc | hc
          · -- treeC
            unfold treeC at hc
            split at hc
            · next he =>
              obtain ⟨D, hD, _⟩ := Option.bind_eq_some_iff.mp hc
              have htb : TreeBase (P.drop 3) := by
                rcases Compose.Tm.orElse_cases hD with hf | hd
                · unfold treeF at hf
                  obtain ⟨s, _, hs⟩ := Option.bind_eq_some_iff.mp hf
                  split at hs
                  · next hsr => exact ⟨s, hsr, by rw [hs]; rfl⟩
                  · cases hs
                · obtain ⟨s, _, hsr, hsd⟩ := (treeD_iff _ _ _).mp hd
                  exact ⟨s, hsr, by rw [hsd]; rfl⟩
              exact absurd (he ▸ .block (.tree htb)) o
            · cases hc
          · -- clearName
            unfold DotCrossRootJunkWord.clearName at hc
            obtain ⟨n, hn, _⟩ := Option.bind_eq_some_iff.mp hc
            have hns := DotCrossRootJunkWord.noteFor_sound hn
            exact absurd (.clear hns.1 hns.2.1) o
        · -- gapN
          unfold gapN at hc
          split at hc
          · next he =>
            obtain ⟨A, hA, _⟩ := Option.bind_eq_some_iff.mp hc
            have hgap : GapT P := ⟨he, by rw [hA]; rfl⟩
            exact absurd (GapT.rank hgap r) hgt.not_gt
          · cases hc
      · -- blkNm
        split at hc
        · next he => exact absurd hc (hblk c i he)
        · cases hc

/-- Two-step non-naming lemma at rank `Calc.zr εF 1`: when `P` has a single unary child `Pc` with
    `childOf Pc = none`, and both `P` and `Pc` satisfy the structural hypotheses above, `¬ HasN tabS P`. -/
theorem not_hasN_of_one_child {F P Pc : Pat}
    (r : HasRankRaw P (Calc.zr εF 1))
    (hc : childOf P = some Pc)
    (hcc : childOf Pc = none)
    (p1 : (endF (tapeFuel P.length) P).isSome = false)
    (p2 : (endF (tapeFuel Pc.length) Pc).isSome = false)
    (ho1 : noOmega P = true) (hs1 : noSum P = true) (hcut1 : cutOnly F (P.drop 3) = true)
    (ho2 : noOmega Pc = true) (hs2 : noSum Pc = true) (hcut2 : cutOnly F (Pc.drop 3) = true)
    (hF : ∀ f k' i' x, blkNm tabS f k' F = some i' → Block F x → ¬ Cl tabS x) :
    ¬ HasN tabS P := by
  have oP : ¬ OrdP P := by
    refine index_outP (s := 0) (omega0_pos.trans omega_zr) ?_
    rw [add_zero, Calc.Gen.zr_eps]; exact r
  rintro ⟨m, hm⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hm
  obtain ⟨k, hk⟩ := firstSome_some hi
  cases k with
  | zero => cases hk
  | succ k =>
    obtain ⟨Q, j, hQ, hj⟩ := compJ_above_core_step r core_lt_zr oP p1 ho1 hs1
      (fun f i' he => blkNm_none_at_zr1 (by rwa [← he]) (by rwa [← he]) hcut1 (hF f) P.length i') hk
    rw [hc] at hQ
    obtain rfl := Option.some.inj hQ
    cases k with
    | zero => cases hj
    | succ k =>
      have rc : HasRankRaw Pc (Calc.zr εF 1) := by
        obtain ⟨_, x, rx, _⟩ := Joint.compJ_sound Joint.all_closed (fun _ h => clauseC_sound tabS_ok h) m (k + 1) trivial hj
        have q := hasRankRaw_unique (unary_rank (childOf_iff.mp hc) rx) r
        split at q
        · exact absurd (q ▸ lt_add_one x) (fun l => (level_add l).ne q)
        · exact q ▸ rx
      have oPc : ¬ OrdP Pc := by
        refine index_outP (s := 0) (omega0_pos.trans omega_zr) ?_
        rw [add_zero, Calc.Gen.zr_eps]; exact rc
      obtain ⟨R, _, hR, _⟩ := compJ_above_core_step rc core_lt_zr oPc p2 ho2 hs2
        (fun f i' he => blkNm_none_at_zr1 (by rwa [← he]) (by rwa [← he]) hcut2 (hF f) Pc.length i') hj
      rw [hcc] at hR; cases hR

/-! ## 2. Refutation of `Open.CompareA` and silent pairs in `cmpJ tabS` -/

theorem newA_not_hasN : ¬ HasN tabS Wide.newA := by
  refine not_hasN_of_one_child (F := Wide.stubB.rows) Wide.newA_rank Wide.newAc_eq
    (by decide +kernel) Wide.newA_end Wide.newAc_end
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro f k i x hi _ _
  exact Wide.stub_blk (blkNm_toC tabS_ok k hi)

theorem newA_not_hasT : ¬ HasT Wide.newA := fun h =>
  Wide.newA_outW (Wide.ordP_ordW (hasT_iff_ordP.mp h))

/-- `Wide.cmpJ tabS` is silent on `(Wide.newA, Q)` and `(Q, Wide.newA)` for every tape `Q` and budget `f`. -/
theorem cmpJ_none_newA (f : ℕ) (Q : Pat) :
    Wide.cmpJ tabS f Wide.newA Q = none ∧ Wide.cmpJ tabS f Q Wide.newA = none := by
  constructor
  · refine Option.eq_none_iff_forall_ne_some.mpr fun o ho => ?_
    have h := (cmpJ_where (P := Wide.newA) (Q := Q)).mp ⟨f, by rw [ho]; rfl⟩
    rcases h with ⟨hw, _⟩ | ⟨hn, _⟩ | ⟨ht, _⟩ | ⟨_, hn, _⟩
    · exact Wide.newA_outW hw
    · exact newA_not_hasN hn
    · exact newA_not_hasT ht
    · exact newA_not_hasN hn
  · refine Option.eq_none_iff_forall_ne_some.mpr fun o ho => ?_
    have h := (cmpJ_where (P := Q) (Q := Wide.newA)).mp ⟨f, by rw [ho]; rfl⟩
    rcases h with ⟨_, hw⟩ | ⟨_, hn⟩ | ⟨_, hn, _⟩ | ⟨ht, _⟩
    · exact Wide.newA_outW hw
    · exact newA_not_hasN hn
    · exact newA_not_hasN hn
    · exact newA_not_hasT ht

/-- **Refutation of `Open.CompareA`**: `Wide.cmpJ tabS` does not answer on all pairs of `OrdA`. -/
theorem not_compareA : ¬ Open.CompareA := by
  intro h
  obtain ⟨f, hf⟩ := h Wide.newA Wide.newA Wide.newA_in Wide.newA_in
  rw [(cmpJ_none_newA f Wide.newA).1] at hf
  cases hf

/-- Rank of `Wide.stubP` (`ε_(coreBound + ω^ω)`). -/
theorem stubP_rank : HasRankRaw Wide.stubP (ε_ (coreBound + (ω : O) ^ (ω : O))) := by
  obtain ⟨a, ha, hv⟩ := Wide.stub_ex
  have b := (Wide.Bl.reads _ ha).2
  rw [Wide.vat, hv, omega0_opow_epsilon] at b
  exact b.rank

theorem stubP_not_hasT : ¬ HasT Wide.stubP := fun h =>
  Wide.stubP_out.2 (OrdP.toC (hasT_iff_ordP.mp h))

theorem stubP_not_hasN : ¬ HasN tabS Wide.stubP := by
  have hgt : coreBound < ε_ (coreBound + (ω : O) ^ (ω : O)) := by
    have h1 : (coreBound : O) < coreBound + (ω : O) ^ (ω : O) :=
      lt_add_of_pos_right coreBound (opow_pos _ omega0_pos)
    exact h1.trans_le (epsilon_jump.normal.strictMono.id_le _)
  have o : ¬ OrdP Wide.stubP := fun h => Wide.stubP_out.2 h.toC
  rintro ⟨m, hm⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hm
  obtain ⟨k, hk⟩ := firstSome_some hi
  cases k with
  | zero => cases hk
  | succ k =>
    obtain ⟨Q, _, hQ, _⟩ := compJ_above_core_step stubP_rank hgt o
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun f i' _ hblk => Wide.stub_blk (blkNm_toC tabS_ok _ hblk)) hk
    have hnone : childOf Wide.stubP = none := by decide +kernel
    rw [hnone] at hQ; cases hQ

/-- A literal mixed `OrdW`-vs-`OrdK` silent pair: `Wide.stubP` is in `OrdW` and `selfT 0` is in `OrdK`,
    yet `Wide.cmpJ tabS` returns `none` for every budget `f`. -/
theorem stubP_selfT_silent (f : ℕ) :
    Wide.cmpJ tabS f Wide.stubP (selfT 0) = none ∧ Wide.cmpJ tabS f (selfT 0) Wide.stubP = none := by
  constructor
  · refine Option.eq_none_iff_forall_ne_some.mpr fun o ho => ?_
    have h := (cmpJ_where (P := Wide.stubP) (Q := selfT 0)).mp ⟨f, by rw [ho]; rfl⟩
    rcases h with ⟨_, hw⟩ | ⟨hn, _⟩ | ⟨ht, _⟩ | ⟨_, hn, _⟩
    · exact Wide.selfT_outW.2 hw
    · exact stubP_not_hasN hn
    · exact stubP_not_hasT ht
    · exact stubP_not_hasN hn
  · refine Option.eq_none_iff_forall_ne_some.mpr fun o ho => ?_
    have h := (cmpJ_where (P := selfT 0) (Q := Wide.stubP)).mp ⟨f, by rw [ho]; rfl⟩
    rcases h with ⟨hw, _⟩ | ⟨_, hn⟩ | ⟨_, hn, _⟩ | ⟨ht, _⟩
    · exact Wide.selfT_outW.2 hw
    · exact stubP_not_hasN hn
    · exact stubP_not_hasN hn
    · exact stubP_not_hasT ht

/-! ## 3. Counterexample `badC` and refutation of `Open.CompareC` -/

/-- The 19-row tape `stem ++ product zetaRows (pb epsStep 0)` in `OrdC`, outside `NamedC tabS` and `OrdW`. -/
def badC : Pat := stem ++ product zetaRows (Calc.pb epsStep 0)
def badCc : Pat := (childOf badC).getD []

theorem badC_len : badC.length = 19 := by decide +kernel
theorem badCc_eq : childOf badC = some badCc := by decide +kernel
theorem badC_ordC : OrdC badC :=
  BlkC.ordC (.mul (.leaf (.cone ⟨zeta_rank.linked, 0, zeta_reached epsilon_jump⟩)) (.leaf (.cone (pb_cone 0))))

theorem badC_rank : HasRankRaw badC (Calc.zr εF 1) := by
  have r := (zeta_rank.mul (Calc.pb_block epsilon_jump 0)).rank
  have heps : (ω : O) ^ Calc.zr εF 1 = Calc.zr εF 1 := by
    have := omega0_opow_epsilon (Calc.zr εF 1)
    rwa [Calc.Gen.zr_eps] at this
  have hlt : deriv (fun x : O => ε_ x) 0 < Calc.zr εF 1 := zeta_lt_core.trans core_lt_zr
  have he : deriv (fun x : O => ε_ x) 0 * Calc.zr εF (0 + 1) = Calc.zr εF 1 :=
    mul_absorb heps zeta_pos hlt
  rwa [he] at r

theorem badC_not_ordW : ¬ Wide.OrdW badC := fun h =>
  Wide.zr_outW ⟨badC, h, badC_rank⟩

theorem badC_not_hasT : ¬ HasT badC := fun h =>
  badC_not_ordW (Wide.ordP_ordW (hasT_iff_ordP.mp h))

theorem badC_not_hasN : ¬ HasN tabS badC := by
  refine not_hasN_of_one_child (F := zetaRows) badC_rank badCc_eq
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro f k i x _ bx hcl
  have heq : x = deriv (fun a : O => ε_ a) 0 := hasRankRaw_unique bx.rank zeta_rank.rank
  exact zeta_not_cl (heq ▸ hcl)

theorem badC_not_namedC : ¬ NamedC tabS badC := fun h =>
  badC_not_hasN (h.hasN tabS_ok)

/-- `cmpC tabS` is silent on `(badC, Q)` and `(Q, badC)` for every tape `Q` and budget `f`. -/
theorem cmpC_none_badC (f : ℕ) (Q : Pat) :
    cmpC tabS f badC Q = none ∧ cmpC tabS f Q badC = none := by
  constructor
  · refine Option.eq_none_iff_forall_ne_some.mpr fun o ho => ?_
    have h := (cmpC_iff tabS_ok (P := badC) (Q := Q)).mp ⟨f, by rw [ho]; rfl⟩
    rcases h with ⟨hn, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hn, _⟩
    · exact badC_not_hasN hn
    · exact badC_not_hasT ht
    · exact badC_not_hasT ht
    · exact badC_not_hasN hn
  · refine Option.eq_none_iff_forall_ne_some.mpr fun o ho => ?_
    have h := (cmpC_iff tabS_ok (P := Q) (Q := badC)).mp ⟨f, by rw [ho]; rfl⟩
    rcases h with ⟨_, hn⟩ | ⟨_, ht⟩ | ⟨_, hn, _⟩ | ⟨ht, _⟩
    · exact badC_not_hasN hn
    · exact badC_not_hasT ht
    · exact badC_not_hasN hn
    · exact badC_not_hasT ht

/-- `Wide.cmpJ tabS` is also silent on `(badC, Q)` and `(Q, badC)` for every tape `Q` and budget `f`. -/
theorem cmpJ_none_badC (f : ℕ) (Q : Pat) :
    Wide.cmpJ tabS f badC Q = none ∧ Wide.cmpJ tabS f Q badC = none := by
  constructor
  · refine Option.eq_none_iff_forall_ne_some.mpr fun o ho => ?_
    have h := (cmpJ_where (P := badC) (Q := Q)).mp ⟨f, by rw [ho]; rfl⟩
    rcases h with ⟨hw, _⟩ | ⟨hn, _⟩ | ⟨ht, _⟩ | ⟨_, hn, _⟩
    · exact badC_not_ordW hw
    · exact badC_not_hasN hn
    · exact badC_not_hasT ht
    · exact badC_not_hasN hn
  · refine Option.eq_none_iff_forall_ne_some.mpr fun o ho => ?_
    have h := (cmpJ_where (P := Q) (Q := badC)).mp ⟨f, by rw [ho]; rfl⟩
    rcases h with ⟨_, hw⟩ | ⟨_, hn⟩ | ⟨_, hn, _⟩ | ⟨ht, _⟩
    · exact badC_not_ordW hw
    · exact badC_not_hasN hn
    · exact badC_not_hasN hn
    · exact badC_not_hasT ht

/-- **Refutation of `Open.CompareC`**: `cmpC tabS` does not answer on all pairs of `OrdC`. -/
theorem not_compareC : ¬ Open.CompareC := by
  intro h
  obtain ⟨f, hf⟩ := h badC badC badC_ordC badC_ordC
  rw [(cmpC_none_badC f badC).1] at hf
  cases hf

/-! ## 4. A strictly larger sound comparison (`nameExt` and `cmpExt`) -/

private theorem orElse_some {α : Type} {a : Option α} {b : Unit → Option α}
    (h : (b ()).isSome = true) : (a.orElse b).isSome = true := by
  cases a
  · exact h
  · rfl

private theorem orElse_some' {α : Type} {a : Option α} {b : Unit → Option α}
    (h : a.isSome = true) : (a.orElse b).isSome = true := by
  cases a
  · cases h
  · rfl

/-- Concrete name of `0` in `epsStep`. -/
def zeroAddr : CutAddr := (0, [.cut 2])

theorem base_pure : Valid base ∧ RawNodeProjection.Pure base :=
  Calc.pureOK_iff.mp (by decide +kernel)

theorem base_rank_zero : HasRankRaw base 0 := by
  have h := PointerCover.Stack.score_exact base_pure.1 base_pure.2
  have e : (PointerCover.Stack.score base).repr = 0 := by
    have : PointerCover.Stack.score base = 0 := by decide +kernel
    rw [this]; rfl
  rwa [e] at h

theorem zeroAddr_denotes : denotesE epsStep zeroAddr 0 :=
  ⟨base, by decide +kernel, base_rank_zero⟩

/-- First `OrdW` term found below budget `f`. -/
def pickW (f : ℕ) (P : Pat) : Option (Compose.Te Wide.NA) := firstSome (fun m => Wide.valWF m P) f

theorem pickW_spec {f : ℕ} {P : Pat} {t : Compose.Te Wide.NA} (h : pickW f P = some t) : Wide.RanksW P t := by
  obtain ⟨m, hm⟩ := firstSome_some h
  rw [Wide.valWF_eq] at hm
  exact Wide.valW_sound m hm

theorem pickW_hit {P : Pat} (h : Wide.OrdW P) : ∃ N, ∀ f, N ≤ f → ∃ t, pickW f P = some t := by
  obtain ⟨N, hN⟩ := h.found
  refine ⟨N + 1, fun f hf => Option.isSome_iff_exists.mp (firstSome_hits (f := fun m => Wide.valWF m P) (c := N) ?_ (by omega))⟩
  rw [Wide.valWF_eq]; exact hN N le_rfl

/-- Sound comparison of a tape `P` (via its `tabS`-name or via an `OrdW` term and a middle tape in
    `OrdW ∩ HasN A`) against a named ordinal `j`. -/
def cmpWToN (A : ℕ → Pat) (f : ℕ) (P : Pat) (j : CutAddr) : Option Ordering :=
  ((pickN A f P).map fun i => cmpE epsStep i j).orElse fun _ =>
    (pickW f P).bind fun t =>
      firstSome (fun n =>
        (pickW f (nthT n)).bind fun s =>
          (pickN A f (nthT n)).bind fun i =>
            joinO (Compose.Te.cmp t s) (cmpE epsStep i j)) f

theorem cmpWToN_spec {A : ℕ → Pat} (ok : AtomsOk epsStep A) {f : ℕ} {P : Pat} {j : CutAddr} {o : Ordering} {x y : O}
    (h : cmpWToN A f P j = some o) (hx : HasRankRaw P x) (dj : denotesE epsStep j y) :
    o.Compares x y := by
  rcases Compose.Tm.orElse_cases h with h | h
  · obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨a, ra, da⟩ := pickN_spec ok hi
    rw [hasRankRaw_unique hx ra]
    exact cmpE_spec epsilon_jump da dj
  · obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n, h⟩ := firstSome_some h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
    have T := pickW_spec ht
    have S := pickW_spec hs
    obtain ⟨z, rz, di⟩ := pickN_spec ok hi
    obtain rfl := hasRankRaw_unique S.rank rz
    rw [hasRankRaw_unique hx T.rank]
    exact joinO_spec (Compose.Te.cmp_spec T.nf S.nf) (cmpE_spec epsilon_jump di dj) h

theorem cmpWToN_hit_named {A : ℕ → Pat} (ok : AtomsOk epsStep A) {P : Pat} {j : CutAddr} {x y : O}
    (hP : HasN A P) (hx : HasRankRaw P x) (dj : denotesE epsStep j y) :
    ∃ N, ∀ f, N ≤ f → ∃ o, cmpWToN A f P j = some o ∧ o.Compares x y := by
  obtain ⟨N, hN⟩ := pickN_hit hP
  refine ⟨N, fun f hf => ?_⟩
  obtain ⟨i, hi⟩ := hN f hf
  have hc : cmpWToN A f P j = some (cmpE epsStep i j) := by
    unfold cmpWToN; rw [hi]; rfl
  exact ⟨_, hc, cmpWToN_spec ok hc hx dj⟩

theorem cmpWToN_hit_mid {A : ℕ → Pat} (ok : AtomsOk epsStep A) {P R : Pat} {j : CutAddr} {x y z : O}
    (hP : Wide.OrdW P) (hR : Wide.OrdW R) (hRn : HasN A R)
    (hx : HasRankRaw P x) (hz : HasRankRaw R z) (dj : denotesE epsStep j y)
    (hmid : (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)) :
    ∃ N, ∀ f, N ≤ f → ∃ o, cmpWToN A f P j = some o ∧ o.Compares x y := by
  obtain ⟨N₁, h₁⟩ := pickW_hit hP
  obtain ⟨N₂, h₂⟩ := pickW_hit hR
  obtain ⟨N₃, h₃⟩ := pickN_hit hRn
  obtain ⟨n, rfl⟩ := nthT_all R
  refine ⟨N₁ + N₂ + N₃ + n + 1, fun f hf => ?_⟩
  have hsome : (cmpWToN A f P j).isSome = true := by
    unfold cmpWToN
    refine orElse_some ?_
    obtain ⟨t, ht⟩ := h₁ f (by omega)
    obtain ⟨s, hs⟩ := h₂ f (by omega)
    obtain ⟨i, hi⟩ := h₃ f (by omega)
    rw [ht]
    refine firstSome_hits (c := n) ?_ (by omega)
    rw [hs, hi]
    have T := pickW_spec ht
    have S := pickW_spec hs
    obtain ⟨z', rz', di⟩ := pickN_spec ok hi
    obtain rfl := hasRankRaw_unique S.rank rz'
    obtain rfl := hasRankRaw_unique rz' hz
    obtain rfl := hasRankRaw_unique T.rank hx
    exact joinO_hit (Compose.Te.cmp_spec T.nf S.nf) (cmpE_spec epsilon_jump di dj) hmid
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨o, ho, cmpWToN_spec ok ho hx dj⟩

/-- Decidable check (at budget `f`) that `j` denotes an epsilon number via `expR`. -/
def isEpsN (A : ℕ → Pat) (f : ℕ) (j : CutAddr) : Bool :=
  match expR epsStep A f j with
  | some j' => decide (cmpE epsStep j' j = .eq)
  | none => false

theorem isEpsN_sound {A : ℕ → Pat} (ok : AtomsOk epsStep A) {f : ℕ} {j : CutAddr} {y : O}
    (dj : denotesE epsStep j y) (h : isEpsN A f j = true) : (ω : O) ^ y = y := by
  unfold isEpsN at h
  cases he : expR epsStep A f j with
  | none => rw [he] at h; cases h
  | some j' =>
    rw [he] at h
    exact (expR_eps ok epsilon_jump dj he).mp (of_decide_eq_true h)

theorem isEpsN_hit {A : ℕ → Pat} (ok : AtomsOk epsStep A) {j : CutAddr} {y : O}
    (dj : denotesE epsStep j y) (hcl : Cl A y) (heps : (ω : O) ^ y = y) :
    ∃ N, ∀ f, N ≤ f → isEpsN A f j = true := by
  obtain ⟨j', ⟨N, hN⟩, _⟩ := opR_settles ok epsilon_jump .exp dj dj hcl hcl
  refine ⟨N, fun f hf => ?_⟩
  have he : expR epsStep A f j = some j' := hN f hf
  unfold isEpsN; rw [he]
  exact decide_eq_true ((expR_eps ok epsilon_jump dj he).mpr heps)

/-- Epsilon-absorption product rule: for `U = product V W` where `V ∈ Wide.BlkA`, `W` is named `j`
    of epsilon rank `y`, and `0 < rank(stem ++ V) < y` via `cmpWToN`, `j` names `U`. -/
def cutAbsorb (A : ℕ → Pat) (rec : Pat → Option CutAddr) (f : ℕ) (U : Pat) (c : ℕ) : Option CutAddr :=
  if (0 < c ∧ c < U.length) ∧ U = layer 0 (U.take c) (unlayer 0 c (U.drop c)) ∧ Wide.blkAQ (U.take c) = true then
    (rec (unlayer 0 c (U.drop c))).bind fun j =>
      if isEpsN A f j = true &&
         decide (cmpWToN A f (stem ++ U.take c) zeroAddr = some .gt) &&
         decide (cmpWToN A f (stem ++ U.take c) j = some .lt)
      then canO j else none
  else none

theorem cutAbsorb_sound {A : ℕ → Pat} (ok : AtomsOk epsStep A) {rec : Pat → Option CutAddr} {f : ℕ} {U : Pat} {c : ℕ} {i : CutAddr}
    (ih : ∀ {W j}, rec W = some j → ∃ y, Block W y ∧ CanAt j y)
    (h : cutAbsorb A rec f U c = some i) : ∃ y, Block U y ∧ CanAt i y := by
  unfold cutAbsorb at h
  split at h
  swap; · cases h
  next q =>
  obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  swap; · cases h
  next cond =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
  obtain ⟨⟨heps, hgt⟩, hlt⟩ := cond
  obtain ⟨y, bW, cj⟩ := ih hj
  obtain ⟨x, bV, _⟩ := (Wide.blkA_iff.mp q.2.2).block
  have hxy_eps : (ω : O) ^ y = y := isEpsN_sound ok cj.1 heps
  have hx_pos : (0 : O) < x :=
    cmpWToN_spec ok hgt bV.rank zeroAddr_denotes
  have hx_lt : x < y :=
    cmpWToN_spec ok hlt bV.rank cj.1
  have habs : x * y = y := mul_absorb hxy_eps hx_pos hx_lt
  refine ⟨y, ?_, canO_some h cj.1⟩
  rw [q.2.1, layer_mul, ← habs]
  exact bV.mul bW

/-- Extended block naming: `blkNm` plus epsilon-absorption on products. -/
def blkNmExt (A : ℕ → Pat) (f : ℕ) : ℕ → Pat → Option CutAddr
  | 0, _ => none
  | k + 1, U => (blkNm A f (k + 1) U).orElse fun _ => firstSome (cutAbsorb A (blkNmExt A f k) f U) U.length

theorem blkNmExt_sound {A : ℕ → Pat} (ok : AtomsOk epsStep A) {f : ℕ} :
    ∀ k {U i}, blkNmExt A f k U = some i → ∃ x, Block U x ∧ CanAt i x
  | 0, _, _, h => by cases h
  | k + 1, U, i, h => by
    unfold blkNmExt at h
    rcases Compose.Tm.orElse_cases h with h | h
    · exact blkNm_sound ok (k + 1) h
    · obtain ⟨c, hc⟩ := firstSome_some h
      exact cutAbsorb_sound ok (@blkNmExt_sound A ok f k) hc

/-- Extended leaf clause and translator. -/
def clauseExt (A : ℕ → Pat) : Joint.Clause := fun f P =>
  (clauseC A f P).orElse fun _ => if P = stem ++ P.drop 3 then blkNmExt A f P.length (P.drop 3) else none

theorem clauseExt_sound {A : ℕ → Pat} (ok : AtomsOk epsStep A) {f : ℕ} {P : Pat} {i : CutAddr}
    (h : clauseExt A f P = some i) : ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  rcases Compose.Tm.orElse_cases h with h | h
  · exact clauseC_sound ok h
  · split at h
    · next e =>
      obtain ⟨x, b, c⟩ := blkNmExt_sound ok _ h
      exact ⟨x, by rw [e]; exact b.rank, c.1⟩
    · cases h

def nameExt (A : ℕ → Pat) : ℕ → Pat → Option CutAddr := nameJ (clauseExt A)

theorem nameExt_sound {A : ℕ → Pat} (ok : AtomsOk epsStep A) {f : ℕ} {P : Pat} {i : CutAddr}
    (h : nameExt A f P = some i) : Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  Joint.nameJ_sound Joint.all_closed (fun _ h => clauseExt_sound ok h) trivial h

def pickNExt (A : ℕ → Pat) (f : ℕ) (P : Pat) : Option CutAddr := firstSome (fun m => nameExt A m P) f

theorem pickNExt_spec {A : ℕ → Pat} (ok : AtomsOk epsStep A) {f : ℕ} {P : Pat} {i : CutAddr}
    (h : pickNExt A f P = some i) : ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  (firstSome_some h).elim fun _ h => (nameExt_sound ok h).2

theorem pickNExt_hit {A : ℕ → Pat} {P : Pat} (h : ∃ m, (nameExt A m P).isSome = true) :
    ∃ N, ∀ f, N ≤ f → ∃ i, pickNExt A f P = some i := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m + 1, fun f hf => Option.isSome_iff_exists.mp (firstSome_hits (f := fun m => nameExt A m P) (c := m) hm (by omega))⟩

/-- **The extended comparison `cmpExt`**: tries `Wide.cmpJ A`, then `nameExt`-vs-`nameExt`, then
    `OrdW`-vs-`nameExt` (both directions) via `cmpWToN`. -/
def cmpExt (A : ℕ → Pat) (f : ℕ) (P Q : Pat) : Option Ordering :=
  (((Wide.cmpJ A f P Q).orElse
    fun _ => (pickNExt A f P).bind fun i => (pickNExt A f Q).map fun j => cmpE epsStep i j).orElse
    fun _ => (pickNExt A f Q).bind fun j => cmpWToN A f P j).orElse
    fun _ => ((pickNExt A f P).bind fun i => cmpWToN A f Q i).map Ordering.swap

/-- **Soundness of `cmpExt`**: every answer is right on all ranked tapes. -/
theorem cmpExt_spec {A : ℕ → Pat} (ok : AtomsOk epsStep A) {f : ℕ} {P Q : Pat} {o : Ordering} {x y : O}
    (h : cmpExt A f P Q = some o) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    o.Compares x y := by
  rcases Compose.Tm.orElse_cases h with h | h
  · rcases Compose.Tm.orElse_cases h with h | h
    · rcases Compose.Tm.orElse_cases h with h | h
      · exact Wide.cmpJ_spec ok h hx hy
      · obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨a, ra, da⟩ := pickNExt_spec ok hi
        obtain ⟨b, rb, db⟩ := pickNExt_spec ok hj
        rw [hasRankRaw_unique hx ra, hasRankRaw_unique hy rb]
        exact cmpE_spec epsilon_jump da db
    · obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b, rb, db⟩ := pickNExt_spec ok hj
      rw [hasRankRaw_unique hy rb]
      exact cmpWToN_spec ok h hx db
  · obtain ⟨o', h', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨i, hi, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨a, ra, da⟩ := pickNExt_spec ok hi
    rw [hasRankRaw_unique hx ra]
    exact Ordering.compares_swap.mpr (cmpWToN_spec ok h' hy da)

/-- **`cmpExt` extends `Wide.cmpJ`** (returning the exact same answer at the same budget). -/
theorem cmpExt_extends_cmpJ {A : ℕ → Pat} {f : ℕ} {P Q : Pat} {o : Ordering}
    (h : Wide.cmpJ A f P Q = some o) : cmpExt A f P Q = some o := by
  unfold cmpExt
  rw [h]; rfl

/-- **`cmpExt` extends `cmpC`**: whenever `cmpC` answers, `cmpExt` answers at the same budget. -/
theorem cmpExt_extends_cmpC {A : ℕ → Pat} {f : ℕ} {P Q : Pat}
    (h : (cmpC A f P Q).isSome = true) : (cmpExt A f P Q).isSome = true := by
  have hj : (Wide.cmpJ A f P Q).isSome = true := orElse_some h
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hj
  rw [cmpExt_extends_cmpJ ho]; rfl

/-! ## 5. `cmpExt` answers on all the silent counterexample pairs and on `OrdW`-vs-`nameExt` with a middle tape -/

/-- Middle tape `midTape` in `OrdZ ⊆ OrdW ∩ NamedC tabS` of rank `ε_(coreBound + coreBound)`,
    lying strictly between `Wide.stubP` (`ε_(coreBound + ω^ω)`) and `Calc.zr εF 1`. -/
def midDesc : Desc := (pureD .seed).add [(some .seed, 0)]
def midTape : Pat := stem ++ tapeW midDesc

theorem midDesc_ok_and_rank : midDesc.Ok ∧ midDesc.rank = ε_ (coreBound + coreBound) := by
  have gs : GoodE .seed := ⟨trivial, trivial, trivial⟩
  have hspec := Desc.add_spec (pureD_ok gs) (gs.digit 0) (pos_digit .seed 0)
  obtain ⟨hok, α, hα, hr⟩ := hspec
  have hval : cnfVal εF [(some .seed, 0)] = coreBound := by
    rw [digit_val]; rfl
  have hα_eq : α = coreBound := by
    have h1 : ε_ α = ε_ coreBound := by
      rw [← hα]
      change ε_ (cnfVal εF [(some .seed, 0)]) = ε_ coreBound
      rw [hval]
    exact epsilon_jump.normal.strictMono.injective h1
  refine ⟨hok, ?_⟩
  change ((pureD .seed).add [(some .seed, 0)]).rank = ε_ (coreBound + coreBound)
  rw [hr, hα_eq, hval]

theorem midDesc_ok : midDesc.Ok := midDesc_ok_and_rank.1

theorem midTape_ordZ : OrdZ midTape :=
  tapeW_ordZ midDesc_ok ((heldBS_iff _).mp rfl)

theorem midTape_ordW : Wide.OrdW midTape := Wide.ordP_ordW midTape_ordZ.toP
theorem midTape_hasN : HasN tabS midTape := midTape_ordZ.toK.named.hasN tabS_ok

theorem midTape_rank : HasRankRaw midTape (ε_ (coreBound + coreBound)) := by
  have r := (tapeW_reads midDesc_ok).block.rank
  rwa [midDesc_ok_and_rank.2] at r

theorem stub_lt_mid : ε_ (coreBound + (ω : O) ^ (ω : O)) < ε_ (coreBound + coreBound) := by
  refine epsilon_jump.normal.strictMono ?_
  have hlt : (ω : O) ^ (ω : O) < coreBound := by
    have h1 : (ω : O) ^ (ω : O) < (ω : O) ^ (ε₀ : O) :=
      (opow_lt_opow_iff_right one_lt_omega0).mpr (omega0_lt_epsilon 0)
    rw [omega0_opow_epsilon 0] at h1
    have he0 : (ε₀ : O) < coreBound :=
      (epsilon_jump.normal.strictMono (epsilon_pos 0)).trans (eps_e0_lt_zeta.trans zeta_lt_core)
    exact h1.trans he0
  exact (isNormal_add_right coreBound).strictMono hlt

theorem mid_lt_zr : ε_ (coreBound + coreBound) < Calc.zr εF 1 := by
  rw [← Calc.Gen.zr_eps]
  refine epsilon_jump.normal.strictMono ?_
  have p := isPrincipal_add_omega0_opow (Calc.zr εF 1)
  rw [zr_pow] at p
  exact p core_lt_zr core_lt_zr

/-- Helper: `nameExt tabS` names any valid tape `stem ++ product V (pb epsStep 0)` when `V ∈ Wide.BlkA`,
    `0 < rank(stem ++ V) < Calc.zr εF 1`, and `cmpWToN tabS` hits `(stem ++ V, zeroAddr)` and `(stem ++ V, j)`. -/
theorem nameExt_product_pb0 {V : Pat} {x : O}
    (hV : Wide.BlkA V) (hVne : V ≠ []) (bV : Block V x) (hx0 : 0 < x) (hxz : x < Calc.zr εF 1)
    (hcmp0 : ∃ N, ∀ f, N ≤ f → ∃ o, cmpWToN tabS f (stem ++ V) zeroAddr = some o ∧ o.Compares x 0)
    (hcmpj : ∀ j, denotesE epsStep j (Calc.zr εF 1) →
      ∃ N, ∀ f, N ≤ f → ∃ o, cmpWToN tabS f (stem ++ V) j = some o ∧ o.Compares x (Calc.zr εF 1)) :
    ∃ m, (nameExt tabS m (stem ++ product V (Calc.pb epsStep 0))).isSome = true := by
  have hWne : Calc.pb epsStep 0 ≠ [] := by decide +kernel
  have hWblk : BlkA tabS (Calc.pb epsStep 0) := .leaf (.cone (pb_cone 0))
  have bW : Block (Calc.pb epsStep 0) (Calc.zr εF 1) := Calc.pb_block epsilon_jump 0
  have heps : (ω : O) ^ Calc.zr εF 1 = Calc.zr εF 1 := by
    have := omega0_opow_epsilon (Calc.zr εF 1)
    rwa [Calc.Gen.zr_eps] at this
  have hU_valid : Valid (stem ++ product V (Calc.pb epsStep 0)) := (bV.mul bW).root.valid
  set U := product V (Calc.pb epsStep 0)
  have hlen : U.length = V.length + (Calc.pb epsStep 0).length := by
    rw [show U = product V (Calc.pb epsStep 0) from rfl, ← layer_mul]
    exact Compose.Tm.lay_len 0 V (Calc.pb epsStep 0)
  have hVpos : 0 < V.length := List.length_pos_iff.mpr hVne
  have hWpos : 0 < (Calc.pb epsStep 0).length := List.length_pos_iff.mpr hWne
  have hUlen : (stem ++ U).length = U.length + 3 := by simp [show stem.length = 3 from rfl]; omega
  obtain ⟨j, ⟨Nw, hNw⟩, cj⟩ := (hWblk.hit tabS_ok).settle tabS_ok bW (k := U.length + 2) (by omega)
  obtain ⟨Ne, hNe⟩ := isEpsN_hit tabS_ok cj.1 (cl_pos epsilon_jump [] 1) heps
  obtain ⟨N0, hN0⟩ := hcmp0
  obtain ⟨Nj, hNj⟩ := hcmpj j cj.1
  let f := max (max Nw Ne) (max N0 Nj)
  have hcut_some : (cutAbsorb tabS (blkNmExt tabS f (U.length + 2)) f U V.length).isSome = true := by
    obtain ⟨tk, dr⟩ := Compose.Tm.lay_parts 0 V (Calc.pb epsStep 0)
    rw [layer_mul] at tk dr
    have hblkW : blkNmExt tabS f (U.length + 2) (Calc.pb epsStep 0) = some j := by
      unfold blkNmExt
      have hw : blkNm tabS f (U.length + 2) (Calc.pb epsStep 0) = some j := hNw f (by omega)
      rw [hw]; rfl
    obtain ⟨o0, ho0, hc0⟩ := hN0 f (by omega)
    have ho0_eq : o0 = .gt := by
      cases o0 <;> simp only [Ordering.Compares] at hc0
      · exact absurd hx0 (not_lt_of_gt hc0)
      · exact absurd hc0 (ne_of_gt hx0)
      · rfl
    obtain ⟨oj, hoj, hcj⟩ := hNj f (by omega)
    have hoj_eq : oj = .lt := by
      cases oj <;> simp only [Ordering.Compares] at hcj
      · rfl
      · exact absurd hcj (ne_of_lt hxz)
      · exact absurd hxz (not_lt_of_gt hcj)
    obtain ⟨jcan, hjcan, _⟩ := canO_spec cj.1
    unfold cutAbsorb
    rw [tk, dr, if_pos ⟨⟨hVpos, by omega⟩, by rw [layer_mul], Wide.blkA_iff.mpr hV⟩, hblkW]
    simp only [Option.bind_some, hNe f (by omega), ho0, ho0_eq, hoj, hoj_eq, decide_true, Bool.and_self, ite_true]
    rw [hjcan]; rfl
  have hblk_some : (blkNmExt tabS f (stem ++ U).length U).isSome = true := by
    rw [hUlen]
    unfold blkNmExt
    exact orElse_some (firstSome_hits (c := V.length) hcut_some (by omega))
  have hcl_some : (clauseExt tabS f (stem ++ U)).isSome = true := by
    unfold clauseExt
    refine orElse_some ?_
    rw [show (stem ++ U).drop 3 = U from rfl, if_pos rfl]
    exact hblk_some
  refine ⟨f + 1, firstSome_hits (c := 1) ?_ (by omega)⟩
  unfold compJ
  rw [if_pos (valid_iff_syntax.mp hU_valid)]
  refine orElse_some ?_
  unfold leafJ
  refine orElse_some ?_
  exact firstSome_hits (c := f) hcl_some (by omega)

/-- `nameExt tabS` names `badC`. -/
theorem badC_hasNExt : ∃ m, (nameExt tabS m badC).isSome = true := by
  have hV : Wide.BlkA zetaRows :=
    .leaf (.inl (.cone ⟨zeta_rank.linked, 0, zeta_reached epsilon_jump⟩))
  have hVk : OrdK (stem ++ zetaRows) := JointInput.path (zeta_reached epsilon_jump)
  have hVn : HasN tabS (stem ++ zetaRows) := hVk.named.hasN tabS_ok
  exact nameExt_product_pb0 hV (by decide +kernel) zeta_rank zeta_pos (zeta_lt_core.trans core_lt_zr)
    (cmpWToN_hit_named tabS_ok hVn zeta_rank.rank zeroAddr_denotes)
    (fun j dj => cmpWToN_hit_named tabS_ok hVn zeta_rank.rank dj)

/-- `nameExt tabS` names `Wide.newA`. -/
theorem newA_hasNExt : ∃ m, (nameExt tabS m Wide.newA).isSome = true := by
  have hV : Wide.BlkA Wide.stubB.rows := .leaf (.inr Wide.stub_wide)
  have hVr : Block Wide.stubB.rows (ε_ (coreBound + (ω : O) ^ (ω : O))) := by
    obtain ⟨a, ha, hv⟩ := Wide.stub_ex
    have b := (Wide.Bl.reads _ ha).2
    rw [Wide.vat, hv, omega0_opow_epsilon] at b
    exact b
  have hpos : (0 : O) < ε_ (coreBound + (ω : O) ^ (ω : O)) := epsilon_pos _
  have hbaseK : OrdK base := JointInput.pure base_pure.1 base_pure.2
  refine nameExt_product_pb0 hV (by decide +kernel) hVr hpos Wide.stub_lt ?_ ?_
  · exact cmpWToN_hit_mid tabS_ok Wide.stubP_out.1.1 (R := base)
      (Wide.ordP_ordW (.clear base_pure.1 (pure_clear base_pure.1 base_pure.2)))
      (hbaseK.named.hasN tabS_ok)
      stubP_rank base_rank_zero zeroAddr_denotes (.inr ⟨le_rfl, hpos.le⟩)
  · intro j dj
    exact cmpWToN_hit_mid tabS_ok Wide.stubP_out.1.1 midTape_ordW midTape_hasN
      stubP_rank midTape_rank dj (.inl ⟨stub_lt_mid.le, mid_lt_zr.le⟩)

/-- `nameExt A` halts on all of `NamedC A` (strictly extending `nameCl A`). -/
theorem nameExt_halts_named {A : ℕ → Pat} (ok : AtomsOk epsStep A) {P : Pat} (h : NamedC A P) :
    Some' fun f => nameExt A f P := by
  have l := h.toC.low
  refine Joint.nameJ_halts (g := clauseExt A) (K := fun P => Valid P ∧ Joint.Low P ∧ WideN A P)
    Joint.low_closed (fun _ h => clauseExt_sound ok h) ?_ (Joint.low_leaves h l) l
  intro Q hQ
  obtain ⟨N, hN⟩ := clauseC_settles ok hQ.1 hQ.2.2
  exact ⟨N, fun f hf => orElse_some' (hN f hf)⟩

/-- `nameExt tabS` names `selfT 0` (since `selfT 0 ∈ OrdK ⊆ NamedC tabS`). -/
theorem selfT_hasNExt : ∃ m, (nameExt tabS m (selfT 0)).isSome = true := by
  have hk : OrdK (selfT 0) := JointInput.path (self_reach 0)
  obtain ⟨N, hN⟩ := nameExt_halts_named tabS_ok hk.named
  exact ⟨N, hN N le_rfl⟩

theorem firstSome_freeze {α : Type} {p : ℕ → Option α} {n m : ℕ} {a : α}
    (h : firstSome p n = some a) (hle : n ≤ m) : firstSome p m = some a := by
  have go : ∀ d, firstSome p (n + d) = some a := by
    intro d
    induction d with
    | zero => exact h
    | succ d ih =>
      show (firstSome p (n + d)).orElse _ = _
      rw [ih]; rfl
  have := go (m - n)
  rwa [Nat.add_sub_cancel' hle] at this

/-- General `nameExt`-vs-`nameExt` hitting theorem for `cmpExt`. -/
theorem cmpExt_answers_pair {P Q : Pat}
    (hP : ∃ m, (nameExt tabS m P).isSome = true)
    (hQ : ∃ m, (nameExt tabS m Q).isSome = true) :
    ∃ f, (cmpExt tabS f P Q).isSome = true := by
  obtain ⟨N₁, h₁⟩ := pickNExt_hit hP
  obtain ⟨N₂, h₂⟩ := pickNExt_hit hQ
  refine ⟨max N₁ N₂, ?_⟩
  obtain ⟨i, hi⟩ := h₁ (max N₁ N₂) (le_max_left _ _)
  obtain ⟨j, hj⟩ := h₂ (max N₁ N₂) (le_max_right _ _)
  unfold cmpExt
  refine orElse_some' (orElse_some' (orElse_some ?_))
  rw [hi, hj]; rfl

/-- General `OrdW`-vs-`nameExt` middle-tape bridge: `cmpExt tabS` answers on `(P, Q)` and `(Q, P)`
    whenever `P ∈ Wide.OrdW`, `Q` has a `nameExt tabS` name, and some middle tape `R ∈ Wide.OrdW ∩ HasN tabS`
    has rank between `P` and `Q`. -/
theorem cmpExt_answers_ordW_named {P Q R : Pat} {x y z : O}
    (hP : Wide.OrdW P) (hQ : ∃ m, (nameExt tabS m Q).isSome = true)
    (hR : Wide.OrdW R) (hRn : HasN tabS R)
    (hx : HasRankRaw P x) (hy : HasRankRaw Q y) (hz : HasRankRaw R z)
    (hmid : (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)) :
    (∃ f, (cmpExt tabS f P Q).isSome = true) ∧ (∃ f, (cmpExt tabS f Q P).isSome = true) := by
  obtain ⟨N₁, h₁⟩ := pickNExt_hit hQ
  obtain ⟨j, hj⟩ := h₁ N₁ le_rfl
  obtain ⟨y', ry', dj⟩ := pickNExt_spec tabS_ok hj
  obtain rfl := hasRankRaw_unique ry' hy
  obtain ⟨N₂, h₂⟩ := cmpWToN_hit_mid tabS_ok hP hR hRn hx hz dj hmid
  constructor
  · refine ⟨max N₁ N₂, ?_⟩
    have hj' : pickNExt tabS (max N₁ N₂) Q = some j := firstSome_freeze hj (le_max_left _ _)
    obtain ⟨o, ho, _⟩ := h₂ (max N₁ N₂) (le_max_right _ _)
    unfold cmpExt
    refine orElse_some' (orElse_some ?_)
    rw [hj', Option.bind_some, ho]; rfl
  · refine ⟨max N₁ N₂, ?_⟩
    have hj' : pickNExt tabS (max N₁ N₂) Q = some j := firstSome_freeze hj (le_max_left _ _)
    obtain ⟨o, ho, _⟩ := h₂ (max N₁ N₂) (le_max_right _ _)
    unfold cmpExt
    refine orElse_some ?_
    rw [hj', Option.bind_some, ho]; rfl

theorem cmpExt_answers_badC :
    (∃ f, (cmpExt tabS f badC badC).isSome = true) ∧
    (∃ f, (cmpExt tabS f badC (selfT 0)).isSome = true) :=
  ⟨cmpExt_answers_pair badC_hasNExt badC_hasNExt, cmpExt_answers_pair badC_hasNExt selfT_hasNExt⟩

theorem cmpExt_answers_newA :
    (∃ f, (cmpExt tabS f Wide.newA Wide.newA).isSome = true) ∧
    (∃ f, (cmpExt tabS f Wide.newA (selfT 0)).isSome = true) ∧
    (∃ f, (cmpExt tabS f badC Wide.newA).isSome = true) :=
  ⟨cmpExt_answers_pair newA_hasNExt newA_hasNExt,
   cmpExt_answers_pair newA_hasNExt selfT_hasNExt,
   cmpExt_answers_pair badC_hasNExt newA_hasNExt⟩

theorem cmpExt_answers_stubP_selfT :
    (∃ f, (cmpExt tabS f Wide.stubP (selfT 0)).isSome = true) ∧
    (∃ f, (cmpExt tabS f (selfT 0) Wide.stubP).isSome = true) :=
  cmpExt_answers_ordW_named Wide.stubP_out.1.1 selfT_hasNExt midTape_ordW midTape_hasN
    stubP_rank self_rank midTape_rank (.inl ⟨stub_lt_mid.le, mid_lt_zr.le⟩)

end LogicUnity.CrossRepo.GeminiCrossRootCompareGap2

#print axioms LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.not_compareA
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.not_compareC
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpJ_none_newA
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpC_none_badC
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpJ_none_badC
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.stubP_selfT_silent
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpExt_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpExt_extends_cmpJ
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpExt_extends_cmpC
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpExt_answers_ordW_named
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpExt_answers_badC
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpExt_answers_newA
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCompareGap2.cmpExt_answers_stubP_selfT
