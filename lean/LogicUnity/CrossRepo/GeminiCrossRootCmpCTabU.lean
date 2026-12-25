import LogicUnity.CrossRepo.RoadCrossRootOpsMeet
import LogicUnity.CrossRepo.RoadCrossRootEpsTabNames
import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.GeminiCrossRootCompareGap

/-!
# CROSS-ROOT (Row 17): `cmpC` and `Wide.cmpJ` on `tabU` — Mixed Pairs and Gap Silence

Addresses `BLOCKED-OPUS56.md` Row 17 (`N:check-compare-gap` §§1.3–1.4):
1. **General Cover Law (`ordP_sub_namedC_of_cover`, `cmpC_mixed_of_cover`, `cmpC_iff_hasN_of_cover`)**:
   For any table `A` with `AtomsOk epsStep A` whose closure contains every epsilon number `< ε_(ε₀)`
   and every epsilon number in `[coreBound, height εF)`, we have `OrdP ⊆ NamedC A` and
   `HasT P → HasN A P`. Consequently, no term-only tapes exist for `A`, `cmpC A` answers on every
   mixed pair `(P, Q)` (`HasT P`, `HasN A Q`), and the halting domain of `cmpC A` collapses to
   `HasN A P ∧ HasN A Q`. Instantiated for `tabU` (`ordP_sub_namedC_tabU`, `no_term_only_tabU`,
   `cmpC_tabU_mixed`, `cmpC_tabU_iff_hasN`).
2. **General Gap Law (`cl_gap_of_avoid`, `badC_not_hasN_of_avoid`, `cmpC_none_badC_of_avoid`,
   `cmpJ_none_badC_of_avoid`)**:
   For any table `A` with `AtomsOk epsStep A` whose atoms avoid `[ε_(ε₀), coreBound)`, the closure
   `Cl A` still has the gap `[ε_(ε₀), coreBound)`, so `ζ₀ = deriv ε 0 ∉ Cl A`, the 19-row `OrdC`
   tape `badC` has neither `HasT` nor `HasN A`, and both `cmpC A` and `Wide.cmpJ A` are silent on
   `(badC, Q)` and `(Q, badC)` for every tape `Q` and every budget `f`. Proving `tabU_avoids_gap`
   yields `not_compareC_tabU` and `not_compareA_tabU`.
3. **Equal-rank mixed-pair criterion (`cmpC_of_mid`, `cmpC_mixed_same_rank`,
   `cmpC_tabS_mixed_same_rank`)**:
   For any `AtomsOk epsStep A` (in particular `tabS`), an equal-rank term-only vs. name-only pair
   `(P, Q)` of rank `x` is compared by `cmpC A` iff some tape of rank `x` lies in `OrdP ∩ HasN A`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
  (Some' AtomsOk Cl Te cl_low cl_pos cl_eps cl_op cl_floor cl_gap opens_eps
   opR_only childOf childOf_iff unLift zetaRows zeta_rank)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer pathLeaf_sound)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab
  (tabU tabU_ok tabU_spec cl_core cl_more zipTab aboveCoreTab
   EpsStep evalStep runProgFrom progOk stepOk progOk_sound stepOk_sound
   posOk_sound baseOk_sound)
open LogicUnity.CrossRepo.RoadCrossRoot.Comp (hasT_iff_ordP)
open LogicUnity.CrossRepo.RoadCrossRoot.Joint (compJ leafJ)
open LogicUnity.CrossRepo.GeminiCrossRootCompareGap
  (zeta_lt_core eps_e0_lt_zeta noOmega noSum cutOnly
   badC badCc badCc_eq badC_ordC badC_rank badC_not_ordW badC_not_hasT)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## Section 1: General Cover Law and `tabU` Mixed-Pair Completeness -/

/-- A table `A` covers the epsilon bands `< ε_(ε₀)` and `[coreBound, height εF)`. -/
def CoversBands (A : ℕ → Pat) : Prop :=
  ∀ a : O, ε_ a < height εF → (ε_ a < ε_ (ε₀) ∨ coreBound ≤ ε_ a) → Cl A (ε_ a)

theorem tabU_coversBands : CoversBands tabU := by
  intro a hi h
  obtain ⟨k, bk⟩ := tabU_spec.2.2 a hi h
  exact .atom bk

theorem desc_rank_cl_of_cover {A : ℕ → Pat} (hc : CoversBands A)
    {D : Gen.Desc} (ok : D.Ok) (hi : D.rank < height εF) : Cl A D.rank := by
  cases D with
  | low f =>
    exact hc f.repr hi (.inl (base_step.normal.strictMono (note_small f.1)))
  | idx c =>
    have hge : coreBound ≤ cnfVal εF c := ok.2.2.ge
    have hge' : coreBound ≤ ε_ (cnfVal εF c) := hge.trans base_step.normal.strictMono.le_apply
    exact hc (cnfVal εF c) hi (.inr hge')

theorem blkM_to_blkA_of_cover {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hc : CoversBands A)
    {U : Pat} (h : BlkM U) : BlkA A U ∧ ∃ x, Block U x ∧ Cl A x := by
  have hg : BlkG (fun V => LeafC V ∧ ∃ x, Block V x ∧ Cl A x) U := by
    induction h with
    | @tree V ht =>
      obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp ((descT_class (U := V)).mpr ht)
      have hR := descT_sound hD
      have hL : LeafC V := .tree ht
      obtain ⟨y, ry, hy⟩ := OrdK.low hL.ordK
      have hrank : y = D.rank := hasRankRaw_unique ry hR.block.rank
      rw [hrank] at hy
      exact .leaf ⟨hL, D.rank, hR.block, desc_rank_cl_of_cover hc hR.ok hy⟩
    | @asm V x ha =>
      have hlt : x < ε_ (ε₀) := ha.bound.trans_le power_low
      have hcl : Cl A x := by
        refine Compose.cl_below (A := A) (P := fun z => z < ε_ (ε₀)) ?_ ?_ hlt
        · intro z hz nz _
          have lo : (ω : O) ^ Ordinal.log ω z ≤ z := Ordinal.opow_log_le_self _ nz
          have hex : Ordinal.log ω z < z := by
            rcases ((Ordinal.right_le_opow _ Ordinal.one_lt_omega0).trans lo).lt_or_eq with h | h
            · exact h
            · exact False.elim (by
                have hfix : (ω : O) ^ z = z := le_antisymm (by rwa [h] at lo) (Ordinal.right_le_opow z Ordinal.one_lt_omega0)
                exact absurd hfix (by assumption))
          exact ⟨hex.trans hz, (Ordinal.sub_le_self z _).trans_lt hz⟩
        · intro z hz hfix
          obtain ⟨a, rfl⟩ := Compose.eps_index hfix
          exact hc a (hz.trans (eps_e0_lt_zeta.trans (zeta_lt_core.trans (core_lt_zr.trans
            (by exact (OrdK.low (LeafC.cone (pb_cone 0)).ordK).elim fun _ h =>
              hasRankRaw_unique h.1 (Calc.pb_block epsilon_jump 0).rank ▸ h.2))))) (.inl hz)
      exact .leaf ⟨.asm ha, x, ha.block, hcl⟩
    | mul _ _ ihu ihv => exact .mul ihu ihv
    | pow _ _ l ihu ihv => exact .pow ihu ihv l
    | self _ l ihu => exact .self ihu l
  exact hg.named ok

/-- Every tape in `OrdP` belongs to `NamedC A` whenever `A` covers both epsilon bands. -/
theorem ordP_sub_namedC_of_cover {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hc : CoversBands A)
    {P : Pat} (h : OrdP P) : NamedC A P := by
  induction h with
  | block hb =>
    obtain ⟨hA, _, b, _⟩ := blkM_to_blkA_of_cover ok hc hb
    exact .extra b.root.valid (.inr ⟨_, rfl, hA⟩)
  | clear v c => exact .extra v (.inl (.inr (.inl c)))
  | add _ _ s h ihu ihv => exact .add ihu ihv s h
  | times _ s h l ihu => exact .times ihu s h l
  | back _ v w ihq => exact .back ihq v w

theorem hasT_imp_hasN_of_cover {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hc : CoversBands A)
    {P : Pat} (h : HasT P) : HasN A P :=
  (ordP_sub_namedC_of_cover ok hc (hasT_iff_ordP.mp h)).hasN ok

theorem no_term_only_of_cover {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hc : CoversBands A) :
    ¬ ∃ P, HasT P ∧ ¬ HasN A P := by
  rintro ⟨P, hT, hN⟩
  exact hN (hasT_imp_hasN_of_cover ok hc hT)

theorem cmpC_mixed_of_cover {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hc : CoversBands A)
    {P Q : Pat} (hP : HasT P) (hQ : HasN A Q) :
    ∃ f, (cmpC A f P Q).isSome = true :=
  (cmpC_iff ok).mpr (.inl ⟨hasT_imp_hasN_of_cover ok hc hP, hQ⟩)

theorem cmpC_iff_hasN_of_cover {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hc : CoversBands A)
    {P Q : Pat} :
    (∃ f, (cmpC A f P Q).isSome = true) ↔ HasN A P ∧ HasN A Q := by
  rw [cmpC_iff ok]
  constructor
  · rintro (h | ⟨hP, hQ⟩ | h | h)
    · exact h
    · exact ⟨hasT_imp_hasN_of_cover ok hc hP, hasT_imp_hasN_of_cover ok hc hQ⟩
    · exact ⟨hasT_imp_hasN_of_cover ok hc h.1, h.2.1⟩
    · exact ⟨h.2.1, hasT_imp_hasN_of_cover ok hc h.1⟩
  · exact .inl

/-! ### Instantiations for `tabU` -/

theorem ordP_sub_namedC_tabU {P : Pat} (h : OrdP P) : NamedC tabU P :=
  ordP_sub_namedC_of_cover tabU_ok tabU_coversBands h

theorem hasT_imp_hasN_tabU {P : Pat} (h : HasT P) : HasN tabU P :=
  hasT_imp_hasN_of_cover tabU_ok tabU_coversBands h

theorem no_term_only_tabU : ¬ ∃ P, HasT P ∧ ¬ HasN tabU P :=
  no_term_only_of_cover tabU_ok tabU_coversBands

theorem cmpC_tabU_mixed {P Q : Pat} (hP : HasT P) (hQ : HasN tabU Q) :
    ∃ f, (cmpC tabU f P Q).isSome = true :=
  cmpC_mixed_of_cover tabU_ok tabU_coversBands hP hQ

theorem cmpC_tabU_iff_hasN {P Q : Pat} :
    (∃ f, (cmpC tabU f P Q).isSome = true) ↔ HasN tabU P ∧ HasN tabU Q :=
  cmpC_iff_hasN_of_cover tabU_ok tabU_coversBands

/-! ## Section 2: General Gap Law and Silence of `cmpC tabU` / `Wide.cmpJ tabU` on `badC` -/

/-- A table `A` avoids the gap `[ε_(ε₀), coreBound)` if none of its atoms has rank in that interval. -/
def AvoidsGap (A : ℕ → Pat) : Prop :=
  ∀ k a, Block (A k) (ε_ a) → ε_ a < ε_ (ε₀) ∨ coreBound ≤ ε_ a

theorem cl_gap_of_avoid {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hav : AvoidsGap A)
    {x : O} (hi : x < coreBound) (c : Cl A x) : x < ε_ (ε₀) := by
  by_contra! lo
  obtain ⟨m, a, b, u, v⟩ := cl_floor ok c ((base_step.normal.monotone zero_le).trans lo)
  have la : ε₀ ≤ a := Order.lt_add_one_iff.mp (base_step.normal.strictMono.lt_iff_lt.mp (lo.trans_lt v))
  have hge_e : ε_ (ε₀) ≤ ε_ a := base_step.normal.monotone la
  have hlt_c : ε_ a < coreBound := u.trans_lt hi
  rcases hav m a b with h1 | h2
  · exact hge_e.not_gt h1
  · exact hlt_c.not_ge h2

theorem zeta_not_cl_of_avoid {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hav : AvoidsGap A) :
    ¬ Cl A (deriv (fun x : O => ε_ x) 0) := fun h =>
  eps_e0_lt_zeta.not_gt (cl_gap_of_avoid ok hav zeta_lt_core h)

/-- Table-polymorphic non-naming lemma for `blkNm A` at rank `Calc.zr εF 1`. -/
theorem blkNm_none_at_zr1_of_ok {A : ℕ → Pat} (ok : AtomsOk epsStep A) {F U : Pat} {f : ℕ}
    (r : HasRankRaw (stem ++ U) (Calc.zr εF 1))
    (p : (endF (tapeFuel (stem ++ U).length) (stem ++ U)).isSome = false)
    (hcut : cutOnly F U = true)
    (hF : ∀ k i x, blkNm A f k F = some i → Block F x → ¬ Cl A x) :
    ∀ k i, blkNm A f k U ≠ some i := by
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
          obtain ⟨x, bx, cx⟩ := blkNm_sound ok k ha
          obtain ⟨y, by_, cy⟩ := blkNm_sound ok k hb
          obtain ⟨hclx, _⟩ := opR_only ok epsilon_jump cx.1 cy.1 hm'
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
        obtain ⟨x, bx, cx⟩ := blkNm_sound ok k ha
        obtain ⟨y, by_, cy⟩ := blkNm_sound ok k hb
        obtain ⟨hclx, _⟩ := opR_only ok epsilon_jump cx.1 cy.1 hm'
        rcases Bool.or_eq_true_iff.mp ht with ht | ht
        · have ht := (Bool.not_eq_true' _).mp ht
          have h1 : decide (0 < c ∧ c < U.length) = true := decide_eq_true q.1
          have h2 : decide (U = layer 1 (U.take c) (unlayer 1 c (U.drop c))) = true := decide_eq_true q.2
          rw [h1, h2] at ht; simp at ht
        · have htake : U.take c = F := of_decide_eq_true ht
          rw [htake] at ha bx
          exact hF k a x ha bx hclx
      · cases hc

/-- Table-polymorphic single-step non-naming lemma for `compJ (clauseC A)` above `coreBound`. -/
theorem compJ_above_core_step_of_ok {A : ℕ → Pat} {P : Pat} {rx : O} {fuel k : ℕ} {i : CutAddr}
    (r : HasRankRaw P rx)
    (hgt : coreBound < rx)
    (o : ¬ OrdP P)
    (p : (endF (tapeFuel P.length) P).isSome = false)
    (ho : noOmega P = true)
    (hs : noSum P = true)
    (hblk : ∀ f i', P = stem ++ P.drop 3 → blkNm A f P.length (P.drop 3) ≠ some i')
    (h : compJ (clauseC A) fuel (k + 1) P = some i) :
    ∃ Q j, childOf P = some Q ∧ compJ (clauseC A) fuel k Q = some j := by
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
          · unfold Compose.pureName at h
            split at h
            · next hp => exact absurd (.clear v (pure_clear v hp)) o
            · cases h
          · unfold Compose.blockName at h
            split at h
            · next e =>
              obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
              split at h
              · next hl =>
                have hr := Compose.Tm.expo_reads (fun h => pathLeaf_sound epsilon_jump fuel h) _ hB
                have rk := hr.2.rank
                rw [← e] at rk
                have heq := hasRankRaw_unique rk r
                have hlt : (ω : O) ^ Compose.Tm.val B < rx :=
                  (Calc.powerLimit_omega (Compose.lowT_iff.mp hl)).trans_le power_low
                    |>.trans eps_e0_lt_zeta |>.trans zeta_lt_core |>.trans hgt
                exact absurd heq hlt.ne
              · cases h
            · cases h
        · unfold Compose.omegaName at h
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
      · obtain ⟨c, hc⟩ := firstSome_some h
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
    · obtain ⟨Q, hQ, h⟩ := Option.bind_eq_some_iff.mp h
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
          · unfold treeC at hc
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
          · unfold DotCrossRootJunkWord.clearName at hc
            obtain ⟨n, hn, _⟩ := Option.bind_eq_some_iff.mp hc
            have hns := DotCrossRootJunkWord.noteFor_sound hn
            exact absurd (.clear hns.1 hns.2.1) o
        · unfold gapN at hc
          split at hc
          · next he =>
            obtain ⟨B, hB, _⟩ := Option.bind_eq_some_iff.mp hc
            have hgap : GapT P := ⟨he, by rw [hB]; rfl⟩
            exact absurd (GapT.rank hgap r) hgt.not_gt
          · cases hc
      · split at hc
        · next he => exact absurd hc (hblk c i he)
        · cases hc

private theorem badC_p1 : (endF (tapeFuel badC.length) badC).isSome = false := by decide +kernel
private theorem badCc_p2 : (endF (tapeFuel badCc.length) badCc).isSome = false := by decide +kernel
private theorem badC_ho1 : noOmega badC = true := by decide +kernel
private theorem badC_hs1 : noSum badC = true := by decide +kernel
private theorem badC_hcut1 : cutOnly zetaRows (badC.drop 3) = true := by decide +kernel
private theorem badCc_ho2 : noOmega badCc = true := by decide +kernel
private theorem badCc_hs2 : noSum badCc = true := by decide +kernel
private theorem badCc_hcut2 : cutOnly zetaRows (badCc.drop 3) = true := by decide +kernel
private theorem badCc_hcc : childOf badCc = none := by decide +kernel

theorem badC_not_hasN_of_avoid {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hav : AvoidsGap A) :
    ¬ HasN A badC := by
  have oP : ¬ OrdP badC := fun h => badC_not_hasT h.hasT
  have hF : ∀ f k' i' x, blkNm A f k' zetaRows = some i' → Block zetaRows x → ¬ Cl A x := by
    intro f k' i' x _ bx hcl
    have heq : x = deriv (fun a : O => ε_ a) 0 := hasRankRaw_unique bx.rank zeta_rank.rank
    exact zeta_not_cl_of_avoid ok hav (heq ▸ hcl)
  rintro ⟨m, hm⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hm
  obtain ⟨k, hk⟩ := firstSome_some hi
  cases k with
  | zero => cases hk
  | succ k =>
    obtain ⟨Q, j, hQ, hj⟩ := compJ_above_core_step_of_ok badC_rank core_lt_zr oP badC_p1 badC_ho1 badC_hs1
      (fun f i' he => blkNm_none_at_zr1_of_ok ok (by rw [← he]; exact badC_rank)
        (by rw [← he]; exact badC_p1) badC_hcut1 (hF f) badC.length i') hk
    rw [badCc_eq] at hQ
    obtain rfl := Option.some.inj hQ
    cases k with
    | zero => cases hj
    | succ k =>
      have rc : HasRankRaw badCc (Calc.zr εF 1) := by
        obtain ⟨_, x, rx, _⟩ := Joint.compJ_sound Joint.all_closed (fun _ h => clauseC_sound ok h) m (k + 1) trivial hj
        have q := hasRankRaw_unique (unary_rank (childOf_iff.mp badCc_eq) rx) badC_rank
        split at q
        · exact absurd (q ▸ lt_add_one x) (fun l => (level_add l).ne q)
        · exact q ▸ rx
      have oPc : ¬ OrdP badCc := by
        refine index_outP (s := 0) (omega0_pos.trans omega_zr) ?_
        rw [add_zero, Calc.Gen.zr_eps]; exact rc
      obtain ⟨R, _, hR, _⟩ := compJ_above_core_step_of_ok rc core_lt_zr oPc badCc_p2 badCc_ho2 badCc_hs2
        (fun f i' he => blkNm_none_at_zr1_of_ok ok (by rw [← he]; exact rc)
          (by rw [← he]; exact badCc_p2) badCc_hcut2 (hF f) badCc.length i') hj
      rw [badCc_hcc] at hR; cases hR

theorem badC_not_namedC_of_avoid {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hav : AvoidsGap A) :
    ¬ NamedC A badC := fun h => badC_not_hasN_of_avoid ok hav (h.hasN ok)

theorem cmpC_none_badC_of_avoid {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hav : AvoidsGap A)
    (f : ℕ) (Q : Pat) :
    cmpC A f badC Q = none ∧ cmpC A f Q badC = none := by
  have hN := badC_not_hasN_of_avoid ok hav
  constructor
  · refine Option.eq_none_iff_forall_ne_some.mpr fun o ho => ?_
    have h := (cmpC_iff ok (P := badC) (Q := Q)).mp ⟨f, by rw [ho]; rfl⟩
    rcases h with ⟨hn, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hn, _⟩
    · exact hN hn
    · exact badC_not_hasT ht
    · exact badC_not_hasT ht
    · exact hN hn
  · refine Option.eq_none_iff_forall_ne_some.mpr fun o ho => ?_
    have h := (cmpC_iff ok (P := Q) (Q := badC)).mp ⟨f, by rw [ho]; rfl⟩
    rcases h with ⟨_, hn⟩ | ⟨_, ht⟩ | ⟨_, hn, _⟩ | ⟨ht, _⟩
    · exact hN hn
    · exact badC_not_hasT ht
    · exact hN hn
    · exact badC_not_hasT ht

theorem cmpJ_none_badC_of_avoid {A : ℕ → Pat} (ok : AtomsOk epsStep A) (hav : AvoidsGap A)
    (f : ℕ) (Q : Pat) :
    Wide.cmpJ A f badC Q = none ∧ Wide.cmpJ A f Q badC = none := by
  have hN := badC_not_hasN_of_avoid ok hav
  constructor
  · refine Option.eq_none_iff_forall_ne_some.mpr fun o ho => ?_
    have h := (Wide.cmpJ_iff (A := A) (P := badC) (Q := Q)).mp ⟨f, by rw [ho]; rfl⟩
    rcases h with ⟨hw, _⟩ | hc
    · exact badC_not_ordW hw
    · have h' := (cmpC_iff ok (P := badC) (Q := Q)).mp hc
      rcases h' with ⟨hn, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hn, _⟩
      · exact hN hn
      · exact badC_not_hasT ht
      · exact badC_not_hasT ht
      · exact hN hn
  · refine Option.eq_none_iff_forall_ne_some.mpr fun o ho => ?_
    have h := (Wide.cmpJ_iff (A := A) (P := Q) (Q := badC)).mp ⟨f, by rw [ho]; rfl⟩
    rcases h with ⟨_, hw⟩ | hc
    · exact badC_not_ordW hw
    · have h' := (cmpC_iff ok (P := Q) (Q := badC)).mp hc
      rcases h' with ⟨_, hn⟩ | ⟨_, ht⟩ | ⟨_, hn, _⟩ | ⟨ht, _⟩
      · exact hN hn
      · exact badC_not_hasT ht
      · exact hN hn
      · exact badC_not_hasT ht

/-! ### `tabU` avoids `[ε_(ε₀), coreBound)` -/

private theorem stepOk_rank_ge {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) {f : ℕ} {s : EpsStep}
    (ok : stepOk T₀ f s = true) {U : Pat} {z : O} (hU : Block U z) (ez : (ω : O) ^ z = z)
    (lU : 0 < U.length) :
    ∃ z', Block (evalStep T₀ U s) z' ∧ (ω : O) ^ z' = z' ∧ 0 < (evalStep T₀ U s).length ∧ z ≤ z' := by
  cases s with
  | feed b k =>
    obtain ⟨F, gb⟩ := baseOk_sound g₀ ok
    have adv := Compose.fromBase_adv gb ez
    have h0 : Block U (Compose.fromBase F z 0) := by rwa [Compose.fromBase, pre_zero]
    refine ⟨Compose.fromBase F z (walkIndex (Compose.fromBase F z) 0 k), adv.feeds h0 lU k,
      pre_eps ez (fun _ => gb.eps _) _, ?_, ?_⟩
    · simp only [evalStep, Product.sequence, List.length_append]; omega
    · calc z = Compose.fromBase F z 0 := (pre_zero _ _).symm
        _ ≤ Compose.fromBase F z (walkIndex (Compose.fromBase F z) 0 k) := adv.normal.monotone zero_le
  | emit b ds =>
    obtain ⟨hb, hds⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨F, gb⟩ := baseOk_sound g₀ hb
    have adv := Compose.fromBase_adv gb ez
    have h0 : Block U (Compose.fromBase F z 0) := by rwa [Compose.fromBase, pre_zero]
    obtain ⟨c, hW, lW⟩ := Compose.emit_value adv ds h0 lU (Compose.digitsOk_blocks g₀ hds)
    exact ⟨Compose.fromBase F z c, hW, pre_eps ez (fun _ => gb.eps _) _, lW,
      calc z = Compose.fromBase F z 0 := (pre_zero _ _).symm
        _ ≤ Compose.fromBase F z c := adv.normal.monotone zero_le⟩
  | reader p b k =>
    obtain ⟨hp, hb⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨π, t⟩ := posOk_sound g₀ hp
    obtain ⟨F, gb⟩ := baseOk_sound g₀ hb
    refine ⟨(sliding π F)^[k] z, t.copies gb hU ez lU k, ?_, ?_, ?_⟩
    · cases k with
      | zero => exact ez
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact sliding_eps gb.normal gb.eps _ _
    · simp only [evalStep, Product.sequence, List.length_append]; omega
    · clear ok
      induction k with
      | zero => exact le_rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (sliding_up gb.normal gb.eps π _).le
  | move b k =>
    obtain ⟨F, gb⟩ := baseOk_sound g₀ ok
    refine ⟨(Decreasing.ascend (firstLevel F))^[k] z, gb.axis_copies hU ez lU k, ?_, ?_, ?_⟩
    · cases k with
      | zero => exact ez
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact (by_position gb.normal gb.eps).ascend_eps (fun _ => gb.eps.atLevel gb.normal _ _) _
    · simp only [evalStep, Product.sequence, List.length_append]; omega
    · clear ok
      induction k with
      | zero => exact le_rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (next_spec ((by_position gb.normal gb.eps).normal _) _).1.1.le

private theorem progOk_rank_ge {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) {f : ℕ}
    {prog : List EpsStep} (ok : progOk T₀ f prog = true)
    {U : Pat} {z : O} (hU : Block U z) (ez : (ω : O) ^ z = z) (lU : 0 < U.length) :
    ∃ z', Block (runProgFrom T₀ U prog) z' ∧ (ω : O) ^ z' = z' ∧
      0 < (runProgFrom T₀ U prog).length ∧ z ≤ z' := by
  induction prog generalizing U z with
  | nil => exact ⟨z, hU, ez, lU, le_rfl⟩
  | cons s ss ih =>
    rw [progOk, List.all_cons, Bool.and_eq_true_iff] at ok
    obtain ⟨z₁, h1, ez1, l1, hle1⟩ := stepOk_rank_ge g₀ ok.1 hU ez lU
    obtain ⟨z', h', ez', l', hle2⟩ := ih ok.2 h1 ez1 l1
    exact ⟨z', h', ez', l', hle1.trans hle2⟩

theorem tabS_avoids_gap : AvoidsGap tabS := by
  intro k a b
  by_cases h : ε_ a < coreBound
  · exact .inl ((cl_gap epsilon_jump epsilon_jump opens_eps opens_eps h).mp (.atom b))
  · exact .inr (not_lt.mp h)

theorem aboveCoreTab_avoids_gap : AvoidsGap (aboveCoreTab epsStep) := by
  intro k a b
  unfold aboveCoreTab at b
  dsimp only at b
  split_ifs at b with h
  · obtain ⟨hok, _⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨z', hX, _, _, hge⟩ := progOk_rank_ge epsilon_jump hok factor_block core_power (by decide)
    have heq : ε_ a = z' := hasRankRaw_unique b.rank hX.rank
    exact .inr (heq ▸ hge)
  · have heq : ε_ a = ε_ 0 := hasRankRaw_unique b.rank rootZero_block.rank
    rw [heq]
    exact .inl (base_step.normal.strictMono (epsilon_pos 0))

theorem tabU_avoids_gap : AvoidsGap tabU := by
  intro k a b
  unfold tabU zipTab at b
  split_ifs at b
  · exact tabS_avoids_gap (k / 2) a b
  · exact aboveCoreTab_avoids_gap (k / 2) a b

theorem badC_not_hasN_tabU : ¬ HasN tabU badC :=
  badC_not_hasN_of_avoid tabU_ok tabU_avoids_gap

theorem badC_not_namedC_tabU : ¬ NamedC tabU badC :=
  badC_not_namedC_of_avoid tabU_ok tabU_avoids_gap

theorem cmpC_tabU_none_badC (f : ℕ) (Q : Pat) :
    cmpC tabU f badC Q = none ∧ cmpC tabU f Q badC = none :=
  cmpC_none_badC_of_avoid tabU_ok tabU_avoids_gap f Q

theorem cmpJ_tabU_none_badC (f : ℕ) (Q : Pat) :
    Wide.cmpJ tabU f badC Q = none ∧ Wide.cmpJ tabU f Q badC = none :=
  cmpJ_none_badC_of_avoid tabU_ok tabU_avoids_gap f Q

/-- `cmpC tabU` still does not answer on all pairs of `OrdC`. -/
theorem not_compareC_tabU :
    ¬ ∀ P Q, OrdC P → OrdC Q → ∃ f, (cmpC tabU f P Q).isSome = true := by
  intro h
  obtain ⟨f, hf⟩ := h badC badC badC_ordC badC_ordC
  rw [(cmpC_tabU_none_badC f badC).1] at hf
  cases hf

/-- `Wide.cmpJ tabU` still does not answer on all pairs of `Wide.OrdA`. -/
theorem not_compareA_tabU :
    ¬ ∀ P Q, Wide.OrdA P → Wide.OrdA Q → ∃ f, (Wide.cmpJ tabU f P Q).isSome = true := by
  intro h
  obtain ⟨f, hf⟩ := h badC badC (Wide.OrdC.toA badC_ordC) (Wide.OrdC.toA badC_ordC)
  rw [(cmpJ_tabU_none_badC f badC).1] at hf
  cases hf

/-! ## Section 3: Equal-Rank Mixed-Pair Criterion for Any Table (and `tabS`) -/

theorem cmpC_of_mid {A : ℕ → Pat} (ok : AtomsOk epsStep A) {P Q R : Pat} {x y z : O}
    (hP : OrdP P) (hQ : HasN A Q) (hRP : OrdP R) (hRN : NamedC A R)
    (rP : HasRankRaw P x) (rQ : HasRankRaw Q y) (rR : HasRankRaw R z)
    (hord : (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)) :
    ∃ f, (cmpC A f P Q).isSome = true :=
  (cmpC_iff ok).mpr (.inr (.inr (.inl
    ⟨hP.hasT, hQ, R, hRP.hasT, hRN.hasN ok, x, y, z, rP, rQ, rR, hord⟩)))

theorem cmpC_mixed_same_rank {A : ℕ → Pat} (ok : AtomsOk epsStep A) {P Q : Pat} {x : O}
    (hPT : HasT P) (hPN : ¬ HasN A P)
    (hQN : HasN A Q) (hQT : ¬ HasT Q)
    (rP : HasRankRaw P x) (rQ : HasRankRaw Q x) :
    (∃ f, (cmpC A f P Q).isSome = true) ↔
      ∃ R, OrdP R ∧ HasN A R ∧ HasRankRaw R x := by
  rw [cmpC_iff ok]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩ | h | h)
    · exact absurd h hPN
    · exact absurd h hQT
    · obtain ⟨_, _, R, hRT, hRN, x', y', z, rx', ry', rz, hord⟩ := h
      have hx' : x' = x := hasRankRaw_unique rx' rP
      have hy' : y' = x := hasRankRaw_unique ry' rQ
      rw [hx', hy'] at hord
      have hzx : z = x := by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact le_antisymm h2 h1
        · exact le_antisymm h2 h1
      exact ⟨R, hasT_iff_ordP.mp hRT, hRN, hzx ▸ rz⟩
    · exact absurd h.1 hQT
  · rintro ⟨R, hRP, hRN, rR⟩
    exact .inr (.inr (.inl ⟨hPT, hQN, R, hRP.hasT, hRN, x, x, x, rP, rQ, rR, .inl ⟨le_rfl, le_rfl⟩⟩))

theorem cmpC_tabS_mixed_same_rank {P Q : Pat} {x : O}
    (hPT : HasT P) (hPN : ¬ HasN tabS P)
    (hQN : HasN tabS Q) (hQT : ¬ HasT Q)
    (rP : HasRankRaw P x) (rQ : HasRankRaw Q x) :
    (∃ f, (cmpC tabS f P Q).isSome = true) ↔
      ∃ R, OrdP R ∧ HasN tabS R ∧ HasRankRaw R x :=
  cmpC_mixed_same_rank tabS_ok hPT hPN hQN hQT rP rQ

end LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU

#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.ordP_sub_namedC_of_cover
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpC_mixed_of_cover
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpC_iff_hasN_of_cover
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.ordP_sub_namedC_tabU
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.no_term_only_tabU
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpC_tabU_mixed
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpC_tabU_iff_hasN
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cl_gap_of_avoid
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.badC_not_hasN_of_avoid
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpC_none_badC_of_avoid
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpJ_none_badC_of_avoid
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.tabU_avoids_gap
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.badC_not_hasN_tabU
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpC_tabU_none_badC
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpJ_tabU_none_badC
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.not_compareC_tabU
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.not_compareA_tabU
#print axioms LogicUnity.CrossRepo.GeminiCrossRootCmpCTabU.cmpC_tabS_mixed_same_rank
