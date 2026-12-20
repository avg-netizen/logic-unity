import LogicUnity.CrossRepo.WilkenBridgePhiOneExactWalls
import LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls
import LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls
import R1Calculator

/-!
# WILKEN-BRIDGE: High-`μ` Fork-plus-Wall-Witness Barrier, Unconditional Two-Point Dichotomy at
`ε_(φ(2, 1) + ω)`, and Exact Zero-Tail Anatomy of Any First High-`μ` Epsilon After `φ(n + 1, 1)`

Advances `ROADMAP.md` Queue #2 (**WILKEN-BRIDGE**) directly from the `A-R2142` / `A-R2147`
frontier (`ε_(φ(2, 1) + ω)` and `(φ(n + 1, 1), φ(n + 1, 2))` for all finite `n ≥ 1`):

1. **General High-`μ` Barrier (`highMuBounded_mu_and_wall_bound`)**:
   Define `HighMuBounded R n a` to mean that the set of epsilons `β < a` with
   `ω ^ (n + 1) ≤ muVal R β` has an upper bound `j < a`.
   For every `n ≥ 1` and every epsilon `a < forkBase (n + 1) = φ(n + 2, 0)` satisfying
   `HighMuBounded R n a`:
   - `muVal R a ≤ ω ^ (n + 1)` (unconditionally rules out every jump strictly above `ω ^ (n + 1)`),
   - `lhVal a ≤ a * ω ^ (n + 1) + a * (n + 1)`, and
   - if `muVal R a = ω ^ (n + 1)`, then `lhVal a = a * ω ^ (n + 1) + a * (n + 1)` (exact zero-tail
     terminal wall, coinciding with `lh2 R (nuVal R a (muVal R a))`).
   Proof: if `ω ^ (n + 1) ≤ muVal R a` and `a * ω ^ (n + 1) + a * (n + 1) < lhVal a`, the
   `(n + 1)`-target `R 2`-fork at `u = a * ω ^ (n + 1)` together with a shifted canonical positive
   seed `u + Y_pre ⊂ (u, u + a)` for `lhVal j` lies strictly below `lhVal a`. Reflecting via
   `nativePull` down into `(0, a)` and taking the least witness `u₀ < a` descends through
   non-epsilons (`min1_shift_iff`), positive residues (`positive_residue_rows`), and positive slots
   (`non_initial_row1_same_address_cell`) to a terminal fork `u₀ = nuVal R b (ω ^ (n + 1))` inside
   an epsilon host `b < a` with `muVal R b = ω ^ (n + 1)`, forcing `lhVal j < b ≤ j`, contradiction.

2. **Unconditional Frontier Barrier at Every `e = ε_(φ(n + 1, 1) + ω)` (`n ≥ 1`)**:
   - `veblen_one_plus_omega_highMuBounded`: discharges `HighMuBounded R n (ε_(φ(n + 1, 1) + ω))`
     unconditionally with witness `j = φ(n + 1, 1)` from `A-R2142` (`gap_mu_agreement_below_veblen_one`)
     and `A-R2147` (`veblen_one_nextEps_orbit_agreement`).
   - `veblen_one_plus_omega_mu_and_wall_bound`: unconditionally at `e = ε_(φ(n + 1, 1) + ω)`:
     `muVal R e ≤ ω ^ (n + 1)`, `lhVal e ≤ e * ω ^ (n + 1) + e * (n + 1)`, and
     `muVal R e = ω ^ (n + 1) → lhVal e = e * ω ^ (n + 1) + e * (n + 1)`.

3. **Exact Two-Point Dichotomy & 5-Way Equivalence at `e = ε_(φ(2, 1) + ω)`**:
   - `phi_two_one_plus_omega_dichotomy`: unconditionally at `e = ε_(φ(2, 1) + ω)`, EITHER
     `(muVal R e = ω ∧ lhVal e = e * (ω + 1) + 1 ∧ ExactWall e ∧ Agreement R e)` OR
     `(muVal R e = ω ^ 2 ∧ lhVal e = e * ω ^ 2 + e * 2)`.
   - `phi_two_one_plus_omega_five_way_equivalence`:
     `muVal R e < ω ^ 2 ↔ muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1 ↔ ExactWall e ↔ Agreement R e`.

4. **Exact Anatomy of Any Least High-`μ` Epsilon After `φ(n + 1, 1)`**:
   - `least_high_mu_after_veblen_one_exact`: for every `n ≥ 1`, any least epsilon
     `a ∈ (φ(n + 1, 1), φ(n + 2, 0))` with `ω ^ (n + 1) ≤ muVal R a` is a limit epsilon
     `a ≥ ε_(φ(n + 1, 1) + ω)` with exact `muVal R a = ω ^ (n + 1)` and exact zero-tail wall
     `lhVal a = a * ω ^ (n + 1) + a * (n + 1)`.
   - `phi_two_two_least_high_mu_anatomy`: specialization at `n = 1` on `(φ(2, 1), φ(2, 2))`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeHighMuBarrier

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1 mem_canonicalRange_iff)
open RnSerialCalibration (rows2_rows1)
open RnCanonicalValueLimit
open RnCodedMinima (codeValue_eq_canonical codeValue_valueIs)
open DotWilkenHeight
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt isSuccLimit_gamma0_local omega0_lt_gamma0_local)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open HeightStopsNextEpsIter (nextEpsIter nextEpsIter_nat_eq_iterate)
open DotWilkenBridgeFiniteVeblenUpper (forkBase native_mu_lt_power_below_forkBase)
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open DotWilkenBridgePowerTerminal (powerTail terminal_wall_power_bounds)
open DotWilkenBridgeBlockFold
open DotWilkenBridgeCellFold
open DotWilkenBridgeNativeCellFold (in_bar_lower address_grid_dvd positive_residue_rows)
open DotWilkenBridgeNativePairFold (non_initial_row1_same_address_cell)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeVeblenGapMuWalls (phi21 phi21_lt_gamma0 phi21_lt_answer phi21_isEps
  gap_mu_agreement_below_veblen_one)
open WilkenBridgePhiOneExactWalls
  (veblen_one_nextEps_orbit_agreement veblen_one_plus_omega_four_way_equivalence
   phi_two_one_plus_omega_four_way_equivalence eps_fixed_add_omega_eq_postEps)
open WilkenBridgePostLandmarkFirstBandNativeWalls (nextEps_iter_agreement_below_BHO)
open WilkenBridgePostFixedVeblenBand (postEps postEps_zero)
open WilkenLocation (ExactWall Agreement)

noncomputable section
set_option maxHeartbeats 4000000

/-! ### Section 1: Fork-plus-Wall-Witness Seed Reflection & General High-`μ` Barrier -/

/-- Upper-boundedness of epsilons `< a` with `muVal ≥ ω ^ (n + 1)`. -/
def HighMuBounded (R : Rows) (n : ℕ) (a : O) : Prop :=
  ∃ j < a, ∀ β < a, IsEps β → (ω : O) ^ ((n + 1 : ℕ) : O) ≤ muVal R β → β ≤ j

private theorem gamma0_lt_towerID_one : (Γ₀ : O) < towerID 1 :=
  DotWilkenBridgePairedGammaFan.first_paired_arithmetic_base_is_gamma ▸
    DotWilkenBridgeBHOArithmeticDonors.donor_lt_BHO 2

private theorem forkBase_lt_gamma0 (n : ℕ) : forkBase n < Γ₀ :=
  veblen_lt_gamma0_of_lt ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local)
    isSuccLimit_gamma0_local.bot_lt

private theorem veblen_one_lt_towerID_one (n : ℕ) :
    veblen ((n + 1 : ℕ) : O) 1 < towerID 1 :=
  (veblen_lt_gamma0_of_lt ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local)
    (by simpa using (natCast_lt_omega0 1).trans omega0_lt_gamma0_local)).trans
    gamma0_lt_towerID_one

private theorem forkBase_lt_answer (n : ℕ) : forkBase n < A :=
  (forkBase_lt_gamma0 n).trans RnGammaZero.gamma0_lt_canonicalAnswer

private theorem canonical_positive_seed_rank_le {R : Rows} (hR : presents (· ≤ 2) false R)
    {m : O} (hm : m ∈ canonicalRange 2) :
    ∃ Y : Finset O, (∀ p ∈ Y, 0 < p ∧ p ≤ m) ∧
      ∀ f : O → O, SeedMap R Y f → (∀ p ∈ Y, 0 < f p) →
        ∀ t : O, (∀ p ∈ Y, f p ≤ t) → m ≤ t := by
  obtain ⟨c, hV, hE⟩ := hm
  have hW : valueIs R 2 c m := by
    rw [← hE, ← codeValue_eq_canonical hR hV]
    exact codeValue_valueIs hR hV
  obtain ⟨⟨g, hg, h1, h2⟩, hMin⟩ := hW
  let Y := (Finset.univ.image g).filter (fun x => 0 < x)
  have hgm (i : Fin (size c)) : g i ≤ m := h2 ⟨i, rfl⟩
  have hmem (i : Fin (size c)) (hp : 0 < g i) : g i ∈ Y :=
    Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, hp⟩
  refine ⟨Y, ?_, ?_⟩
  · intro p hp
    obtain ⟨hI, hpos⟩ := Finset.mem_filter.1 hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hI
    exact ⟨hpos, hgm i⟩
  · intro f hF hf0 t hft
    let g' : Fin (size c) → O := fun i => if g i = 0 then 0 else f (g i)
    have rels : ∀ i j : Fin (size c), ∀ k ≤ 2, R k (g i) (g j) → R k (g' i) (g' j) := by
      intro i j k hk H
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · have lij := (hR.1 _ _).1 H
        apply (hR.1 _ _).2
        rcases lij.lt_or_eq with Olt | Oeq
        · by_cases iz : g i = 0
          · simp only [g', if_pos iz, zero_le]
          · have ip : 0 < g i := pos_iff_ne_zero.2 iz
            simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
            exact (hF.1 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt).le
        · simp [g', Oeq]
      · have lij := (laws hR).le H
        rcases lij.lt_or_eq with Olt | Oeq
        · by_cases iz : g i = 0
          · have J : 0 < A := RnCarlsonRecurrence.nat_lt_canonicalAnswer_two 0
            have B := (kappaVal_spec hR J).2.1.2
            rw [kappaVal_zero hR, lhVal_zero] at B
            rw [iz] at H Olt
            exact (Olt.not_ge (B H)).elim
          · have ip : 0 < g i := pos_iff_ne_zero.2 iz
            simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
            exact hF.2.1 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt H
        · have I : g' i = g' j := by simp [g', Oeq]
          rw [I]; exact (laws hR).refl _
      · have lij := (laws hR).le (rows2_rows1 hR H)
        rcases lij.lt_or_eq with Olt | Oeq
        · by_cases iz : g i = 0
          · have J : 0 < A := RnCarlsonRecurrence.nat_lt_canonicalAnswer_two 0
            have B := (kappaVal_spec hR J).2.1.2
            rw [kappaVal_zero hR, lhVal_zero] at B
            rw [iz] at H Olt
            exact (Olt.not_ge (B (rows2_rows1 hR H))).elim
          · have ip : 0 < g i := pos_iff_ne_zero.2 iz
            simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
            exact hF.2.2 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt H
        · have I : g' i = g' j := by simp [g', Oeq]
          rw [I]; exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
    have hS : StrictMono g' := by
      intro i j hij
      have Olt := hg.1 hij
      by_cases iz : g i = 0
      · have jp : 0 < g j := iz ▸ Olt
        simp only [g', if_pos iz, if_neg jp.ne']
        exact hf0 _ (hmem j jp)
      · have ip : 0 < g i := pos_iff_ne_zero.2 iz
        simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
        exact hF.1 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt
    have hG' : covers R 2 c g' := ⟨hS, fun k hk i j e => rels i j k hk (hg.2 k hk i j e)⟩
    obtain ⟨i, hI⟩ := h1
    have hgmax : IsGreatest (Set.range g') (g' i) := by
      refine ⟨⟨i, rfl⟩, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact hS.monotone (hg.1.le_iff_le.1 ((hgm j).trans_eq hI.symm))
    have hB := hMin ⟨g', hG', hgmax⟩
    exact hB.trans (by
      by_cases iz : g i = 0
      · simp [g', iz]
      · simp only [g', if_neg iz]
        exact hft _ (hmem i (pos_iff_ne_zero.2 iz)))

private theorem seedMap_comp {R : Rows} {Y : Finset O} {f g : O → O}
    (hf : SeedMap R Y f)
    (hg_lt : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → g (f x) < g (f y))
    (hg1 : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → R 1 (f x) (f y) → R 1 (g (f x)) (g (f y)))
    (hg2 : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → R 2 (f x) (f y) → R 2 (g (f x)) (g (f y))) :
    SeedMap R Y (fun x => g (f x)) :=
  ⟨fun x hx y hy hxy => hg_lt x hx y hy (hf.1 x hx y hy hxy),
   fun x hx y hy hxy hr => hg1 x hx y hy (hf.1 x hx y hy hxy) (hf.2.1 x hx y hy hxy hr),
   fun x hx y hy hxy hr => hg2 x hx y hy (hf.1 x hx y hy hxy) (hf.2.2 x hx y hy hxy hr)⟩

/-- An `(n + 1)`-target `R 2`-fork anchored at `u'` with a positive seed `Y_pre` inside `(u', v 0)`. -/
private def HasForkSeed (R : Rows) (n : ℕ) (Y_pre : Finset O) (u' : O) : Prop :=
  ∃ v : Fin (n + 1) → O, ∃ f_pre : O → O,
    u' < v ⟨0, Nat.succ_pos n⟩ ∧
    (∀ i : Fin n, v ⟨i.val, by omega⟩ < v ⟨i.val + 1, by omega⟩) ∧
    (∀ i : Fin (n + 1), R 2 u' (v i)) ∧
    (∀ q ∈ Y_pre, u' < f_pre q ∧ f_pre q < v ⟨0, Nat.succ_pos n⟩) ∧
    SeedMap R Y_pre f_pre

private theorem hasForkSeed_v_mono {n : ℕ} {v : Fin (n + 1) → O}
    (hinc : ∀ i : Fin n, v ⟨i.val, by omega⟩ < v ⟨i.val + 1, by omega⟩) :
    StrictMono v := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  induction d generalizing b with
  | zero =>
    have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
    rw [hb]
    exact hinc ⟨a.val, by omega⟩
  | succ d ih =>
    have h1 := ih (b := ⟨a.val + 1 + d, by omega⟩) (by change a.val < a.val + 1 + d; omega)
      (by show a.val + 1 + d = a.val + d + 1; omega)
    have h2 : v ⟨a.val + 1 + d, by omega⟩ < v b := by
      have hval : b.val = (a.val + 1 + d) + 1 := by omega
      have hb : b = ⟨(a.val + 1 + d) + 1, by omega⟩ := Fin.ext hval
      exact (hinc ⟨a.val + 1 + d, by omega⟩).trans_eq (congrArg v hb.symm)
    exact h1.trans h2

private theorem hasForkSeed_shift_down_min1 {R : Rows} (hR : presents (· ≤ 2) false R)
    {n : ℕ} {Y_pre : Finset O} {κ u' : O} (hMin : Min1 (R 1) κ)
    (hκu : κ < u') (hW : HasForkSeed R n Y_pre u') :
    HasForkSeed R n Y_pre (u' - κ) := by
  obtain ⟨v, f_pre, huv0, hinc, h2, hpreB, hpreM⟩ := hW
  have hv_mono := hasForkSeed_v_mono hinc
  have hu_lt_vi (i : Fin (n + 1)) : u' < v i :=
    huv0.trans_le (hv_mono.monotone (Nat.zero_le _))
  have hsub (x : O) (hx : κ < x) : κ + (x - κ) = x ∧ 0 < x - κ := by
    have heq := Ordinal.add_sub_cancel_of_le hx.le
    refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_⟩
    rw [hz, add_zero] at heq
    exact hx.ne heq
  have hlt_sub {x y : O} (hx : κ < x) (hxy : x < y) : x - κ < y - κ := by
    rw [← add_lt_add_iff_left κ, (hsub x hx).1, (hsub y (hx.trans hxy)).1]
    exact hxy
  have hR1_sub {x y : O} (hx : κ < x) (hxy : x < y) (hr : R 1 x y) : R 1 (x - κ) (y - κ) := by
    have hlt := hlt_sub hx hxy
    have h := (min1_shift_iff hR hMin (hsub x hx).2 hlt.le).1.1
    rw [(hsub x hx).1, (hsub y (hx.trans hxy)).1] at h
    exact h hr
  have hR2_sub {x y : O} (hx : κ < x) (hxy : x < y) (hr : R 2 x y) : R 2 (x - κ) (y - κ) := by
    have hlt := hlt_sub hx hxy
    have h := (min1_shift_iff hR hMin (hsub x hx).2 hlt.le).2.1
    rw [(hsub x hx).1, (hsub y (hx.trans hxy)).1] at h
    exact h hr
  refine ⟨fun i => v i - κ, fun q => f_pre q - κ,
    hlt_sub hκu huv0,
    fun i => hlt_sub (hκu.trans (hu_lt_vi ⟨i.val, by omega⟩)) (hinc i),
    fun i => hR2_sub hκu (hu_lt_vi i) (h2 i), ?_, ?_⟩
  · intro q hq
    exact ⟨hlt_sub hκu (hpreB q hq).1, hlt_sub (hκu.trans (hpreB q hq).1) (hpreB q hq).2⟩
  · exact seedMap_comp (g := fun x => x - κ) hpreM
      (fun x hx _ _ h => hlt_sub (hκu.trans (hpreB x hx).1) h)
      (fun x hx _ _ h hr => hR1_sub (hκu.trans (hpreB x hx).1) h hr)
      (fun x hx _ _ h hr => hR2_sub (hκu.trans (hpreB x hx).1) h hr)

private theorem terminal_fork_pinned {R : Rows} (hR : presents (· ≤ 2) false R)
    {n : ℕ} {b ξ : O} (hb : b < forkBase (n + 1)) (hEb : IsEps b) (hξμ : ξ ≤ muVal R b)
    {v : Fin (n + 1) → O}
    (huv0 : nuVal R b ξ < v ⟨0, Nat.succ_pos n⟩)
    (hinc : ∀ i : Fin n, v ⟨i.val, by omega⟩ < v ⟨i.val + 1, by omega⟩)
    (h2 : ∀ i : Fin (n + 1), R 2 (nuVal R b ξ) (v i)) :
    let m : O := ((n + 1 : ℕ) : O)
    muVal R b = (ω : O) ^ m ∧
    ξ = (ω : O) ^ m ∧
    nuVal R b ξ = b * (ω : O) ^ m ∧
    ∀ i : Fin (n + 1), v i = b * (ω : O) ^ m + b * ((i.val + 1 : ℕ) : O) := by
  dsimp only
  let m : O := ((n + 1 : ℕ) : O)
  let u₀ := nuVal R b ξ
  have mp : (0 : O) < m := by change (0 : O) < ((n + 1 : ℕ) : O); exact_mod_cast Nat.succ_pos n
  have hbΓ : b < Γ₀ := hb.trans (forkBase_lt_gamma0 (n + 1))
  have hbA : b < A := hbΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  obtain ⟨b1, bi⟩ := admissible_epsilon hEb
  have hkb : kappaVal R b = b := (native_epsilon_fixed_through_gamma0 hR hbΓ.le hEb).1
  have hN := nuVal_mem_nuSet hR b1 hbA bi hξμ
  have hsm_b : muVal R b < b :=
    (no_self_exceeding_below_gamma0 hR b hbΓ hEb).lt_of_ne (epsilon_mu_ne_base hR hbA hEb)
  have hμ_lt : muVal R b < (ω : O) ^ ((n + 2 : ℕ) : O) :=
    native_mu_lt_power_below_forkBase hR hEb (n + 1) hb
  obtain ⟨jμ, hjμp, hjμeq⟩ := muVal_exists_opow hR hbA hEb
  have hjμ_le : jμ ≤ m := by
    have hlt : jμ < m + 1 := (opow_lt_opow_iff_right one_lt_omega0).1 (by
      rw [← hjμeq]
      simpa only [m, show ((n + 2 : ℕ) : O) = ((n + 1 : ℕ) : O) + 1 by norm_cast] using hμ_lt)
    exact Order.lt_add_one_iff.1 hlt
  have hμ_le : muVal R b ≤ (ω : O) ^ m := by
    rw [hjμeq]; exact (isNormal_opow one_lt_omega0).monotone hjμ_le
  have hv_mono := hasForkSeed_v_mono hinc
  have hu_lt_vi (i : Fin (n + 1)) : u₀ < v i :=
    huv0.trans_le (hv_mono.monotone (Nat.zero_le _))
  have hv_bar_dvd (i : Fin (n + 1)) : v i ∈ blockJBar R b ξ ∧ b ∣ v i := by
    have h := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 hbA bi hξμ).1 (h2 i)
    rwa [hkb] at h
  have hu₀_dvd : b ∣ u₀ := hkb ▸ hN.2.1
  let s (i : Fin (n + 1)) : O := slot u₀ b (v i)
  have hv_eq (i : Fin (n + 1)) : u₀ + b * s i = v i := by
    have hsp : u₀ + b * s i + rem u₀ b (v i) = v i := slot_split (x := v i) (v := u₀) (k := b) (hu_lt_vi i).le
    have hrem_dvd : b ∣ rem u₀ b (v i) := by
      have hd1 : b ∣ v i - u₀ := by
        obtain ⟨cu, hcu⟩ := hu₀_dvd
        obtain ⟨cv, hcv⟩ := (hv_bar_dvd i).2
        refine ⟨cv - cu, ?_⟩
        rw [Ordinal.mul_sub, ← hcu, ← hcv]
      have hsum : b * s i + rem u₀ b (v i) = v i - u₀ := by
        apply add_left_cancel (a := u₀)
        rw [← add_assoc, hsp, Ordinal.add_sub_cancel_of_le (hu_lt_vi i).le]
      obtain ⟨q1, hq1⟩ := hd1
      refine ⟨q1 - s i, ?_⟩
      have hle : s i ≤ q1 := by
        apply (Ordinal.isNormal_mul_right b1.pos).strictMono.le_iff_le.1
        rw [← hq1, ← hsum]
        exact le_self_add
      apply add_left_cancel (a := b * s i)
      rw [hsum, hq1, ← mul_add, Ordinal.add_sub_cancel_of_le hle]
    have hrem_lt : rem u₀ b (v i) < b := rem_lt b1.pos
    have hrem0 : rem u₀ b (v i) = 0 := by
      obtain ⟨q, hq⟩ := hrem_dvd
      rcases eq_zero_or_pos q with rfl | hqp
      · simpa using hq
      · exact absurd (hq ▸ Ordinal.le_mul_left b hqp) (not_le_of_gt hrem_lt)
    simpa only [hrem0, add_zero] using hsp
  have hs_pos : 0 < s ⟨0, Nat.succ_pos n⟩ := by
    by_contra! h0
    have hs0 : s ⟨0, Nat.succ_pos n⟩ = 0 := nonpos_iff_eq_zero.1 h0
    have := hv_eq ⟨0, Nat.succ_pos n⟩
    rw [hs0, mul_zero, add_zero] at this
    exact huv0.ne this
  have hs_mono : StrictMono s := by
    intro a c hac
    have hlt := hv_mono hac
    rw [← hv_eq a, ← hv_eq c, add_lt_add_iff_left] at hlt
    exact (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 hlt
  have hs_ge (k : ℕ) (hk : k < n + 1) : ((k + 1 : ℕ) : O) ≤ s ⟨k, hk⟩ := by
    induction k with
    | zero => simpa using Order.one_le_iff_pos.2 hs_pos
    | succ k ih =>
      have hprev := ih (by omega)
      have hlt : s ⟨k, by omega⟩ < s ⟨k + 1, hk⟩ := hs_mono (by change k < k + 1; omega)
      have h1 : ((k + 1 : ℕ) : O) + 1 ≤ s ⟨k + 1, hk⟩ :=
        Order.add_one_le_of_lt (hprev.trans_lt hlt)
      simpa only [Nat.cast_succ] using h1
  have hvn_ge : u₀ + b * m ≤ v ⟨n, Nat.lt_succ_self n⟩ := by
    rw [← hv_eq ⟨n, Nat.lt_succ_self n⟩]
    exact add_le_add_right (mul_le_mul_right (hs_ge n (Nat.lt_succ_self n)) b) u₀
  have hξ_eq : ξ = muVal R b := by
    refine hξμ.eq_or_lt.resolve_right fun hnt => ?_
    have hξ_lt_ωm : ξ < (ω : O) ^ m := hnt.trans_le hμ_le
    have hvn_bar := (hv_bar_dvd ⟨n, Nat.lt_succ_self n⟩).1
    rw [blockJBar, if_pos hnt] at hvn_bar
    have hend := nuWidth_endpoint hR hbA hEb hnt
    have hvn_lt : v ⟨n, Nat.lt_succ_self n⟩ < u₀ + nuWidth R b ξ := by
      have h2 := hvn_bar.2
      rwa [← hend] at h2
    have hw_le : nuWidth R b ξ ≤ b * m := by
      rcases eq_zero_or_pos ξ with rfl | hξp
      · rw [zero_width hR hbA hEb hnt, hkb]
        simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.2 mp) b
      · obtain ⟨σ, j, hE, hP⟩ := exists_add_opow_last ξ hξp
        have hj_lt_m : j < m := (opow_lt_opow_iff_right one_lt_omega0).1 (hP.trans_lt hξ_lt_ωm)
        have hj1_le_m : j + 1 ≤ m := Order.add_one_le_of_lt hj_lt_m
        have hj_lt_b : j < b := (right_le_opow j one_lt_omega0).trans_lt (hP.trans_lt (hnt.trans hsm_b))
        rw [nonterminal_width_of_last_power hR hbA hEb hj_lt_b hnt hE, hkb]
        exact mul_le_mul_right hj1_le_m b
    exact (hvn_ge.trans_lt hvn_lt).not_ge (add_le_add_right hw_le u₀)
  have hμ_eq : muVal R b = (ω : O) ^ m := by
    rw [hjμeq]
    congr 1
    refine hjμ_le.eq_or_lt.resolve_right fun hj_lt => ?_
    have hj1_le : jμ + 1 ≤ m := Order.add_one_le_of_lt hj_lt
    have hvn_le_lh : v ⟨n, Nat.lt_succ_self n⟩ ≤ lhVal b := by
      have hbar := (hv_bar_dvd ⟨n, Nat.lt_succ_self n⟩).1
      rw [blockJBar, hξ_eq, if_neg (lt_irrefl _)] at hbar
      exact hbar.2
    have hnu_b : u₀ = b * (ω : O) ^ jμ := by
      change nuVal R b ξ = b * (ω : O) ^ jμ
      rw [hξ_eq, hjμeq]
      exact (nuVal_power_exact_of_small hR hbA hEb hsm_b hjμp hjμeq.ge).trans
        (congrArg (· * _) hkb)
    have hlt_lh := (terminal_wall_power_bounds hR hbA hEb hjμp hjμeq.symm hsm_b).2
    have hlt_lh' : lhVal b < u₀ + b * (jμ + 1) := by
      rw [powerTail, hkb, mul_add] at hlt_lh
      rw [hnu_b, mul_add_one, ← add_assoc]
      exact hlt_lh
    have hle_top : u₀ + b * (jμ + 1) ≤ u₀ + b * m :=
      add_le_add_right (mul_le_mul_right hj1_le b) u₀
    exact (hvn_ge.trans_lt (hvn_le_lh.trans_lt (hlt_lh'.trans_le hle_top))).false
  have hξ_ωm : ξ = (ω : O) ^ m := hξ_eq.trans hμ_eq
  have hnu_eq : u₀ = b * (ω : O) ^ m := by
    change nuVal R b ξ = b * (ω : O) ^ m
    rw [hξ_ωm]
    exact (nuVal_power_exact_of_small hR hbA hEb hsm_b mp hμ_eq.ge).trans (congrArg (· * _) hkb)
  have hvn_le_lh : v ⟨n, Nat.lt_succ_self n⟩ ≤ lhVal b := by
    have hbar := (hv_bar_dvd ⟨n, Nat.lt_succ_self n⟩).1
    rw [blockJBar, hξ_eq, if_neg (lt_irrefl _)] at hbar
    exact hbar.2
  have hlt_lh := (terminal_wall_power_bounds hR hbA hEb mp hμ_eq.symm hsm_b).2
  have hs_n_lt : s ⟨n, Nat.lt_succ_self n⟩ < m + 1 := by
    have hlt : u₀ + b * s ⟨n, Nat.lt_succ_self n⟩ < u₀ + b * (m + 1) := by
      rw [hv_eq, hnu_eq, mul_add_one, ← add_assoc]
      have h' : lhVal b < b * (ω : O) ^ m + b * m + b := by
        simpa only [powerTail, hkb, mul_add] using hlt_lh
      exact hvn_le_lh.trans_lt h'
    exact (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 ((add_lt_add_iff_left u₀).1 hlt)
  have hs_n_eq : s ⟨n, Nat.lt_succ_self n⟩ = m :=
    le_antisymm (Order.lt_add_one_iff.1 hs_n_lt) (hs_ge n (Nat.lt_succ_self n))
  have hs_exact : ∀ i : Fin (n + 1), s i = ((i.val + 1 : ℕ) : O) := by
    have hdown : ∀ d : ℕ, d ≤ n → s ⟨n - d, by omega⟩ ≤ (((n - d) + 1 : ℕ) : O) := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa only [Nat.sub_zero, m] using hs_n_eq.le
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hlt : s ⟨n - (d + 1), by omega⟩ < s ⟨n - d, by omega⟩ :=
          hs_mono (by change n - (d + 1) < n - d; omega)
        have hlt' : s ⟨n - (d + 1), by omega⟩ < ((n - (d + 1) + 1 : ℕ) : O) + 1 := by
          have hnat : (n - d) + 1 = (n - (d + 1) + 1) + 1 := by omega
          rw [hnat, Nat.cast_succ] at hprev
          exact hlt.trans_le hprev
        exact Order.lt_add_one_iff.1 hlt'
    intro i
    refine le_antisymm ?_ (hs_ge i.val i.isLt)
    have hd : n - i.val ≤ n := Nat.sub_le n i.val
    have h := hdown (n - i.val) hd
    have heq : n - (n - i.val) = i.val := Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)
    have hfin : (⟨n - (n - i.val), by omega⟩ : Fin (n + 1)) = i := Fin.ext heq
    simpa only [hfin, heq] using h
  refine ⟨hμ_eq, hξ_ωm, hnu_eq, fun i => ?_⟩
  rw [← hv_eq i, hnu_eq, hs_exact i]

/-- **Core fork-plus-wall-witness exclusion**: if `a < φ(n + 2, 0)` is an epsilon satisfying
`HighMuBounded R n a`, then `a` cannot simultaneously have `ω ^ (n + 1) ≤ muVal R a` and
`a * ω ^ (n + 1) + a * (n + 1) < lhVal a`. -/
theorem highMuBounded_no_strict_wall_above_power {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {a : O} (ha : a < forkBase (n + 1)) (hEa : IsEps a)
    (hBnd : HighMuBounded R n a)
    (hμ : (ω : O) ^ ((n + 1 : ℕ) : O) ≤ muVal R a)
    (hbad : a * (ω : O) ^ ((n + 1 : ℕ) : O) + a * ((n + 1 : ℕ) : O) < lhVal a) : False := by
  let m : O := ((n + 1 : ℕ) : O)
  have mp : (0 : O) < m := by change (0 : O) < ((n + 1 : ℕ) : O); exact_mod_cast Nat.succ_pos n
  have aΓ : a < Γ₀ := ha.trans (forkBase_lt_gamma0 (n + 1))
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  obtain ⟨a1, ai⟩ := admissible_epsilon hEa
  have ka : kappaVal R a = a := (native_epsilon_fixed_through_gamma0 hR aΓ.le hEa).1
  have hsm_a : muVal R a < a :=
    (no_self_exceeding_below_gamma0 hR a aΓ hEa).lt_of_ne (epsilon_mu_ne_base hR aA hEa)
  obtain ⟨j, hj_lt_a, hj_max⟩ := hBnd
  have hjA : j < A := hj_lt_a.trans aA
  have hlhj_lt_a : lhVal j < a := (lhVal_lt_kappaVal_of_lt hR hj_lt_a aA).trans_eq ka
  -- Step 1: canonical positive seed `Y_pre` for `lhVal j`
  have hmem_j : lhVal j ∈ canonicalRange 2 := lhVal_mem hjA
  obtain ⟨Y_pre, hY_pre_B, hY_pre_rank⟩ := canonical_positive_seed_rank_le hR hmem_j
  -- Step 2: realize the `(n + 1)`-fork at `u = a * ω ^ m` + shifted `Y_pre` inside `[a, lhVal a)`
  let ξa : O := (ω : O) ^ m
  let u : O := a * ξa
  have hnu : nuVal R a ξa = u := by
    have h := nuVal_power_exact_of_small hR aA hEa hsm_a mp hμ
    rwa [ka] at h
  let y (i : Fin (n + 1)) : O := u + a * ((i.val + 1 : ℕ) : O)
  let v_top : O := u + a * m
  have hy_le_top (i : Fin (n + 1)) : y i ≤ v_top := by
    apply add_le_add_right
    apply mul_le_mul_right
    change ((i.val + 1 : ℕ) : O) ≤ ((n + 1 : ℕ) : O)
    exact_mod_cast (show i.val + 1 ≤ n + 1 by omega)
  have ma : m < a := (natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self hEa)
  have hy_bar (i : Fin (n + 1)) : y i ∈ blockJBar R a ξa := by
    rcases hμ.lt_or_eq with nt | e
    · have W := powerCap_below_base hR aA hEa ma nt
      have I : powerWidthIdx R a m = m + 1 := mul_left_cancel₀ a1.pos.ne' W
      have endp := nuWidth_endpoint hR aA hEa nt
      rw [← powerWidthIdx_mul hR aA hEa nt, I, hnu, ka] at endp
      unfold blockJBar
      rw [if_pos nt, hnu, ← endp]
      exact ⟨le_self_add, (hy_le_top i).trans_lt ((add_lt_add_iff_left _).2
        ((Ordinal.isNormal_mul_right a1.pos).strictMono (lt_add_one m)))⟩
    · unfold blockJBar
      rw [if_neg (not_lt_of_ge e.ge), hnu]
      exact ⟨le_self_add, (hy_le_top i).trans hbad.le⟩
  have hy_R2 (i : Fin (n + 1)) : R 2 u (y i) := by
    have h := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai hμ).2 ⟨hy_bar i, by
      rw [ka]; exact dvd_add (dvd_mul_right a _) (dvd_mul_right a _)⟩
    rw [hnu] at h
    exact h
  have hy0_gt : u < y ⟨0, Nat.succ_pos n⟩ := by
    simpa only [y, Fin.val_mk, zero_add, Nat.cast_one, mul_one] using lt_add_of_pos_right u a1.pos
  have hy_inc (i : Fin n) : y ⟨i.val, by omega⟩ < y ⟨i.val + 1, by omega⟩ := by
    apply (add_lt_add_iff_left u).2
    apply (Ordinal.isNormal_mul_right a1.pos).strictMono
    exact_mod_cast (show i.val + 1 < (i.val + 1) + 1 by omega)
  have ha_le_u : a ≤ u := Ordinal.le_mul_left a (opow_pos m omega0_pos)
  let Z : Finset O := (insert u (Finset.univ.image y)) ∪ Y_pre.image (fun q => u + q)
  have hZ_band : ∀ w ∈ Z, kappaVal R a ≤ w ∧ w < lhVal a := by
    rw [ka]
    intro w hw
    rcases Finset.mem_union.1 hw with hw0 | hw_pre
    · rcases Finset.mem_insert.1 hw0 with rfl | hwi
      · exact ⟨ha_le_u, (hy0_gt.trans_le (hy_le_top _)).trans hbad⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hwi
        exact ⟨ha_le_u.trans le_self_add, (hy_le_top i).trans_lt hbad⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hw_pre
      have hqB := hY_pre_B q hq
      have huq_lt : u + q < y ⟨0, Nat.succ_pos n⟩ := by
        simpa only [y, Fin.val_mk, zero_add, Nat.cast_one, mul_one] using
          (add_lt_add_iff_left u).2 (hqB.2.trans_lt hlhj_lt_a)
      exact ⟨ha_le_u.trans le_self_add, huq_lt.trans ((hy_le_top _).trans_lt hbad)⟩
  have hpull : nativePull R (kappaVal R a) (lhVal a) (fun _ _ => True) := by
    have hclause := ((RnCoreConverse313.clauses hR (lhVal_lt_coreBound aA) (kappaVal R a)).1).1
      (kappaVal_spec hR aA).2.1.1
    exact nativePull_iff.2 ((DotWilkenHeightPure.pull_one_first hclause.1).2 hclause.2)
  obtain ⟨g, ⟨hgc, _⟩, _, hg_hi, _⟩ := hpull ∅ Z (by simp) hZ_band
  simp only [Finset.empty_union] at hgc
  have huZ : u ∈ Z := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hyZ (i : Fin (n + 1)) : y i ∈ Z :=
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hpreZ {q : O} (hq : q ∈ Y_pre) : u + q ∈ Z :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
  have hSeed_pre_at_u : SeedMap R Y_pre (fun q => u + q) := by
    refine ⟨fun x _ y' _ h => (add_lt_add_iff_left u).2 h, ?_, ?_⟩
    · intro x hx y' hy' hxy hr
      have h := (smallInterval_recurrence hR a1 aA ai ξa x y' (hY_pre_B x hx).1 hxy.le
        (((hY_pre_B y' hy').2.trans_lt hlhj_lt_a).le.trans_eq ka.symm)).1.2 hr
      simpa only [u, ka] using h
    · intro x hx y' hy' hxy hr
      have h := (smallInterval_recurrence hR a1 aA ai ξa x y' (hY_pre_B x hx).1 hxy.le
        (((hY_pre_B y' hy').2.trans_lt hlhj_lt_a).le.trans_eq ka.symm)).2.2 hr
      simpa only [u, ka] using h
  have hgu_lt_a : g u < a := (hg_hi u huZ).trans_eq ka
  have hgu_wit : HasForkSeed R n Y_pre (g u) := by
    refine ⟨fun i => g (y i), fun q => g (u + q),
      hgc.1 u huZ _ (hyZ _) hy0_gt,
      fun i => hgc.1 _ (hyZ _) _ (hyZ _) (hy_inc i),
      fun i => hgc.2.2 u huZ _ (hyZ i) (hy_R2 i), ?_, ?_⟩
    · intro q hq
      have hqB := hY_pre_B q hq
      have huq_lt : u + q < y ⟨0, Nat.succ_pos n⟩ := by
        simpa only [y, Fin.val_mk, zero_add, Nat.cast_one, mul_one] using
          (add_lt_add_iff_left u).2 (hqB.2.trans_lt hlhj_lt_a)
      exact ⟨hgc.1 u huZ _ (hpreZ hq) (lt_add_of_pos_right u hqB.1),
        hgc.1 _ (hpreZ hq) _ (hyZ _) huq_lt⟩
    · exact seedMap_comp hSeed_pre_at_u
        (fun x hx y' hy' h => hgc.1 _ (hpreZ hx) _ (hpreZ hy') h)
        (fun x hx y' hy' _ hr => hgc.2.1 _ (hpreZ hx) _ (hpreZ hy') hr)
        (fun x hx y' hy' _ hr => hgc.2.2 _ (hpreZ hx) _ (hpreZ hy') hr)
  -- Step 3: Minimal witness `u₀ < a` descends to a terminal fork in some epsilon host `b < a`
  let S : Set O := {w : O | HasForkSeed R n Y_pre w}
  let u₀ : O := sInf S
  have hLeast : IsLeast S u₀ := isLeast_csInf ⟨g u, hgu_wit⟩
  have hu₀_lt_a : u₀ < a := (hLeast.2 hgu_wit).trans_lt hgu_lt_a
  obtain ⟨v', f_pre, hu₀v0, hinc', h2', hpreB', hpreM'⟩ := hLeast.1
  have hv'_mono := hasForkSeed_v_mono hinc'
  have hu₀_lt_vi (i : Fin (n + 1)) : u₀ < v' i :=
    hu₀v0.trans_le (hv'_mono.monotone (Nat.zero_le _))
  let b : O := kIndex u₀
  have hb_lt_a : b < a := (lt_kappaVal_iff_kIndex_lt hR aA).1 (ka.symm ▸ hu₀_lt_a)
  have hbA : b < A := hb_lt_a.trans aA
  have hu₀_comp : u₀ ∈ RnCarlsonRecurrence.CompI R b :=
    (kIndex_eq_iff_mem_compI hR hbA).1 rfl
  have hR1_kb_u₀ : R 1 (kappaVal R b) u₀ :=
    (laws hR).between (kappaVal_spec hR hbA).2.1.1 hu₀_comp.1 hu₀_comp.2
  have hvi_le_lhb (i : Fin (n + 1)) : v' i ≤ lhVal b :=
    (kappaVal_spec hR hbA).2.1.2 ((laws hR).trans hR1_kb_u₀ (rows2_rows1 hR (h2' i)))
  have hb_pos : 0 < b := by
    by_contra! hb0
    have hb0' : b = 0 := nonpos_iff_eq_zero.1 hb0
    have hv0_le := hvi_le_lhb ⟨0, Nat.succ_pos n⟩
    rw [hb0', lhVal_zero] at hv0_le
    exact (zero_le.trans_lt hu₀v0).not_ge hv0_le
  have hkb_lt_u₀ : kappaVal R b < u₀ := by
    refine hu₀_comp.1.lt_of_ne fun heq => ?_
    exact RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
      (kappaVal_spec hR hbA).1 (heq ▸ hu₀v0) (heq ▸ h2' ⟨0, Nat.succ_pos n⟩)
  -- Case A: `b` is not an epsilon → shift down by `kappaVal R b`
  by_cases hEb : IsEps b
  swap
  · have hlhb_lt : lhVal b < kappaVal R b + kappaVal R b := by
      by_contra! hge
      have hRdouble : R 1 (kappaVal R b) (kappaVal R b + kappaVal R b) :=
        (laws hR).between (kappaVal_spec hR hbA).2.1.1 le_self_add hge
      exact hEb ((kappaVal_rowOne_double_iff_epsilon hR hb_pos hbA).1 hRdouble)
    have hu''_lt : u₀ - kappaVal R b < u₀ := by
      have hlt_kb : u₀ - kappaVal R b < kappaVal R b := by
        rw [← add_lt_add_iff_left (kappaVal R b), Ordinal.add_sub_cancel_of_le hkb_lt_u₀.le]
        exact hu₀_comp.2.trans_lt hlhb_lt
      exact hlt_kb.trans hkb_lt_u₀
    exact hu''_lt.not_ge (hLeast.2
      (hasForkSeed_shift_down_min1 hR (kappaVal_spec hR hbA).1 hkb_lt_u₀ hLeast.1))
  -- Case B: `b` is an epsilon `< a < forkBase (n + 1)`
  have hb_fb : b < forkBase (n + 1) := hb_lt_a.trans ha
  have hbΓ : b < Γ₀ := hb_fb.trans (forkBase_lt_gamma0 (n + 1))
  have hkb : kappaVal R b = b := (native_epsilon_fixed_through_gamma0 hR hbΓ.le hEb).1
  obtain ⟨b1, bi⟩ := admissible_epsilon hEb
  have hsm_b : muVal R b < b :=
    (no_self_exceeding_below_gamma0 hR b hbΓ hEb).lt_of_ne (epsilon_mu_ne_base hR hbA hEb)
  have hlhb_lt_sq : lhVal b < b * b := by
    have h := DotWilkenBridgeSquareThreshold.lhVal_lt_kappa_mul_base_of_mu_le hR hbA hEb hsm_b.le
    rwa [hkb] at h
  obtain ⟨ξ, hξμ, hu₀_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hu₀_comp
  let q := slot (nuVal R b ξ) (kappaVal R b) u₀
  let r := rem (nuVal R b ξ) (kappaVal R b) u₀
  have hr_lt : r < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
  have hu₀_addr : address R b ξ q r = u₀ := slot_split (in_bar_lower hu₀_bar)
  have hq_lt_b : q < b := by
    have hqb_le : b * q ≤ lhVal b := by
      have h1 : kappaVal R b * q ≤ address R b ξ q r := le_add_self.trans le_self_add
      rw [hkb, hu₀_addr] at h1
      exact h1.trans hu₀_comp.2
    exact (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hqb_le.trans_lt hlhb_lt_sq)
  -- Subcase B1: `0 < r` → shift down by `grid`
  by_cases hr0 : r = 0
  swap
  · have hrp : 0 < r := pos_iff_ne_zero.2 hr0
    let grid := nuVal R b ξ + kappaVal R b * q
    have hgrid_u : grid + r = u₀ := hu₀_addr
    have hsame_cell (x : O) (hx_comp : x ∈ RnCarlsonRecurrence.CompI R b) (hx_R1 : R 1 u₀ x) :
        ∃ tx < kappaVal R b, grid + tx = x := by
      obtain ⟨ζx, hζxμ, hx_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hx_comp
      let sx := slot (nuVal R b ζx) (kappaVal R b) x
      let tx := rem (nuVal R b ζx) (kappaVal R b) x
      have htx_lt : tx < kappaVal R b :=
        rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
      have hx_addr : address R b ζx sx tx = x := slot_split (in_bar_lower hx_bar)
      have hsame := non_initial_row1_same_address_cell hR hbA hEb hξμ hζxμ hq_lt_b hr_lt htx_lt
        (Or.inr hrp) (hu₀_addr.symm ▸ hu₀_bar) (hx_addr.symm ▸ hx_bar)
        (hu₀_addr.symm ▸ hx_addr.symm ▸ hx_R1)
      refine ⟨tx, htx_lt, ?_⟩
      rw [← hsame.1, ← hsame.2] at hx_addr
      exact hx_addr
    have hvi_lt_cell (i : Fin (n + 1)) : v' i < grid + kappaVal R b := by
      obtain ⟨ti, hti, heq⟩ := hsame_cell (v' i)
        ⟨hu₀_comp.1.trans (hu₀_lt_vi i).le, hvi_le_lhb i⟩ (rows2_rows1 hR (h2' i))
      exact heq ▸ (add_lt_add_iff_left grid).2 hti
    have hgrid_lt_u₀ : grid < u₀ := hgrid_u ▸ lt_add_of_pos_right grid hrp
    have hsub_grid {x : O} (hx : grid < x) (hx_lt : x < grid + kappaVal R b) :
        grid + (x - grid) = x ∧ 0 < x - grid ∧ x - grid < kappaVal R b := by
      have heq := Ordinal.add_sub_cancel_of_le hx.le
      refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_, (add_lt_add_iff_left grid).1 (heq.trans_lt hx_lt)⟩
      rw [hz, add_zero] at heq
      exact hx.ne heq
    have hlt_g {x y' : O} (hx : grid < x) (hxy : x < y') : x - grid < y' - grid := by
      rw [← add_lt_add_iff_left grid, Ordinal.add_sub_cancel_of_le hx.le,
        Ordinal.add_sub_cancel_of_le (hx.trans hxy).le]
      exact hxy
    have hR1_g {x y' : O} (hx : grid < x) (hy : y' < grid + kappaVal R b) (hxy : x < y')
        (hr : R 1 x y') : R 1 (x - grid) (y' - grid) := by
      have sx := hsub_grid hx (hxy.trans hy)
      have sy := hsub_grid (hx.trans hxy) hy
      have h := (positive_residue_rows (q := q) hR hbA hEb hξμ sx.2.1 (hlt_g hx hxy).le
        sy.2.2.le).1.1
      change R 1 (grid + (x - grid)) (grid + (y' - grid)) → R 1 (x - grid) (y' - grid) at h
      rw [sx.1, sy.1] at h
      exact h hr
    have hR2_g {x y' : O} (hx : grid < x) (hy : y' < grid + kappaVal R b) (hxy : x < y')
        (hr : R 2 x y') : R 2 (x - grid) (y' - grid) := by
      have sx := hsub_grid hx (hxy.trans hy)
      have sy := hsub_grid (hx.trans hxy) hy
      have h := (positive_residue_rows (q := q) hR hbA hEb hξμ sx.2.1 (hlt_g hx hxy).le
        sy.2.2.le).2.1
      change R 2 (grid + (x - grid)) (grid + (y' - grid)) → R 2 (x - grid) (y' - grid) at h
      rw [sx.1, sy.1] at h
      exact h hr
    have hW_r : HasForkSeed R n Y_pre r := by
      have hr_eq : u₀ - grid = r := by rw [← hgrid_u, Ordinal.add_sub_cancel]
      rw [← hr_eq]
      refine ⟨fun i => v' i - grid, fun q' => f_pre q' - grid,
        hlt_g hgrid_lt_u₀ hu₀v0,
        fun i => hlt_g (hgrid_lt_u₀.trans (hu₀_lt_vi ⟨i.val, by omega⟩)) (hinc' i),
        fun i => hR2_g hgrid_lt_u₀ (hvi_lt_cell i) (hu₀_lt_vi i) (h2' i), ?_, ?_⟩
      · intro q' hq'
        exact ⟨hlt_g hgrid_lt_u₀ (hpreB' q' hq').1,
          hlt_g (hgrid_lt_u₀.trans (hpreB' q' hq').1) (hpreB' q' hq').2⟩
      · exact seedMap_comp (g := fun x => x - grid) hpreM'
          (fun x hx _ _ h => hlt_g (hgrid_lt_u₀.trans (hpreB' x hx).1) h)
          (fun x hx y' hy' h hr => hR1_g (hgrid_lt_u₀.trans (hpreB' x hx).1)
            ((hpreB' y' hy').2.trans (hvi_lt_cell ⟨0, Nat.succ_pos n⟩)) h hr)
          (fun x hx y' hy' h hr => hR2_g (hgrid_lt_u₀.trans (hpreB' x hx).1)
            ((hpreB' y' hy').2.trans (hvi_lt_cell ⟨0, Nat.succ_pos n⟩)) h hr)
    exact (hr_lt.trans_le hu₀_comp.1).not_ge (hLeast.2 hW_r)
  -- Subcase B2: `r = 0` and `0 < q` → impossible
  by_cases hq0 : q = 0
  swap
  · have hqp : 0 < q := pos_iff_ne_zero.2 hq0
    have hv0_comp : v' ⟨0, Nat.succ_pos n⟩ ∈ RnCarlsonRecurrence.CompI R b :=
      ⟨hu₀_comp.1.trans hu₀v0.le, hvi_le_lhb ⟨0, Nat.succ_pos n⟩⟩
    obtain ⟨ζv, hζvμ, hv0_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hv0_comp
    let sv := slot (nuVal R b ζv) (kappaVal R b) (v' ⟨0, Nat.succ_pos n⟩)
    let tv := rem (nuVal R b ζv) (kappaVal R b) (v' ⟨0, Nat.succ_pos n⟩)
    have htv_lt : tv < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
    have hv0_addr : address R b ζv sv tv = v' ⟨0, Nat.succ_pos n⟩ := slot_split (in_bar_lower hv0_bar)
    have hsame_v := non_initial_row1_same_address_cell hR hbA hEb hξμ hζvμ hq_lt_b hr_lt htv_lt
      (Or.inl hqp) (hu₀_addr.symm ▸ hu₀_bar) (hv0_addr.symm ▸ hv0_bar)
      (hu₀_addr.symm ▸ hv0_addr.symm ▸ rows2_rows1 hR (h2' ⟨0, Nat.succ_pos n⟩))
    have hdvd_u₀ : kappaVal R b ∣ u₀ := by
      rw [← hu₀_addr, address, hr0, add_zero]
      exact address_grid_dvd hR hbA hEb hξμ q
    have hdvd_v0 : kappaVal R b ∣ v' ⟨0, Nat.succ_pos n⟩ :=
      dvd_of_rowTwo_dvd hR b1 hbA bi hdvd_u₀ (h2' ⟨0, Nat.succ_pos n⟩)
    have hv0_eq_u₀_add : u₀ + tv = v' ⟨0, Nat.succ_pos n⟩ := by
      have h := hv0_addr
      rw [← hsame_v.1, ← hsame_v.2] at h
      change (nuVal R b ξ + kappaVal R b * q) + tv = v' ⟨0, Nat.succ_pos n⟩ at h
      have hu₀_eq : nuVal R b ξ + kappaVal R b * q = u₀ := by
        simpa only [address, hr0, add_zero] using hu₀_addr
      rwa [hu₀_eq] at h
    have htv_dvd : kappaVal R b ∣ tv := by
      obtain ⟨c1, hc1⟩ := hdvd_u₀
      obtain ⟨c2, hc2⟩ := hdvd_v0
      have hle : c1 ≤ c2 := by
        apply (Ordinal.isNormal_mul_right (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))).strictMono.le_iff_le.1
        rw [← hc1, ← hc2]
        exact hu₀v0.le
      refine ⟨c2 - c1, ?_⟩
      apply add_left_cancel (a := u₀)
      rw [hv0_eq_u₀_add, hc1, ← mul_add, Ordinal.add_sub_cancel_of_le hle, hc2]
    obtain ⟨ct, hct⟩ := htv_dvd
    rcases eq_zero_or_pos ct with rfl | hctp
    · rw [mul_zero] at hct
      rw [hct, add_zero] at hv0_eq_u₀_add
      exact hu₀v0.ne hv0_eq_u₀_add
    · exact (hct ▸ Ordinal.le_mul_left _ hctp).not_gt htv_lt
  -- Subcase B3: `r = 0` and `q = 0` → `u₀ = nuVal R b ξ`
  have hu₀_eq_nu : u₀ = nuVal R b ξ := by
    simpa only [address, hq0, mul_zero, add_zero, hr0] using hu₀_addr.symm
  obtain ⟨hμb, _, hnu_b, hv'_pin⟩ := terminal_fork_pinned hR hb_fb hEb hξμ
    (hu₀_eq_nu ▸ hu₀v0) hinc' (fun i => hu₀_eq_nu ▸ h2' i)
  have hb_le_j : b ≤ j := hj_max b hb_lt_a hEb hμb.ge
  -- Unshift `Y_pre` inside `(u₀, v' 0) = (b * ω ^ m, b * ω ^ m + b)` to force `lhVal j < b`
  have hu₀_val : u₀ = b * (ω : O) ^ m := hu₀_eq_nu.trans hnu_b
  have hv'0_val : v' ⟨0, Nat.succ_pos n⟩ = u₀ + b := by
    have h := hv'_pin ⟨0, Nat.succ_pos n⟩
    dsimp only at h
    rw [zero_add, Nat.cast_one, mul_one, ← hu₀_val] at h
    exact h
  have hsub_u₀ {x : O} (hx : u₀ < x) (hx_lt : x < u₀ + b) :
      u₀ + (x - u₀) = x ∧ 0 < x - u₀ ∧ x - u₀ < b := by
    have heq := Ordinal.add_sub_cancel_of_le hx.le
    refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_, (add_lt_add_iff_left u₀).1 (heq.trans_lt hx_lt)⟩
    rw [hz, add_zero] at heq
    exact hx.ne heq
  have hlt_u₀ {x y' : O} (hx : u₀ < x) (hxy : x < y') : x - u₀ < y' - u₀ := by
    rw [← add_lt_add_iff_left u₀, Ordinal.add_sub_cancel_of_le hx.le,
      Ordinal.add_sub_cancel_of_le (hx.trans hxy).le]
    exact hxy
  have hpre_seed_sub : SeedMap R Y_pre (fun q' => f_pre q' - u₀) := by
    refine ⟨fun x hx y' hy' h => hlt_u₀ (hpreB' x hx).1 (hpreM'.1 x hx y' hy' h), ?_, ?_⟩
    · intro x hx y' hy' hxy hr
      have hlt := hpreM'.1 x hx y' hy' hxy
      have sx := hsub_u₀ (hpreB' x hx).1 (hv'0_val ▸ (hpreB' x hx).2)
      have sy := hsub_u₀ (hpreB' y' hy').1 (hv'0_val ▸ (hpreB' y' hy').2)
      have h := (smallInterval_recurrence hR b1 hbA bi ((ω : O) ^ m)
        (f_pre x - u₀) (f_pre y' - u₀) sx.2.1 (hlt_u₀ (hpreB' x hx).1 hlt).le
        (sy.2.2.le.trans_eq hkb.symm)).1.1
      rw [hkb, ← hu₀_val, sx.1, sy.1] at h
      exact h (hpreM'.2.1 x hx y' hy' hxy hr)
    · intro x hx y' hy' hxy hr
      have hlt := hpreM'.1 x hx y' hy' hxy
      have sx := hsub_u₀ (hpreB' x hx).1 (hv'0_val ▸ (hpreB' x hx).2)
      have sy := hsub_u₀ (hpreB' y' hy').1 (hv'0_val ▸ (hpreB' y' hy').2)
      have h := (smallInterval_recurrence hR b1 hbA bi ((ω : O) ^ m)
        (f_pre x - u₀) (f_pre y' - u₀) sx.2.1 (hlt_u₀ (hpreB' x hx).1 hlt).le
        (sy.2.2.le.trans_eq hkb.symm)).2.1
      rw [hkb, ← hu₀_val, sx.1, sy.1] at h
      exact h (hpreM'.2.2 x hx y' hy' hxy hr)
  let sup_pre : O := Y_pre.sup (fun q' => f_pre q' - u₀)
  have hsup_lt : sup_pre < b :=
    (Finset.sup_lt_iff b1.pos).2 fun q' hq' =>
      (hsub_u₀ (hpreB' q' hq').1 (hv'0_val ▸ (hpreB' q' hq').2)).2.2
  have hlhj_lt_b : lhVal j < b :=
    (hY_pre_rank (fun q' => f_pre q' - u₀) hpre_seed_sub
      (fun q' hq' => (hsub_u₀ (hpreB' q' hq').1 (hv'0_val ▸ (hpreB' q' hq').2)).2.1)
      sup_pre (fun q' hq' => Finset.le_sup (f := fun q' => f_pre q' - u₀) hq')).trans_lt hsup_lt
  have hj_le_lhj : j ≤ lhVal j := (le_kappaVal hR hjA).trans (kappaVal_le_lhVal hR hjA)
  exact (hj_le_lhj.trans_lt hlhj_lt_b).not_ge hb_le_j

/-- **General High-`μ` Barrier Theorem**:
For every `n : ℕ` and every epsilon `a < φ(n + 2, 0)` satisfying `HighMuBounded R n a`:
1. `muVal R a ≤ ω ^ (n + 1)`,
2. `lhVal a ≤ a * ω ^ (n + 1) + a * (n + 1)`, and
3. if `muVal R a = ω ^ (n + 1)`, then `lhVal a = a * ω ^ (n + 1) + a * (n + 1)`. -/
theorem highMuBounded_mu_and_wall_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) {a : O} (ha : a < forkBase (n + 1)) (hEa : IsEps a)
    (hBnd : HighMuBounded R n a) :
    let m : O := ((n + 1 : ℕ) : O)
    muVal R a ≤ (ω : O) ^ m ∧
    lhVal a ≤ a * (ω : O) ^ m + a * m ∧
    (muVal R a = (ω : O) ^ m → lhVal a = a * (ω : O) ^ m + a * m) := by
  dsimp only
  let m : O := ((n + 1 : ℕ) : O)
  have mp : (0 : O) < m := by change (0 : O) < ((n + 1 : ℕ) : O); exact_mod_cast Nat.succ_pos n
  have aΓ : a < Γ₀ := ha.trans (forkBase_lt_gamma0 (n + 1))
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  obtain ⟨a1, ai⟩ := admissible_epsilon hEa
  have ka : kappaVal R a = a := (native_epsilon_fixed_through_gamma0 hR aΓ.le hEa).1
  have hsm_a : muVal R a < a :=
    (no_self_exceeding_below_gamma0 hR a aΓ hEa).lt_of_ne (epsilon_mu_ne_base hR aA hEa)
  have ma : m < a := (natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self hEa)
  have hμ_le : muVal R a ≤ (ω : O) ^ m := by
    by_contra! hgt
    have hnu : nuVal R a ((ω : O) ^ m) = a * (ω : O) ^ m := by
      have h := nuVal_power_exact_of_small hR aA hEa hsm_a mp hgt.le
      rwa [ka] at h
    have W := powerCap_below_base hR aA hEa ma hgt
    have I : powerWidthIdx R a m = m + 1 := mul_left_cancel₀ a1.pos.ne' W
    have endp := nuWidth_endpoint hR aA hEa hgt
    rw [← powerWidthIdx_mul hR aA hEa hgt, I, hnu, ka] at endp
    have hlt_next : a * (ω : O) ^ m + a * m < nuVal R a ((ω : O) ^ m + 1) := by
      rw [← endp]
      exact (add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right a1.pos).strictMono (lt_add_one m))
    have hnext_le : nuVal R a ((ω : O) ^ m + 1) ≤ lhVal a :=
      (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt hgt)).1.2
    exact highMuBounded_no_strict_wall_above_power hR n ha hEa hBnd hgt.le (hlt_next.trans_le hnext_le)
  have hlh_le : lhVal a ≤ a * (ω : O) ^ m + a * m := by
    rcases hμ_le.eq_or_lt with hEq | hLt
    · exact le_of_not_gt fun hbad =>
        highMuBounded_no_strict_wall_above_power hR n ha hEa hBnd hEq.ge hbad
    · obtain ⟨jμ, hjμp, hjμeq⟩ := muVal_exists_opow hR aA hEa
      have hj_lt : jμ < m := (opow_lt_opow_iff_right one_lt_omega0).1 (hjμeq ▸ hLt)
      have hj1_le : jμ + 1 ≤ m := Order.add_one_le_of_lt hj_lt
      have htop := (terminal_wall_power_bounds hR aA hEa hjμp hjμeq.symm hsm_a).2
      rw [powerTail, ka, mul_add] at htop
      have hω_le : a * (ω : O) ^ jμ + a * jμ + a ≤ a * (ω : O) ^ m + a * m := by
        calc a * (ω : O) ^ jμ + a * jμ + a
            = a * (ω : O) ^ jμ + a * (jμ + 1) := by rw [mul_add_one, add_assoc]
          _ ≤ a * (ω : O) ^ m + a * m :=
              add_le_add (mul_le_mul_right ((isNormal_opow one_lt_omega0).monotone hj_lt.le) a)
                (mul_le_mul_right hj1_le a)
      exact (htop.trans_le hω_le).le
  refine ⟨hμ_le, hlh_le, fun hEq => le_antisymm hlh_le ?_⟩
  have hlow := (terminal_wall_power_bounds hR aA hEa mp hEq.symm hsm_a).1
  rw [powerTail, ka, add_zero, mul_add] at hlow
  exact hlow

/-! ### Section 2: Unconditional Frontier Barrier at Every `e = ε_(φ(n + 1, 1) + ω)` (`n ≥ 1`) -/

private theorem forkBase_succ_isEps (n : ℕ) : IsEps (forkBase (n + 1)) :=
  (veblen_zero_apply _).symm.trans
    (veblen_veblen_of_lt (by exact_mod_cast Nat.succ_pos (n + 1)) 0)

private theorem veblen_one_lt_forkBase_succ (n : ℕ) :
    veblen ((n + 1 : ℕ) : O) 1 < forkBase (n + 1) :=
  WilkenBridgeFiniteVeblenNativeWalls.veblen_lt_forkBase_succ n
    (one_lt_of_eps (forkBase_succ_isEps n))

private theorem veblen_one_isEps (n : ℕ) : IsEps (veblen ((n + 1 : ℕ) : O) 1) :=
  (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt (by exact_mod_cast Nat.succ_pos n) 1)

private theorem eps_veblen_one_add_omega_lt_forkBase_succ (n : ℕ) (hn : 1 ≤ n) :
    ε_ (veblen ((n + 1 : ℕ) : O) 1 + ω) < forkBase (n + 1) := by
  have hfb_eps : ε_ (forkBase (n + 1)) = forkBase (n + 1) := by
    change veblen 1 (veblen ((n + 2 : ℕ) : O) 0) = veblen ((n + 2 : ℕ) : O) 0
    exact veblen_veblen_of_lt (by exact_mod_cast (show 1 < n + 2 by omega)) 0
  have hfb_add : IsPrincipal (· + ·) (forkBase (n + 1)) :=
    principal_of_eps (forkBase_succ_isEps n)
  have hω_lt : (ω : O) < forkBase (n + 1) := by
    have hε0_eps : IsEps (ε_ 0) :=
      (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt zero_lt_one 0)
    have hε0_lt : ε_ 0 < forkBase (n + 1) := by
      rw [← hfb_eps]
      exact veblen_right_strictMono 1 (one_lt_of_eps (forkBase_succ_isEps n)).pos
    exact (omega0_le_of_opow_self hε0_eps).trans_lt hε0_lt
  have harg : veblen ((n + 1 : ℕ) : O) 1 + ω < forkBase (n + 1) :=
    hfb_add (veblen_one_lt_forkBase_succ n) hω_lt
  rw [← hfb_eps]
  exact veblen_right_strictMono 1 harg

/-- For every `n ≥ 1`, `HighMuBounded R n (ε_(φ(n + 1, 1) + ω))` holds unconditionally
with witness `j = φ(n + 1, 1)`. -/
theorem veblen_one_plus_omega_highMuBounded {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) :
    HighMuBounded R n (ε_ (veblen ((n + 1 : ℕ) : O) 1 + ω)) := by
  let b := veblen ((n + 1 : ℕ) : O) 1
  have hbE : IsEps b := veblen_one_isEps n
  have h1lt : (1 : O) < ((n + 1 : ℕ) : O) := by exact_mod_cast (show 1 < n + 1 by omega)
  have hbFix : ε_ b = b := by
    change veblen 1 (veblen ((n + 1 : ℕ) : O) 1) = veblen ((n + 1 : ℕ) : O) 1
    exact veblen_veblen_of_lt h1lt 1
  have hb_lt_e : b < ε_ (b + ω) := by
    conv_lhs => rw [← hbFix]
    exact veblen_right_strictMono 1 (lt_add_of_pos_right b omega0_pos)
  refine ⟨b, hb_lt_e, fun β hβ hEβ hμβ => ?_⟩
  rcases le_or_gt β b with hle | hgt
  · exact hle
  · exfalso
    -- Since `b < β < ε_(b + ω) = postEps b ω = ⨆ k : ℕ, nextEps^[k + 1] b`,
    -- `β` must be `nextEps^[k + 1] b` for some `k : ℕ`, where `muVal R β = ω < ω ^ (n + 1)`!
    have he_eq : ε_ (b + ω) = postEps b ω := eps_fixed_add_omega_eq_postEps hbFix
    rw [he_eq, WilkenBridgePostFixedVeblenBand.postEps_limit b isSuccLimit_omega0,
      Ordinal.lt_iSup_iff] at hβ
    obtain ⟨⟨δ, hδω⟩, hβδ⟩ := hβ
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hδω
    have hpost_k : postEps b (k : O) = nextEps^[k + 1] b := by
      rw [postEps, nextEpsIter_nat_eq_iterate, Function.iterate_succ_apply]
    rw [hpost_k] at hβδ
    -- Every epsilon `β` with `b < β < nextEps^[k + 1] b` equals `nextEps^[r + 1] b` for some `r < k`
    have hmem_orbit : ∀ m : ℕ, ∀ x : O, b < x → x < nextEps^[m] b → IsEps x →
        ∃ r : ℕ, x = nextEps^[r + 1] b := by
      intro m
      induction m with
      | zero => intro x h1 h2 _; exact absurd (h1.trans h2) (lt_irrefl _)
      | succ m ih =>
        intro x hbx hxlt hEx
        rw [Function.iterate_succ_apply'] at hxlt
        rcases lt_or_ge x (nextEps^[m] b) with hlt | hge
        · exact ih x hbx hlt hEx
        · rcases hge.eq_or_lt with rfl | hgt'
          · cases m with
            | zero => exact absurd hbx (lt_irrefl _)
            | succ r => exact ⟨r, rfl⟩
          · exact absurd (nextEps_le_of_lt_eps hgt' hEx) hxlt.not_ge
    obtain ⟨r, rfl⟩ := hmem_orbit (k + 1) β hgt hβδ hEβ
    have hck := nextEps_iter_agreement_below_BHO hR (veblen_one_lt_towerID_one n) r
    have hpost_r : postEps b (r : O) = nextEps^[r + 1] b := by
      rw [postEps, nextEpsIter_nat_eq_iterate, Function.iterate_succ_apply]
    have hμ_eq : muVal R (nextEps^[r + 1] b) = ω := hpost_r ▸ hck.2.2.2.1
    rw [hμ_eq] at hμβ
    have hω_lt : (ω : O) < (ω : O) ^ ((n + 1 : ℕ) : O) := by
      conv_lhs => rw [← Ordinal.opow_one (ω : O)]
      exact Ordinal.isNormal_opow one_lt_omega0 |>.strictMono h1lt
    exact hω_lt.not_ge hμβ

/-- **Unconditional frontier barrier at `e = ε_(φ(n + 1, 1) + ω)` for every `n ≥ 1`**:
1. `muVal R e ≤ ω ^ (n + 1)`,
2. `lhVal e ≤ e * ω ^ (n + 1) + e * (n + 1)`, and
3. `muVal R e = ω ^ (n + 1) → lhVal e = e * ω ^ (n + 1) + e * (n + 1)`. -/
theorem veblen_one_plus_omega_mu_and_wall_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) :
    let e := ε_ (veblen ((n + 1 : ℕ) : O) 1 + ω)
    let m : O := ((n + 1 : ℕ) : O)
    muVal R e ≤ (ω : O) ^ m ∧
    lhVal e ≤ e * (ω : O) ^ m + e * m ∧
    (muVal R e = (ω : O) ^ m → lhVal e = e * (ω : O) ^ m + e * m) := by
  dsimp only
  have heE : IsEps (ε_ (veblen ((n + 1 : ℕ) : O) 1 + ω)) := by
    change (ω : O) ^ (ε_ (veblen ((n + 1 : ℕ) : O) 1 + ω)) = ε_ (veblen ((n + 1 : ℕ) : O) 1 + ω)
    rw [← veblen_zero_apply, ← HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact veblen_veblen_of_lt zero_lt_one _
  exact highMuBounded_mu_and_wall_bound hR n
    (eps_veblen_one_add_omega_lt_forkBase_succ n hn) heE
    (veblen_one_plus_omega_highMuBounded hR n hn)

/-! ### Section 3: Exact Two-Point Dichotomy & 5-Way Equivalence at `ε_(φ(2, 1) + ω)` -/

/-- **Unconditional exact two-point dichotomy at `e = ε_(φ(2, 1) + ω)`**:
either `e` has Wilken's value `muVal R e = ω` with exact wall `e * (ω + 1) + 1`, `ExactWall e`,
and full `Agreement R e`, OR `muVal R e = ω ^ 2` with exact zero-tail terminal wall
`lhVal e = e * ω ^ 2 + e * 2`.
No third value of `muVal R e` and no positive tail above `e * ω ^ 2 + e * 2` can occur. -/
theorem phi_two_one_plus_omega_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R) :
    let e := ε_ (phi21 + ω)
    (muVal R e = ω ∧ lhVal e = e * (ω + 1) + 1 ∧ ExactWall e ∧ Agreement R e) ∨
    (muVal R e = (ω : O) ^ (2 : O) ∧
      lhVal e = e * (ω : O) ^ (2 : O) + e * 2) := by
  dsimp only
  have hB := veblen_one_plus_omega_mu_and_wall_bound hR 1 le_rfl
  dsimp only at hB
  have h2 : ((1 + 1 : ℕ) : O) = 2 := by norm_num
  rw [h2] at hB
  change muVal R (ε_ (phi21 + ω)) ≤ (ω : O) ^ (2 : O) ∧
    lhVal (ε_ (phi21 + ω)) ≤ ε_ (phi21 + ω) * (ω : O) ^ (2 : O) + ε_ (phi21 + ω) * 2 ∧
    (muVal R (ε_ (phi21 + ω)) = (ω : O) ^ (2 : O) →
      lhVal (ε_ (phi21 + ω)) = ε_ (phi21 + ω) * (ω : O) ^ (2 : O) + ε_ (phi21 + ω) * 2) at hB
  have heE : IsEps (ε_ (phi21 + ω)) := by
    change (ω : O) ^ (ε_ (phi21 + ω)) = ε_ (phi21 + ω)
    rw [← veblen_zero_apply, ← HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact veblen_veblen_of_lt zero_lt_one _
  have heA : ε_ (phi21 + ω) < A :=
    (eps_veblen_one_add_omega_lt_forkBase_succ 1 le_rfl).trans
      ((forkBase_lt_gamma0 2).trans RnGammaZero.gamma0_lt_canonicalAnswer)
  obtain ⟨ξ, _, hξ⟩ := muVal_exists_opow hR heA heE
  have hωle : (ω : O) ≤ muVal R (ε_ (phi21 + ω)) := omega0_le_muVal hR heA heE
  have h1le : (1 : O) ≤ ξ := by
    have hωle' : (ω : O) ^ (1 : O) ≤ (ω : O) ^ ξ := by
      simpa only [Ordinal.opow_one, ← hξ] using hωle
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.le_iff_le.1 hωle'
  have hle2 : ξ ≤ 2 := by
    have hμle := hB.1
    rw [hξ] at hμle
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.le_iff_le.1 hμle
  rcases h1le.eq_or_lt with h1eq | h1lt
  · left
    have hμω : muVal R (ε_ (phi21 + ω)) = ω := by rw [hξ, ← h1eq, Ordinal.opow_one]
    have h4 := phi_two_one_plus_omega_four_way_equivalence hR
    dsimp only at h4
    have hW := h4.1.1 hμω
    have hEW := h4.2.1.1 hW
    have hAg := h4.2.2.1 hEW
    exact ⟨hμω, hW, hEW, hAg⟩
  · right
    have h2le : (2 : O) ≤ ξ := by
      have h11 : (1 : O) + 1 = 2 := by norm_num
      rw [← h11]
      exact Order.add_one_le_of_lt h1lt
    have hξ2 : ξ = 2 := le_antisymm hle2 h2le
    have hμ2 : muVal R (ε_ (phi21 + ω)) = (ω : O) ^ (2 : O) := by rw [hξ, hξ2]
    exact ⟨hμ2, hB.2.2 hμ2⟩

/-- **Unconditional 5-way equivalence at `e = ε_(φ(2, 1) + ω)`**:
`muVal R e < ω ^ 2 ↔ muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1 ↔ ExactWall e ↔ Agreement R e`. -/
theorem phi_two_one_plus_omega_five_way_equivalence {R : Rows} (hR : presents (· ≤ 2) false R) :
    let e := ε_ (phi21 + ω)
    (muVal R e < (ω : O) ^ (2 : O) ↔ muVal R e = ω) ∧
    (muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1) ∧
    (lhVal e = e * (ω + 1) + 1 ↔ ExactWall e) ∧
    (ExactWall e ↔ Agreement R e) := by
  dsimp only
  have h4 := phi_two_one_plus_omega_four_way_equivalence hR
  dsimp only at h4
  refine ⟨?_, h4.1, h4.2.1, h4.2.2⟩
  constructor
  · intro hlt
    rcases phi_two_one_plus_omega_dichotomy hR with h1 | h2
    · exact h1.1
    · exact absurd h2.1 hlt.ne
  · intro hμ
    rw [hμ]
    conv_lhs => rw [← Ordinal.opow_one (ω : O)]
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono (by norm_num)

/-! ### Section 4: Exact Anatomy of Any Least High-`μ` Epsilon After `φ(n + 1, 1)` -/

/-- **Exact anatomy of any least high-`μ` epsilon after `φ(n + 1, 1)`** (for every `n ≥ 1`):
If `a` is an epsilon in `(φ(n + 1, 1), φ(n + 2, 0))` with `ω ^ (n + 1) ≤ muVal R a`, and no
strictly smaller epsilon `β ∈ (φ(n + 1, 1), a)` satisfies `ω ^ (n + 1) ≤ muVal R β`, then:
1. `ε_(φ(n + 1, 1) + ω) ≤ a` (every `nextEps`-iterate of `φ(n + 1, 1)` has `muVal = ω`),
2. `a` is a limit epsilon (`∀ b, a ≠ nextEps b`),
3. `muVal R a = ω ^ (n + 1)` (exact, no jump above `ω ^ (n + 1)`), and
4. `lhVal a = a * ω ^ (n + 1) + a * (n + 1)` and `lh2 R (nuVal R a (muVal R a)) = a * ω ^ (n + 1) + a * (n + 1)`
   (exact zero-tail terminal wall). -/
theorem least_high_mu_after_veblen_one_exact {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) {a : O}
    (hgt : veblen ((n + 1 : ℕ) : O) 1 < a)
    (hlt : a < forkBase (n + 1)) (hE : IsEps a)
    (hμge : (ω : O) ^ ((n + 1 : ℕ) : O) ≤ muVal R a)
    (hmin : ∀ β, veblen ((n + 1 : ℕ) : O) 1 < β → β < a → IsEps β →
      muVal R β < (ω : O) ^ ((n + 1 : ℕ) : O)) :
    ε_ (veblen ((n + 1 : ℕ) : O) 1 + ω) ≤ a ∧
    (∀ b : O, a ≠ nextEps b) ∧
    muVal R a = (ω : O) ^ ((n + 1 : ℕ) : O) ∧
    lhVal a = a * (ω : O) ^ ((n + 1 : ℕ) : O) + a * ((n + 1 : ℕ) : O) := by
  let b := veblen ((n + 1 : ℕ) : O) 1
  have h1lt : (1 : O) < ((n + 1 : ℕ) : O) := by exact_mod_cast (show 1 < n + 1 by omega)
  have hω_lt : (ω : O) < (ω : O) ^ ((n + 1 : ℕ) : O) := by
    conv_lhs => rw [← Ordinal.opow_one (ω : O)]
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono h1lt
  have hHMB : HighMuBounded R n a := by
    refine ⟨b, hgt, fun β hβ hEβ hμβ => ?_⟩
    rcases le_or_gt β b with hle | hgt'
    · exact hle
    · exact absurd hμβ (hmin β hgt' hβ hEβ).not_ge
  have hB := highMuBounded_mu_and_wall_bound hR n hlt hE hHMB
  have hμeq : muVal R a = (ω : O) ^ ((n + 1 : ℕ) : O) := le_antisymm hB.1 hμge
  have hW := hB.2.2 hμeq
  have hge_e : ε_ (b + ω) ≤ a := by
    by_contra hlt_e
    push Not at hlt_e
    have hbFix : ε_ b = b := by
      change veblen 1 (veblen ((n + 1 : ℕ) : O) 1) = veblen ((n + 1 : ℕ) : O) 1
      exact veblen_veblen_of_lt h1lt 1
    have he_eq : ε_ (b + ω) = postEps b ω := eps_fixed_add_omega_eq_postEps hbFix
    rw [he_eq, WilkenBridgePostFixedVeblenBand.postEps_limit b isSuccLimit_omega0,
      Ordinal.lt_iSup_iff] at hlt_e
    obtain ⟨⟨δ, hδω⟩, haδ⟩ := hlt_e
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hδω
    have hpost_k : postEps b (k : O) = nextEps^[k + 1] b := by
      rw [postEps, nextEpsIter_nat_eq_iterate, Function.iterate_succ_apply]
    rw [hpost_k] at haδ
    have hmem_orbit : ∀ m : ℕ, ∀ x : O, b < x → x < nextEps^[m] b → IsEps x →
        ∃ r : ℕ, x = nextEps^[r + 1] b := by
      intro m
      induction m with
      | zero => intro x h1 h2 _; exact absurd (h1.trans h2) (lt_irrefl _)
      | succ m ih =>
        intro x hbx hxlt hEx
        rw [Function.iterate_succ_apply'] at hxlt
        rcases lt_or_ge x (nextEps^[m] b) with hlt' | hge'
        · exact ih x hbx hlt' hEx
        · rcases hge'.eq_or_lt with rfl | hgt''
          · cases m with
            | zero => exact absurd hbx (lt_irrefl _)
            | succ r => exact ⟨r, rfl⟩
          · exact absurd (nextEps_le_of_lt_eps hgt'' hEx) hxlt.not_ge
    obtain ⟨r, rfl⟩ := hmem_orbit (k + 1) a hgt haδ hE
    have hck := nextEps_iter_agreement_below_BHO hR (veblen_one_lt_towerID_one n) r
    have hpost_r : postEps b (r : O) = nextEps^[r + 1] b := by
      rw [postEps, nextEpsIter_nat_eq_iterate, Function.iterate_succ_apply]
    have hμ_eq : muVal R (nextEps^[r + 1] b) = ω := hpost_r ▸ hck.2.2.2.1
    rw [hμ_eq] at hμge
    exact hω_lt.not_ge hμge
  have hlim : ∀ c : O, a ≠ nextEps c := by
    intro c hac
    have haBHO : a < towerID 1 :=
      hlt.trans ((forkBase_lt_gamma0 (n + 1)).trans gamma0_lt_towerID_one)
    have hc_lt : c < a := hac ▸ lt_nextEps c
    have hcBHO : c < towerID 1 := hc_lt.trans haBHO
    have hck := nextEps_iter_agreement_below_BHO hR hcBHO 0
    have hpost0 : postEps c (0 : O) = nextEps c := by
      rw [postEps_zero]
    have hμ_next : muVal R (nextEps c) = ω := hpost0 ▸ hck.2.2.2.1
    rw [← hac, hμeq] at hμ_next
    exact hω_lt.ne' hμ_next
  exact ⟨hge_e, hlim, hμeq, hW⟩

/-- Concrete specialization of `least_high_mu_after_veblen_one_exact` at `n = 1` on
`(φ(2, 1), φ(3, 0))` (and in particular on `(φ(2, 1), φ(2, 2)]`). -/
theorem phi_two_two_least_high_mu_anatomy {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (hgt : phi21 < a) (hlt : a < forkBase 2) (hE : IsEps a)
    (hμge : (ω : O) ^ (2 : O) ≤ muVal R a)
    (hmin : ∀ β, phi21 < β → β < a → IsEps β → muVal R β < (ω : O) ^ (2 : O)) :
    ε_ (phi21 + ω) ≤ a ∧
    (∀ b : O, a ≠ nextEps b) ∧
    muVal R a = (ω : O) ^ (2 : O) ∧
    lhVal a = a * (ω : O) ^ (2 : O) + a * 2 := by
  have h2 : ((1 + 1 : ℕ) : O) = 2 := by norm_num
  have hphi : veblen ((1 + 1 : ℕ) : O) 1 = phi21 := by rw [h2]; rfl
  have h := least_high_mu_after_veblen_one_exact hR 1 le_rfl (hphi.symm ▸ hgt) hlt hE
    (h2.symm ▸ hμge) (fun β h1 h2' h3 => h2.symm ▸ hmin β (hphi ▸ h1) h2' h3)
  rw [h2] at h
  exact h

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks
open R1Calculator

private def n1 : NONote := NONote.ofNat 1
private def n2 : NONote := NONote.ofNat 2
private def n3 : NONote := NONote.ofNat 3
private def n4 : NONote := NONote.ofNat 4
private def nW : NONote := NONote.oadd n1 1 0 ONote.NFBelow.zero
private def nW1 : NONote := nW + n1
private def nW2p : NONote := NONote.oadd n2 1 0 ONote.NFBelow.zero
private def nW2p2 : NONote := nW2p + n2
private def nW3p : NONote := NONote.oadd n3 1 0 ONote.NFBelow.zero
private def nW3p3 : NONote := nW3p + n3
private def nW4p : NONote := NONote.oadd n4 1 0 ONote.NFBelow.zero
private def nW4p4 : NONote := nW4p + n4

/-- `< ε₀` kernel check: `endpoint (ω^m) = ω^m + m` and `intervalCheck (ω^m) (ω^m + m) = true`
for `m = 1, 2, 3, 4` (matching the zero-tail wall coefficient `e * ω^m + e * m` at `m = n + 1`). -/
theorem r1calc_power_walls :
    (endpoint nW.val = nW1.val ∧ intervalCheck nW nW1 = true) ∧
    (endpoint nW2p.val = nW2p2.val ∧ intervalCheck nW2p nW2p2 = true) ∧
    (endpoint nW3p.val = nW3p3.val ∧ intervalCheck nW3p nW3p3 = true) ∧
    (endpoint nW4p.val = nW4p4.val ∧ intervalCheck nW4p nW4p4 = true) := by decide

end R1CalculatorChecks

#print axioms highMuBounded_no_strict_wall_above_power
#print axioms highMuBounded_mu_and_wall_bound
#print axioms veblen_one_plus_omega_highMuBounded
#print axioms veblen_one_plus_omega_mu_and_wall_bound
#print axioms phi_two_one_plus_omega_dichotomy
#print axioms phi_two_one_plus_omega_five_way_equivalence
#print axioms least_high_mu_after_veblen_one_exact
#print axioms phi_two_two_least_high_mu_anatomy
#print axioms r1calc_power_walls

end
end LogicUnity.CrossRepo.WilkenBridgeHighMuBarrier
