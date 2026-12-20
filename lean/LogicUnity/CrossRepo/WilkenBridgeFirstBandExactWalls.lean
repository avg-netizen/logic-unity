import LogicUnity.CrossRepo.WilkenBridgeNonEpsilonReduction
import LogicUnity.CrossRepo.WilkenBridgeFirstBandLimitWalls
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomRecurrence
import LogicUnity.CrossRepo.DotWilkenBridgeFirstBandTails
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictWall
import LogicUnity.CrossRepo.DotWilkenBridgeExactQ2
import LogicUnity.CrossRepo.Wilken2021W68SecondVeblenBand
import R1Calculator

/-!
# WILKEN-BRIDGE: Exact Native First-Band Terminal Walls & Unconditional All-Ordinals
`ExactWall` / `κ`-Agreement Below `φ(2, 0)`

Advances `ROADMAP.md` Queue #2 (`WILKEN-BRIDGE`) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`.

Main results:
1. `first_band_room_iff_index_divisibility`: for every `η < φ(2, 0)` and `j < ε_ η`,
   `FirstBandRoom R (ε_ η) (kappaVal R j) ↔ j = 0 ∨ (0 < η ∧ (ω : O) ^ j ∣ η)`.
2. `first_band_native_wall_exact_logend`: for EVERY `η < φ(2, 0)`,
   `lhVal (ε_ η) = ε_ η * (ω + 1) + lhVal (Wilken2021.logend η)`.
3. `first_band_full_repaired_comparison`: for EVERY `η < φ(2, 0)`,
   `κ`, `μ`, full `ν`, `lh2 R (nuVal R a (muVal R a)) = a * (ω + 1)`, and
   `lhVal (ε_ η) = (trackingPair [] (ε_ η)).total ↔ lhVal (logend η) = (trackingPair [] (logend η)).total`.
4. `exactWall_and_kappa_below_phi_two`: UNCONDITIONAL all-ordinals `ExactWall a` and
   `kappaVal R a = fixedOps.kappa [] a` for EVERY ordinal `a < φ(2, 0)` (clearing the
   entire first Veblen band, jumping from `a < ε_(ω * 2)` to `a < φ(2, 0)`).
-/

namespace LogicUnity.CrossRepo.WilkenBridgeFirstBandExactWalls

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1)
open RnSerialCalibration (rows2_rows1)
open RnCanonicalValueLimit
open RnQ2DirectUpper (unit unit_epsilon_fixed)
open DotWilkenHeight (towerID nativeChainIndex nativeChainIndex_lt_A bar_rowone
  rowTwo_nuVal_iff_mem_bar_dvd)
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open DotWilkenBridgeFirstVeblenBand (native_mu_eq_omega_below_phi_two)
open DotWilkenBridgeWilkenFirstBand (pure_mu_bridge_below_phi_two)
open DotWilkenBridgeOmegaTerminal (finite_native_nu_at_mu_omega native_nu_omega_exact
  terminal_wall_omega_bounds native_pair_at_mu_omega)
open DotWilkenBridgeOmegaCopy (omegaTail omega_tail_succ_of_cofinal_copy)
open DotWilkenBridgeFirstBandTails (first_veblen_lt_gamma first_veblen_lt_answer
  kappa_fixed_below_first_veblen cofinal_opow_dvd opow_dvd_opow_of_le)
open DotWilkenBridgePacketDescent (LocalIso subtract_min_root_local_iso
  no_proper_three_chain_below_native_first_host)
open DotWilkenBridgeLimitRoofNormalize (subtract_nongrid_full_local_iso)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open DotWilkenBridgeTransfiniteStrictWall (two_logend_definitions_agree)
open RnDepthTwo (opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenLocation (ExactWall)
open WilkenBridgeFirstBandLimitWalls (first_band_repaired_wall_reduction first_band_native_lh2)
open WilkenBridgeNonEpsilonReduction (below_BHO_exactWall_iff_limit_eps
  below_BHO_kappa_eq_of_exactWall)
open DotWilkenBridgeEpsilonGridIdentity (first_sector_epsilon_grid_identity)
open DotWilkenBridgeFullCommonNu (native_repaired_nu_entire_common_domain)

noncomputable section
set_option maxHeartbeats 4000000

private theorem unit_lt_towerID_one : unit < towerID 1 :=
  first_veblen_lt_gamma.trans
    (DotWilkenBridgePairedGammaFan.first_paired_arithmetic_base_is_gamma ▸
      DotWilkenBridgeBHOArithmeticDonors.donor_lt_BHO 2)

private theorem unit_lt_nativeChainIndex_one : unit < nativeChainIndex 1 :=
  unit_lt_towerID_one.trans_eq HeightChainUpper.host.symm

private theorem eps_lt_unit {η : O} (small : η < unit) : ε_ η < unit :=
  ((veblen_right_strictMono 1) small).trans_eq unit_epsilon_fixed

private theorem eps_index_of_isEps {x : O} (e : IsEps x) : ∃ η : O, x = ε_ η := by
  have H : x ∈ Set.range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro b hb
    have e0 := Order.lt_one_iff.1 hb
    subst b
    simpa only [veblen_zero_apply] using (show (ω : O) ^ x = x from e)
  obtain ⟨η, eq⟩ := H
  exact ⟨η, eq.symm⟩

/-! ### Section 1: First-band terminal room and root-to-wall closure -/

/-- Terminal room above `a * (ω + 1)` inside `lhVal a` for a first-band epsilon `a < φ(2, 0)`. -/
def FirstBandRoom (_R : Rows) (a r : O) : Prop :=
  r < a ∧ a * (ω + 1) + r ≤ lhVal a

theorem first_band_room_zero {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (aU : a < unit) (E : IsEps a) : FirstBandRoom R a 0 := by
  have aA := aU.trans first_veblen_lt_answer
  have K := kappa_fixed_below_first_veblen hR aU.le E
  have M := native_mu_eq_omega_below_phi_two hR aU E
  refine ⟨(one_lt_of_eps E).pos, ?_⟩
  have hb := (terminal_wall_omega_bounds hR aA E M).1
  rw [K] at hb
  simpa only [add_zero] using hb

theorem first_band_room_at_root_iff_wall {R : Rows} (hR : presents (· ≤ 2) false R)
    {a x : O} (aU : a < unit) (E : IsEps a) (xa : x < a) :
    FirstBandRoom R a (kappaVal R x) ↔ FirstBandRoom R a (lhVal x) := by
  have aA := aU.trans first_veblen_lt_answer
  have K := kappa_fixed_below_first_veblen hR aU.le E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  rcases eq_zero_or_pos x with rfl | xp
  · rw [kappaVal_zero hR, lhVal_zero]
  constructor
  · intro S
    have xA := xa.trans aA
    have lxa := (lhVal_lt_kappaVal_of_lt hR xa aA).trans_eq K
    let w := a * (ω + 1)
    have J' : w = kappaVal R a * (ω + 1) := by simp [w, K]
    have kL := kappaVal_le_lhVal hR xA
    have R0 : R 1 (kappaVal R x) (lhVal x) := (kappaVal_spec hR xA).2.1.1
    have R1 : R 1 (w + kappaVal R x) (w + lhVal x) := by
      rw [J']
      exact (smallInterval_recurrence hR a1 aA ai (ω + 1) _ _
        (xp.trans_le (le_kappaVal hR xA)) kL (lxa.le.trans_eq K.symm)).1.2 R0
    have lo : a ≤ w + kappaVal R x :=
      (Ordinal.le_mul_left a (omega0_pos.trans (lt_add_one ω))).trans le_self_add
    have base : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR aA).2.1.1
    rw [K] at base
    have R2 : R 1 a (w + kappaVal R x) := (laws hR).between base lo S.2
    have R3 := (laws hR).trans R2 R1
    have R4 : R 1 (kappaVal R a) (w + lhVal x) := K.symm ▸ R3
    exact ⟨lxa, (kappaVal_spec hR aA).2.1.2 R4⟩
  · intro S
    have xA := xa.trans aA
    have U := kappaVal_le_lhVal hR xA
    exact ⟨U.trans_lt S.1, (add_le_add_right U _).trans S.2⟩

/-! ### Section 2: 3-point row-2 normalization and first-band demand reflection -/

/-- Minimal 3-point demand system with two positive seed families `Y` (above `y`) and `Z` (above `x`). -/
def FirstBandDemands (R : Rows) (Y Z : Finset O) (t : O) : Prop :=
  ∃ x y, x < y ∧ y ≤ t ∧ R 2 x y ∧ R 1 x t ∧
    (∃ f : O → O, SeedMap R Y f ∧ ∀ p ∈ Y, y < f p ∧ f p ≤ t) ∧
    (∃ g : O → O, SeedMap R Z g ∧ ∀ p ∈ Z, x < g p ∧ g p ≤ t)

theorem reflect_first_band_demands {R : Rows} (hR : presents (· ≤ 2) false R)
    {Y Z : Finset O} {a t L : O}
    (H : R 1 a L) (T : t < L) (J : FirstBandDemands R Y Z t) :
    ∃ e < a, FirstBandDemands R Y Z e := by
  obtain ⟨x, y, xy, yt, R2xy, R1xt, ⟨f, F, Qf⟩, ⟨f₀, F₀, Qf₀⟩⟩ := J
  let S := insert x (insert y (insert t (Y.image f ∪ Z.image f₀)))
  have xS : x ∈ S := by simp [S]
  have yS : y ∈ S := by simp [S]
  have tS : t ∈ S := by simp [S]
  have fS (p) (P : p ∈ Y) : f p ∈ S := by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact .inr (.inr (.inr (.inl ⟨p, P, rfl⟩)))
  have fS₀ (p) (P : p ∈ Z) : f₀ p ∈ S := by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact .inr (.inr (.inr (.inr ⟨p, P, rfl⟩)))
  have SL (p) (P : p ∈ S) : p < L := by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at P
    rcases P with rfl | rfl | rfl | (⟨p, P, rfl⟩ | ⟨p, P, rfl⟩)
    · exact xy.trans (yt.trans_lt T)
    · exact yt.trans_lt T
    · exact T
    · exact (Qf p P).2.trans_lt T
    · exact (Qf₀ p P).2.trans_lt T
  obtain ⟨g, C, Ga, _⟩ := covering_lt_of_rowOne hR H SL
  have mono {p q : O} (P : p ∈ S) (Q : q ∈ S) (L : p ≤ q) : g p ≤ g q := by
    rcases L.lt_or_eq with R | rfl
    · exact (C.1 p P q Q R).le
    · exact le_rfl
  refine ⟨g t, Ga _ tS, g x, g y, C.1 _ xS _ yS xy, mono yS tS yt,
    C.2.2 _ xS _ yS R2xy, C.2.1 _ xS _ tS R1xt,
    ⟨g ∘ f, ⟨fun p P q Q L => C.1 _ (fS p P) _ (fS q Q) (F.1 p P q Q L),
      fun p P q Q L U => C.2.1 _ (fS p P) _ (fS q Q) (F.2.1 p P q Q L U),
      fun p P q Q L U => C.2.2 _ (fS p P) _ (fS q Q) (F.2.2 p P q Q L U)⟩,
      fun p P => ⟨C.1 _ yS _ (fS p P) (Qf p P).1, mono (fS p P) tS (Qf p P).2⟩⟩,
    ⟨g ∘ f₀, ⟨fun p P q Q L => C.1 _ (fS₀ p P) _ (fS₀ q Q) (F₀.1 p P q Q L),
      fun p P q Q L U => C.2.1 _ (fS₀ p P) _ (fS₀ q Q) (F₀.2.1 p P q Q L U),
      fun p P q Q L U => C.2.2 _ (fS₀ p P) _ (fS₀ q Q) (F₀.2.2 p P q Q L U)⟩,
      fun p P => ⟨C.1 _ xS _ (fS₀ p P) (Qf₀ p P).1, mono (fS₀ p P) tS (Qf₀ p P).2⟩⟩⟩

theorem realize_first_band_demands {R : Rows} (hR : presents (· ≤ 2) false R)
    {a r : O} (aU : a < unit) (E : IsEps a) (Room : FirstBandRoom R a r)
    {Y Z : Finset O}
    (BY : ∀ p ∈ Y, 0 < p ∧ p ≤ r) (BZ : ∀ p ∈ Z, 0 < p ∧ p < a) :
    FirstBandDemands R Y Z (a * (ω + 1) + r) := by
  have aA := aU.trans first_veblen_lt_answer
  have K := kappa_fixed_below_first_veblen hR aU.le E
  have M := native_mu_eq_omega_below_phi_two hR aU E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have ap := a1.pos
  let x := a * ω
  let y := a * (ω + 1)
  let t := y + r
  have xy : x < y := (Ordinal.isNormal_mul_right ap).strictMono (lt_add_one ω)
  have yt : y ≤ t := le_self_add
  have R2xy : R 2 x y := by
    have P := native_pair_at_mu_omega hR aA E M
    rwa [K] at P
  have R1xt : R 1 x t := by
    have hv : nuVal R a ω = x := by
      have h := native_nu_omega_exact hR aA E M
      rwa [K] at h
    have hbar : t ∈ blockJBar R a ω := by
      unfold blockJBar
      rw [M, if_neg (lt_irrefl _), hv]
      exact ⟨xy.le.trans yt, Room.2⟩
    have h1 := bar_rowone hR a1 aA ai M.ge hbar
    rwa [hv] at h1
  refine ⟨x, y, xy, yt, R2xy, R1xt,
    ⟨(y + ·),
      DotWilkenBridgeStrictRoomDemands.shift_positive_seed_at_grid hR aA E K
        (dvd_mul_right a (ω + 1)) (fun p P => ⟨(BY p P).1, (BY p P).2.trans_lt Room.1⟩),
      fun p P => ⟨lt_add_of_pos_right _ (BY p P).1, (add_le_add_iff_left _).2 (BY p P).2⟩⟩,
    ⟨(x + ·),
      DotWilkenBridgeStrictRoomDemands.shift_positive_seed_at_grid hR aA E K
        (dvd_mul_right a ω) BZ,
      fun p P => ⟨lt_add_of_pos_right _ (BZ p P).1, by
        have hlt : x + p < y := by
          change a * ω + p < a * (ω + 1)
          rw [mul_add_one]
          exact (add_lt_add_iff_left _).2 (BZ p P).2
        exact hlt.le.trans yt⟩⟩⟩

/-- 3-point row-2 normalization below `φ(2, 0)`: any triple `x < y ≤ e < φ(2, 0)` with
`R 2 x y` and `R 1 x e` shifts via a local isomorphism `· - d` to a grid multiple `x - d`
inside `CompI R b` for some epsilon `b < φ(2, 0)` with `e - d ≤ lhVal b`. -/
theorem normalize_row2_tail_below_unit {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ (e : O) {x y : O}, e < unit → x < y → y ≤ e → R 2 x y → R 1 x e →
      ∃ b < unit, IsEps b ∧ ∃ d ≤ x,
        LocalIso R x e (· - d) ∧ x - d ∈ CompI R b ∧ kappaVal R b ∣ (x - d) ∧
        e - d ≤ e ∧ e - d ≤ lhVal b := by
  intro e
  induction e using Ordinal.lt_wf.induction with
  | h e IH =>
    intro x y B xY yE R2xy R1xe
    have xe : x < e := xY.trans_le yE
    have eH : e < nativeChainIndex 1 := B.trans unit_lt_nativeChainIndex_one
    have hA := nativeChainIndex_lt_A 1
    have hK := (NativeMuFirstLevel.nativeChainIndex_one_data hR).1
    have xC : x < coreBound := (xe.trans eH).trans (hK ▸ kappaVal_lt_coreBound hR hA)
    let a := kIndex x
    have aA := (kIndex_spec_of_lt_coreBound xC).1
    have C := (kIndex_eq_iff_mem_compI hR aA).1 (rfl : kIndex x = a)
    let k := kappaVal R a
    have ax : a ≤ x := (le_kappaVal hR aA).trans C.1
    have ab : a < unit := ax.trans_lt (xe.trans B)
    have R0 := (laws hR).between (kappaVal_spec hR aA).2.1.1 C.1 C.2
    have eL : e ≤ lhVal a := (kappaVal_spec hR aA).2.1.2 ((laws hR).trans R0 R1xe)
    have recurse (d : O) (D : d ≤ x) (Q : LocalIso R x e (· - d)) (F : e - d < e) :
        ∃ b < unit, IsEps b ∧ ∃ c ≤ x,
          LocalIso R x e (· - c) ∧ x - c ∈ CompI R b ∧ kappaVal R b ∣ (x - c) ∧
            e - c ≤ e ∧ e - c ≤ lhVal b := by
      have xy' : x - d < y - d := (Q x y le_rfl xe.le xY.le yE).1.2 xY
      have ye' : y - d ≤ e - d := Q.le xY.le yE le_rfl
      have R2' : R 2 (x - d) (y - d) := (Q x y le_rfl xe.le xY.le yE).2.2.2 R2xy
      have R1' : R 1 (x - d) (e - d) := (Q x e le_rfl xe.le xe.le le_rfl).2.1.2 R1xe
      obtain ⟨b, bB, EB, c, cx, Q', CX, GD, EL, LH⟩ :=
        IH (e - d) F (F.trans B) xy' ye' R2' R1'
      have l (p : O) (P : x ≤ p) : d + (p - d) = p := Ordinal.add_sub_cancel_of_le (D.trans P)
      have cd : d + c ≤ x := ((add_le_add_iff_left d).2 cx).trans_eq (l x le_rfl)
      have cc (p : O) (P : x ≤ p) : p - (d + c) = p - d - c := by
        have L := (add_le_add_iff_left d).1 ((l x le_rfl).trans_le (P.trans_eq (l p P).symm))
        have S := Ordinal.add_sub_cancel_of_le (cx.trans L)
        have J : d + c + (p - (d + c)) = d + c + (p - d - c) := by
          rw [Ordinal.add_sub_cancel_of_le (cd.trans P), add_assoc, S, l p P]
        exact ((add_le_add_iff_left (d + c)).1 J.le).antisymm ((add_le_add_iff_left (d + c)).1 J.ge)
      refine ⟨b, bB, EB, d + c, cd, ?_, ?_, ?_, ?_, ?_⟩
      · intro p q P PU U UU
        obtain ⟨F1, F2, F3⟩ := Q p q P PU U UU
        obtain ⟨Z1, Z2, Z3⟩ := Q' (p - d) (q - d) (Q.le le_rfl P PU) (Q.le P PU le_rfl)
          (Q.le le_rfl U UU) (Q.le U UU le_rfl)
        dsimp only
        rw [cc p P, cc q U]
        exact ⟨Z1.trans F1, Z2.trans F2, Z3.trans F3⟩
      · rwa [cc x le_rfl]
      · rwa [cc x le_rfl]
      · rw [cc e xe.le]; exact EL.trans F.le
      · rwa [cc e xe.le]
    by_cases E : IsEps a
    · by_cases GD : k ∣ x
      · refine ⟨a, ab, E, 0, zero_le, ?_, ?_, ?_, ?_, ?_⟩
        · intro p q _ _ _ _; simp
        · simpa only [Ordinal.sub_zero] using C
        · simpa only [Ordinal.sub_zero] using GD
        · simp only [Ordinal.sub_zero, le_refl]
        · simpa only [Ordinal.sub_zero] using eL
      · obtain ⟨D, L, Q⟩ := subtract_nongrid_full_local_iso hR aA E GD R1xe
        exact recurse _ D.le Q (L.trans_le (C.1.trans xe.le))
    · have ap : 0 < a := by
        by_contra! P
        have Z := nonpos_iff_eq_zero.1 P
        rw [Z, lhVal_zero] at eL
        exact xe.not_ge (eL.trans zero_le)
      obtain ⟨p, q, J, W⟩ := exists_add_opow_last a ap
      have qa : q < a := by
        have le := (Ordinal.right_le_opow q one_lt_omega0).trans W
        refine le.lt_of_ne fun T => E ?_
        rw [← T]
        exact (W.trans_eq T.symm).antisymm (Ordinal.right_le_opow q one_lt_omega0)
      have Wall : lhVal a = k + lhVal q := by
        dsimp only [k]; rw [J]; exact lhVal_add_opow hR (J ▸ aA)
      have kx : k < x := C.1.lt_of_ne (fun Eq =>
        RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
          (Eq ▸ (kappaVal_spec hR aA).1) xY R2xy)
      have L := subtract_min_root_local_iso (d := e) hR (kappaVal_spec hR aA).1 kx
      have FD := Ordinal.add_sub_cancel_of_le (kx.le.trans xe.le)
      have FDL : e - k ≤ lhVal q :=
        (add_le_add_iff_left k).1 (FD.trans_le (eL.trans_eq Wall))
      exact recurse k kx.le L (FDL.trans_lt ((lhVal_lt_kappaVal_of_lt hR qa aA).trans (kx.trans xe)))

theorem first_band_seed_rank_reads_residual {R : Rows} (hR : presents (· ≤ 2) false R)
    {b t r : O} (bU : b < unit) (E : IsEps b) (tL : t ≤ lhVal b)
    {Y : Finset O} {f : O → O} (F : SeedMap R Y f)
    (B : ∀ p ∈ Y, b * (ω + 1) < f p ∧ f p ≤ t)
    (Rank : ∀ g : O → O, SeedMap R Y g → (∀ p ∈ Y, 0 < g p) →
      ∀ x : O, (∀ p ∈ Y, g p ≤ x) → r ≤ x)
    (W : b * (ω + 1) ≤ t) : FirstBandRoom R b r := by
  let w := b * (ω + 1)
  have bA := bU.trans first_veblen_lt_answer
  have K := kappa_fixed_below_first_veblen hR bU.le E
  have M := native_mu_eq_omega_below_phi_two hR bU E
  obtain ⟨b1, bi⟩ := admissible_epsilon E
  have Hit : lhVal b < w + b := by
    have hb := (terminal_wall_omega_bounds hR bA E M).2
    rw [K] at hb
    rwa [show w + b = b * (ω + 2) by
      dsimp only [w]
      rw [← mul_add_one, add_assoc, show (1 : O) + 1 = 2 by norm_num]]
  have cap : t - w < b :=
    (add_lt_add_iff_left w).1 ((Ordinal.add_sub_cancel_of_le W).trans_lt (tL.trans_lt Hit))
  have J : w = kappaVal R b * (ω + 1) := by simp [w, K]
  let g (p : O) := f p - w
  have gE (p) (P : p ∈ Y) : w + g p = f p := Ordinal.add_sub_cancel_of_le (B p P).1.le
  have gL (p) (P : p ∈ Y) : g p ≤ t - w := (add_le_add_iff_left w).1
    ((gE p P).trans_le ((B p P).2.trans_eq (Ordinal.add_sub_cancel_of_le W).symm))
  have gp (p) (P : p ∈ Y) : 0 < g p :=
    (add_lt_add_iff_left w).1 (by rw [add_zero, gE p P]; exact (B p P).1)
  have gl (p) (P : p ∈ Y) (q) (Q : q ∈ Y) (L : p < q) : g p < g q :=
    (add_lt_add_iff_left w).1 ((gE p P).trans_lt ((F.1 p P q Q L).trans_eq (gE q Q).symm))
  have GG : SeedMap R Y g := by
    refine ⟨gl, ?_, ?_⟩
    · intro p P q Q L U
      have T := F.2.1 p P q Q L U
      rw [← gE p P, ← gE q Q, J] at T
      exact (smallInterval_recurrence hR b1 bA bi (ω + 1) _ _ (gp p P) (gl p P q Q L).le
        (((gL q Q).trans_lt cap).le.trans_eq K.symm)).1.1 T
    · intro p P q Q L U
      have T := F.2.2 p P q Q L U
      rw [← gE p P, ← gE q Q, J] at T
      exact (smallInterval_recurrence hR b1 bA bi (ω + 1) _ _ (gp p P) (gl p P q Q L).le
        (((gL q Q).trans_lt cap).le.trans_eq K.symm)).2.1 T
  have L := Rank g GG gp _ gL
  exact ⟨L.trans_lt cap,
    (((add_le_add_iff_left w).2 L).trans_eq (Ordinal.add_sub_cancel_of_le W)).trans tL⟩

theorem first_band_demands_normalize_to_earlier_room {R : Rows} (hR : presents (· ≤ 2) false R)
    {a e c r : O} (aU : a < unit) (EA : e < a)
    {Y Z : Finset O} (P : FirstBandDemands R Y Z e)
    (RankY : ∀ g : O → O, SeedMap R Y g → (∀ p ∈ Y, 0 < g p) →
      ∀ x : O, (∀ p ∈ Y, g p ≤ x) → r ≤ x)
    (RankZ : ∀ g : O → O, SeedMap R Z g → (∀ p ∈ Z, 0 < g p) →
      ∀ x : O, (∀ p ∈ Z, g p ≤ x) → lhVal (c + 1) ≤ x)
    (CA : c + 1 < A) :
    ∃ b, c < b ∧ b < a ∧ IsEps b ∧ FirstBandRoom R b r := by
  obtain ⟨x, y, xy, ye, R2xy, R1xe, ⟨f, F, Gx⟩, ⟨g, G, Gy⟩⟩ := P
  have xe : x < e := xy.trans_le ye
  have eU : e < unit := EA.trans aU
  obtain ⟨b, bU, E, d, dx, L, C, D, EE, EW⟩ :=
    normalize_row2_tail_below_unit hR e eU xy ye R2xy R1xe
  have bA := bU.trans first_veblen_lt_answer
  have K := kappa_fixed_below_first_veblen hR bU.le E
  have M := native_mu_eq_omega_below_phi_two hR bU E
  obtain ⟨b1, bi⟩ := admissible_epsilon E
  have bp := b1.pos
  have xy' : x - d < y - d := (L x y le_rfl xe.le xy.le ye).1.2 xy
  have ye' : y - d ≤ e - d := L.le xy.le ye le_rfl
  have R2' : R 2 (x - d) (y - d) := (L x y le_rfl xe.le xy.le ye).2.2.2 R2xy
  obtain ⟨q, Q, Bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 bA bi).1 C
  have Rq := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 bA bi Q).2 ⟨Bar, D⟩
  have eH : e < nativeChainIndex 1 := eU.trans unit_lt_nativeChainIndex_one
  have Xq : nuVal R b q = x - d := (in_bar_lower Bar).antisymm (le_of_not_gt fun J =>
    no_proper_three_chain_below_native_first_host hR
      ((ye'.trans EE).trans_lt eH) J xy' Rq R2')
  have Ydata := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 bA bi Q).1 (Xq.symm ▸ R2')
  have qω : q = ω := by
    have qle : q ≤ ω := M ▸ Q
    refine qle.eq_of_not_lt fun hlt => ?_
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hlt
    have hbarY := Ydata.1
    unfold blockJBar at hbarY
    rw [M, if_pos hlt] at hbarY
    have hnu_n : nuVal R b (n : O) = b * ((n : O) + 1) := by
      have h := finite_native_nu_at_mu_omega hR bA E M n
      rwa [K] at h
    have hnu_s : nuVal R b ((n : O) + 1) = b * ((n : O) + 1 + 1) := by
      have h := finite_native_nu_at_mu_omega hR bA E M (n + 1)
      rw [K, Nat.cast_succ] at h
      exact h
    obtain ⟨m, hm⟩ := K ▸ Ydata.2
    have h1 : b * ((n : O) + 1) < b * m := by
      rw [← hnu_n, Xq, ← hm]; exact xy'
    have h2 : b * m < b * ((n : O) + 1 + 1) := by
      rw [← hnu_s, ← hm]; exact hbarY.2
    have hm1 : (n : O) + 1 < m := (mul_lt_mul_iff_right₀ bp).1 h1
    have hm2 : m < (n : O) + 1 + 1 := (mul_lt_mul_iff_right₀ bp).1 h2
    exact (Order.add_one_le_of_lt hm1).not_gt hm2
  have Xval : x - d = b * ω := by
    rw [← Xq, qω]
    have h := native_nu_omega_exact hR bA E M
    rwa [K] at h
  have Yge : b * (ω + 1) ≤ y - d := by
    obtain ⟨m, hm⟩ := K ▸ Ydata.2
    have hm1 : ω < m := (mul_lt_mul_iff_right₀ bp).1 (by rw [← Xval, ← hm]; exact xy')
    rw [hm]
    exact mul_le_mul_right (Order.add_one_le_of_lt hm1) b
  have BL : b < a :=
    ((le_kappaVal hR bA).trans C.1).trans_lt ((xy'.trans_le (ye'.trans EE)).trans EA)
  have FG := seed_map_through_local_chart L G (fun p P => ⟨(Gy p P).1.le, (Gy p P).2⟩)
  have gp (p) (P : p ∈ Z) : 0 < g p - d := zero_le.trans_lt
    ((L x (g p) le_rfl xe.le (Gy p P).1.le (Gy p P).2).1.2 (Gy p P).1)
  have GD (p) (P : p ∈ Z) : g p - d ≤ e - d := L.le (Gy p P).1.le (Gy p P).2 le_rfl
  have D0 := RankZ _ FG gp _ GD
  have CB : c < b := by
    by_contra! N
    exact (lhVal_strictMono (N.trans_lt (lt_add_one c)) CA).not_ge (D0.trans EW)
  have FF := seed_map_through_local_chart L F (fun p P => ⟨xy.le.trans (Gx p P).1.le, (Gx p P).2⟩)
  refine ⟨b, CB, BL, E, first_band_seed_rank_reads_residual hR bU E EW FF ?_ RankY (Yge.trans ye')⟩
  intro p P
  exact ⟨Yge.trans_lt ((L y (f p) xy.le ye (xy.le.trans (Gx p P).1.le) (Gx p P).2).1.2 (Gx p P).1),
    L.le (xy.le.trans (Gx p P).1.le) (Gx p P).2 le_rfl⟩

/-! ### Section 3: Exact successor equivalence, divisibility characterization, and `lhVal (ε_ η)` -/

theorem first_band_room_successor_reflects {R : Rows} (hR : presents (· ≤ 2) false R)
    {a r : O} (aU : a < unit) (E : IsEps a)
    (RC : r ∈ canonicalRange 2) (Room : FirstBandRoom R a (r + 1)) :
    ∀ z < a, ∃ b, z < b ∧ b < a ∧ IsEps b ∧ FirstBandRoom R b r := by
  intro z Z
  let c := max z r
  have aA := aU.trans first_veblen_lt_answer
  have K := kappa_fixed_below_first_veblen hR aU.le E
  have ca : c < a := max_lt Z ((lt_add_one r).trans Room.1)
  have c1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt ca
  have c1A := c1.trans aA
  have L := (lhVal_lt_kappaVal_of_lt hR c1 aA).trans_eq K
  obtain ⟨Zset, ZB, ZR⟩ := canonical_positive_seed_rank hR (lhVal_mem c1A) L
  obtain ⟨Yset, YB, YR⟩ := canonical_positive_seed_rank hR RC (lt_add_one r)
  have RR : FirstBandRoom R a r := ⟨(lt_add_one r).trans Room.1,
    ((add_le_add_iff_left _).2 (lt_add_one _).le).trans Room.2⟩
  have Reach : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR aA).2.1.1
  rw [K] at Reach
  obtain ⟨t, TA, J⟩ := reflect_first_band_demands hR Reach
    (((add_lt_add_iff_left _).2 (lt_add_one r)).trans_le Room.2)
    (realize_first_band_demands hR aU E RR
      (fun p P => ⟨(YB p P).1, Order.lt_add_one_iff.1 (YB p P).2⟩) ZB)
  obtain ⟨b, CB, BA, BE, BR⟩ :=
    first_band_demands_normalize_to_earlier_room hR aU TA J YR ZR c1A
  exact ⟨b, (le_max_left _ _).trans_lt CB, BA, BE, BR⟩

theorem first_band_room_successor_of_cofinal {R : Rows} (hR : presents (· ≤ 2) false R)
    {a r : O} (aU : a < unit) (E : IsEps a)
    (Room : FirstBandRoom R a r)
    (Donors : ∀ z < a, ∃ b, z < b ∧ b < a ∧ IsEps b ∧ FirstBandRoom R b r) :
    FirstBandRoom R a (r + 1) := by
  have aA := aU.trans first_veblen_lt_answer
  have K := kappa_fixed_below_first_veblen hR aU.le E
  have M := native_mu_eq_omega_below_phi_two hR aU E
  have raK : r < kappaVal R a := K.symm ▸ Room.1
  have reach : omegaTail R a r ≤ lhVal a := by simpa only [omegaTail, K] using Room.2
  have cof : ∀ z < a, ∃ β, z < β ∧ β < a ∧ (ω : O) ^ β = β ∧ muVal R β = ω ∧
      omegaTail R β r ≤ lhVal β := by
    intro z Z
    obtain ⟨b, zb, ba, bE, bR⟩ := Donors z Z
    have bU := ba.trans aU
    have bK := kappa_fixed_below_first_veblen hR bU.le bE
    exact ⟨b, zb, ba, bE, native_mu_eq_omega_below_phi_two hR bU bE,
      by simpa only [omegaTail, bK] using bR.2⟩
  have bc : omegaTail R a r + 1 < coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt
      (reach.trans_lt (lhVal_lt_coreBound aA))
  have row := omega_tail_succ_of_cofinal_copy hR aA E M raK reach cof bc
  have bound := (kappaVal_spec hR aA).2.1.2 row
  refine ⟨(NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt Room.1, ?_⟩
  simpa only [omegaTail, K, add_assoc] using bound

theorem first_band_room_successor_iff_cofinal {R : Rows} (hR : presents (· ≤ 2) false R)
    {a r : O} (aU : a < unit) (E : IsEps a)
    (RA : r < a) (RC : r ∈ canonicalRange 2) :
    FirstBandRoom R a (r + 1) ↔
      ∀ z < a, ∃ b, z < b ∧ b < a ∧ IsEps b ∧ FirstBandRoom R b r := by
  refine ⟨first_band_room_successor_reflects hR aU E RC, ?_⟩
  intro D
  have donors (z s : O) (za : z < a) (sr : s ≤ r) :
      ∃ b, z < b ∧ b < a ∧ IsEps b ∧ FirstBandRoom R b s := by
    obtain ⟨b, Z, B, eb, rb⟩ := D z za
    exact ⟨b, Z, B, eb, sr.trans_lt rb.1, (add_le_add_right sr _).trans rb.2⟩
  have L (s : O) : s ≤ r → FirstBandRoom R a s := by
    induction s using Ordinal.lt_wf.induction with
    | h s IH =>
      intro sr
      rcases Ordinal.zero_or_succ_or_isSuccLimit s with rfl | ⟨c, rfl⟩ | Lim
      · exact first_band_room_zero hR aU E
      · have u : c ≤ r := (Order.lt_succ c).le.trans sr
        simpa only [Order.succ_eq_add_one] using
          first_band_room_successor_of_cofinal hR aU E (IH c (Order.lt_succ c) u)
            (fun z Z => donors z c Z u)
      · refine ⟨sr.trans_lt RA, ?_⟩
        rw [(Ordinal.isNormal_add_right (a * (ω + 1))).apply_of_isSuccLimit Lim]
        exact Ordinal.iSup_le fun q => (IH q.1 q.2 (q.2.le.trans sr)).2
  exact first_band_room_successor_of_cofinal hR aU E (L r le_rfl) D

theorem first_band_wall_index_successor_iff_cofinal {R : Rows} (hR : presents (· ≤ 2) false R)
    {a x : O} (aU : a < unit) (E : IsEps a) (XA : x < a) :
    FirstBandRoom R a (kappaVal R (x + 1)) ↔
      ∀ z < a, ∃ b, z < b ∧ b < a ∧ IsEps b ∧ FirstBandRoom R b (kappaVal R x) := by
  have aA := aU.trans first_veblen_lt_answer
  have K := kappa_fixed_below_first_veblen hR aU.le E
  have W : lhVal x < a := (lhVal_lt_kappaVal_of_lt hR XA aA).trans_eq K
  have xA := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt XA |>.trans aA
  rw [kappaVal_succ hR xA]
  refine (first_band_room_successor_iff_cofinal hR aU E W (lhVal_mem (XA.trans aA))).trans ?_
  constructor
  · intro C z za
    obtain ⟨b, Z, B, Bε, V⟩ := C z za
    have XB : x < b := (le_kappaVal hR (XA.trans aA)).trans
      (kappaVal_le_lhVal hR (XA.trans aA)) |>.trans_lt V.1
    exact ⟨b, Z, B, Bε, (first_band_room_at_root_iff_wall hR (B.trans aU) Bε XB).2 V⟩
  · intro C z za
    obtain ⟨b, Z, B, Bε, V⟩ := C z za
    have XB : x < b := (le_kappaVal hR (XA.trans aA)).trans_lt V.1
    exact ⟨b, Z, B, Bε, (first_band_room_at_root_iff_wall hR (B.trans aU) Bε XB).1 V⟩

/-- **Exact divisibility characterization of first-band terminal room**:
for every `η < φ(2, 0)` and `j < ε_ η`,
`FirstBandRoom R (ε_ η) (kappaVal R j) ↔ j = 0 ∨ (0 < η ∧ (ω : O) ^ j ∣ η)`. -/
theorem first_band_room_iff_index_divisibility {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ (j η : O), η < unit → j < ε_ η →
      (FirstBandRoom R (ε_ η) (kappaVal R j) ↔ j = 0 ∨ (0 < η ∧ (ω : O) ^ j ∣ η)) := by
  intro j
  induction j using Ordinal.lt_wf.induction with
  | h j IH =>
    intro η small lb
    let a := ε_ η
    have aU : a < unit := eps_lt_unit small
    have aA := aU.trans first_veblen_lt_answer
    have E : IsEps a := omega0_opow_epsilon η
    have K := kappa_fixed_below_first_veblen hR aU.le E
    rcases Ordinal.zero_or_succ_or_isSuccLimit j with rfl | ⟨γ, rfl⟩ | Lim
    · simp only [kappaVal_zero hR, true_or, iff_true]
      exact first_band_room_zero hR aU E
    · have X : Order.succ γ = γ + 1 := Order.succ_eq_add_one γ
      have L : γ < a := (Order.lt_succ γ).trans lb
      have F := first_band_wall_index_successor_iff_cofinal hR aU E L
      constructor
      · intro W
        have W' : FirstBandRoom R a (kappaVal R (γ + 1)) := X ▸ W
        have C := F.1 W'
        obtain ⟨b0, _, b0a, b0E, _⟩ := C 0 (one_lt_of_eps E).pos
        obtain ⟨δ0, rfl⟩ := eps_index_of_isEps b0E
        have ηp : 0 < η := zero_le.trans_lt ((veblen_right_strictMono 1).lt_iff_lt.1 b0a)
        refine .inr ⟨ηp, ?_⟩
        rw [X]
        apply opow_succ_dvd_of_cofinal
        intro i I
        have hi_lt : ε_ i < a := veblen_right_strictMono 1 I
        obtain ⟨b, hb1, hba, bE, bR⟩ := C (ε_ i) hi_lt
        obtain ⟨δ, rfl⟩ := eps_index_of_isEps bE
        have hiδ : i < δ := (veblen_right_strictMono 1).lt_iff_lt.1 hb1
        have hδη : δ < η := (veblen_right_strictMono 1).lt_iff_lt.1 hba
        have γlt : γ < ε_ δ := (le_kappaVal hR (L.trans aA)).trans_lt bR.1
        have H := (IH γ (Order.lt_succ γ) δ (hδη.trans small) γlt).1 bR
        refine ⟨δ, hiδ, hδη, ?_⟩
        rcases H with H0 | ⟨_, H'⟩
        · rw [H0, opow_zero]; exact one_dvd _
        · exact H'
      · intro W
        have H : 0 < η ∧ (ω : O) ^ (γ + 1) ∣ η := by
          rcases W with Z | W
          · exact ((Order.lt_succ γ).trans_eq Z).not_ge zero_le |>.elim
          · simpa only [X] using W
        have ηL : IsSuccLimit η := by
          refine Ordinal.isSuccLimit_iff.2 ⟨H.1.ne', ?_⟩
          intro x h
          obtain ⟨δ, xδ, δη, _⟩ := cofinal_opow_dvd H.1 H.2 x h.lt
          exact h.2 xδ δη
        rw [X]
        refine F.2 fun z Z => ?_
        obtain ⟨δ0, δ0η, zδ0⟩ := ((isNormal_veblen 1).lt_iff_exists_lt ηL).1 (max_lt Z L)
        obtain ⟨δ, δ0δ, δη, Dδ⟩ := cofinal_opow_dvd H.1 H.2 δ0 δ0η
        have hδp : 0 < δ := zero_le.trans_lt δ0δ
        have hlt : max z γ < ε_ δ := zδ0.trans (veblen_right_strictMono 1 δ0δ)
        have zb : z < ε_ δ := (le_max_left _ _).trans_lt hlt
        have γb : γ < ε_ δ := (le_max_right _ _).trans_lt hlt
        have bR : FirstBandRoom R (ε_ δ) (kappaVal R γ) :=
          (IH γ (Order.lt_succ γ) δ (δη.trans small) γb).2 (.inr ⟨hδp, Dδ⟩)
        exact ⟨ε_ δ, zb, veblen_right_strictMono 1 δη, omega0_opow_epsilon δ, bR⟩
    · constructor
      · intro W
        have j0 : 0 < j := Lim.bot_lt
        have h1 : (1 : O) < j := Lim.add_one_lt j0 |> fun h => by simpa only [zero_add] using h
        have h1R : FirstBandRoom R a (kappaVal R 1) := by
          have hk : kappaVal R 1 < kappaVal R j := kappaVal_strictMono hR h1 (lb.trans aA)
          exact ⟨hk.trans W.1, (add_le_add_right hk.le _).trans W.2⟩
        have hηp : 0 < η := by
          rcases (IH 1 h1 η small (h1.trans lb)).1 h1R with h0 | ⟨hp, _⟩
          · exact (one_ne_zero h0).elim
          · exact hp
        refine .inr ⟨hηp, opow_dvd_of_forall_lt fun γ hγ => ?_⟩
        have hγ1 : γ + 1 < j := Lim.add_one_lt hγ
        have hk : kappaVal R (γ + 1) < kappaVal R j := kappaVal_strictMono hR hγ1 (lb.trans aA)
        have hγR : FirstBandRoom R a (kappaVal R (γ + 1)) :=
          ⟨hk.trans W.1, (add_le_add_right hk.le _).trans W.2⟩
        rcases (IH (γ + 1) hγ1 η small (hγ1.trans lb)).1 hγR with h0 | ⟨_, hd⟩
        · exact ((lt_add_one γ).bot_lt.ne' h0).elim
        · exact hd
      · intro W
        have H : 0 < η ∧ (ω : O) ^ j ∣ η := by
          rcases W with Z | W
          · exact (Lim.bot_lt.ne' Z).elim
          · exact W
        refine ⟨(kappaVal_strictMono hR lb aA).trans_eq K, ?_⟩
        rw [kappaVal_limit hR Lim (lb.trans aA)]
        have hbase : a * (ω + 1) ≤ lhVal a := by
          have := (first_band_room_zero hR aU E).2
          rwa [add_zero] at this
        rw [← Ordinal.add_sub_cancel_of_le hbase, add_le_add_iff_left]
        refine Ordinal.iSup_le fun γ => ?_
        have hγR : FirstBandRoom R a (kappaVal R γ.1) :=
          (IH γ.1 γ.2 η small (γ.2.trans lb)).2
            (.inr ⟨H.1, dvd_trans (opow_dvd_opow_of_le γ.2.le) H.2⟩)
        exact (add_le_add_iff_left (a * (ω + 1))).1
          (hγR.2.trans_eq (Ordinal.add_sub_cancel_of_le hbase).symm)

/-- **Exact native terminal wall formula across the entire first Veblen band `η < φ(2, 0)`**:
for EVERY `η < φ(2, 0)`,
`lhVal (ε_ η) = ε_ η * (ω + 1) + lhVal (Wilken2021.logend η)`. -/
theorem first_band_native_wall_exact_logend {R : Rows} (hR : presents (· ≤ 2) false R)
    {η : O} (small : η < unit) :
    lhVal (ε_ η) = ε_ η * (ω + 1) + lhVal (Wilken2021.logend η) := by
  let a : O := ε_ η
  let d : O := RnWilken2006Veblen.logend η
  have aU : a < unit := eps_lt_unit small
  have aA := aU.trans first_veblen_lt_answer
  have E : IsEps a := omega0_opow_epsilon η
  have K := kappa_fixed_below_first_veblen hR aU.le E
  have D : d < a :=
    (RnWilken2006Veblen.logend_le_self η).trans_lt
      (EffectiveSelfIndexedEpsilon.strict_epsilon_below_top small)
  have D1 : d + 1 < a := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D
  have hiff (j : O) (jA : j < a) :
      FirstBandRoom R a (kappaVal R j) ↔ j ≤ d := by
    rw [first_band_room_iff_index_divisibility hR j η small jA, RnWilken2006Veblen.le_logend_iff]
    rcases eq_zero_or_pos j with rfl | jp
    · simp
    · simp only [jp.ne', false_or]
      exact ⟨fun ⟨hp, hd⟩ => ⟨hd, fun _ => hp⟩, fun ⟨hd, hp⟩ => ⟨hp jp, hd⟩⟩
  have hL := (first_band_room_at_root_iff_wall hR aU E D).1 ((hiff d D).2 le_rfl)
  have hU : lhVal a ≤ a * (ω + 1) + lhVal d := le_of_not_gt fun N => by
    have P : a * (ω + 1) + (lhVal d + 1) ≤ lhVal a := by
      rw [← add_assoc]
      exact Order.add_one_le_of_lt N
    have E0 := kappaVal_succ hR (D1.trans aA)
    have T : FirstBandRoom R a (kappaVal R (d + 1)) := by
      refine ⟨(kappaVal_strictMono hR D1 aA).trans_eq K, ?_⟩
      rwa [E0]
    exact (lt_add_one d).not_ge ((hiff (d + 1) D1).1 T)
  have hEq : lhVal a = a * (ω + 1) + lhVal d := hU.antisymm hL.2
  simpa only [a, d, two_logend_definitions_agree] using hEq

/-! ### Section 4: Full first-band comparison & unconditional all-ordinals agreement below `φ(2, 0)` -/

/-- **Full 4-way native / repaired-Wilken comparison across the entire first Veblen band**:
for EVERY `η < φ(2, 0)`, `κ`, `μ`, full `ν`, and `lh2` agree unconditionally, and
`ExactWall (ε_ η) ↔ ExactWall (Wilken2021.logend η)`. -/
theorem first_band_full_repaired_comparison {R : Rows} (hR : presents (· ≤ 2) false R)
    {η : O} (small : η < unit) :
    let a := ε_ η
    let r := Wilken2021.logend η
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω + 1) ∧
    r < a ∧
    (ExactWall a ↔ ExactWall r) := by
  let a : O := ε_ η
  let r : O := Wilken2021.logend η
  have aU : a < unit := eps_lt_unit small
  have aA := aU.trans first_veblen_lt_answer
  have E : IsEps a := omega0_opow_epsilon η
  have H : a ≤ towerID 1 := (aU.trans unit_lt_towerID_one).le
  have K : kappaVal R a = a := kappa_fixed_below_first_veblen hR aU.le E
  have KF : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have hM : muVal R a = muBase 1 a := pure_mu_bridge_below_phi_two hR aU E
  have hN : ∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ := fun ξ hξ =>
    native_repaired_nu_entire_common_domain hR aA E H K ξ hξ (hξ.trans_eq hM)
  have hr : r < a :=
    (Wilken2021.logend_le_self η).trans_lt
      (EffectiveSelfIndexedEpsilon.strict_epsilon_below_top small)
  refine ⟨K.trans KF.symm, hM, hN, first_band_native_lh2 hR small, hr, ?_⟩
  unfold ExactWall
  rw [first_band_native_wall_exact_logend hR small, first_band_repaired_wall_reduction small]
  exact ⟨fun h => add_left_cancel h, fun h => by rw [h]⟩

/-- **Unconditional All-Ordinals Wall & `κ` Agreement Across the Entire First Veblen Band
(`a < φ(2, 0)`)**: for EVERY ordinal `a < φ(2, 0)` (every finite, non-epsilon, successor-epsilon,
and limit-epsilon ordinal alike — including `ε_ω`, `ε_(ω * k)`, `ε_(ω^k)`, `ε_(ω^ω)`, `ε_(ε_0)`,
etc.), both `ExactWall a` (`lhVal a = (trackingPair [] a).total`) and
`kappaVal R a = fixedOps.kappa [] a` hold unconditionally in pure `R₂`. -/
theorem exactWall_and_kappa_below_phi_two {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ a < unit, ExactWall a ∧ kappaVal R a = fixedOps.kappa [] a := by
  have hW : ∀ a < unit, ExactWall a := by
    intro a
    induction a using Ordinal.lt_wf.induction with
    | h a ih =>
      intro haU
      by_cases hE : IsEps a
      · obtain ⟨η, rfl⟩ := eps_index_of_isEps hE
        have hηU : η < unit := by
          by_contra! hle
          have hge : unit ≤ ε_ η := unit_epsilon_fixed ▸ (veblen_right_strictMono 1).monotone hle
          exact haU.not_ge hge
        have hcmp := first_band_full_repaired_comparison hR hηU
        exact hcmp.2.2.2.2.2.2 (ih _ hcmp.2.2.2.2.1 (hcmp.2.2.2.2.1.trans haU))
      · have hsucc_le : a + 1 ≤ towerID 1 :=
          Order.add_one_le_of_lt (haU.trans unit_lt_towerID_one)
        have hAll := (below_BHO_exactWall_iff_limit_eps hR hsucc_le).2 fun e he hEe _ _ => by
          have hea : e < a := by
            rcases (Order.lt_add_one_iff.1 he).lt_or_eq with hlt | rfl
            · exact hlt
            · exact (hE hEe).elim
          exact ih e hea (hea.trans haU)
        exact hAll a (lt_add_one a)
  have hK := below_BHO_kappa_eq_of_exactWall hR unit_lt_towerID_one.le hW
  exact fun a ha => ⟨hW a ha, hK a ha⟩

/-- Corollary: for every `η < φ(2, 0)`, full 4-way agreement holds unconditionally at `ε_ η`:
`κ`, `μ`, full `ν`, `ExactWall (ε_ η)`, and `lh2 R (nuVal R (ε_ η) (muVal R (ε_ η))) = ε_ η * (ω + 1)`. -/
theorem first_band_unconditional_agreement {R : Rows} (hR : presents (· ≤ 2) false R)
    {η : O} (small : η < unit) :
    let a := ε_ η
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    ExactWall a ∧
    lhVal a = a * (ω + 1) + lhVal (Wilken2021.logend η) ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω + 1) := by
  have hcmp := first_band_full_repaired_comparison hR small
  have hW := (exactWall_and_kappa_below_phi_two hR _ (eps_lt_unit small)).1
  exact ⟨hcmp.1, hcmp.2.1, hcmp.2.2.1, hW, first_band_native_wall_exact_logend hR small,
    hcmp.2.2.2.1⟩

/-- **Exact native / repaired-Wilken wall & 4-way agreement at `φ(2, 0)` (`unit`)**:
`lhVal unit = (trackingPair [] unit).total = unit * ω^2 + unit + unit`, together with
`κ`, `μ = ω^2`, and full `ν` agreement. -/
theorem phi_two_full_unconditional_agreement {R : Rows} (hR : presents (· ≤ 2) false R) :
    kappaVal R unit = fixedOps.kappa [] unit ∧
    muVal R unit = muBase 1 unit ∧
    (∀ ξ ≤ muVal R unit, nuVal R unit ξ = fixedOps.nu [unit] ξ) ∧
    ExactWall unit ∧
    lhVal unit = unit * (ω : O) ^ (2 : O) + unit + unit := by
  have aA : unit < A := first_veblen_lt_answer
  have E : IsEps unit := RnQ2DirectUpper.unit_exponential_fixed
  have H : unit ≤ towerID 1 := unit_lt_towerID_one.le
  have I : unit < infOp 1 := DotWilkenBridgeEpsilonGridIdentity.eps_first_sector_bho_inf H
  have K : kappaVal R unit = unit := kappa_fixed_below_first_veblen hR le_rfl E
  have KF : fixedOps.kappa [] unit = unit := first_sector_epsilon_grid_identity E H
  have hM : muVal R unit = muBase 1 unit := DotWilkenBridgeExactQ2.pure_mu_bridge_phi_two hR
  have hMval : muVal R unit = (ω : O) ^ (2 : O) := DotWilkenBridgeExactQ2.native_phi_two_mu hR
  have hN : ∀ ξ ≤ muVal R unit, nuVal R unit ξ = fixedOps.nu [unit] ξ := fun ξ hξ =>
    native_repaired_nu_entire_common_domain hR aA E H K ξ hξ (hξ.trans_eq hM)
  have hM1 : (1 : O) < muBase 1 unit := by
    rw [← hM, hMval]
    exact one_lt_opow.2 ⟨one_lt_omega0, by norm_num⟩
  have hnu : fixedOps.nu [unit] (muBase 1 unit) = unit * (ω : O) ^ (2 : O) := by
    rw [← hM, ← hN _ le_rfl, hMval]
    exact DotWilkenBridgeExactQ2.native_phi_two_nu_omega_sq hR
  have hlam : lambdaOp stdΩ (baseΩ unit) unit = unit + unit := by
    change lambdaOp stdΩ (baseΩ (veblen 2 0)) (veblen 2 0) = veblen 2 0 + veblen 2 0
    rw [← Wilken2021W68SecondVeblenBand.D_eq_phi20]
    exact Wilken2021W67Q2ArithmeticFixture.lambda_D
  have hlam_tot : (trackingPair [unit] (lambdaOp stdΩ (baseΩ unit) unit)).total = unit + unit := by
    open Wilken2021W82CountableBlockKappaDepth in
    open Wilken2021W98RecursiveEmptyScopeKappa in
    open DotWilkenBridgeLowKappaLinear in
    open Wilken2021W102IntrinsicCountableAdditiveCut in
    open Wilken2021W177CriticalKappaEvaluation in
    open DotWilkenBridgeTernaryRepairedWall in
    have ap : (0 : O) < unit := (one_lt_of_eps E).pos
    let S := singletonScope unit E I
    have hcap : S.stack.cap = unit + unit := by
      change lambdaOp (baseΩ primaryBlock.floor) (baseΩ unit) unit = unit + unit
      rw [primary_floor, baseΩ_one, hlam]
    have hin : unit + unit < infOp unit := by
      rw [← hlam]
      simpa only [baseΩ_one] using
        Wilken2021W43CanonicalLambda.lambda_in_segment (.inl rfl) E (one_lt_of_eps E) I
    let s : State primaryBlock := ⟨S.stack, unit + unit, S.legal,
      by change unit + unit ≤ S.stack.cap; rw [hcap],
      by change unit + unit < infOp S.stack.base; exact hin⟩
    have htp : trackingPair [unit] (lambdaOp stdΩ (baseΩ unit) unit) = localCountableFix s := by
      rw [hlam]
      exact tracking_pair_from_state s (by change [unit] ≠ []; simp)
    rw [htp]
    have J : unit < s.x := by
      change unit < unit + unit
      exact lt_add_of_pos_right unit ap
    have nz : s.x ≠ 0 := (ap.trans J).ne'
    have notP : ¬ IsAddPrincipal s.x := fun p => (p.1 J J).ne rfl
    have hlog : log ω s.x = unit := by
      refine (log_eq_iff one_lt_omega0 nz unit).2 ⟨E.le.trans le_self_add, ?_⟩
      rw [opow_add_one, E]
      change unit + unit < unit * ω
      rw [← Ordinal.mul_two]
      exact (Ordinal.isNormal_mul_right ap).strictMono
        (by simpa only [Nat.cast_two] using natCast_lt_omega0 2)
    let C := chosenCut s nz notP
    have U := intrinsic_additive_cut s nz notP
    change C.g = ω ^ log ω s.x ∧ C.d = s.x - ω ^ log ω s.x at U
    rw [hlog, E] at U
    have hD : C.d = unit := U.2.trans (Ordinal.add_sub_cancel unit unit)
    have hP1 := repaired_singleton_base E H (s.cut C.g C.gle) rfl U.1
    have hP2 := repaired_singleton_base E H (s.cut C.d C.dle) rfl hD
    rw [localCountableFix, fixed_sum _ s nz notP]
    change Pair.total ((localCountableFix (s.cut C.g C.gle)).total +
      (localCountableFix (s.cut C.d C.dle)).1, (localCountableFix (s.cut C.d C.dle)).2) = _
    rw [hP1, hP2]
    simp [Pair.total]
  have hrep : (trackingPair [] unit).total = unit * (ω : O) ^ (2 : O) + unit + unit := by
    rw [DotWilkenBridgeGlobalWall.global_epsilon_wall_formula E I hM1, KF, hnu, hlam_tot]
    have hAS : unit + unit * (ω : O) ^ (2 : O) = unit * (ω : O) ^ (2 : O) := by
      calc
        unit + unit * (ω : O) ^ (2 : O) = unit * (1 + (ω : O) ^ (2 : O)) := by
          rw [mul_add, mul_one]
        _ = unit * (ω : O) ^ (2 : O) := by
          have h1 : (1 : O) < (ω : O) ^ (2 : O) := one_lt_opow.2 ⟨one_lt_omega0, by norm_num⟩
          rw [(isPrincipal_add_omega0_opow (2 : O)).add_eq_right h1]
    rw [← add_assoc, hAS, ← add_assoc]
  have hnat : lhVal unit = unit * (ω : O) ^ (2 : O) + unit + unit := by
    simpa only [RnQ2DirectUpper.roof, RnQ2DirectUpper.wing, RnQ2DirectUpper.src] using
      DotWilkenBridgeExactQ2.native_phi_two_wall hR
  exact ⟨K.trans KF.symm, hM, hN, hnat.trans hrep.symm, hnat⟩

private theorem eps_unit_add_omega_lt_towerID_one : ε_ (unit + ω) < towerID 1 := by
  have h1 : (1 : O) < Γ₀ :=
    one_lt_omega0.trans HeightThetaGammaZero.omega0_lt_gamma0_local
  have h2 : (2 : O) < Γ₀ :=
    (Ordinal.natCast_lt_omega0 2).trans HeightThetaGammaZero.omega0_lt_gamma0_local
  have hv21_lt : veblen 2 1 < Γ₀ := HeightThetaGammaZero.veblen_lt_gamma0_of_lt h2 h1
  have hv21_eps : (ω : O) ^ (veblen 2 1) = veblen 2 1 := by
    have h0 : veblen 0 (veblen 2 1) = veblen 2 1 :=
      Ordinal.veblen_veblen_of_lt (by norm_num : (0 : O) < 2) 1
    simpa only [veblen_zero_apply] using h0
  have hunit_lt : unit < veblen 2 1 := veblen_right_strictMono 2 zero_lt_one
  have hω_lt : (ω : O) < veblen 2 1 :=
    (omega0_lt_epsilon 0).trans ((eps_lt_unit (one_lt_of_eps RnQ2DirectUpper.unit_exponential_fixed).pos).trans hunit_lt)
  have hadd : unit + ω < Γ₀ :=
    ((hv21_eps ▸ isPrincipal_add_omega0_opow (veblen 2 1)) hunit_lt hω_lt).trans hv21_lt
  have hlt_gamma : ε_ (unit + ω) < Γ₀ :=
    HeightThetaGammaZero.veblen_lt_gamma0_of_lt h1 hadd
  exact hlt_gamma.trans
    (DotWilkenBridgePairedGammaFan.first_paired_arithmetic_base_is_gamma ▸
      DotWilkenBridgeBHOArithmeticDonors.donor_lt_BHO 2)

private theorem nextEps_eq_eps_succ (η : O) :
    HeightStopsTerminalCaps.nextEps (ε_ η) = ε_ (η + 1) := by
  have h1 : ε_ η < ε_ (η + 1) := veblen_right_strictMono 1 (lt_add_one η)
  have hle : HeightStopsTerminalCaps.nextEps (ε_ η) ≤ ε_ (η + 1) :=
    HeightStopsTerminalCaps.nextEps_le_of_lt_eps h1 (omega0_opow_epsilon (η + 1))
  have hge : ε_ (η + 1) ≤ HeightStopsTerminalCaps.nextEps (ε_ η) := by
    obtain ⟨ξ, hξ⟩ := eps_index_of_isEps (HeightStopsTerminalCaps.nextEps_isEps (ε_ η))
    have hη_lt_ξ : η < ξ := by
      by_contra hle'
      push Not at hle'
      have := (veblen_right_strictMono 1).monotone hle'
      change ε_ ξ ≤ ε_ η at this
      rw [← hξ] at this
      exact (HeightStopsTerminalCaps.lt_nextEps (ε_ η)).not_ge this
    rw [hξ]
    exact (veblen_right_strictMono 1).monotone (Order.add_one_le_of_lt hη_lt_ξ)
  exact le_antisymm hle hge

/-- **Unconditional All-Ordinals Wall & `κ` Agreement Below `ε_(φ(2, 0) + ω)`**:
for EVERY ordinal `a < ε_(φ(2, 0) + ω)` (covering all `a < φ(2, 0)`, `φ(2, 0)` itself,
and every successor-epsilon band up to `ε_(φ(2, 0) + n)` for all `n : ℕ`), both
`ExactWall a` and `kappaVal R a = fixedOps.kappa [] a` hold unconditionally in pure `R₂`. -/
theorem exactWall_and_kappa_below_eps_phi_two_plus_omega {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ a < ε_ (unit + ω), ExactWall a ∧ kappaVal R a = fixedOps.kappa [] a := by
  have hW : ∀ a < ε_ (unit + ω), ExactWall a := by
    rw [below_BHO_exactWall_iff_limit_eps hR eps_unit_add_omega_lt_towerID_one.le]
    intro e he hE hne0 hnolim
    obtain ⟨η, rfl⟩ := eps_index_of_isEps hE
    have hη_lt : η < unit + ω := (veblen_right_strictMono 1).lt_iff_lt.1 he
    rcases lt_trichotomy η unit with hlt | rfl | hgt
    · exact (exactWall_and_kappa_below_phi_two hR (ε_ η) (eps_lt_unit hlt)).1
    · rw [unit_epsilon_fixed]
      exact (phi_two_full_unconditional_agreement hR).2.2.2.1
    · exfalso
      have hdiff : η - unit < ω := by
        have hsum : unit + (η - unit) = η := Ordinal.add_sub_cancel_of_le hgt.le
        exact (add_lt_add_iff_left unit).1 (hsum.symm ▸ hη_lt)
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiff
      have hsum : unit + (n : O) = η := by rw [← hn, Ordinal.add_sub_cancel_of_le hgt.le]
      cases n with
      | zero => exact hgt.ne (by simpa using hsum)
      | succ m =>
        have hsucc : (unit + (m : O)) + 1 = η := by simpa [Nat.cast_succ, add_assoc] using hsum
        have hlt_eps : ε_ (unit + (m : O)) < ε_ η :=
          veblen_right_strictMono 1 (hsucc ▸ lt_add_one _)
        exact hnolim (ε_ (unit + (m : O))) hlt_eps (by rw [nextEps_eq_eps_succ, hsucc])
  have hK := below_BHO_kappa_eq_of_exactWall hR eps_unit_add_omega_lt_towerID_one.le hW
  exact fun a ha => ⟨hW a ha, hK a ha⟩

/-- Corollary: `ExactWall a` and `kappaVal R a = fixedOps.kappa [] a` hold unconditionally for
every ordinal `a ≤ φ(2, 0)`. -/
theorem exactWall_and_kappa_le_phi_two {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (ha : a ≤ unit) :
    ExactWall a ∧ kappaVal R a = fixedOps.kappa [] a := by
  have hlt : unit < ε_ (unit + ω) :=
    calc
      unit = ε_ unit := unit_epsilon_fixed.symm
      _ < ε_ (unit + ω) := veblen_right_strictMono 1 (lt_add_of_pos_right unit omega0_pos)
  exact exactWall_and_kappa_below_eps_phi_two_plus_omega hR a (ha.trans_lt hlt)

/-! ### Section 5: `R1Calculator` `< ε₀` kernel checks (`by decide`) and axiom audit -/

section R1CalculatorChecks
open R1Calculator

private def n1 : NONote := NONote.ofNat 1
private def n2 : NONote := NONote.ofNat 2
private def nW : NONote := NONote.oadd n1 1 0 ONote.NFBelow.zero
private def nW1 : NONote := nW + n1
private def nW2 : NONote := NONote.oadd n2 1 0 ONote.NFBelow.zero
private def nW2p2 : NONote := nW2 + n2
private def nWMul2 : NONote := NONote.oadd n1 2 0 ONote.NFBelow.zero
private def nWMul2p1 : NONote := nWMul2 + n1
private def nWW : NONote := NONote.oadd nW 1 0 ONote.NFBelow.zero
private def nWWpWp1 : NONote := nWW + nW1

/-- `< ε₀` check for `logend (ω * 2) = 1`: `lhVal 1 = 1`. -/
theorem r1calc_tail_one : endpoint n1.val = n1.val ∧ intervalCheck n1 n1 = true := by decide

/-- `< ε₀` check for `logend (ω^2) = 2`: `lhVal 2 = 2`. -/
theorem r1calc_tail_two : endpoint n2.val = n2.val ∧ intervalCheck n2 n2 = true := by decide

/-- `< ε₀` check for `logend (ω^ω) = ω`: `lhVal ω = ω + 1`. -/
theorem r1calc_tail_omega : endpoint nW.val = nW1.val ∧ intervalCheck nW nW1 = true := by decide

/-- `< ε₀` check for `logend (ω^(ω * 2)) = ω * 2`: `lhVal (ω * 2) = ω * 2 + 1`. -/
theorem r1calc_tail_omega_mul_two :
    endpoint nWMul2.val = nWMul2p1.val ∧ intervalCheck nWMul2 nWMul2p1 = true := by decide

/-- `< ε₀` check for `logend (ω^(ω^2)) = ω^2`: `lhVal (ω^2) = ω^2 + 2`. -/
theorem r1calc_tail_omega_sq :
    endpoint nW2.val = nW2p2.val ∧ intervalCheck nW2 nW2p2 = true := by decide

/-- `< ε₀` check for `logend (ω^(ω^ω)) = ω^ω`: `lhVal (ω^ω) = ω^ω + ω + 1`. -/
theorem r1calc_tail_omega_pow_omega :
    endpoint nWW.val = nWWpWp1.val ∧ intervalCheck nWW nWWpWp1 = true := by decide

end R1CalculatorChecks

#print axioms first_band_room_zero
#print axioms first_band_room_at_root_iff_wall
#print axioms reflect_first_band_demands
#print axioms realize_first_band_demands
#print axioms normalize_row2_tail_below_unit
#print axioms first_band_seed_rank_reads_residual
#print axioms first_band_demands_normalize_to_earlier_room
#print axioms first_band_room_successor_reflects
#print axioms first_band_room_successor_of_cofinal
#print axioms first_band_room_successor_iff_cofinal
#print axioms first_band_wall_index_successor_iff_cofinal
#print axioms first_band_room_iff_index_divisibility
#print axioms first_band_native_wall_exact_logend
#print axioms first_band_full_repaired_comparison
#print axioms exactWall_and_kappa_below_phi_two
#print axioms first_band_unconditional_agreement
#print axioms phi_two_full_unconditional_agreement
#print axioms exactWall_and_kappa_below_eps_phi_two_plus_omega
#print axioms exactWall_and_kappa_le_phi_two
#print axioms r1calc_tail_omega_pow_omega

end
end LogicUnity.CrossRepo.WilkenBridgeFirstBandExactWalls

