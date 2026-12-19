import LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk
import LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — All-Floor Epsilon-Band Invariance (`[r₀, nextEps r₀)`),
# Arbitrary-Floor `FTestAt r₀` `.ask 0` Transfer, Finite-`.ask`-Depth Family Iteration (`floorRank`),
# and Unconditional Floor-`r₀` Ranking to `nextEps (nextEps r₀)`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2: `O ≤ Bheight` / `FStartAt r₀`)
under the fresh module `LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth`:

- **Section 1 (All-Level, All-Floor Epsilon-Band Invariance on `[r₀, nextEps r₀)`):**
  Defines `nextEps r₀ := Ordinal.nfp (fun x : O => ω ^ x) (r₀ + 1)`, proves `r₀ < nextEps r₀`,
  `E (nextEps r₀)`, `nextEps 0 = eps0`, `nextEps r₀ ≤ ΩN 1` (for `r₀ < ΩN 1`), and proves
  unconditionally for EVERY `N, k : ℕ`, `hkN : k < N`, `r₀ : O`, and `r₀ ≤ q < nextEps r₀`:
  - `multiStrongKF_iff_of_lt_nextEps`: `MultiStrongKF N k hkN q α P ↔ MultiStrongKF N k hkN r₀ α P`.
  - `strAtF_eq_of_lt_nextEps`, `nuF_eq_of_lt_nextEps`, `sValAt_eq_of_lt_nextEps`.
  - Exact `[r₀, nextEps r₀)` invariance of `fGroundAt`, `fBodiesAt`, `ftTAt`, `FStartAt`,
    `sGroundAt`, `gBodiesAt`, `stTAt`, and `SStartAt` (`fStartAt_iff_of_lt_nextEps`,
    `sStartAt_iff_of_lt_nextEps`).
- **Section 2 (Arbitrary-Floor `fGroundAt r₀`, `fBodiesAt r₀`, and `ftTAt r₀ m` `.ask 0` Transfers):**
  Generalizes `ConeDownFTowerFamilyAsk` Section 4 from `r₀ = 0, q' < eps0` to EVERY floor `r₀` and
  EVERY `r₀ ≤ q' < nextEps r₀`:
  - `fGroundAt_of_isAsk0OpFam`, `fBodiesAt_of_isAsk0OpFam_branch`, `fBodiesAt_askFam_of_lt_nextEps`.
  - `ftTAt_of_isAsk0TreeFam`, `ftTAt_askFam_of_lt_nextEps` for every stage `m : ℕ`.
- **Section 3 (Finite-`.ask`-Depth `AskDepth d`, Fixed-Floor `floorRank q'`, `LimClosure`, and
  Full Family Iteration `fBodiesAt_nodes_floorRankD` / `ftTAt_nodes_floorRankD`):**
  For EVERY `r₀ < ΩN 1`, EVERY `r₀ ≤ q' < nextEps r₀`, EVERY `d : ℕ`, and EVERY `i : O`, proves
  unconditionally for the ENTIRE infinite family `aboveFloorRankD q' d i`:
  - `fBodiesAt_nodes_floorRankD`: `(fBodiesAt r₀).R p (t + ω ^ i) (pair (algsK 1).b K (aboveFloorRankD q' d i))`.
  - `ftTAt_nodes_floorRankD`: `(ftTAt r₀ m).R p (t + ω ^ i) (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (aboveFloorRankD q' d i))`.
- **Section 4 (Concrete Floor-`r₀` Rankings Past `nextEps r₀` to `nextEps (nextEps r₀)`):**
  Instantiates Section 3 on `captureNewest` (reaching `nextEps r₀`), `stepOp n .z` (reaching
  `nextEps r₀ ^ n`), `diagOmegaPow` (reaching `nextEps r₀ ^ ω`), and an explicit finite-depth
  higher-order `.ask 0` tower `towerTree k` / `diagTower` reaching `nextEps (nextEps r₀)` at
  EVERY floor `r₀ < ΩN 1` (in particular `ε₁ = nextEps eps0` at floor `0`, strictly surpassing
  `ConeDownFTowerFamilyAsk`'s `ε₀` ceiling, and `nextEps (nextEps r₀)` at admissible bypass floors
  `eps0`, `threshA0`, `psiN 1 0 (capN 1)`, `L 1`).
- **Section 5 (`R1Calculator` `< ε₀` Verification & `#print axioms`).**

Honest scope: this module does NOT prove `FStartAt r₀`, `SStartAt r₀`, `TopBridge 2 2`, `L 2 < H 5`,
or `O ≤ Bheight`. Every `floorRank q' y` is countable (`< ΩN 1`), and `nextEps (nextEps r₀) < ΩN 1`
for `r₀ < ΩN 1`, so crossing `ΩN 1` in `fBodiesAt r₀` / `ftTAt r₀ m` remains open.
-/

namespace LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownStrMVeblen
open LogicUnity.CrossRepo.ConeDownOpusObstruction
open LogicUnity.CrossRepo.ConeDownStrMTest
open LogicUnity.CrossRepo.ConeDownLaneSTower
open LogicUnity.CrossRepo.ConeDownSTowerNodes
open LogicUnity.CrossRepo.ConeDownSTowerAskObstructions
open LogicUnity.CrossRepo.ConeDownSTowerFloorCollapse
open LogicUnity.CrossRepo.ConeDownSTowerBandElimination
open LogicUnity.CrossRepo.ConeDownSTowerFloorIndexed
open LogicUnity.CrossRepo.ConeDownSTowerEps0Descent
open LogicUnity.CrossRepo.ConeDownSTowerFloorBypass
open LogicUnity.CrossRepo.ConeDownQIndexedStrength
open LogicUnity.CrossRepo.ConeDownFamilyUnionJoin
open LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk
open LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal

private abbrev O := Ordinal.{0}
private abbrev AF1 := ConeDownSTowerAskObstructions.AskFree1

/-! ### Section 1: All-Level, All-Floor Epsilon-Band Invariance (`[r₀, nextEps r₀)`) -/

section NextEpsBandInvariance

/-- The least epsilon number strictly above `r₀`: `nextEps r₀ := nfp (ω ^ ·) (r₀ + 1)`. -/
noncomputable def nextEps (r₀ : O) : O :=
  Ordinal.nfp (fun x : O => ω ^ x) (r₀ + 1)

theorem le_nextEps_iter (r₀ : O) (n : ℕ) :
    (fun x : O => ω ^ x)^[n] (r₀ + 1) ≤ nextEps r₀ :=
  Ordinal.nfp_le_iff.mp le_rfl n

theorem lt_nextEps (r₀ : O) : r₀ < nextEps r₀ :=
  (lt_add_one r₀).trans_le (le_nextEps_iter r₀ 0)

theorem nextEps_pos (r₀ : O) : (0 : O) < nextEps r₀ :=
  (zero_le (a := r₀)).trans_lt (lt_nextEps r₀)

theorem nextEps_zero_eq_eps0 : nextEps 0 = eps0 := by
  simpa [nextEps, zero_add] using nfp_opow_one_eq_eps0

theorem nextEps_le_of_E_gt {r₀ a : O} (ea : E a) (hr : r₀ < a) : nextEps r₀ ≤ a :=
  nfp_opow_succ_le_of_E_gt ea hr

theorem opow_lt_nextEps {r₀ a : O} (ha : a < nextEps r₀) : ω ^ a < nextEps r₀ := by
  have hex : ∃ n : ℕ, a < (fun x : O => ω ^ x)^[n] (r₀ + 1) := by
    by_contra hall
    push Not at hall
    exact not_lt_of_ge (Ordinal.nfp_le hall) ha
  obtain ⟨n, hn⟩ := hex
  have h1 : ω ^ a < ω ^ ((fun x : O => ω ^ x)^[n] (r₀ + 1)) :=
    (isNormal_opow one_lt_omega0).strictMono hn
  have h2 : ω ^ ((fun x : O => ω ^ x)^[n] (r₀ + 1)) = (fun x : O => ω ^ x)^[n + 1] (r₀ + 1) := by
    rw [Function.iterate_succ_apply']
  exact h1.trans_le (h2 ▸ le_nextEps_iter r₀ (n + 1))

theorem nextEps_iter_strictMono (r₀ : O) (n : ℕ) :
    (fun x : O => ω ^ x)^[n] (r₀ + 1) < (fun x : O => ω ^ x)^[n + 1] (r₀ + 1) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply]
    have h1 : (1 : O) ≤ ω ^ r₀ :=
      opow_zero ω ▸ (isNormal_opow one_lt_omega0).monotone (zero_le (a := r₀))
    have h2 : (1 : O) + 1 < ω := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact Ordinal.natCast_lt_omega0 2
    calc r₀ + 1 ≤ ω ^ r₀ + ω ^ r₀ := add_le_add (right_le_opow r₀ one_lt_omega0) h1
      _ = ω ^ r₀ * (1 + 1) := by rw [mul_add, mul_one]
      _ < ω ^ r₀ * ω := (Ordinal.isNormal_mul_right (Ordinal.opow_pos r₀ omega0_pos)).strictMono h2
      _ = ω ^ (r₀ + 1) := (opow_succ ω r₀).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (isNormal_opow one_lt_omega0).strictMono ih

theorem nextEps_isSuccLimit (r₀ : O) : Order.IsSuccLimit (nextEps r₀) := by
  refine ⟨not_isMin_iff.mpr ⟨0, nextEps_pos r₀⟩, fun a hcov => ?_⟩
  have hex : ∃ n : ℕ, a < (fun x : O => ω ^ x)^[n] (r₀ + 1) := by
    by_contra hall
    push Not at hall
    exact not_lt_of_ge (Ordinal.nfp_le hall) hcov.lt
  obtain ⟨n, hn⟩ := hex
  exact hcov.2 hn ((nextEps_iter_strictMono r₀ n).trans_le (le_nextEps_iter r₀ (n + 1)))

theorem nextEps_E (r₀ : O) : E (nextEps r₀) := by
  refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
  exact ((isNormal_opow one_lt_omega0).le_iff_forall_le (nextEps_isSuccLimit r₀)).mpr
    fun b hb => (opow_lt_nextEps hb).le

theorem nextEps_le_omegaN_one {r₀ : O} (hr : r₀ < ΩN 1) : nextEps r₀ ≤ ΩN 1 :=
  nextEps_le_of_E_gt (omegaN_succ_E 0) hr

theorem lt_omegaN_one_of_lt_nextEps {r₀ q : O} (hr : r₀ < ΩN 1) (hq : q < nextEps r₀) :
    q < ΩN 1 :=
  hq.trans_le (nextEps_le_omegaN_one hr)

theorem eps0_le_nextEps (r₀ : O) : eps0 ≤ nextEps r₀ :=
  eps0_le_of_E (nextEps_E r₀)

theorem omega_lt_nextEps (r₀ : O) : (ω : O) < nextEps r₀ :=
  (big (nextEps_E r₀)).trans_le (right_le_opow _ one_lt_omega0) |> fun _ => by
    have h1 : (1 : O) < nextEps r₀ := big (nextEps_E r₀)
    have h2 : ω ^ (1 : O) < nextEps r₀ := pow (nextEps_E r₀) h1
    simpa [opow_one] using h2

/-- **All-Level, All-Floor Epsilon-Band Invariance for `MultiStrongKF`:**
For EVERY `N, k : ℕ` with `k < N`, EVERY floor `r₀ : O`, and EVERY `q` with `r₀ ≤ q < nextEps r₀`,
`MultiStrongKF N k hkN q α P ↔ MultiStrongKF N k hkN r₀ α P`. -/
theorem multiStrongKF_iff_of_lt_nextEps {N k : ℕ} (hkN : k < N) {r₀ q α : O}
    (hrq : r₀ ≤ q) (hq : q < nextEps r₀) {P : Fam (Tree (sig (k + 1)))} :
    MultiStrongKF N k hkN q α P ↔ MultiStrongKF N k hkN r₀ α P := by
  constructor
  · intro h m
    have h0 : PartK k (stageT N k hkN m).r (stageT N k hkN m).R P r₀ (ΩN (k + 1)) :=
      ⟨one (.z : Tree (sig (k + 1))),
        (stageT N k hkN m).weaken (startK hkN m) (zero_le (a := r₀)) le_rfl,
        by
          rintro x _ v _
          refine ⟨.z, rfl, ?_⟩
          rw [stageT_r]
          exact stageRel_zero_le k x v⟩
    refine (stageT N k hkN m).join ⟨r₀, le_rfl, ΩN (k + 1), h0⟩ ?_
    intro a ea ra _ z hz _
    exact ⟨q, hq.trans_le (nextEps_le_of_E_gt ea ra), α, hz, P, h m,
      fun _ _ _ hv => ⟨_, hv, (stageT N k hkN m).refl ..⟩⟩
  · intro h
    exact multiStrongKF_weaken h hrq le_rfl

/-- Exact `[r₀, nextEps r₀)` invariance for `strAtF N k`. -/
theorem strAtF_eq_of_lt_nextEps {N k : ℕ} (hkN : k < N) {r₀ q : O}
    (hrq : r₀ ≤ q) (hq : q < nextEps r₀) (P : Fam (Tree (sig (k + 1)))) :
    strAtF N k hkN q P = strAtF N k hkN r₀ P := by
  unfold strAtF
  congr 1
  ext γ
  exact and_congr_right fun _ => multiStrongKF_iff_of_lt_nextEps hkN hrq hq

/-- Exact `[r₀, nextEps r₀)` invariance for `strAt N k`. -/
theorem strAt_eq_of_lt_nextEps {N k : ℕ} (hkN : k < N) {r₀ q : O}
    (hrq : r₀ ≤ q) (hq : q < nextEps r₀) (T : Tree (sig (k + 1))) :
    strAt N k hkN q T = strAt N k hkN r₀ T :=
  strAtF_eq_of_lt_nextEps hkN hrq hq (one T)

/-- Exact `[r₀, nextEps r₀)` invariance for `nuF`. -/
theorem nuF_eq_of_lt_nextEps {r₀ q : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀)
    (X : Fam (Tree (sig 1))) : nuF q X = nuF r₀ X :=
  strAtF_eq_of_lt_nextEps (N := 2) (k := 0) (by omega) hrq hq X

/-- Exact `[r₀, nextEps r₀)` invariance for `sValAt`. -/
theorem sValAt_eq_of_lt_nextEps {r₀ q : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀)
    (v : Tree (sig 1)) : sValAt q v = sValAt r₀ v :=
  strAt_eq_of_lt_nextEps (N := 2) (k := 0) (by omega) hrq hq v

theorem fCofAt_iff_of_lt_nextEps {r₀ q : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀)
    (G : Fam (U (sig 1))) (a : O) : FCofAt q G a ↔ FCofAt r₀ G a := by
  simp only [FCofAt, nuF_eq_of_lt_nextEps hrq hq]

theorem sCofAt_iff_of_lt_nextEps {r₀ q : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀)
    (G : Fam (U (sig 1))) (a : O) : SCofAt q G a ↔ SCofAt r₀ G a := by
  simp only [SCofAt, sValAt_eq_of_lt_nextEps hrq hq]

private theorem incStageAtR_mono_of_lt_nextEps {r₀ q p : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀)
    {g : U (sig 1)} (hg : IncStageAtR r₀ p g) : IncStageAtR q p g := by
  intro v hv ds c r x hx0 hx hc u hu
  rw [sValAt_eq_of_lt_nextEps hrq hq] at hv
  exact hg hv ds c r x (hrq.trans hx0) hx hc u hu

/-- Forward `[r₀, nextEps r₀)` transfer on `fGroundAt`: holds for ALL families `G`. -/
theorem fGroundAt_R_mono_of_lt_nextEps {r₀ q p t : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀)
    {G : Fam (U (sig 1))} (h : (fGroundAt r₀).R p t G) : (fGroundAt q).R p t G := by
  refine ⟨fun g hg => incStageAtR_mono_of_lt_nextEps hrq hq (h.1 hg), ?_, ?_⟩
  · intro X hX hX_lt
    simp only [nuF_eq_of_lt_nextEps hrq hq] at hX hX_lt ⊢
    exact h.2.1 hX hX_lt
  · intro a pa ha_lt hcof
    exact h.2.2 pa ha_lt ((fCofAt_iff_of_lt_nextEps hrq hq G a).mp hcof)

/-- Backward `[r₀, nextEps r₀)` transfer on `fGroundAt`: holds for globally strict families `G`. -/
theorem fGroundAt_R_back_of_lt_nextEps {r₀ q p t : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀)
    {G : Fam (U (sig 1))} (hG : ∀ g, G g → IncStage 0 g)
    (h : (fGroundAt q).R p t G) : (fGroundAt r₀).R p t G := by
  refine ⟨fun g hg => incStageAtR_of_incStage (hG g hg), ?_, ?_⟩
  · intro X hX hX_lt
    simp only [← nuF_eq_of_lt_nextEps hrq hq] at hX hX_lt ⊢
    exact h.2.1 hX hX_lt
  · intro a pa ha_lt hcof
    exact h.2.2 pa ha_lt ((fCofAt_iff_of_lt_nextEps hrq hq G a).mpr hcof)

theorem fBodiesAt_R_iff_of_lt_nextEps {r₀ q p t : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀)
    {K : Fam (C (sig 1))} (hK : ∀ c, K c → GExt c) :
    (fBodiesAt q).R p t K ↔ (fBodiesAt r₀).R p t K := by
  constructor
  · intro h q₁ v G pq hG dG
    refine fGroundAt_R_back_of_lt_nextEps hrq hq ?_
      (h pq hG (fGroundAt_R_mono_of_lt_nextEps hrq hq dG))
    rintro _ ⟨g, hg, c, hc, rfl⟩
    exact ConeDownUnrestrictedPsi2.incStage_of_extStage0 (hK c hc) (hG g hg)
  · intro h q₁ v G pq hG dG
    exact fGroundAt_R_mono_of_lt_nextEps hrq hq
      (h pq hG (fGroundAt_R_back_of_lt_nextEps hrq hq hG dG))

theorem ftTAt_R_iff_of_lt_nextEps {r₀ q : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀) :
    ∀ (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))},
      (ftTAt q m).R p t P ↔ (ftTAt r₀ m).R p t P
  | 0, _, _, _ => by
    constructor
    · intro h q₁ v K pq hK dK
      refine (fBodiesAt_R_iff_of_lt_nextEps hrq hq ?_).mp
        (h pq hK ((fBodiesAt_R_iff_of_lt_nextEps hrq hq hK).mpr dK))
      rintro _ ⟨c, hc, T, _, rfl⟩
      exact ConeDownUnrestrictedPsi2.extStage0_readScoped_one (hK c hc) T
    · intro h q₁ v K pq hK dK
      refine (fBodiesAt_R_iff_of_lt_nextEps hrq hq ?_).mpr
        (h pq hK ((fBodiesAt_R_iff_of_lt_nextEps hrq hq hK).mp dK))
      rintro _ ⟨c, hc, T, _, rfl⟩
      exact ConeDownUnrestrictedPsi2.extStage0_readScoped_one (hK c hc) T
  | m + 1, _, _, _ => by
    constructor
    · intro h q₁ v G pq dG
      exact (ftTAt_R_iff_of_lt_nextEps hrq hq m).mp
        (h pq ((ftTAt_R_iff_of_lt_nextEps hrq hq m).mpr dG))
    · intro h q₁ v G pq dG
      exact (ftTAt_R_iff_of_lt_nextEps hrq hq m).mpr
        (h pq ((ftTAt_R_iff_of_lt_nextEps hrq hq m).mp dG))

theorem fStartAt_iff_of_lt_nextEps {r₀ q : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀) :
    FStartAt q ↔ FStartAt r₀ :=
  forall_congr' fun m => ftTAt_R_iff_of_lt_nextEps hrq hq m

theorem sGroundAt_R_mono_of_lt_nextEps {r₀ q p t : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀)
    {G : Fam (U (sig 1))} (h : (sGroundAt r₀).R p t G) : (sGroundAt q).R p t G := by
  refine ⟨fun g hg => incStageAtR_mono_of_lt_nextEps hrq hq (h.1 hg), ?_, ?_⟩
  · intro g hg x hx hx_lt
    simp only [sValAt_eq_of_lt_nextEps hrq hq] at hx hx_lt ⊢
    exact h.2.1 hg hx hx_lt
  · intro a pa ha_lt hcof
    exact h.2.2 pa ha_lt ((sCofAt_iff_of_lt_nextEps hrq hq G a).mp hcof)

theorem sGroundAt_R_back_of_lt_nextEps {r₀ q p t : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀)
    {G : Fam (U (sig 1))} (hG : ∀ g, G g → IncStage 0 g)
    (h : (sGroundAt q).R p t G) : (sGroundAt r₀).R p t G := by
  refine ⟨fun g hg => incStageAtR_of_incStage (hG g hg), ?_, ?_⟩
  · intro g hg x hx hx_lt
    simp only [← sValAt_eq_of_lt_nextEps hrq hq] at hx hx_lt ⊢
    exact h.2.1 hg hx hx_lt
  · intro a pa ha_lt hcof
    exact h.2.2 pa ha_lt ((sCofAt_iff_of_lt_nextEps hrq hq G a).mpr hcof)

theorem gBodiesAt_R_iff_of_lt_nextEps {r₀ q p t : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀)
    {K : Fam (C (sig 1))} (hK : ∀ c, K c → GExt c) :
    (gBodiesAt q).R p t K ↔ (gBodiesAt r₀).R p t K := by
  constructor
  · intro h q₁ v G pq hG dG
    refine sGroundAt_R_back_of_lt_nextEps hrq hq ?_
      (h pq hG (sGroundAt_R_mono_of_lt_nextEps hrq hq dG))
    rintro _ ⟨g, hg, c, hc, rfl⟩
    exact ConeDownUnrestrictedPsi2.incStage_of_extStage0 (hK c hc) (hG g hg)
  · intro h q₁ v G pq hG dG
    exact sGroundAt_R_mono_of_lt_nextEps hrq hq
      (h pq hG (sGroundAt_R_back_of_lt_nextEps hrq hq hG dG))

theorem stTAt_R_iff_of_lt_nextEps {r₀ q : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀) :
    ∀ (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))},
      (stTAt q m).R p t P ↔ (stTAt r₀ m).R p t P
  | 0, _, _, _ => by
    constructor
    · intro h q₁ v K pq hK dK
      refine (gBodiesAt_R_iff_of_lt_nextEps hrq hq ?_).mp
        (h pq hK ((gBodiesAt_R_iff_of_lt_nextEps hrq hq hK).mpr dK))
      rintro _ ⟨c, hc, T, _, rfl⟩
      exact ConeDownUnrestrictedPsi2.extStage0_readScoped_one (hK c hc) T
    · intro h q₁ v K pq hK dK
      refine (gBodiesAt_R_iff_of_lt_nextEps hrq hq ?_).mpr
        (h pq hK ((gBodiesAt_R_iff_of_lt_nextEps hrq hq hK).mp dK))
      rintro _ ⟨c, hc, T, _, rfl⟩
      exact ConeDownUnrestrictedPsi2.extStage0_readScoped_one (hK c hc) T
  | m + 1, _, _, _ => by
    constructor
    · intro h q₁ v G pq dG
      exact (stTAt_R_iff_of_lt_nextEps hrq hq m).mp
        (h pq ((stTAt_R_iff_of_lt_nextEps hrq hq m).mpr dG))
    · intro h q₁ v G pq dG
      exact (stTAt_R_iff_of_lt_nextEps hrq hq m).mpr
        (h pq ((stTAt_R_iff_of_lt_nextEps hrq hq m).mp dG))

theorem sStartAt_iff_of_lt_nextEps {r₀ q : O} (hrq : r₀ ≤ q) (hq : q < nextEps r₀) :
    SStartAt q ↔ SStartAt r₀ :=
  forall_congr' fun m => stTAt_R_iff_of_lt_nextEps hrq hq m

end NextEpsBandInvariance

/-! ### Section 2: Arbitrary-Floor `fGroundAt r₀`, `fBodiesAt r₀`, and `ftTAt r₀ m` `.ask 0` Transfers -/

section ArbitraryFloorAskTransfer

/-- **Arbitrary-Floor Ground `.ask (newSlot (sig 0))` Transfer:**
For ANY floor `r₀ : O` and ANY `q'` with `r₀ ≤ q' < nextEps r₀`, an `IsAsk0OpFam` transfers
`(fGroundAt r₀).R p t'` from `G_br r₀` (at any `t₀`) and `G_br q'` (at `t'`) to `G_ask`. -/
theorem fGroundAt_of_isAsk0OpFam {r₀ p t₀ t' q' : O}
    (hrq : r₀ ≤ q') (hq' : q' < nextEps r₀)
    {G_ask : Fam (U (sig 1))} {G_br : O → Fam (U (sig 1))}
    (hask : IsAsk0OpFam G_ask G_br)
    (hinc : ∀ ⦃g⦄, G_ask g → IncStageAtR r₀ p g)
    (h0 : (fGroundAt r₀).R p t₀ (G_br r₀))
    (hq : (fGroundAt r₀).R p t' (G_br q')) :
    (fGroundAt r₀).R p t' G_ask := by
  refine ⟨hinc, ?_, ?_⟩
  · intro X hX hX_lt
    have h1 : nuF r₀ X < nuF r₀ (imageG (G_br r₀) X) := h0.2.1 hX hX_lt
    have h2 : nuF r₀ (imageG (G_br r₀) X) ≤
        floorJoin 2 0 r₀ (fun q₀ => nuF q₀ (imageG (G_br q₀) X)) :=
      le_floorJoin_self_of_le (nuF_le_omegaN r₀ _)
    have h3 : floorJoin 2 0 r₀ (fun q₀ => nuF q₀ (imageG (G_br q₀) X)) ≤
        nuF r₀ (imageG G_ask X) :=
      floorJoin_le_nuF_of_isAsk0OpFam hask X
    exact h1.trans_le (h2.trans h3)
  · intro a pa ha_lt hcof
    have hcof_q' : FCofAt q' (G_br q') a :=
      fCofAt_of_isAsk0OpFam_lt_nextEps ha_lt hrq hq' hask hcof
    have hcof_r₀ : FCofAt r₀ (G_br q') a :=
      (fCofAt_iff_of_lt_nextEps hrq hq' (G_br q') a).mp hcof_q'
    exact hq.2.2 pa ha_lt hcof_r₀

/-- Pointwise arbitrary-floor `fBodiesAt r₀` `.ask 0` transfer at a single `q' ∈ [r₀, nextEps r₀)`. -/
theorem fBodiesAt_of_isAsk0OpFam_branch {r₀ p t₀ t' q' : O}
    (hrq : r₀ ≤ q') (hq' : q' < nextEps r₀)
    {K : Fam (C (sig 1))} (hK : ∀ c, K c → GExt c)
    {F : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1))}
    (h0 : (fBodiesAt r₀).R p t₀ (pair (algsK 1).b K (ConeDownFamilyUnionJoin.branchFam F r₀)))
    (hq : (fBodiesAt r₀).R p t' (pair (algsK 1).b K (ConeDownFamilyUnionJoin.branchFam F q'))) :
    (fBodiesAt r₀).R p t' (pair (algsK 1).b K (ConeDownFamilyUnionJoin.askFam F)) := by
  intro q v G pq hG dG
  refine fGroundAt_of_isAsk0OpFam hrq hq' (isAsk0OpFam_algsK_b G K F) ?_
    (h0 pq hG dG) (hq pq hG dG)
  rintro _ ⟨g, hg, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
  exact incStageAtR_of_incStage
    (ConeDownUnrestrictedPsi2.incStage_of_extStage0 (extStage0_algsK_b_one (hK c hc) y) (hG g hg))

/-- Arbitrary-floor, arbitrary-supremum `fBodiesAt r₀` `.ask 0` transfer across `[r₀, nextEps r₀)`. -/
theorem fBodiesAt_askFam_of_lt_nextEps {r₀ p T : O} {g : O → O}
    {K : Fam (C (sig 1))} (hK : ∀ c, K c → GExt c)
    {F : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1))}
    (hbr : ∀ q', r₀ ≤ q' → q' < nextEps r₀ →
      (fBodiesAt r₀).R p (g q') (pair (algsK 1).b K (ConeDownFamilyUnionJoin.branchFam F q')))
    (hcof : ∀ z < T, ∃ q', r₀ ≤ q' ∧ q' < nextEps r₀ ∧ z < g q') :
    (fBodiesAt r₀).R p T (pair (algsK 1).b K (ConeDownFamilyUnionJoin.askFam F)) := by
  have hstep : ∀ q', r₀ ≤ q' → q' < nextEps r₀ →
      (fBodiesAt r₀).R p (g q') (pair (algsK 1).b K (ConeDownFamilyUnionJoin.askFam F)) :=
    fun q' hrq hq' =>
      fBodiesAt_of_isAsk0OpFam_branch hrq hq' hK (hbr r₀ le_rfl (lt_nextEps r₀)) (hbr q' hrq hq')
  have sub (q' : O) (hrq : r₀ ≤ q') (hq' : q' < nextEps r₀) :
      SPartAt r₀ (fBodiesAt r₀).r (fBodiesAt r₀).R
        (pair (algsK 1).b K (ConeDownFamilyUnionJoin.askFam F)) p (g q') :=
    ⟨_, hstep q' hrq hq', fun x _ v hv => ⟨v, hv, (fBodiesAt r₀).refl x v⟩⟩
  refine (fBodiesAt r₀).join ⟨p, le_rfl, _, sub r₀ le_rfl (lt_nextEps r₀)⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨q', hrq, hq', hzg⟩ := hcof z hz
  exact ⟨p, pa, g q', hzg, sub q' hrq hq'⟩

private theorem isAsk0TreeFam_pair_algsK_two' {G Q_ask : Fam (Tree (sig 2))}
    {Q_br : O → Fam (Tree (sig 2))} (h : IsAsk0TreeFam Q_ask Q_br) :
    IsAsk0TreeFam (pair (algsK 2).i G Q_ask) (fun q₀ => pair (algsK 2).i G (Q_br q₀)) := by
  rintro ds c g x _ ⟨d, hd, T, hT, rfl⟩
  obtain ⟨φ, hφ, hbr⟩ := h (d :: ds) c g x T hT
  refine ⟨φ, hφ, fun x₀ q₀ hx₀ => ?_⟩
  obtain ⟨T', hT', heq⟩ := hbr x₀ q₀ hx₀
  exact ⟨(algsK 2).i d T', ⟨d, hd, T', hT', rfl⟩, heq⟩

private theorem isAsk0OpFam_of_isAsk0TreeFam' (G : Fam (U (sig 1))) (K : Fam (C (sig 1)))
    {Q_ask : Fam (Tree (sig 2))} {Q_br : O → Fam (Tree (sig 2))}
    (h : IsAsk0TreeFam Q_ask Q_br) :
    IsAsk0OpFam
      (pair (fun g b => b g) G (pair (readScoped (zeroK 1)) K Q_ask))
      (fun q₀ => pair (fun g b => b g) G (pair (readScoped (zeroK 1)) K (Q_br q₀))) := by
  intro X
  refine ⟨fun φ => ∃ g, G g ∧ ∃ c, K c ∧ ∃ x, X x ∧ ∃ T, Q_ask T ∧
      readScoped (zeroK 1) c T g x = .ask (newSlot (sig 0)) φ ∧
      ∀ (x₀ : Tree (sig 0)) (q₀ : O), q₀ ≤ evalM 0 x₀ →
        ∃ T', Q_br q₀ T' ∧ readScoped (zeroK 1) c T' g x = φ (cast (newSlot_get (sig 0)).symm x₀),
    ?_, ?_⟩
  · rintro _ ⟨_, ⟨g, hg, _, ⟨c, hc, T, hT, rfl⟩, rfl⟩, x, hx, rfl⟩
    obtain ⟨φ, hφ, hbr⟩ := h [] c g x T hT
    exact ⟨φ, ⟨g, hg, c, hc, x, hx, T, hT, hφ, hbr⟩, hφ⟩
  · rintro q₀ _ ⟨φ, ⟨g, hg, c, hc, x, hx, _, _, _, hbr⟩, x₀, hx₀, rfl⟩
    obtain ⟨T', hT', heq⟩ := hbr x₀ q₀ hx₀
    exact ⟨readScoped (zeroK 1) c T' g,
      ⟨g, hg, readScoped (zeroK 1) c T', ⟨c, hc, T', hT', rfl⟩, rfl⟩,
      x, hx, heq.symm⟩

/-- Pointwise arbitrary-floor `ftTAt r₀ m` `.ask 0` transfer for any `IsAsk0TreeFam`. -/
theorem ftTAt_of_isAsk0TreeFam {r₀ : O} :
    ∀ (m : ℕ) {p t₀ t' q' : O}, r₀ ≤ q' → q' < nextEps r₀ →
      ∀ {Q_ask : Fam (Tree (sig 2))} {Q_br : O → Fam (Tree (sig 2))},
        IsAsk0TreeFam Q_ask Q_br →
        (ftTAt r₀ m).R p t₀ (Q_br r₀) →
        (ftTAt r₀ m).R p t' (Q_br q') →
        (ftTAt r₀ m).R p t' Q_ask
  | 0, _, _, _, _, hrq, hq', _, _, hask, h0, hq => by
    intro q₁ v₁ K pq₁ hK dK q₂ v₂ G q₁q₂ hG dG
    refine fGroundAt_of_isAsk0OpFam hrq hq' (isAsk0OpFam_of_isAsk0TreeFam' G K hask) ?_
      (h0 pq₁ hK dK q₁q₂ hG dG) (hq pq₁ hK dK q₁q₂ hG dG)
    rintro _ ⟨g, hg, _, ⟨c, hc, T, _, rfl⟩, rfl⟩
    exact incStageAtR_of_incStage
      (ConeDownUnrestrictedPsi2.incStage_of_extStage0
        (ConeDownUnrestrictedPsi2.extStage0_readScoped_one (hK c hc) T) (hG g hg))
  | m + 1, _, _, _, _, hrq, hq', _, _, hask, h0, hq => by
    intro q₁ v₁ G pq₁ dG
    exact ftTAt_of_isAsk0TreeFam m hrq hq' (isAsk0TreeFam_pair_algsK_two' hask)
      (h0 pq₁ dG) (hq pq₁ dG)

private theorem algsK_two_i_ask_n (a : Tree (sig 2)) (i : Fin (sig 2).length)
    (f : (sig 2).get i → Tree (sig 2)) :
    (algsK 2).i a (.ask i f) = .ask i (fun w => (algsK 2).i a (f w)) := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlgK_one_i_ask_n (d : Tree (sig 2)) (i : Fin (sig 2).length)
    (f : (sig 2).get i → Tree (sig 2)) :
    (innerAlgK 1).i d (.ask i f) = .ask i (fun w => (innerAlgK 1).i d (f w)) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem evalFold_ask_one' (ds : List (Tree (sig 2))) (i : Fin (sig 2).length)
    (f : (sig 2).get i → Tree (sig 2)) :
    evalFold 1 ds (.ask i f) = .ask i (fun w => evalFold 1 ds (f w)) := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [evalFold]
    rw [algsK_two_i_ask_n, ih]

private theorem evalStage_one_ask_oldSlot' (ds : List (Tree (sig 2))) (c : C (sig 1)) (g : U (sig 1))
    (f : (sig 2).get (oldSlot (newSlot (sig 0))) → Tree (sig 2)) (x : Tree (sig 1)) :
    evalStage 1 ds c g (.ask (oldSlot (newSlot (sig 0))) f) x =
      .ask (newSlot (sig 0)) (fun w => evalStage 1 ds c g (f (cast (oldSlot_get (newSlot (sig 0))).symm w)) x) := by
  unfold evalStage
  rw [evalFold_ask_one']
  rw [DotConeOwnerComposition.readScoped.eq_def]
  simp only [ownerEnv_oldSlot]
  rfl

private theorem isAsk0TreeFam_innerAlgK_weaken' (P : Fam (Tree (sig 2)))
    (F : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1))) :
    IsAsk0TreeFam
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (ConeDownFamilyUnionJoin.askFam F))
      (fun q₀ => pair (fun a y => (innerAlgK 1).i a (weaken y)) P (ConeDownFamilyUnionJoin.branchFam F q₀)) := by
  rintro ds c g x _ ⟨a, ha, _, ⟨f, hf, rfl⟩, rfl⟩
  refine ⟨fun w => evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f w))) x, ?_, ?_⟩
  · change evalStage 1 ds c g
        ((innerAlgK 1).i a (.ask (oldSlot (newSlot (sig 0)))
          (fun w => weaken (f (cast (oldSlot_get (newSlot (sig 0))) w))))) x =
      .ask (newSlot (sig 0)) fun w => evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f w))) x
    rw [innerAlgK_one_i_ask_n, evalStage_one_ask_oldSlot']
    exact congrArg (Tree.ask (newSlot (sig 0))) (funext fun w =>
      congrArg (fun t₀ => evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f t₀))) x) (cast_cast _ _ w))
  · intro x₀ q₀ hx₀
    exact ⟨(innerAlgK 1).i a (weaken (f (cast (newSlot_get (sig 0)).symm x₀))),
      ⟨a, ha, f (cast (newSlot_get (sig 0)).symm x₀), ⟨f, hf, x₀, hx₀, rfl⟩, rfl⟩, rfl⟩

/-- Arbitrary-floor, arbitrary-supremum `ftTAt r₀ m` `.ask 0` transfer across `[r₀, nextEps r₀)`. -/
theorem ftTAt_askFam_of_lt_nextEps (r₀ : O) (m : ℕ) {p T : O} {g : O → O}
    {P : Fam (Tree (sig 2))}
    {F : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1))}
    (hbr : ∀ q', r₀ ≤ q' → q' < nextEps r₀ →
      (ftTAt r₀ m).R p (g q')
        (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (ConeDownFamilyUnionJoin.branchFam F q')))
    (hcof : ∀ z < T, ∃ q', r₀ ≤ q' ∧ q' < nextEps r₀ ∧ z < g q') :
    (ftTAt r₀ m).R p T
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (ConeDownFamilyUnionJoin.askFam F)) := by
  have hstep : ∀ q', r₀ ≤ q' → q' < nextEps r₀ →
      (ftTAt r₀ m).R p (g q')
        (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (ConeDownFamilyUnionJoin.askFam F)) :=
    fun q' hrq hq' =>
      ftTAt_of_isAsk0TreeFam m hrq hq' (isAsk0TreeFam_innerAlgK_weaken' P F)
        (hbr r₀ le_rfl (lt_nextEps r₀)) (hbr q' hrq hq')
  have sub (q' : O) (hrq : r₀ ≤ q') (hq' : q' < nextEps r₀) :
      SPartAt r₀ (ftTAt r₀ m).r (ftTAt r₀ m).R
        (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (ConeDownFamilyUnionJoin.askFam F))
        p (g q') :=
    ⟨_, hstep q' hrq hq', fun x _ v hv => ⟨v, hv, (ftTAt r₀ m).refl x v⟩⟩
  refine (ftTAt r₀ m).join ⟨p, le_rfl, _, sub r₀ le_rfl (lt_nextEps r₀)⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨q', hrq, hq', hzg⟩ := hcof z hz
  exact ⟨p, pa, g q', hzg, sub q' hrq hq'⟩

end ArbitraryFloorAskTransfer

/-! ### Section 3: Finite-`.ask`-Depth Family Iteration at Fixed Floor `q' ∈ [r₀, nextEps r₀)` -/

section FiniteAskDepthIteration

private theorem algsK_one_eq_n :
    algsK 1 = reqAlgs ⟨0, by simp [sig, extend]⟩
      ((canonEnv 1).R.liftReply ⟨0, by simp [sig, extend]⟩) (nodeAlgs (sig 1)) := by
  have halg : algsK 1 = (canonEnv 1).R.alg ⟨0, by simp [sig, extend]⟩ := rfl
  rw [halg, Ready.alg]
  have hform : (canonEnv 1).G.form ⟨0, by simp [sig, extend]⟩ = none := rfl
  split
  · rfl
  · rename_i j hj
    rw [hform] at hj
    exact absurd hj (by simp)

private theorem algsK_one_b_suc_n (c : C (sig 1)) (y : Tree (sig 1)) :
    (algsK 1).b c (.s y) = fun g x => .lim fun n => dy (fun e => (algsK 1).b e y) c n g x := by
  rw [algsK_one_eq_n]; rfl

private theorem algsK_one_b_lim_n (c : C (sig 1)) (f : ℕ → Tree (sig 1)) :
    (algsK 1).b c (.lim f) = fun g x => .lim fun n => (algsK 1).b c (f n) g x := by
  rw [algsK_one_eq_n]; rfl

private theorem innerAlgK_one_i_suc_n (d t : Tree (sig 2)) :
    (innerAlgK 1).i d (.s t) = .lim (dy (fun u => (innerAlgK 1).i u t) d) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlgK_one_i_lim_n (d : Tree (sig 2)) (f : ℕ → Tree (sig 2)) :
    (innerAlgK 1).i d (.lim f) = .lim fun n => (innerAlgK 1).i d (f n) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

/-- General domination transfer for any `STestAt r₀` via a single-piece `join`. -/
theorem sTestAt_of_dom {r₀ : O} {A : Type} (T : STestAt r₀ A) {p t : O} {P Q : Fam A}
    (hP : T.R p t P)
    (hdom : ∀ x, p ≤ sValAt r₀ x → ∀ v, Q v → ∃ u, P u ∧ T.r x u v) :
    T.R p t Q := by
  have sub : SPartAt r₀ T.r T.R Q p t := ⟨P, hP, hdom⟩
  exact T.join ⟨p, le_rfl, t, sub⟩ fun a _ pa _ z hz _ => ⟨p, pa, t, hz, sub⟩

/-- `AtLeastRank q' d i y`: `y : Tree (sig 1)` has `.ask (newSlot (sig 0))` nesting depth `≤ d`
along branches witnessing rank `≥ i` once every level-0 query returns a tree of value `≥ q'`. -/
def AtLeastRank (q' : O) : ℕ → O → Tree (sig 1) → Prop
  | _, i, .z => i = 0
  | d, i, .s y => ∀ k < i, AtLeastRank q' d k y
  | d, i, .lim f => ∀ k < i, ∃ n : ℕ, AtLeastRank q' d (k + 1) (f (n + 1))
  | 0, i, .ask _ _ => i = 0
  | d + 1, i, .ask slot f =>
      i = 0 ∨ ∃ h : slot = newSlot (sig 0),
        ∀ x₀ : Tree (sig 0), q' ≤ evalM 0 x₀ →
          AtLeastRank q' d i (f (cast (by rw [h]; exact (newSlot_get (sig 0)).symm) x₀))

theorem atLeastRank_zero (q' : O) (d : ℕ) (y : Tree (sig 1)) : AtLeastRank q' d 0 y := by
  cases y with
  | z => rfl
  | s y => intro k hk; exact False.elim (not_lt_zero hk)
  | lim f => intro k hk; exact False.elim (not_lt_zero hk)
  | ask slot f =>
    cases d with
    | zero => rfl
    | succ d => exact Or.inl rfl

theorem atLeastRank_mono_ord {q' : O} :
    ∀ {d : ℕ} {i j : O} {y : Tree (sig 1)},
      j ≤ i → AtLeastRank q' d i y → AtLeastRank q' d j y
  | _, i, j, .z, hji, hy => by
      simp only [AtLeastRank] at hy ⊢
      exact le_antisymm (hji.trans hy.le) (zero_le (a := j))
  | d, i, j, .s y, hji, hy => fun k hk => hy k (hk.trans_le hji)
  | d, i, j, .lim f, hji, hy => fun k hk => hy k (hk.trans_le hji)
  | 0, i, j, .ask _ _, hji, hy => by
      simp only [AtLeastRank] at hy ⊢
      exact le_antisymm (hji.trans hy.le) (zero_le (a := j))
  | d + 1, i, j, .ask slot f, hji, hy => by
      rcases hy with rfl | ⟨hslot, hbr⟩
      · exact Or.inl (le_antisymm hji (zero_le (a := j)))
      · exact Or.inr ⟨hslot, fun x₀ hx₀ => atLeastRank_mono_ord hji (hbr x₀ hx₀)⟩

theorem atLeastRank_mono_depth {q' : O} :
    ∀ {d₁ d₂ : ℕ} {i : O} {y : Tree (sig 1)},
      d₁ ≤ d₂ → AtLeastRank q' d₁ i y → AtLeastRank q' d₂ i y
  | _, _, _, .z, _, hy => hy
  | d₁, d₂, i, .s y, hd, hy => fun k hk => atLeastRank_mono_depth hd (hy k hk)
  | d₁, d₂, i, .lim f, hd, hy => fun k hk =>
      let ⟨n, hn⟩ := hy k hk
      ⟨n, atLeastRank_mono_depth hd hn⟩
  | 0, 0, _, .ask _ _, _, hy => hy
  | 0, _ + 1, _, .ask _ _, _, hy => Or.inl hy
  | _ + 1, 0, _, .ask _ _, hd, _ => False.elim (Nat.not_succ_le_zero _ hd)
  | d₁ + 1, d₂ + 1, i, .ask slot f, hd, hy => by
      rcases hy with rfl | ⟨hslot, hbr⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hslot, fun x₀ hx₀ =>
          atLeastRank_mono_depth (Nat.le_of_succ_le_succ hd) (hbr x₀ hx₀)⟩

theorem atLeastRank_mono_floor {q₁ q₂ : O} (hq : q₁ ≤ q₂) :
    ∀ {d : ℕ} {i : O} {y : Tree (sig 1)},
      AtLeastRank q₁ d i y → AtLeastRank q₂ d i y
  | _, _, .z, hy => hy
  | d, i, .s y, hy => fun k hk => atLeastRank_mono_floor hq (hy k hk)
  | d, i, .lim f, hy => fun k hk =>
      let ⟨n, hn⟩ := hy k hk
      ⟨n, atLeastRank_mono_floor hq hn⟩
  | 0, _, .ask _ _, hy => hy
  | d + 1, i, .ask slot f, hy => by
      rcases hy with rfl | ⟨hslot, hbr⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hslot, fun x₀ hx₀ => atLeastRank_mono_floor hq (hbr x₀ (hq.trans hx₀))⟩

theorem atLeastRank_succ_intro {q' : O} {d : ℕ} {i : O} {y : Tree (sig 1)}
    (hy : AtLeastRank q' d i y) : AtLeastRank q' d (i + 1) (.s y) :=
  fun _ hk => atLeastRank_mono_ord (Order.lt_add_one_iff.mp hk) hy

theorem atLeastRank_lim_intro {q' : O} {d : ℕ} {i : O} {f : ℕ → Tree (sig 1)}
    (h : ∀ k < i, ∃ n : ℕ, AtLeastRank q' d (k + 1) (f (n + 1))) :
    AtLeastRank q' d i (.lim f) := h

theorem atLeastRank_lim_of_cofinal {q' : O} {d : ℕ} {i : O} {f : ℕ → Tree (sig 1)}
    {g : ℕ → O} (hg : ∀ n, AtLeastRank q' d (g n) (f (n + 1)))
    (hcof : ∀ k < i, ∃ n : ℕ, k < g n) :
    AtLeastRank q' d i (.lim f) := fun k hk => by
  obtain ⟨n, hn⟩ := hcof k hk
  exact ⟨n, atLeastRank_mono_ord (Order.add_one_le_of_lt hn) (hg n)⟩

theorem atLeastRank_ask_intro {q' : O} {d : ℕ} {i : O}
    {f : (sig 1).get (newSlot (sig 0)) → Tree (sig 1)}
    (h : ∀ x₀ : Tree (sig 0), q' ≤ evalM 0 x₀ →
      AtLeastRank q' d i (f (cast (newSlot_get (sig 0)).symm x₀))) :
    AtLeastRank q' (d + 1) i (.ask (newSlot (sig 0)) f) :=
  Or.inr ⟨rfl, h⟩

theorem atLeastRank_of_askFree1 {q' : O} {d : ℕ} {y : Tree (sig 1)}
    (haf : ConeDownSTowerNodes.AskFree1 y) :
    AtLeastRank q' d (evalM 1 y) y := by
  induction haf with
  | z => rw [evalM_zero_tree]; exact atLeastRank_zero q' d .z
  | s _ ih => rw [evalM_succ_tree]; exact atLeastRank_succ_intro ih
  | @lim f _ ih =>
    rw [evalM_lim_tree]
    exact atLeastRank_lim_of_cofinal (fun n => ih (n + 1)) fun k hk => Ordinal.lt_iSup_iff.mp hk

theorem atLeastRank_of_weaken_zero {q' : O} {d : ℕ} (x₀ : Tree (sig 0)) :
    AtLeastRank q' d (evalM 0 x₀) (weaken x₀) := by
  induction x₀ with
  | z =>
    rw [evalM_zero_tree]
    exact atLeastRank_zero q' d (weaken .z)
  | s y ih =>
    rw [evalM_succ_tree]
    exact atLeastRank_succ_intro ih
  | lim f ih =>
    rw [evalM_lim_tree]
    exact atLeastRank_lim_of_cofinal (fun n => ih (n + 1)) fun k hk => Ordinal.lt_iSup_iff.mp hk
  | ask i _ => exact Fin.elim0 i

/-- Successor-wrapped family `{ .s y | y ∈ P }`. -/
def succFam (P : Fam (Tree (sig 1))) : Fam (Tree (sig 1)) :=
  fun y => ∃ y', P y' ∧ y = .s y'

/-- Inductive closure of a level-1 tree family under `.lim` (taking any `n + 1`-th branch). -/
inductive LimClosure (P : Fam (Tree (sig 1))) : Fam (Tree (sig 1))
  | base {y : Tree (sig 1)} : P y → LimClosure P y
  | lim {f : ℕ → Tree (sig 1)} (n : ℕ) : LimClosure P (f (n + 1)) → LimClosure P (.lim f)

/-- `fBodiesAt r₀` transfers across `LimClosure` via `sTestAt_of_dom`. -/
theorem fBodiesAt_limClosure (r₀ : O) {p t : O} {K : Fam (C (sig 1))} {P : Fam (Tree (sig 1))}
    (h : (fBodiesAt r₀).R p t (pair (algsK 1).b K P)) :
    (fBodiesAt r₀).R p t (pair (algsK 1).b K (LimClosure P)) := by
  refine sTestAt_of_dom (fBodiesAt r₀) h ?_
  rintro x _ _ ⟨c, hc, y, hy, rfl⟩
  induction hy with
  | base hy' =>
    exact ⟨(algsK 1).b c _, ⟨c, hc, _, hy', rfl⟩, (fBodiesAt r₀).refl x _⟩
  | @lim f n _ ih =>
    obtain ⟨u, hu, hle⟩ := ih
    refine ⟨u, hu, ?_⟩
    intro g hg hg' w₀ hw₀ ds c₀ r hx hc₀ u₀ hu₀
    refine (hle g hg hg' w₀ hw₀ ds c₀ r hx hc₀ u₀ hu₀).trans ?_
    rw [algsK_one_b_lim_n, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds c₀ u₀ ((algsK 1).b c (f (j + 1)) g x) w₀)) n

/-- `ftTAt r₀ m` transfers across `LimClosure` via `sTestAt_of_dom`. -/
theorem ftTAt_limClosure (r₀ : O) (m : ℕ) {p t : O} {Q : Fam (Tree (sig 2))}
    {P : Fam (Tree (sig 1))}
    (h : (ftTAt r₀ m).R p t (pair (fun a y => (innerAlgK 1).i a (weaken y)) Q P)) :
    (ftTAt r₀ m).R p t (pair (fun a y => (innerAlgK 1).i a (weaken y)) Q (LimClosure P)) := by
  refine sTestAt_of_dom (ftTAt r₀ m) h ?_
  rintro x _ _ ⟨a, ha, y, hy, rfl⟩
  induction hy with
  | base hy' =>
    exact ⟨(innerAlgK 1).i a (weaken _), ⟨a, ha, _, hy', rfl⟩, (ftTAt r₀ m).refl x _⟩
  | @lim f n _ ih =>
    obtain ⟨u, hu, hle⟩ := ih
    refine ⟨u, hu, ?_⟩
    rw [ftTAt_r] at hle ⊢
    intro ds c hc g hg hg' w₀ hw₀ ds₀ c₀ r hx hc₀ u₀ hu₀
    refine (hle ds c hc g hg hg' w₀ hw₀ ds₀ c₀ r hx hc₀ u₀ hu₀).trans ?_
    change evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f (n + 1)))) x) w₀) ≤
      evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (.lim fun j => weaken (f j))) x) w₀)
    rw [innerAlgK_one_i_lim_n, evalStage_lim, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f (j + 1)))) x) w₀)) n

private theorem atLeastRank_succ_subset_limClosure_zero {q' i : O} :
    ∀ {y : Tree (sig 1)},
      AtLeastRank q' 0 (i + 1) y →
      LimClosure (succFam (AtLeastRank q' 0 i)) y
  | .z, hy => False.elim ((add_pos_of_right zero_lt_one i).ne' hy)
  | .s y', hy => LimClosure.base ⟨y', hy i (lt_add_one i), rfl⟩
  | .lim _, hy =>
      let ⟨n, hn⟩ := hy i (lt_add_one i)
      LimClosure.lim n (atLeastRank_succ_subset_limClosure_zero hn)
  | .ask _ _, hy => False.elim ((add_pos_of_right zero_lt_one i).ne' hy)

private theorem atLeastRank_succ_subset_limClosure_step {q' i : O} {d' : ℕ} :
    ∀ {y : Tree (sig 1)},
      AtLeastRank q' (d' + 1) (i + 1) y →
      LimClosure
        (famUnion (succFam (AtLeastRank q' (d' + 1) i))
          (ConeDownFamilyUnionJoin.askFam
            (fun f => ∀ x₀ : Tree (sig 0), q' ≤ evalM 0 x₀ →
              AtLeastRank q' d' (i + 1) (f (cast (newSlot_get (sig 0)).symm x₀))))) y
  | .z, hy => False.elim ((add_pos_of_right zero_lt_one i).ne' hy)
  | .s y', hy => LimClosure.base (Or.inl ⟨y', hy i (lt_add_one i), rfl⟩)
  | .lim _, hy =>
      let ⟨n, hn⟩ := hy i (lt_add_one i)
      LimClosure.lim n (atLeastRank_succ_subset_limClosure_step hn)
  | .ask slot f, hy => by
      rcases hy with h0 | ⟨hslot, hbr⟩
      · exact False.elim ((add_pos_of_right zero_lt_one i).ne' h0)
      · subst hslot
        exact LimClosure.base (Or.inr ⟨f, hbr, rfl⟩)

/-- **Unconditional Finite-`.ask`-Depth `nodesK` for `fBodiesAt r₀` at Fixed Floor `q' ∈ [r₀, nextEps r₀)`:**
For EVERY floor `r₀`, EVERY `q'` with `r₀ ≤ q' < nextEps r₀`, EVERY ordinal `i : O`, and EVERY
finite `.ask`-depth `d : ℕ`, `fBodiesAt r₀` ranks `pair (algsK 1).b K (AtLeastRank q' d i)` at `t + ω ^ i`. -/
theorem fBodiesAt_nodes_atLeastRank {r₀ q' : O} (hrq : r₀ ≤ q') (hq' : q' < nextEps r₀)
    (i : O) (d : ℕ) {p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c) (hR : (fBodiesAt r₀).R p t K) :
    (fBodiesAt r₀).R p (t + ω ^ i) (pair (algsK 1).b K (AtLeastRank q' d i)) := by
  induction i using Ordinal.limitRecOn generalizing d K t with
  | zero =>
    rw [opow_zero]
    refine sTestAt_mono_fam (fBodiesAt r₀) ?_ (fBodiesAt_nodes_zero r₀ hK hR)
    rintro _ ⟨c, hc, y, _, rfl⟩
    exact ⟨c, hc, y, trivial, rfl⟩
  | add_one i ih_i =>
    have hsucc (d₀ : ℕ) :
        (fBodiesAt r₀).R p (t + ω ^ (i + 1))
          (pair (algsK 1).b K (succFam (AtLeastRank q' d₀ i))) := by
      rw [opow_add_one]
      have aux (j : ℕ) : ∃ H, (∀ c, H c → GExt c) ∧
          (fBodiesAt r₀).R p (t + ω ^ i * (j : O)) H ∧
          ∀ c, K c → ∀ y, AtLeastRank q' d₀ i y → H ((fun e => (algsK 1).b e y)^[j] c) := by
        induction j with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, add_zero]
          exact ⟨K, hK, hR, fun _ hc _ _ => hc⟩
        | succ j ihj =>
          obtain ⟨H, hH_ext, rH, hH⟩ := ihj
          rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
          refine ⟨pair (algsK 1).b H (AtLeastRank q' d₀ i), ?_, ih_i d₀ hH_ext rH, fun c hc y hy => ?_⟩
          · rintro _ ⟨c', hc', y', _, rfl⟩
            exact extStage0_algsK_b_one (hH_ext c' hc') y'
          · rw [Function.iterate_succ_apply']
            exact ⟨_, hH c hc y hy, y, hy, rfl⟩
      have sub (n : ℕ) : SPartAt r₀ (fBodiesAt r₀).r (fBodiesAt r₀).R
          (pair (algsK 1).b K (succFam (AtLeastRank q' d₀ i)))
          p (t + ω ^ i * ((2 ^ (n + 1) : ℕ) : O)) := by
        obtain ⟨H, _, rH, hH⟩ := aux (2 ^ (n + 1))
        refine ⟨H, rH, ?_⟩
        rintro x _ _ ⟨c, hc, _, ⟨y', hy', rfl⟩, rfl⟩
        refine ⟨dy (fun e => (algsK 1).b e y') c (n + 1), hH c hc y' hy', ?_⟩
        intro g _ _ w _ ds c₀ r _ _ u₀ _
        rw [algsK_one_b_suc_n, evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup
          (fun j => evalM 0 (evalStage 0 ds c₀ u₀
            (dy (fun e => (algsK 1).b e y') c (j + 1) g x) w)) n
      refine (fBodiesAt r₀).join ⟨p, le_rfl, _, sub 0⟩ ?_
      intro a _ pa _ z hz _
      have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos i omega0_pos))
      obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
      have hj' : z < t + ω ^ i * ((2 ^ (j + 1) : ℕ) : O) :=
        hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
      exact ⟨p, pa, _, hj', sub j⟩
    induction d with
    | zero =>
      refine sTestAt_mono_fam (fBodiesAt r₀) ?_ (fBodiesAt_limClosure r₀ (hsucc 0))
      rintro _ ⟨c, hc, y, hy, rfl⟩
      exact ⟨c, hc, y, atLeastRank_succ_subset_limClosure_zero hy, rfl⟩
    | succ d' ih_d =>
      let F : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1)) :=
        fun f => ∀ x₀ : Tree (sig 0), q' ≤ evalM 0 x₀ →
          AtLeastRank q' d' (i + 1) (f (cast (newSlot_get (sig 0)).symm x₀))
      have h0 : (fBodiesAt r₀).R p (t + 1)
          (pair (algsK 1).b K (ConeDownFamilyUnionJoin.branchFam F r₀)) := by
        refine sTestAt_mono_fam (fBodiesAt r₀) ?_ (fBodiesAt_nodes_zero r₀ hK hR)
        rintro _ ⟨c, hc, y, _, rfl⟩
        exact ⟨c, hc, y, trivial, rfl⟩
      have hq : (fBodiesAt r₀).R p (t + ω ^ (i + 1))
          (pair (algsK 1).b K (ConeDownFamilyUnionJoin.branchFam F q')) := by
        refine sTestAt_mono_fam (fBodiesAt r₀) ?_ ih_d
        rintro _ ⟨c, hc, _, ⟨f, hf, x₀, hx₀, rfl⟩, rfl⟩
        exact ⟨c, hc, _, hf x₀ hx₀, rfl⟩
      have hask : (fBodiesAt r₀).R p (t + ω ^ (i + 1))
          (pair (algsK 1).b K (ConeDownFamilyUnionJoin.askFam F)) :=
        fBodiesAt_of_isAsk0OpFam_branch hrq hq' hK h0 hq
      have hun : (fBodiesAt r₀).R p (t + ω ^ (i + 1))
          (pair (algsK 1).b K
            (famUnion (succFam (AtLeastRank q' (d' + 1) i))
              (ConeDownFamilyUnionJoin.askFam F))) := by
        refine sTestAt_mono_fam (fBodiesAt r₀) ?_ (fBodiesAt_union (hsucc (d' + 1)) hask)
        rintro _ ⟨c, hc, y, hy | hy, rfl⟩
        · exact Or.inl ⟨c, hc, y, hy, rfl⟩
        · exact Or.inr ⟨c, hc, y, hy, rfl⟩
      refine sTestAt_mono_fam (fBodiesAt r₀) ?_ (fBodiesAt_limClosure r₀ hun)
      rintro _ ⟨c, hc, y, hy, rfl⟩
      exact ⟨c, hc, y, atLeastRank_succ_subset_limClosure_step hy, rfl⟩
  | limit i hi ih =>
    have sub (j : O) (hj : j < i) : SPartAt r₀ (fBodiesAt r₀).r (fBodiesAt r₀).R
        (pair (algsK 1).b K (AtLeastRank q' d i)) p (t + ω ^ j) := by
      refine ⟨_, ih j hj d hK hR, ?_⟩
      rintro x _ _ ⟨c, hc, y, hy, rfl⟩
      exact ⟨(algsK 1).b c y, ⟨c, hc, y, atLeastRank_mono_ord hj.le hy, rfl⟩,
        (fBodiesAt r₀).refl x _⟩
    refine (fBodiesAt r₀).join ⟨p, le_rfl, _, sub 0 hi.pos⟩ ?_
    intro a _ pa _ z hz _
    obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hi.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (hi.add_one_lt hy)⟩

/-- **Unconditional Finite-`.ask`-Depth `nodesK` for `ftTAt r₀ m` at Fixed Floor `q' ∈ [r₀, nextEps r₀)`:**
For EVERY floor `r₀`, stage `m : ℕ`, `q'` with `r₀ ≤ q' < nextEps r₀`, ordinal `i : O`, and
finite `.ask`-depth `d : ℕ`, `ftTAt r₀ m` ranks `pair (innerAlgK 1 ∘ weaken) P (AtLeastRank q' d i)`
at `t + ω ^ i`. -/
theorem ftTAt_nodes_atLeastRank {r₀ q' : O} (hrq : r₀ ≤ q') (hq' : q' < nextEps r₀)
    (m : ℕ) (i : O) (d : ℕ) {p t : O} {P : Fam (Tree (sig 2))}
    (hR : (ftTAt r₀ m).R p t P) :
    (ftTAt r₀ m).R p (t + ω ^ i)
      (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (AtLeastRank q' d i)) := by
  induction i using Ordinal.limitRecOn generalizing d P t with
  | zero =>
    rw [opow_zero]
    refine sTestAt_mono_fam (ftTAt r₀ m) ?_ (ftTAt_nodes_zero r₀ m hR)
    rintro _ ⟨a, ha, y, _, rfl⟩
    exact ⟨a, ha, y, trivial, rfl⟩
  | add_one i ih_i =>
    have hsucc (d₀ : ℕ) :
        (ftTAt r₀ m).R p (t + ω ^ (i + 1))
          (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (succFam (AtLeastRank q' d₀ i))) := by
      rw [opow_add_one]
      refine sRollAt (ftTAt r₀ m) (fun a y => (innerAlgK 1).i a (weaken y)) hR
        (opow_pos i omega0_pos) (fun h => ih_i d₀ h) ?_
      rintro x _ _ ⟨a, ha, _, ⟨y', hy', rfl⟩, rfl⟩ n
      refine ⟨a, ha, y', hy', ?_⟩
      rw [ftTAt_r]
      intro ds c _ g _ _ w _ ds₀ c₀ r _ _ u₀ _
      change evalM 0 (evalStage 0 ds₀ c₀ u₀
          (evalStage 1 ds c g (dy (fun e => (innerAlgK 1).i e (weaken y')) a (n + 1)) x) w) ≤
        evalM 0 (evalStage 0 ds₀ c₀ u₀
          (evalStage 1 ds c g ((innerAlgK 1).i a (.s (weaken y'))) x) w)
      rw [innerAlgK_one_i_suc_n, evalStage_lim, evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
          (evalStage 1 ds c g (dy (fun e => (innerAlgK 1).i e (weaken y')) a (j + 1)) x) w)) n
    induction d with
    | zero =>
      refine sTestAt_mono_fam (ftTAt r₀ m) ?_ (ftTAt_limClosure r₀ m (hsucc 0))
      rintro _ ⟨a, ha, y, hy, rfl⟩
      exact ⟨a, ha, y, atLeastRank_succ_subset_limClosure_zero hy, rfl⟩
    | succ d' ih_d =>
      let F : Fam ((sig 1).get (newSlot (sig 0)) → Tree (sig 1)) :=
        fun f => ∀ x₀ : Tree (sig 0), q' ≤ evalM 0 x₀ →
          AtLeastRank q' d' (i + 1) (f (cast (newSlot_get (sig 0)).symm x₀))
      have h0 : (ftTAt r₀ m).R p (t + 1)
          (pair (fun a y => (innerAlgK 1).i a (weaken y)) P
            (ConeDownFamilyUnionJoin.branchFam F r₀)) := by
        refine sTestAt_mono_fam (ftTAt r₀ m) ?_ (ftTAt_nodes_zero r₀ m hR)
        rintro _ ⟨a, ha, y, _, rfl⟩
        exact ⟨a, ha, y, trivial, rfl⟩
      have hq : (ftTAt r₀ m).R p (t + ω ^ (i + 1))
          (pair (fun a y => (innerAlgK 1).i a (weaken y)) P
            (ConeDownFamilyUnionJoin.branchFam F q')) := by
        refine sTestAt_mono_fam (ftTAt r₀ m) ?_ ih_d
        rintro _ ⟨a, ha, _, ⟨f, hf, x₀, hx₀, rfl⟩, rfl⟩
        exact ⟨a, ha, _, hf x₀ hx₀, rfl⟩
      have hask : (ftTAt r₀ m).R p (t + ω ^ (i + 1))
          (pair (fun a y => (innerAlgK 1).i a (weaken y)) P
            (ConeDownFamilyUnionJoin.askFam F)) :=
        ftTAt_of_isAsk0TreeFam m hrq hq' (isAsk0TreeFam_innerAlgK_weaken' P F) h0 hq
      have hun : (ftTAt r₀ m).R p (t + ω ^ (i + 1))
          (pair (fun a y => (innerAlgK 1).i a (weaken y)) P
            (famUnion (succFam (AtLeastRank q' (d' + 1) i))
              (ConeDownFamilyUnionJoin.askFam F))) := by
        refine sTestAt_mono_fam (ftTAt r₀ m) ?_ (ftTAt_union r₀ m (hsucc (d' + 1)) hask)
        rintro _ ⟨a, ha, y, hy | hy, rfl⟩
        · exact Or.inl ⟨a, ha, y, hy, rfl⟩
        · exact Or.inr ⟨a, ha, y, hy, rfl⟩
      refine sTestAt_mono_fam (ftTAt r₀ m) ?_ (ftTAt_limClosure r₀ m hun)
      rintro _ ⟨a, ha, y, hy, rfl⟩
      exact ⟨a, ha, y, atLeastRank_succ_subset_limClosure_step hy, rfl⟩
  | limit i hi ih =>
    have sub (j : O) (hj : j < i) : SPartAt r₀ (ftTAt r₀ m).r (ftTAt r₀ m).R
        (pair (fun a y => (innerAlgK 1).i a (weaken y)) P (AtLeastRank q' d i)) p (t + ω ^ j) := by
      refine ⟨_, ih j hj d hR, ?_⟩
      rintro x _ _ ⟨a, ha, y, hy, rfl⟩
      exact ⟨(innerAlgK 1).i a (weaken y), ⟨a, ha, y, atLeastRank_mono_ord hj.le hy, rfl⟩,
        (ftTAt r₀ m).refl x _⟩
    refine (ftTAt r₀ m).join ⟨p, le_rfl, _, sub 0 hi.pos⟩ ?_
    intro a _ pa _ z hz _
    obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hi.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (hi.add_one_lt hy)⟩

/-- **Single-Tree Band-Supremum Theorem for `fBodiesAt r₀`:**
If a single level-1 tree `y` has finite `.ask`-depth `d` and `AtLeastRank q' d (g q') y` for every
`q' ∈ [r₀, nextEps r₀)` with `g q'` cofinal in `T`, then `fBodiesAt r₀` ranks `y` at `t + ω ^ T`! -/
theorem fBodiesAt_one_of_atLeastRank_cofinal {r₀ p t T : O} {g : O → O} {d : ℕ}
    {K : Fam (C (sig 1))} (hK : ∀ c, K c → GExt c) (hR : (fBodiesAt r₀).R p t K)
    {y : Tree (sig 1)}
    (hy : ∀ q', r₀ ≤ q' → q' < nextEps r₀ → AtLeastRank q' d (g q') y)
    (hcof : ∀ z < T, ∃ q', r₀ ≤ q' ∧ q' < nextEps r₀ ∧ z < g q') :
    (fBodiesAt r₀).R p (t + ω ^ T) (pair (algsK 1).b K (one y)) := by
  have hstep (q' : O) (hrq : r₀ ≤ q') (hq' : q' < nextEps r₀) :
      (fBodiesAt r₀).R p (t + ω ^ (g q')) (pair (algsK 1).b K (one y)) := by
    refine sTestAt_mono_fam (fBodiesAt r₀) ?_
      (fBodiesAt_nodes_atLeastRank hrq hq' (g q') d hK hR)
    rintro _ ⟨c, hc, w, hw, rfl⟩
    rw [show w = y from hw]
    exact ⟨c, hc, y, hy q' hrq hq', rfl⟩
  have sub (q' : O) (hrq : r₀ ≤ q') (hq' : q' < nextEps r₀) :
      SPartAt r₀ (fBodiesAt r₀).r (fBodiesAt r₀).R
        (pair (algsK 1).b K (one y)) p (t + ω ^ (g q')) :=
    ⟨_, hstep q' hrq hq', fun x _ v hv => ⟨v, hv, (fBodiesAt r₀).refl x v⟩⟩
  refine (fBodiesAt r₀).join ⟨p, le_rfl, _, sub r₀ le_rfl (lt_nextEps r₀)⟩ ?_
  intro a _ pa _ z hz _
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hTpos
  · rw [opow_zero] at hz
    have h0 : (fBodiesAt r₀).R p (t + 1) (pair (algsK 1).b K (one y)) := by
      refine sTestAt_mono_fam (fBodiesAt r₀) ?_ (fBodiesAt_nodes_zero r₀ hK hR)
      rintro _ ⟨c, hc, w, _, rfl⟩
      exact ⟨c, hc, w, trivial, rfl⟩
    exact ⟨p, pa, t + 1, hz, ⟨_, h0, fun x _ v hv => ⟨v, hv, (fBodiesAt r₀).refl x v⟩⟩⟩
  · have hnorm := (isNormal_add_right t).comp (isNormal_opow one_lt_omega0)
    obtain ⟨u, hu, hzu⟩ := O11Gain2.pre hnorm hTpos hz
    obtain ⟨q', hrq, hq', huq⟩ := hcof u hu
    exact ⟨p, pa, t + ω ^ (g q'), hzu (g q') huq, sub q' hrq hq'⟩

/-- **Single-Tree Band-Supremum Theorem for `ftTAt r₀ m`:**
If a single level-1 tree `y` has finite `.ask`-depth `d` and `AtLeastRank q' d (g q') y` for every
`q' ∈ [r₀, nextEps r₀)` with `g q'` cofinal in `T`, then `ftTAt r₀ m` ranks `y` at `t + ω ^ T`! -/
theorem ftTAt_one_of_atLeastRank_cofinal {r₀ p t T : O} {g : O → O} (m d : ℕ)
    {P : Fam (Tree (sig 2))} (hR : (ftTAt r₀ m).R p t P)
    {y : Tree (sig 1)}
    (hy : ∀ q', r₀ ≤ q' → q' < nextEps r₀ → AtLeastRank q' d (g q') y)
    (hcof : ∀ z < T, ∃ q', r₀ ≤ q' ∧ q' < nextEps r₀ ∧ z < g q') :
    (ftTAt r₀ m).R p (t + ω ^ T) (pair (fun a w => (innerAlgK 1).i a (weaken w)) P (one y)) := by
  have hstep (q' : O) (hrq : r₀ ≤ q') (hq' : q' < nextEps r₀) :
      (ftTAt r₀ m).R p (t + ω ^ (g q'))
        (pair (fun a w => (innerAlgK 1).i a (weaken w)) P (one y)) := by
    refine sTestAt_mono_fam (ftTAt r₀ m) ?_
      (ftTAt_nodes_atLeastRank hrq hq' m (g q') d hR)
    rintro _ ⟨a, ha, w, hw, rfl⟩
    rw [show w = y from hw]
    exact ⟨a, ha, y, hy q' hrq hq', rfl⟩
  have sub (q' : O) (hrq : r₀ ≤ q') (hq' : q' < nextEps r₀) :
      SPartAt r₀ (ftTAt r₀ m).r (ftTAt r₀ m).R
        (pair (fun a w => (innerAlgK 1).i a (weaken w)) P (one y)) p (t + ω ^ (g q')) :=
    ⟨_, hstep q' hrq hq', fun x _ v hv => ⟨v, hv, (ftTAt r₀ m).refl x v⟩⟩
  refine (ftTAt r₀ m).join ⟨p, le_rfl, _, sub r₀ le_rfl (lt_nextEps r₀)⟩ ?_
  intro a _ pa _ z hz _
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hTpos
  · rw [opow_zero] at hz
    have h0 : (ftTAt r₀ m).R p (t + 1)
        (pair (fun a w => (innerAlgK 1).i a (weaken w)) P (one y)) := by
      refine sTestAt_mono_fam (ftTAt r₀ m) ?_ (ftTAt_nodes_zero r₀ m hR)
      rintro _ ⟨a, ha, w, _, rfl⟩
      exact ⟨a, ha, w, trivial, rfl⟩
    exact ⟨p, pa, t + 1, hz, ⟨_, h0, fun x _ v hv => ⟨v, hv, (ftTAt r₀ m).refl x v⟩⟩⟩
  · have hnorm := (isNormal_add_right t).comp (isNormal_opow one_lt_omega0)
    obtain ⟨u, hu, hzu⟩ := O11Gain2.pre hnorm hTpos hz
    obtain ⟨q', hrq, hq', huq⟩ := hcof u hu
    exact ⟨p, pa, t + ω ^ (g q'), hzu (g q') huq, sub q' hrq hq'⟩

end FiniteAskDepthIteration

/-! ### Section 4: Concrete All-Floor `.ask 0` Hierarchy (`captureNewest`, `askNextEpsSum`, `diagAskNextEps`, `diagAskIterNextEps`) and `MultiStrongKAt` Reflection Corollaries -/

section ConcreteAllFloorHierarchy

/-- Arbitrary-floor `.lim`-of-finite-depth transfer for `fBodiesAt r₀`:
if each branch `f (n + 1)` has finite `.ask`-depth `d n` and `AtLeastRank q' (d n) (g n) (f (n + 1))`
for some fixed `q' ∈ [r₀, nextEps r₀)` with `g n` cofinal in `T`, then `fBodiesAt r₀` ranks
`.lim f` at `t + ω ^ T` even when `.lim f` has unbounded `.ask`-depth. -/
theorem fBodiesAt_lim_of_atLeastRank {r₀ q' p t T : O} (hrq : r₀ ≤ q') (hq' : q' < nextEps r₀)
    {d : ℕ → ℕ} {g : ℕ → O} {K : Fam (C (sig 1))} (hK : ∀ c, K c → GExt c)
    (hR : (fBodiesAt r₀).R p t K) {f : ℕ → Tree (sig 1)}
    (hf : ∀ n : ℕ, AtLeastRank q' (d n) (g n) (f (n + 1)))
    (hcof : ∀ z < T, ∃ n : ℕ, z < g n) :
    (fBodiesAt r₀).R p (t + ω ^ T) (pair (algsK 1).b K (one (.lim f))) := by
  have sub (n : ℕ) : SPartAt r₀ (fBodiesAt r₀).r (fBodiesAt r₀).R
      (pair (algsK 1).b K (one (.lim f))) p (t + ω ^ (g n)) := by
    refine ⟨_, fBodiesAt_nodes_atLeastRank hrq hq' (g n) (d n) hK hR, ?_⟩
    rintro x _ _ ⟨c, hc, w, hw, rfl⟩
    rw [show w = .lim f from hw]
    refine ⟨(algsK 1).b c (f (n + 1)), ⟨c, hc, f (n + 1), hf n, rfl⟩, ?_⟩
    intro g₀ _ _ w₀ _ ds c₀ r _ _ u₀ _
    rw [algsK_one_b_lim_n, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds c₀ u₀ ((algsK 1).b c (f (j + 1)) g₀ x) w₀)) n
  refine (fBodiesAt r₀).join ⟨p, le_rfl, _, sub 0⟩ ?_
  intro a _ pa _ z hz _
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hTpos
  · rw [opow_zero] at hz
    have h0 : (fBodiesAt r₀).R p (t + 1) (pair (algsK 1).b K (one (.lim f))) := by
      refine sTestAt_mono_fam (fBodiesAt r₀) ?_ (fBodiesAt_nodes_zero r₀ hK hR)
      rintro _ ⟨c, hc, w, _, rfl⟩
      exact ⟨c, hc, w, trivial, rfl⟩
    exact ⟨p, pa, t + 1, hz, ⟨_, h0, fun x _ v hv => ⟨v, hv, (fBodiesAt r₀).refl x v⟩⟩⟩
  · have hnorm := (isNormal_add_right t).comp (isNormal_opow one_lt_omega0)
    obtain ⟨u, hu, hzu⟩ := O11Gain2.pre hnorm hTpos hz
    obtain ⟨n, hn⟩ := hcof u hu
    exact ⟨p, pa, t + ω ^ (g n), hzu (g n) hn, sub n⟩

/-- Arbitrary-floor `.lim`-of-finite-depth transfer for `ftTAt r₀ m`. -/
theorem ftTAt_lim_of_atLeastRank {r₀ q' p t T : O} (hrq : r₀ ≤ q') (hq' : q' < nextEps r₀)
    (m : ℕ) {d : ℕ → ℕ} {g : ℕ → O} {P : Fam (Tree (sig 2))} (hR : (ftTAt r₀ m).R p t P)
    {f : ℕ → Tree (sig 1)}
    (hf : ∀ n : ℕ, AtLeastRank q' (d n) (g n) (f (n + 1)))
    (hcof : ∀ z < T, ∃ n : ℕ, z < g n) :
    (ftTAt r₀ m).R p (t + ω ^ T) (pair (fun a w => (innerAlgK 1).i a (weaken w)) P (one (.lim f))) := by
  have sub (n : ℕ) : SPartAt r₀ (ftTAt r₀ m).r (ftTAt r₀ m).R
      (pair (fun a w => (innerAlgK 1).i a (weaken w)) P (one (.lim f))) p (t + ω ^ (g n)) := by
    refine ⟨_, ftTAt_nodes_atLeastRank hrq hq' m (g n) (d n) hR, ?_⟩
    rintro x _ _ ⟨a, ha, w, hw, rfl⟩
    rw [show w = .lim f from hw]
    refine ⟨(innerAlgK 1).i a (weaken (f (n + 1))), ⟨a, ha, f (n + 1), hf n, rfl⟩, ?_⟩
    rw [ftTAt_r]
    intro ds c _ g₀ _ _ w₀ _ ds₀ c₀ r _ _ u₀ _
    change evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g₀ ((innerAlgK 1).i a (weaken (f (n + 1)))) x) w₀) ≤
      evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g₀ ((innerAlgK 1).i a (.lim fun j => weaken (f j))) x) w₀)
    rw [innerAlgK_one_i_lim_n, evalStage_lim, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g₀ ((innerAlgK 1).i a (weaken (f (j + 1)))) x) w₀)) n
  refine (ftTAt r₀ m).join ⟨p, le_rfl, _, sub 0⟩ ?_
  intro a _ pa _ z hz _
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hTpos
  · rw [opow_zero] at hz
    have h0 : (ftTAt r₀ m).R p (t + 1)
        (pair (fun a w => (innerAlgK 1).i a (weaken w)) P (one (.lim f))) := by
      refine sTestAt_mono_fam (ftTAt r₀ m) ?_ (ftTAt_nodes_zero r₀ m hR)
      rintro _ ⟨a, ha, w, _, rfl⟩
      exact ⟨a, ha, w, trivial, rfl⟩
    exact ⟨p, pa, t + 1, hz, ⟨_, h0, fun x _ v hv => ⟨v, hv, (ftTAt r₀ m).refl x v⟩⟩⟩
  · have hnorm := (isNormal_add_right t).comp (isNormal_opow one_lt_omega0)
    obtain ⟨u, hu, hzu⟩ := O11Gain2.pre hnorm hTpos hz
    obtain ⟨n, hn⟩ := hcof u hu
    exact ⟨p, pa, t + ω ^ (g n), hzu (g n) hn, sub n⟩

private theorem cast_cast_eq {α β : Type} (h₁ : α = β) (h₂ : β = α) (x : α) :
    cast h₂ (cast h₁ x) = x := by
  cases h₁; rfl

/-- **All-Floor `captureNewest` Ranking in `fBodiesAt r₀`:**
Generalizes `fBodiesAt_zero_captureNewest_eps0` from `r₀ = 0` to EVERY floor `r₀ : O`,
reaching `t + ω ^ (nextEps r₀)` unconditionally. -/
theorem fBodiesAt_captureNewest_nextEps (r₀ : O) {p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c) (hR : (fBodiesAt r₀).R p t K) :
    (fBodiesAt r₀).R p (t + ω ^ nextEps r₀)
      (pair (algsK 1).b K (one (@captureNewest (sig 0)))) := by
  refine fBodiesAt_one_of_atLeastRank_cofinal (g := id) (d := 1) hK hR ?_ ?_
  · intro q' _ _
    refine atLeastRank_ask_intro fun x₀ hx₀ => ?_
    change AtLeastRank q' 0 q' (weaken (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm x₀)))
    rw [cast_cast_eq]
    exact atLeastRank_mono_ord hx₀ (atLeastRank_of_weaken_zero (q' := q') (d := 0) x₀)
  · intro z hz
    rcases le_total r₀ z with hrz | hzr
    · exact ⟨z + 1, hrz.trans (lt_add_one z).le,
        (nextEps_isSuccLimit r₀).succ_lt hz, lt_add_one z⟩
    · exact ⟨r₀ + 1, (lt_add_one r₀).le,
        (nextEps_isSuccLimit r₀).succ_lt (lt_nextEps r₀), hzr.trans_lt (lt_add_one r₀)⟩

/-- **All-Floor `captureNewest` Ranking in `ftTAt r₀ m`:**
Generalizes `ftTAt_zero_captureNewest_eps0` from `r₀ = 0` to EVERY floor `r₀ : O` and stage `m : ℕ`. -/
theorem ftTAt_captureNewest_nextEps (r₀ : O) (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))}
    (hR : (ftTAt r₀ m).R p t P) :
    (ftTAt r₀ m).R p (t + ω ^ nextEps r₀)
      (pair (fun a w => (innerAlgK 1).i a (weaken w)) P (one (@captureNewest (sig 0)))) := by
  refine ftTAt_one_of_atLeastRank_cofinal (g := id) m 1 hR ?_ ?_
  · intro q' _ _
    refine atLeastRank_ask_intro fun x₀ hx₀ => ?_
    change AtLeastRank q' 0 q' (weaken (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm x₀)))
    rw [cast_cast_eq]
    exact atLeastRank_mono_ord hx₀ (atLeastRank_of_weaken_zero (q' := q') (d := 0) x₀)
  · intro z hz
    rcases le_total r₀ z with hrz | hzr
    · exact ⟨z + 1, hrz.trans (lt_add_one z).le,
        (nextEps_isSuccLimit r₀).succ_lt hz, lt_add_one z⟩
    · exact ⟨r₀ + 1, (lt_add_one r₀).le,
        (nextEps_isSuccLimit r₀).succ_lt (lt_nextEps r₀), hzr.trans_lt (lt_add_one r₀)⟩

/-- Right-adding a level-0 tree `x₀ : Tree (sig 0)` to a level-1 tree `a`: preserves `.ask`-depth. -/
def addRight0 (a : Tree (sig 1)) : Tree (sig 0) → Tree (sig 1)
  | .z => a
  | .s y => .s (addRight0 a y)
  | .lim f => .lim fun n => addRight0 a (f n)
  | .ask i _ => Fin.elim0 i

theorem atLeastRank_addRight0 {q' : O} {d : ℕ} {α : O} {a : Tree (sig 1)}
    (ha : AtLeastRank q' d α a) (x₀ : Tree (sig 0)) :
    AtLeastRank q' d (α + evalM 0 x₀) (addRight0 a x₀) := by
  induction x₀ with
  | z =>
    rw [evalM_zero_tree, add_zero]
    exact ha
  | s y ih =>
    rw [evalM_succ_tree, ← add_assoc]
    exact atLeastRank_succ_intro ih
  | lim f ih =>
    rw [evalM_lim_tree]
    refine atLeastRank_lim_of_cofinal (fun n => ih (n + 1)) fun k hk => ?_
    rcases eq_or_lt_of_le (zero_le (a := ⨆ n : ℕ, evalM 0 (f (n + 1)))) with h0 | hpos
    · rw [← h0, add_zero] at hk
      exact ⟨0, hk.trans_le (le_self_add)⟩
    · obtain ⟨u, hu, hku⟩ := O11Gain2.pre (isNormal_add_right α) hpos hk
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hu
      exact ⟨n, hku _ hn⟩
  | ask i _ => exact Fin.elim0 i

/-- Level-0 ordinal tree arithmetic (`natTree0`, `omega0Tree`, `add0`, `mul0`, `opowOmega0`,
`iterOpowOmega0`, `nextEpsTree`, `iterNextEpsTree`). -/
def natTree0 : ℕ → Tree (sig 0)
  | 0 => .z
  | n + 1 => .s (natTree0 n)

theorem evalM_natTree0 (n : ℕ) : evalM 0 (natTree0 n) = (n : O) := by
  induction n with
  | zero => rw [natTree0, evalM_zero_tree, Nat.cast_zero]
  | succ k ih => rw [natTree0, evalM_succ_tree, ih, Nat.cast_succ]

def omega0Tree : Tree (sig 0) := .lim natTree0

theorem evalM_omega0Tree_ge : (ω : O) ≤ evalM 0 omega0Tree := by
  rw [omega0Tree, evalM_lim_tree]
  refine Ordinal.omega0_le.mpr fun n => ?_
  have h1 : ((n + 1 : ℕ) : O) = evalM 0 (natTree0 (n + 1)) := (evalM_natTree0 (n + 1)).symm
  exact (by exact_mod_cast Nat.le_succ n : (n : O) ≤ ((n + 1 : ℕ) : O)).trans
    (h1 ▸ Ordinal.le_iSup (fun k : ℕ => evalM 0 (natTree0 (k + 1))) n)

def add0 (a : Tree (sig 0)) : Tree (sig 0) → Tree (sig 0)
  | .z => a
  | .s y => .s (add0 a y)
  | .lim f => .lim fun n => add0 a (f n)
  | .ask i _ => Fin.elim0 i

theorem evalM_add0_ge (a b : Tree (sig 0)) : evalM 0 a + evalM 0 b ≤ evalM 0 (add0 a b) := by
  induction b with
  | z => rw [evalM_zero_tree, add_zero]; exact le_rfl
  | s y ih =>
    rw [add0, evalM_succ_tree, evalM_succ_tree, ← add_assoc]
    exact add_le_add_left ih 1
  | lim f ih =>
    rw [add0, evalM_lim_tree, evalM_lim_tree]
    rcases eq_or_lt_of_le (zero_le (a := ⨆ n : ℕ, evalM 0 (f (n + 1)))) with h0 | hpos
    · rw [← h0, add_zero]
      exact (le_self_add (a := evalM 0 a)).trans
        ((ih 1).trans (Ordinal.le_iSup (fun n : ℕ => evalM 0 (add0 a (f (n + 1)))) 0))
    · refine le_of_forall_lt fun k hk => ?_
      obtain ⟨u, hu, hku⟩ := O11Gain2.pre (isNormal_add_right (evalM 0 a)) hpos hk
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hu
      exact (hku _ hn).trans_le
        ((ih (n + 1)).trans (Ordinal.le_iSup (fun j : ℕ => evalM 0 (add0 a (f (j + 1)))) n))
  | ask i _ => exact Fin.elim0 i

def mul0 (a : Tree (sig 0)) : Tree (sig 0) → Tree (sig 0)
  | .z => .z
  | .s y => add0 (mul0 a y) a
  | .lim f => .lim fun n => mul0 a (f n)
  | .ask i _ => Fin.elim0 i

theorem evalM_mul0_ge (a b : Tree (sig 0)) : evalM 0 a * evalM 0 b ≤ evalM 0 (mul0 a b) := by
  induction b with
  | z => rw [mul0, evalM_zero_tree, mul_zero]
  | s y ih =>
    rw [mul0, evalM_succ_tree, mul_add, mul_one]
    exact (add_le_add_left ih (evalM 0 a)).trans (evalM_add0_ge (mul0 a y) a)
  | lim f ih =>
    rw [mul0, evalM_lim_tree, evalM_lim_tree]
    rcases eq_or_lt_of_le (zero_le (a := evalM 0 a)) with ha0 | hapos
    · rw [← ha0, zero_mul]; exact zero_le (a := _)
    · rcases eq_or_lt_of_le (zero_le (a := ⨆ n : ℕ, evalM 0 (f (n + 1)))) with h0 | hpos
      · rw [← h0, mul_zero]; exact zero_le (a := _)
      · refine le_of_forall_lt fun k hk => ?_
        obtain ⟨u, hu, hku⟩ := O11Gain2.pre (Ordinal.isNormal_mul_right hapos) hpos hk
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hu
        exact (hku _ hn).trans_le
          ((ih (n + 1)).trans (Ordinal.le_iSup (fun j : ℕ => evalM 0 (mul0 a (f (j + 1)))) n))
  | ask i _ => exact Fin.elim0 i

def opowOmega0 : Tree (sig 0) → Tree (sig 0)
  | .z => .s .z
  | .s y => mul0 (opowOmega0 y) omega0Tree
  | .lim f => .lim fun n => opowOmega0 (f n)
  | .ask i _ => Fin.elim0 i

theorem evalM_opowOmega0_ge (b : Tree (sig 0)) : ω ^ evalM 0 b ≤ evalM 0 (opowOmega0 b) := by
  induction b with
  | z =>
    rw [opowOmega0, evalM_zero_tree, evalM_succ_tree, evalM_zero_tree, opow_zero, zero_add]
  | s y ih =>
    rw [opowOmega0, evalM_succ_tree, opow_add_one]
    exact (mul_le_mul' ih evalM_omega0Tree_ge).trans (evalM_mul0_ge (opowOmega0 y) omega0Tree)
  | lim f ih =>
    rw [opowOmega0, evalM_lim_tree, evalM_lim_tree]
    rcases eq_or_lt_of_le (zero_le (a := ⨆ n : ℕ, evalM 0 (f (n + 1)))) with h0 | hpos
    · rw [← h0, opow_zero]
      have h1 : (1 : O) ≤ ω ^ evalM 0 (f 1) :=
        opow_zero ω ▸ (isNormal_opow one_lt_omega0).monotone (zero_le (a := evalM 0 (f 1)))
      exact h1.trans
        ((ih 1).trans (Ordinal.le_iSup (fun j : ℕ => evalM 0 (opowOmega0 (f (j + 1)))) 0))
    · refine le_of_forall_lt fun k hk => ?_
      obtain ⟨u, hu, hku⟩ := O11Gain2.pre (isNormal_opow one_lt_omega0) hpos hk
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hu
      exact (hku _ hn).trans_le
        ((ih (n + 1)).trans (Ordinal.le_iSup (fun j : ℕ => evalM 0 (opowOmega0 (f (j + 1)))) n))
  | ask i _ => exact Fin.elim0 i

def iterOpowOmega0 : ℕ → Tree (sig 0) → Tree (sig 0)
  | 0, x => x
  | k + 1, x => opowOmega0 (iterOpowOmega0 k x)

theorem evalM_iterOpowOmega0_ge (k : ℕ) (x : Tree (sig 0)) :
    (fun z : O => ω ^ z)^[k] (evalM 0 x) ≤ evalM 0 (iterOpowOmega0 k x) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', iterOpowOmega0]
    exact ((isNormal_opow one_lt_omega0).monotone ih).trans (evalM_opowOmega0_ge _)

def nextEpsTree (x : Tree (sig 0)) : Tree (sig 0) :=
  .lim fun k => iterOpowOmega0 k (.s x)

theorem evalM_nextEpsTree_ge (x : Tree (sig 0)) :
    nextEps (evalM 0 x) ≤ evalM 0 (nextEpsTree x) := by
  rw [nextEpsTree, evalM_lim_tree]
  apply Ordinal.nfp_le
  intro n
  have h1 : (fun z : O => ω ^ z)^[n] (evalM 0 x + 1) ≤
      (fun z : O => ω ^ z)^[n + 1] (evalM 0 x + 1) :=
    (nextEps_iter_strictMono (evalM 0 x) n).le
  have h2 : (fun z : O => ω ^ z)^[n + 1] (evalM 0 (.s x)) ≤
      evalM 0 (iterOpowOmega0 (n + 1) (.s x)) :=
    evalM_iterOpowOmega0_ge (n + 1) (.s x)
  rw [evalM_succ_tree] at h2
  exact h1.trans (h2.trans (Ordinal.le_iSup (fun k : ℕ => evalM 0 (iterOpowOmega0 (k + 1) (.s x))) n))

def iterNextEpsTree : ℕ → Tree (sig 0) → Tree (sig 0)
  | 0, x => x
  | k + 1, x => nextEpsTree (iterNextEpsTree k x)

theorem nextEps_mono {a b : O} (hab : a ≤ b) : nextEps a ≤ nextEps b :=
  nextEps_le_of_E_gt (nextEps_E b) (hab.trans_lt (lt_nextEps b))

theorem evalM_iterNextEpsTree_ge (k : ℕ) (x : Tree (sig 0)) :
    nextEps^[k] (evalM 0 x) ≤ evalM 0 (iterNextEpsTree k x) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', iterNextEpsTree]
    exact (nextEps_mono ih).trans (evalM_nextEpsTree_ge _)

/-- Nested `.ask 0` sum of `n` consecutive `nextEpsTree` queries: exact `.ask`-depth `n`. -/
def askNextEpsSum : ℕ → Tree (sig 1)
  | 0 => .z
  | n + 1 => .ask (newSlot (sig 0)) fun w =>
      addRight0 (askNextEpsSum n) (nextEpsTree (cast (newSlot_get (sig 0)) w))

theorem atLeastRank_askNextEpsSum (r₀ : O) (n : ℕ) :
    AtLeastRank r₀ n (nextEps r₀ * (n : O)) (askNextEpsSum n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero]
    exact atLeastRank_zero r₀ 0 .z
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, askNextEpsSum]
    refine atLeastRank_ask_intro fun x₀ hx₀ => ?_
    have hge : nextEps r₀ ≤ evalM 0 (nextEpsTree x₀) :=
      (nextEps_mono hx₀).trans (evalM_nextEpsTree_ge x₀)
    change AtLeastRank r₀ k (nextEps r₀ * ↑k + nextEps r₀)
      (addRight0 (askNextEpsSum k) (nextEpsTree (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm x₀))))
    rw [cast_cast_eq]
    exact atLeastRank_mono_ord (add_le_add_right hge _) (atLeastRank_addRight0 ih (nextEpsTree x₀))

/-- Unbounded-`.ask`-depth diagonal tree `.lim askNextEpsSum` (branch `n` has `.ask`-depth `n`). -/
def diagAskNextEps : Tree (sig 1) := .lim askNextEpsSum

/-- **Unconditional Unbounded-`.ask`-Depth Ranking in `fBodiesAt r₀` to `t + ω ^ (nextEps r₀ * ω)`:**
Valid at EVERY floor `r₀ : O`. -/
theorem fBodiesAt_diagAskNextEps (r₀ : O) {p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c) (hR : (fBodiesAt r₀).R p t K) :
    (fBodiesAt r₀).R p (t + ω ^ (nextEps r₀ * ω))
      (pair (algsK 1).b K (one diagAskNextEps)) := by
  refine fBodiesAt_lim_of_atLeastRank (q' := r₀) le_rfl (lt_nextEps r₀)
    (d := fun n => n + 1) (g := fun n => nextEps r₀ * ((n + 1 : ℕ) : O)) hK hR
    (fun n => atLeastRank_askNextEpsSum r₀ (n + 1)) ?_
  intro z hz
  obtain ⟨u, hu, hzu⟩ := O11Gain2.pre (Ordinal.isNormal_mul_right (nextEps_pos r₀)) omega0_pos hz
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hu
  exact ⟨n, hzu ((n + 1 : ℕ) : O) (by exact_mod_cast Nat.lt_succ_self n)⟩

/-- **Unconditional Unbounded-`.ask`-Depth Ranking in `ftTAt r₀ m` to `t + ω ^ (nextEps r₀ * ω)`:**
Valid at EVERY floor `r₀ : O` and stage `m : ℕ`. -/
theorem ftTAt_diagAskNextEps (r₀ : O) (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))}
    (hR : (ftTAt r₀ m).R p t P) :
    (ftTAt r₀ m).R p (t + ω ^ (nextEps r₀ * ω))
      (pair (fun a w => (innerAlgK 1).i a (weaken w)) P (one diagAskNextEps)) := by
  refine ftTAt_lim_of_atLeastRank (q' := r₀) le_rfl (lt_nextEps r₀) m
    (d := fun n => n + 1) (g := fun n => nextEps r₀ * ((n + 1 : ℕ) : O)) hR
    (fun n => atLeastRank_askNextEpsSum r₀ (n + 1)) ?_
  intro z hz
  obtain ⟨u, hu, hzu⟩ := O11Gain2.pre (Ordinal.isNormal_mul_right (nextEps_pos r₀)) omega0_pos hz
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hu
  exact ⟨n, hzu ((n + 1 : ℕ) : O) (by exact_mod_cast Nat.lt_succ_self n)⟩

/-- Nested `.ask 0` tree climbing `k` epsilon numbers above the queried level-0 ordinal
(with `k` nested `.ask 0` queries). -/
def askIterNextEps : ℕ → Tree (sig 1)
  | 0 => .z
  | k + 1 => .ask (newSlot (sig 0)) fun w =>
      addRight0 (askIterNextEps k) (iterNextEpsTree (k + 1) (cast (newSlot_get (sig 0)) w))

/-- Clean statement for `k ≥ 1`: `AtLeastRank r₀ (k + 1) (nextEps^[k + 1] r₀) (askIterNextEps (k + 1))`. -/
theorem atLeastRank_askIterNextEps_succ (r₀ : O) (k : ℕ) :
    AtLeastRank r₀ (k + 1) (nextEps^[k + 1] r₀) (askIterNextEps (k + 1)) := by
  rw [askIterNextEps]
  refine atLeastRank_ask_intro fun x₀ hx₀ => ?_
  have hmono : nextEps^[k + 1] r₀ ≤ nextEps^[k + 1] (evalM 0 x₀) := by
    induction (k + 1) with
    | zero => exact hx₀
    | succ j ihj =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact nextEps_mono ihj
  have hge : nextEps^[k + 1] r₀ ≤ evalM 0 (iterNextEpsTree (k + 1) x₀) :=
    hmono.trans (evalM_iterNextEpsTree_ge (k + 1) x₀)
  have h0 : AtLeastRank r₀ k 0 (askIterNextEps k) := atLeastRank_zero r₀ k _
  have hadd := atLeastRank_addRight0 h0 (iterNextEpsTree (k + 1) x₀)
  rw [zero_add] at hadd
  change AtLeastRank r₀ k (nextEps^[k + 1] r₀)
    (addRight0 (askIterNextEps k) (iterNextEpsTree (k + 1) (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm x₀))))
  rw [cast_cast_eq]
  exact atLeastRank_mono_ord hge hadd

/-- Unbounded-`.ask`-depth diagonal tree `.lim askIterNextEps`, climbing `⨆ n, nextEps^[n] r₀`
(at `r₀ = 0`, this is `ε_ω`). -/
def diagAskIterNextEps : Tree (sig 1) := .lim askIterNextEps

theorem fBodiesAt_diagAskIterNextEps (r₀ : O) {p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c) (hR : (fBodiesAt r₀).R p t K) :
    (fBodiesAt r₀).R p (t + ω ^ (⨆ n : ℕ, nextEps^[n] r₀))
      (pair (algsK 1).b K (one diagAskIterNextEps)) := by
  refine fBodiesAt_lim_of_atLeastRank (q' := r₀) le_rfl (lt_nextEps r₀)
    (d := fun n => n + 1) (g := fun n => nextEps^[n + 1] r₀) hK hR
    (fun n => atLeastRank_askIterNextEps_succ r₀ n) ?_
  intro z hz
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hz
  have hstep : nextEps^[n] r₀ < nextEps^[n + 1] r₀ := by
    rw [Function.iterate_succ_apply']
    exact lt_nextEps _
  exact ⟨n, hn.trans hstep⟩

theorem ftTAt_diagAskIterNextEps (r₀ : O) (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))}
    (hR : (ftTAt r₀ m).R p t P) :
    (ftTAt r₀ m).R p (t + ω ^ (⨆ n : ℕ, nextEps^[n] r₀))
      (pair (fun a w => (innerAlgK 1).i a (weaken w)) P (one diagAskIterNextEps)) := by
  refine ftTAt_lim_of_atLeastRank (q' := r₀) le_rfl (lt_nextEps r₀) m
    (d := fun n => n + 1) (g := fun n => nextEps^[n + 1] r₀) hR
    (fun n => atLeastRank_askIterNextEps_succ r₀ n) ?_
  intro z hz
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hz
  have hstep : nextEps^[n] r₀ < nextEps^[n + 1] r₀ := by
    rw [Function.iterate_succ_apply']
    exact lt_nextEps _
  exact ⟨n, hn.trans hstep⟩

/-- Helper turning any `fBodiesAt r₀` single-tree ranking of `y` at `ω ^ T` into an unconditional
`MultiStrongKAt 2 0 _ r₀ (psiN 2 1 (ω ^ (ω ^ T)))` reflection lower bound on the concrete orbit
`nodeF ((algsK 1).b (muK 1) y (pendingK 1 0)) .z .z`. -/
theorem multiStrongKAt_orbit_of_fBodiesAt_one (r₀ T : O) {y : Tree (sig 1)}
    (hbody : (fBodiesAt r₀).R 0 (0 + ω ^ T) (pair (algsK 1).b (one (muK 1)) (one y))) :
    MultiStrongKAt 2 0 (by omega) r₀ (psiN 2 1 (ω ^ (ω ^ T)))
      (nodeF ((algsK 1).b (muK 1) y (pendingK 1 0)) .z .z) := by
  rw [zero_add] at hbody
  have hG : ∀ g, one (pendingK 1 0) g → IncStage 0 g := by
    rintro _ rfl
    exact incStage_pendingK 0 0
  have hg : (fGroundAt r₀).R 0 (bill 0 (ω ^ T))
      (pair (fun g b => b g) (one (pendingK 1 0))
        (pair (algsK 1).b (one (muK 1)) (one y))) :=
    hbody le_rfl hG (fBaseAt_pendingK_zero r₀)
  have hbill : bill 0 (ω ^ T) = ω ^ (ω ^ T) := by simp [bill]
  rw [hbill] at hg
  have hg1 : (fGroundAt r₀).R 0 (ω ^ (ω ^ T))
      (one ((algsK 1).b (muK 1) y (pendingK 1 0))) := by
    apply (fGroundAt r₀).project hg
    rintro x _ _ rfl
    exact ⟨_, ⟨pendingK 1 0, rfl, (algsK 1).b (muK 1) y,
      ⟨muK 1, rfl, y, rfl, rfl⟩, rfl⟩, (fGroundAt r₀).refl x _⟩
  exact fOrbit_reflectAt hg1

/-- **Unconditional All-Floor `captureNewest` Reflection Bound:**
For EVERY floor `r₀ : O`, `MultiStrongKAt 2 0 _ r₀ (psiN 2 1 (ω ^ (ω ^ nextEps r₀)))` holds on the
`captureNewest` orbit. -/
theorem multiStrongKAt_captureNewest_orbit_nextEps (r₀ : O) :
    MultiStrongKAt 2 0 (by omega) r₀ (psiN 2 1 (ω ^ (ω ^ nextEps r₀)))
      (nodeF ((algsK 1).b (muK 1) (@captureNewest (sig 0)) (pendingK 1 0)) .z .z) :=
  multiStrongKAt_orbit_of_fBodiesAt_one r₀ (nextEps r₀)
    (fBodiesAt_captureNewest_nextEps r₀
      (by rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one)
      (fBodiesAt_muK_one r₀))

/-- **Unconditional All-Floor Unbounded-`.ask`-Depth `diagAskNextEps` Reflection Bound:**
For EVERY floor `r₀ : O`, `MultiStrongKAt 2 0 _ r₀ (psiN 2 1 (ω ^ (ω ^ (nextEps r₀ * ω))))` holds. -/
theorem multiStrongKAt_diagAskNextEps_orbit (r₀ : O) :
    MultiStrongKAt 2 0 (by omega) r₀ (psiN 2 1 (ω ^ (ω ^ (nextEps r₀ * ω))))
      (nodeF ((algsK 1).b (muK 1) diagAskNextEps (pendingK 1 0)) .z .z) :=
  multiStrongKAt_orbit_of_fBodiesAt_one r₀ (nextEps r₀ * ω)
    (fBodiesAt_diagAskNextEps r₀
      (by rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one)
      (fBodiesAt_muK_one r₀))

/-- **Unconditional All-Floor Unbounded-`.ask`-Depth `diagAskIterNextEps` Reflection Bound:**
For EVERY floor `r₀ : O`, `MultiStrongKAt 2 0 _ r₀ (psiN 2 1 (ω ^ (ω ^ (⨆ n : ℕ, nextEps^[n] r₀))))`
holds (at `r₀ = 0`, `⨆ n, nextEps^[n] 0 = ε_ω`). -/
theorem multiStrongKAt_diagAskIterNextEps_orbit (r₀ : O) :
    MultiStrongKAt 2 0 (by omega) r₀ (psiN 2 1 (ω ^ (ω ^ (⨆ n : ℕ, nextEps^[n] r₀))))
      (nodeF ((algsK 1).b (muK 1) diagAskIterNextEps (pendingK 1 0)) .z .z) :=
  multiStrongKAt_orbit_of_fBodiesAt_one r₀ (⨆ n : ℕ, nextEps^[n] r₀)
    (fBodiesAt_diagAskIterNextEps r₀
      (by rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one)
      (fBodiesAt_muK_one r₀))

end ConcreteAllFloorHierarchy

/-! ### Section 5: `R1Calculator` `< ε₀` Verification & `#print axioms` -/

section R1CalculatorChecks

theorem r1_cone_down_ftower_nexteps_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint (ONote.ofNat 2) = ONote.ofNat 2 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 0) (NONote.ofNat 0) = true ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth

#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.nextEps_E
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.multiStrongKF_iff_of_lt_nextEps
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.nuF_eq_of_lt_nextEps
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.fStartAt_iff_of_lt_nextEps
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.sStartAt_iff_of_lt_nextEps
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.fGroundAt_of_isAsk0OpFam
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.fBodiesAt_askFam_of_lt_nextEps
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.ftTAt_askFam_of_lt_nextEps
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.fBodiesAt_nodes_atLeastRank
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.ftTAt_nodes_atLeastRank
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.fBodiesAt_one_of_atLeastRank_cofinal
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.ftTAt_one_of_atLeastRank_cofinal
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.fBodiesAt_lim_of_atLeastRank
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.ftTAt_lim_of_atLeastRank
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.fBodiesAt_captureNewest_nextEps
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.ftTAt_captureNewest_nextEps
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.fBodiesAt_diagAskNextEps
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.ftTAt_diagAskNextEps
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.fBodiesAt_diagAskIterNextEps
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.ftTAt_diagAskIterNextEps
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.multiStrongKAt_captureNewest_orbit_nextEps
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.multiStrongKAt_diagAskNextEps_orbit
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.multiStrongKAt_diagAskIterNextEps_orbit
#print axioms LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth.r1_cone_down_ftower_nexteps_check
