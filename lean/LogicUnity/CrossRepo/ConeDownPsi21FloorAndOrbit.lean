import LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth
import LogicUnity.CrossRepo.ConeDownSTowerPsi21Zero
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — Universal `psiN N (k + 1) 0` Floor of `MultiStrongKF`,
# Closed `[0, psiN 2 1 0]` Collapse & `[1, nextEps (psiN 2 1 0))` Band Elimination,
# Exact `floorJoin 2 0 p (psiN 2 1) = psiN 2 1 (psiN 2 1 0)`, and Explicit Orbit Trees
# Reaching `psiN 2 1 (psiN 2 1 0)` and `nextEps (psiN 2 1 (psiN 2 1 0))`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2: `O ≤ Bheight` / `SStartAt r₀` /
`FStartAt r₀`) under the fresh module `LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit`:

- **Section 1 (Universal `GenHull` Gap Below `psiN N (k + 1) 0` & Universal `psiN N (k + 1) 0` Floor):**
  Because `baseN N = ΩN N > psiN N (k + 1) 0` and every `f ∈ fsN N k` satisfies `psiN N (k + 1) 0 ≤ f x`,
  `GenHull [baseN N] (fsN N k) a y` with `E a`, `a < ΩN (k + 1)`, and `y < psiN N (k + 1) 0` implies
  `y < a`. Hence `MultiStrongKF N k hkN p (psiN N (k + 1) 0) P` holds unconditionally for ALL
  `k + 1 < N`, ALL `p : O`, and ALL families `P`:
  - `psiN_succ_zero_le_strAtF`: `psiN N (k + 1) 0 ≤ strAtF N k hkN p P`.
  - At `N = 2, k = 0`: `psiN 2 1 0 ≤ nuF p X` and `psiN 2 1 0 ≤ sValAt p T` for EVERY `p, X, T`
    (including `T = .z`), showing that `ConeDownSTowerPsi21Zero`'s `psiN 2 1 0` lower bound already
    holds identically on `.z`, and `aboveSAt p i = fun _ => True` for every `i ≤ psiN 2 1 0`.
- **Section 2 (Closed `[0, psiN 2 1 0]` Floor Collapse & `[1, B]` Band Elimination Below `nextEps (psiN 2 1 0)`):**
  Upgrades the `[0, ΩN 1]` floor collapse of `ConeDownSTowerFloorCollapse` / `ConeDownFTowerFamilyAsk`
  to the entire closed interval `[0, psiN 2 1 0]` for `sGroundAt`, `gBodiesAt`, `stTAt`, `fGroundAt`,
  `fBodiesAt`, and `ftTAt`, and upgrades `[1, B]` band elimination from `B < psiN 2 1 0` to EVERY
  `B < nextEps (psiN 2 1 0)` (eliminating the closed degenerate band `[1, psiN 2 1 0]` completely)
  for both `SStartAt r₀` and `FStartAt r₀` (and hence `L 2 < H 5` at any floor
  `r₀ < evalM 0 (nodeF (pendingK 0 4) .z .z)`).
- **Section 3 (Exact `GenHull` Collapse Below `psiN 2 1 (psiN 2 1 0)` & `floorJoin 2 0 p (psiN 2 1)`):**
  Proves that for `E a`, `a < ΩN 1`, and `y ∈ GenHull [baseN 2] (fsN 2 0) a` with
  `y < psiN 2 1 (psiN 2 1 0)`, there exists `q < a` with `y < psiN 2 1 q`. Deduces:
  - `psiN_two_one_self_le_floorJoin`: `psiN 2 1 (psiN 2 1 0) ≤ floorJoin 2 0 p f` whenever
    `∀ q < ΩN 1, psiN 2 1 q ≤ f q`.
  - `floorJoin_psiN_two_one_eq`: exact equality `floorJoin 2 0 p (psiN 2 1) = psiN 2 1 (psiN 2 1 0)`
    for every `p < ΩN 1`.
- **Section 4 (Family Orbit Reflection `fOrbit_reflectAt_fam`, Explicit `diagPsi21Orbit`, and `nextEpsTree`):**
  Proves family-level orbit reflection `fOrbit_reflectAt_fam` in `fGroundAt r₀`, constructs the
  explicit single-`.ask 0` tree `diagPsi21Orbit` and ask-free `nextEpsTree`, and proves at EVERY
  floor `p : O`:
  - `nextEps_psiN_two_one_zero_le_sValAt`: `nextEps (psiN 2 1 0) ≤ sValAt p (nextEpsTree .z)`
    (already breaking the upgraded `[1, nextEps (psiN 2 1 0))` band with an ask-free tree).
  - `psiN_two_one_self_le_sValAt_diagPsi21Orbit`:
    `psiN 2 1 (psiN 2 1 0) ≤ sValAt p diagPsi21Orbit` (strictly above both `psiN 2 1 0` and
    `psiN 2 1 (ΩN 1)`).
  - `nextEps_psiN_two_one_self_le_sValAt`:
    `nextEps (psiN 2 1 (psiN 2 1 0)) ≤ sValAt p (nextEpsTree diagPsi21Orbit)`.
- **Section 5 (`R1Calculator` `< ε₀` Kernel Verification & `#print axioms`).**

Honest scope: this module does NOT prove `SStartAt r₀`, `FStartAt r₀`, `TopBridge 2 2`, `L 2 < H 5`,
or `O ≤ Bheight`. Eliminating `[1, B]` for `B < nextEps (psiN 2 1 0)` and realizing
`nextEps (psiN 2 1 (psiN 2 1 0))` in `sValAt p` still leave `SNodesBAt r₀` / `FNodesBAt r₀` and
`SNodesTAt r₀` / `FNodesTAt r₀` open above `nextEps (psiN 2 1 0)` up to `ΩN 2`.
-/

namespace LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit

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
open LogicUnity.CrossRepo.ConeDownSTowerFloorBypass
open LogicUnity.CrossRepo.ConeDownQIndexedStrength
open LogicUnity.CrossRepo.ConeDownFamilyUnionJoin
open LogicUnity.CrossRepo.ConeDownFTowerFamilyAsk
open LogicUnity.CrossRepo.ConeDownFTowerNextEpsDepth
open LogicUnity.CrossRepo.ConeDownSTowerAskDiagonal
open LogicUnity.CrossRepo.ConeDownSTowerPsi21Zero

private abbrev O := Ordinal.{0}

/-! ### Section 1: Universal `GenHull` Gap Below `psiN N (k + 1) 0` & Universal `psiN N (k + 1) 0` Floor -/

section UniversalPsiNFloor

private theorem psiN_zero_le_of_E_gt_baseN {N j : ℕ} {b : O}
    (hb : E b) (hgt : baseN j < b) : psiN N j 0 ≤ b := by
  refine genPsi_le hgt ?_
  rw [GenReflect]
  exact ⟨hb, fun u hu => False.elim ((not_lt_of_ge (zero_le (a := u))) hu)⟩

private theorem psiStack_E_and_gt_baseN (N : ℕ) :
    ∀ (d : ℕ), d ≤ N → ∀ {f : O → O}, f ∈ psiStack N d →
      ∀ x : O, E (f x) ∧ baseN (N - d) < f x
  | 0, _, _, hf, _ => by simp [psiStack] at hf
  | d + 1, hd, f, hf, x => by
    simp only [psiStack, List.mem_cons] at hf
    rcases hf with rfl | hf'
    · have hspec := genPsi_spec (N - 1 - d) [baseN N] (psiStack N d) x
        (baseN_lt_omegaN_succ (N - 1 - d))
      have hidx : N - (d + 1) = N - 1 - d := by omega
      rw [hidx]
      exact ⟨hspec.2.2.e, hspec.1⟩
    · obtain ⟨hE, hgt⟩ := psiStack_E_and_gt_baseN N d (by omega) hf' x
      exact ⟨hE, (baseN_mono (by omega : N - (d + 1) ≤ N - d)).trans_lt hgt⟩

/-- Every higher collapsing operator `f ∈ fsN N k` (for `k + 1 < N`) maps every ordinal `x`
to an epsilon number `≥ psiN N (k + 1) 0`. -/
theorem psiN_succ_zero_le_of_mem_fsN {N k : ℕ} (hk : k + 1 < N) {f : O → O}
    (hf : f ∈ fsN N k) (x : O) : psiN N (k + 1) 0 ≤ f x := by
  have hd : N - 1 - k ≤ N := by omega
  obtain ⟨hE, hgt⟩ := psiStack_E_and_gt_baseN N (N - 1 - k) hd hf x
  have hidx : N - (N - 1 - k) = k + 1 := by omega
  rw [hidx] at hgt
  exact psiN_zero_le_of_E_gt_baseN hE hgt

/-- **Universal `GenHull` Gap Below `psiN N (k + 1) 0`:**
For `k + 1 < N`, every epsilon `a : O`, and every `y ∈ GenHull [baseN N] (fsN N k) a`,
if `y < psiN N (k + 1) 0` then `y < a`. -/
theorem genHull_lt_psiN_succ_zero_imp_lt {N k : ℕ} (hk : k + 1 < N) {a y : O}
    (ha : E a) (hy : GenHull [baseN N] (fsN N k) a y)
    (hylt : y < psiN N (k + 1) 0) : y < a := by
  induction hy with
  | @old z hz => exact hz
  | @c c hc =>
    simp only [List.mem_singleton] at hc
    subst hc
    have h1 : psiN N (k + 1) 0 < ΩN (k + 2) := (psiN_spec N (k + 1) 0).2.1
    have h2 : ΩN (k + 2) ≤ baseN N := by
      cases N with
      | zero => omega
      | succ m =>
        simp only [baseN]
        exact omegaN_strictMono.monotone (by omega : k + 2 ≤ m + 1)
    exact False.elim (hylt.not_ge (h1.le.trans h2))
  | @add x₁ x₂ _ _ ih₁ ih₂ =>
    have hx₁ : x₁ < psiN N (k + 1) 0 := le_self_add.trans_lt hylt
    have hx₂ : x₂ < psiN N (k + 1) 0 := le_add_self.trans_lt hylt
    exact plus ha (ih₁ hx₁) (ih₂ hx₂)
  | @exp x _ ih =>
    have hx : x < psiN N (k + 1) 0 := (right_le_opow x one_lt_omega0).trans_lt hylt
    exact pow ha (ih hx)
  | @app f x hf _ _ =>
    exact False.elim (hylt.not_ge (psiN_succ_zero_le_of_mem_fsN hk hf x))

/-- **Universal `psiN N (k + 1) 0` Floor of `MultiStrongKF`:**
For EVERY `N, k : ℕ` with `k + 1 < N`, EVERY floor `p : O`, and EVERY family `P`,
`MultiStrongKF N k _ p (psiN N (k + 1) 0) P` holds unconditionally. -/
theorem multiStrongKF_psiN_succ_zero_all {N k : ℕ} (hk : k + 1 < N) (p : O)
    (P : Fam (Tree (sig (k + 1)))) :
    MultiStrongKF N k (by omega) p (psiN N (k + 1) 0) P := by
  have hkN : k < N := by omega
  have hbase : PartK k (MTest N k hkN).r (MTest N k hkN).R P p (ΩN (k + 1)) :=
    ⟨P, multiStrongKF_omegaN_all hkN p P, fun x _ v hv => ⟨v, hv, (MTest N k hkN).refl x v⟩⟩
  refine (MTest N k hkN).join ⟨p, le_rfl, ΩN (k + 1), hbase⟩ ?_
  intro a ea pa ha_lt z hz hc
  have hza : z < a := genHull_lt_psiN_succ_zero_imp_lt hk ea hc hz
  exact ⟨p, pa, ΩN (k + 1), hza.trans ha_lt, hbase⟩

/-- Universal `psiN N (k + 1) 0` lower bound on `strAtF N k`. -/
theorem psiN_succ_zero_le_strAtF {N k : ℕ} (hk : k + 1 < N) (p : O)
    (P : Fam (Tree (sig (k + 1)))) :
    psiN N (k + 1) 0 ≤ strAtF N k (by omega) p P :=
  (multiStrongKF_iff_le_strAtF (by omega) (psiN_spec N (k + 1) 0).2.1 P).mp
    (multiStrongKF_psiN_succ_zero_all hk p P)

/-- Universal `psiN N (k + 1) 0` lower bound on `strAt N k`. -/
theorem psiN_succ_zero_le_strAt {N k : ℕ} (hk : k + 1 < N) (p : O)
    (T : Tree (sig (k + 1))) :
    psiN N (k + 1) 0 ≤ strAt N k (by omega) p T :=
  psiN_succ_zero_le_strAtF hk p (one T)

/-- At `N = 2, k = 0`, EVERY family `X` has `psiN 2 1 0 ≤ nuF p X` at every floor `p`. -/
theorem psiN_two_one_zero_le_nuF (p : O) (X : Fam (Tree (sig 1))) :
    psiN 2 1 0 ≤ nuF p X :=
  psiN_succ_zero_le_strAtF (N := 2) (k := 0) (by omega) p X

/-- At `N = 2, k = 0`, EVERY level-1 tree `T` has `psiN 2 1 0 ≤ sValAt p T` at every floor `p`. -/
theorem psiN_two_one_zero_le_sValAt (p : O) (T : Tree (sig 1)) :
    psiN 2 1 0 ≤ sValAt p T :=
  psiN_two_one_zero_le_nuF p (one T)

/-- In particular, even the trivial zero tree `.z` already satisfies `psiN 2 1 0 ≤ sValAt p .z`. -/
theorem psiN_two_one_zero_le_sValAt_z (p : O) :
    psiN 2 1 0 ≤ sValAt p .z :=
  psiN_two_one_zero_le_sValAt p .z

/-- For every `i ≤ psiN 2 1 0`, `aboveSAt p i` is the universal family `fun _ => True`. -/
theorem aboveSAt_eq_univ_of_le_psiN_two_one_zero {p i : O} (hi : i ≤ psiN 2 1 0) :
    aboveSAt p i = fun _ => True := by
  funext T
  exact propext ⟨fun _ => trivial, fun _ => hi.trans (psiN_two_one_zero_le_sValAt p T)⟩

end UniversalPsiNFloor

/-! ### Section 2: Closed `[0, psiN 2 1 0]` Floor Collapse & `[1, B]` Band Elimination Below `nextEps (psiN 2 1 0)` -/

section ClosedPsi21ZeroCollapseAndBandElimination

theorem not_sCofAt_of_le_psiN_two_one_zero {r₀ : O} {G : Fam (U (sig 1))} {a : O}
    (ha_pos : 0 < a) (ha_le : a ≤ psiN 2 1 0) : ¬ SCofAt r₀ G a := by
  intro hcof
  obtain ⟨g, _, x, _, hlt⟩ := hcof 0 ha_pos
  exact (psiN_two_one_zero_le_sValAt r₀ (g x)).not_gt (hlt.trans_le ha_le)

theorem not_fCofAt_of_le_psiN_two_one_zero {r₀ : O} {G : Fam (U (sig 1))} {a : O}
    (ha_pos : 0 < a) (ha_le : a ≤ psiN 2 1 0) : ¬ FCofAt r₀ G a := by
  intro hcof
  obtain ⟨X, _, hlt⟩ := hcof 0 ha_pos
  exact (psiN_two_one_zero_le_nuF r₀ (imageG G X)).not_gt (hlt.trans_le ha_le)

theorem incStageAtR_iff_psiN_two_one_zero {r₀ p : O} (hp : p ≤ psiN 2 1 0) {g : U (sig 1)} :
    IncStageAtR r₀ p g ↔ IncStageAtR r₀ (psiN 2 1 0) g := by
  constructor
  · exact incStageAtR_mono hp
  · intro hg v _
    exact hg (psiN_two_one_zero_le_sValAt r₀ v)

/-- Closed `[0, psiN 2 1 0]` floor collapse for `sGroundAt r₀`. -/
theorem sGroundAt_R_iff_psiN_two_one_zero {r₀ p t : O} (hp : p ≤ psiN 2 1 0) {G : Fam (U (sig 1))} :
    (sGroundAt r₀).R p t G ↔ (sGroundAt r₀).R (psiN 2 1 0) t G := by
  constructor
  · intro h; exact (sGroundAt r₀).weaken h hp le_rfl
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro g hg; exact (incStageAtR_iff_psiN_two_one_zero hp).mpr (h.1 hg)
    · intro g hg x _ hx_lt; exact h.2.1 hg (psiN_two_one_zero_le_sValAt r₀ x) hx_lt
    · intro a pa ha_lt hcof
      rcases le_or_gt a (psiN 2 1 0) with ha1 | ha1
      · exact False.elim (not_sCofAt_of_le_psiN_two_one_zero
          ((zero_le (a := p)).trans_lt pa) ha1 hcof)
      · exact h.2.2 ha1 ha_lt hcof

/-- Closed `[0, psiN 2 1 0]` floor collapse for `gBodiesAt r₀`. -/
theorem gBodiesAt_R_iff_psiN_two_one_zero {r₀ p t : O} (hp : p ≤ psiN 2 1 0)
    {K : Fam (C (sig 1))} :
    (gBodiesAt r₀).R p t K ↔ (gBodiesAt r₀).R (psiN 2 1 0) t K := by
  constructor
  · intro h; exact (gBodiesAt r₀).weaken h hp le_rfl
  · intro h q v G pq hG d
    rcases le_or_gt q (psiN 2 1 0) with hq | hq
    · have d1 : (sGroundAt r₀).R (psiN 2 1 0) v G := (sGroundAt_R_iff_psiN_two_one_zero hq).mp d
      exact (sGroundAt_R_iff_psiN_two_one_zero hq).mpr (h le_rfl hG d1)
    · exact h hq.le hG d

/-- Closed `[0, psiN 2 1 0]` floor collapse for `stTAt r₀ m`. -/
theorem stTAt_R_iff_psiN_two_one_zero (r₀ : O) : ∀ (m : ℕ) {p t : O}, p ≤ psiN 2 1 0 →
    ∀ {P : Fam (Tree (sig 2))}, (stTAt r₀ m).R p t P ↔ (stTAt r₀ m).R (psiN 2 1 0) t P
  | 0, p, t, hp, P => by
    constructor
    · intro h; exact (stTAt r₀ 0).weaken h hp le_rfl
    · intro h q v K pq hK d
      rcases le_or_gt q (psiN 2 1 0) with hq | hq
      · have d1 : (gBodiesAt r₀).R (psiN 2 1 0) v K := (gBodiesAt_R_iff_psiN_two_one_zero hq).mp d
        exact (gBodiesAt_R_iff_psiN_two_one_zero hq).mpr (h le_rfl hK d1)
      · exact h hq.le hK d
  | m + 1, p, t, hp, P => by
    constructor
    · intro h; exact (stTAt r₀ (m + 1)).weaken h hp le_rfl
    · intro h q v G pq d
      rcases le_or_gt q (psiN 2 1 0) with hq | hq
      · have d1 : (stTAt r₀ m).R (psiN 2 1 0) v G := (stTAt_R_iff_psiN_two_one_zero r₀ m hq).mp d
        exact (stTAt_R_iff_psiN_two_one_zero r₀ m hq).mpr (h le_rfl d1)
      · exact h hq.le d

/-- Closed `[0, psiN 2 1 0]` floor collapse for `fGroundAt r₀`. -/
theorem fGroundAt_R_iff_psiN_two_one_zero {r₀ p t : O} (hp : p ≤ psiN 2 1 0) {G : Fam (U (sig 1))} :
    (fGroundAt r₀).R p t G ↔ (fGroundAt r₀).R (psiN 2 1 0) t G := by
  constructor
  · intro h; exact (fGroundAt r₀).weaken h hp le_rfl
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro g hg; exact (incStageAtR_iff_psiN_two_one_zero hp).mpr (h.1 hg)
    · intro X _ hX_lt; exact h.2.1 (psiN_two_one_zero_le_nuF r₀ X) hX_lt
    · intro a pa ha_lt hcof
      rcases le_or_gt a (psiN 2 1 0) with ha1 | ha1
      · exact False.elim (not_fCofAt_of_le_psiN_two_one_zero
          ((zero_le (a := p)).trans_lt pa) ha1 hcof)
      · exact h.2.2 ha1 ha_lt hcof

/-- Closed `[0, psiN 2 1 0]` floor collapse for `fBodiesAt r₀`. -/
theorem fBodiesAt_R_iff_psiN_two_one_zero {r₀ p t : O} (hp : p ≤ psiN 2 1 0)
    {K : Fam (C (sig 1))} :
    (fBodiesAt r₀).R p t K ↔ (fBodiesAt r₀).R (psiN 2 1 0) t K := by
  constructor
  · intro h; exact (fBodiesAt r₀).weaken h hp le_rfl
  · intro h q v G pq hG d
    rcases le_or_gt q (psiN 2 1 0) with hq | hq
    · have d1 : (fGroundAt r₀).R (psiN 2 1 0) v G := (fGroundAt_R_iff_psiN_two_one_zero hq).mp d
      exact (fGroundAt_R_iff_psiN_two_one_zero hq).mpr (h le_rfl hG d1)
    · exact h hq.le hG d

/-- Closed `[0, psiN 2 1 0]` floor collapse for `ftTAt r₀ m`. -/
theorem ftTAt_R_iff_psiN_two_one_zero (r₀ : O) : ∀ (m : ℕ) {p t : O}, p ≤ psiN 2 1 0 →
    ∀ {P : Fam (Tree (sig 2))}, (ftTAt r₀ m).R p t P ↔ (ftTAt r₀ m).R (psiN 2 1 0) t P
  | 0, p, t, hp, P => by
    constructor
    · intro h; exact (ftTAt r₀ 0).weaken h hp le_rfl
    · intro h q v K pq hK d
      rcases le_or_gt q (psiN 2 1 0) with hq | hq
      · have d1 : (fBodiesAt r₀).R (psiN 2 1 0) v K := (fBodiesAt_R_iff_psiN_two_one_zero hq).mp d
        exact (fBodiesAt_R_iff_psiN_two_one_zero hq).mpr (h le_rfl hK d1)
      · exact h hq.le hK d
  | m + 1, p, t, hp, P => by
    constructor
    · intro h; exact (ftTAt r₀ (m + 1)).weaken h hp le_rfl
    · intro h q v G pq d
      rcases le_or_gt q (psiN 2 1 0) with hq | hq
      · have d1 : (ftTAt r₀ m).R (psiN 2 1 0) v G := (ftTAt_R_iff_psiN_two_one_zero r₀ m hq).mp d
        exact (ftTAt_R_iff_psiN_two_one_zero r₀ m hq).mpr (h le_rfl d1)
      · exact h hq.le d

private theorem gBodiesAt_R_of_max_psiN_two_one_zero {r₀ q t : O} {K : Fam (C (sig 1))}
    (h : (gBodiesAt r₀).R (max q (psiN 2 1 0)) t K) : (gBodiesAt r₀).R q t K := by
  rcases le_or_gt q (psiN 2 1 0) with hq | hq
  · rw [max_eq_right hq] at h
    exact (gBodiesAt_R_iff_psiN_two_one_zero hq).mpr h
  · rwa [max_eq_left hq.le] at h

private theorem stTAt_R_of_max_psiN_two_one_zero (r₀ : O) (m : ℕ) {q t : O}
    {P : Fam (Tree (sig 2))}
    (h : (stTAt r₀ m).R (max q (psiN 2 1 0)) t P) : (stTAt r₀ m).R q t P := by
  rcases le_or_gt q (psiN 2 1 0) with hq | hq
  · rw [max_eq_right hq] at h
    exact (stTAt_R_iff_psiN_two_one_zero r₀ m hq).mpr h
  · rwa [max_eq_left hq.le] at h

private theorem fBodiesAt_R_of_max_psiN_two_one_zero {r₀ q t : O} {K : Fam (C (sig 1))}
    (h : (fBodiesAt r₀).R (max q (psiN 2 1 0)) t K) : (fBodiesAt r₀).R q t K := by
  rcases le_or_gt q (psiN 2 1 0) with hq | hq
  · rw [max_eq_right hq] at h
    exact (fBodiesAt_R_iff_psiN_two_one_zero hq).mpr h
  · rwa [max_eq_left hq.le] at h

private theorem ftTAt_R_of_max_psiN_two_one_zero (r₀ : O) (m : ℕ) {q t : O}
    {P : Fam (Tree (sig 2))}
    (h : (ftTAt r₀ m).R (max q (psiN 2 1 0)) t P) : (ftTAt r₀ m).R q t P := by
  rcases le_or_gt q (psiN 2 1 0) with hq | hq
  · rw [max_eq_right hq] at h
    exact (ftTAt_R_iff_psiN_two_one_zero r₀ m hq).mpr h
  · rwa [max_eq_left hq.le] at h

private theorem fGroundAt_R_large {r₀ q t : O} {F : Fam (U (sig 1))} (hq : ΩN 2 ≤ q)
    (hF : ∀ g, F g → IncStage 0 g) : (fGroundAt r₀).R q t F :=
  ⟨fun _ hg => incStageAtR_of_incStage (hF _ hg),
   fun _ hx hlt => absurd (hx.trans_lt hlt) (not_lt.mpr hq),
   fun _ pa ha => absurd (pa.trans ha) (not_lt.mpr hq)⟩

private theorem fBodiesAt_R_large {r₀ q t : O} {P : Fam (C (sig 1))} (hq : ΩN 2 ≤ q)
    (hP : ∀ c, P c → GExt c) : (fBodiesAt r₀).R q t P := by
  intro q' v G hq' hG _
  apply fGroundAt_R_large (hq.trans hq')
  rintro _ ⟨g, hg, c, hc, rfl⟩
  exact ConeDownUnrestrictedPsi2.incStage_of_extStage0 (hP c hc) (hG g hg)

private theorem ftTAt_R_large (r₀ : O) : ∀ (m : ℕ) {q t : O} {P : Fam (Tree (sig 2))},
    ΩN 2 ≤ q → (ftTAt r₀ m).R q t P
  | 0, _, _, _, hq => by
    intro q' v K hq' hK _
    apply fBodiesAt_R_large (hq.trans hq')
    rintro _ ⟨c, hc, T, _, rfl⟩
    exact ConeDownUnrestrictedPsi2.extStage0_readScoped_one (hK c hc) T
  | m + 1, _, _, _, hq => by
    intro q' v G hq' _
    exact ftTAt_R_large r₀ m (hq.trans hq')

/-- Every epsilon number `a > psiN 2 1 0` satisfies `B + 1 < a` for EVERY `B < nextEps (psiN 2 1 0)`
(in particular for `B = psiN 2 1 0`). -/
theorem add_one_lt_of_lt_nextEps_psiN_two_one_zero {B a : O}
    (hB : B < nextEps (psiN 2 1 0)) (ea : E a) (ha : psiN 2 1 0 < a) : B + 1 < a :=
  (plus (nextEps_E (psiN 2 1 0)) hB (big (nextEps_E (psiN 2 1 0)))).trans_le
    (nextEps_le_of_E_gt ea ha)

/-- **Upgraded `[1, B]` Band Elimination for `SStartAt r₀` up to `nextEps (psiN 2 1 0)`:**
Eliminates the ENTIRE closed degenerate band `[1, psiN 2 1 0]` (and any `[1, B]` with
`B < nextEps (psiN 2 1 0)`) at every level-0 floor `r₀`. -/
theorem sStartAt_of_nodes_above_lt_nextEps_psiN_zero (r₀ : O) {B : O}
    (hB_lt : B < nextEps (psiN 2 1 0))
    (hB : ∀ i, B < i → i < ΩN 2 → SNodesBAt r₀ i)
    (hT : ∀ m, ∀ i, B < i → i < ΩN 2 → SNodesTAt r₀ m i) :
    SStartAt r₀ := by
  intro m
  cases m with
  | zero =>
    intro q v K _ hK d
    apply gBodiesAt_R_of_max_psiN_two_one_zero
    set q' : O := max q (psiN 2 1 0)
    have hq1 : psiN 2 1 0 ≤ q' := le_max_right q (psiN 2 1 0)
    have d' : (gBodiesAt r₀).R q' v K := (gBodiesAt r₀).weaken d (le_max_left q (psiN 2 1 0)) le_rfl
    rcases lt_or_ge q' (ΩN 2) with hq | hq
    swap
    · apply gBodiesAt_R_large hq
      rintro _ ⟨c, hc, _, rfl, rfl⟩
      exact ConeDownUnrestrictedPsi2.extStage0_zeroK_one (hK c hc)
    have sub0 : SPartAt r₀ (gBodiesAt r₀).r (gBodiesAt r₀).R
        (pair (readScoped (zeroK 1)) K (one .z)) q' (v + ω ^ (0 : O)) := by
      refine ⟨_, by simpa [opow_zero] using gBodiesAt_nodes_zero r₀ hK d', ?_⟩
      rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
      exact ⟨_, ⟨c, hc, x, trivial, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
    have sub (i : O) (hiB : B < i) (l : q' ≤ i) (hi2 : i < ΩN 2) :
        SPartAt r₀ (gBodiesAt r₀).r (gBodiesAt r₀).R
          (pair (readScoped (zeroK 1)) K (one .z)) i (v + ω ^ i) := by
      refine ⟨_, hB i hiB hi2 hK ((gBodiesAt r₀).weaken d' l le_rfl), ?_⟩
      rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
      exact ⟨_, ⟨c, hc, x, hx, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
    refine (gBodiesAt r₀).join ⟨q', le_rfl, _, sub0⟩ ?_
    intro a e qa ha_lt z hz c
    obtain ⟨y, hy, fy, b⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c (omegaN_pos 2) v hz
    have ya : y + 1 < a := plus e (oldHull_gen (N := 2) (k := 1) (by omega) e hy fy) (big e)
    have hBa : B + 1 < a := add_one_lt_of_lt_nextEps_psiN_two_one_zero hB_lt e (hq1.trans_lt qa)
    let i : O := max (B + 1) (max q' (y + 1))
    have hiB : B < i := (lt_add_one B).trans_le (le_max_left _ _)
    have hqi : q' ≤ i := (le_max_left _ _).trans (le_max_right _ _)
    have hia : i < a := max_lt hBa (max_lt qa ya)
    have hyi : y + 1 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨i, hia, v + ω ^ i,
      b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hyi)),
      sub i hiB hqi (hia.trans ha_lt)⟩
  | succ m =>
    intro q v G _ d
    apply stTAt_R_of_max_psiN_two_one_zero r₀ m
    set q' : O := max q (psiN 2 1 0)
    have hq1 : psiN 2 1 0 ≤ q' := le_max_right q (psiN 2 1 0)
    have d' : (stTAt r₀ m).R q' v G := (stTAt r₀ m).weaken d (le_max_left q (psiN 2 1 0)) le_rfl
    rcases lt_or_ge q' (ΩN 2) with hq | hq
    swap
    · exact stTAt_R_large r₀ m hq
    have sub0 : SPartAt r₀ (stTAt r₀ m).r (stTAt r₀ m).R
        (pair (algsK 2).i G (one .z)) q' (v + ω ^ (0 : O)) := by
      refine ⟨_, by simpa [opow_zero] using stTAt_nodes_zero r₀ m d', ?_⟩
      rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
      refine ⟨_, ⟨a, ha, x, trivial, rfl⟩, ?_⟩
      rw [stTAt_r]
      intro ds c _ g _ _ w _
      change stageRel 0 w (evalStage 1 ds c g ((innerAlgK 1).i a (weaken x)) x)
        (evalStage 1 ds c g ((algsK 2).i a .z) x)
      rw [evalStage_algsK_i_zero]
      exact fun _ _ _ _ _ _ _ => le_rfl
    have sub (i : O) (hiB : B < i) (l : q' ≤ i) (hi2 : i < ΩN 2) :
        SPartAt r₀ (stTAt r₀ m).r (stTAt r₀ m).R
          (pair (algsK 2).i G (one .z)) i (v + ω ^ i) := by
      refine ⟨_, hT m i hiB hi2 ((stTAt r₀ m).weaken d' l le_rfl), ?_⟩
      rintro x hx _ ⟨a, ha, _, rfl, rfl⟩
      refine ⟨_, ⟨a, ha, x, hx, rfl⟩, ?_⟩
      rw [stTAt_r]
      intro ds c _ g _ _ w _
      change stageRel 0 w (evalStage 1 ds c g ((innerAlgK 1).i a (weaken x)) x)
        (evalStage 1 ds c g ((algsK 2).i a .z) x)
      rw [evalStage_algsK_i_zero]
      exact fun _ _ _ _ _ _ _ => le_rfl
    refine (stTAt r₀ m).join ⟨q', le_rfl, _, sub0⟩ ?_
    intro a e qa ha_lt z hz c
    obtain ⟨y, hy, fy, b⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c (omegaN_pos 2) v hz
    have ya : y + 1 < a := plus e (oldHull_gen (N := 2) (k := 1) (by omega) e hy fy) (big e)
    have hBa : B + 1 < a := add_one_lt_of_lt_nextEps_psiN_two_one_zero hB_lt e (hq1.trans_lt qa)
    let i : O := max (B + 1) (max q' (y + 1))
    have hiB : B < i := (lt_add_one B).trans_le (le_max_left _ _)
    have hqi : q' ≤ i := (le_max_left _ _).trans (le_max_right _ _)
    have hia : i < a := max_lt hBa (max_lt qa ya)
    have hyi : y + 1 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨i, hia, v + ω ^ i,
      b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hyi)),
      sub i hiB hqi (hia.trans ha_lt)⟩

/-- Floor-`r₀` family-measured body iteration law at `i`. -/
def FNodesBAt (r₀ i : O) : Prop :=
  ∀ ⦃p t : O⦄ ⦃K : Fam (C (sig 1))⦄, (∀ c, K c → GExt c) → (fBodiesAt r₀).R p t K →
    (fBodiesAt r₀).R p (t + ω ^ i) (pair (algsK 1).b K (aboveSAt r₀ i))

/-- Floor-`r₀` family-measured stage-`m` iteration law at `i`. -/
def FNodesTAt (r₀ : O) (m : ℕ) (i : O) : Prop :=
  ∀ ⦃p t : O⦄ ⦃P : Fam (Tree (sig 2))⦄, (ftTAt r₀ m).R p t P →
    (ftTAt r₀ m).R p (t + ω ^ i)
      (pair (fun a (y : Tree (sig 1)) => (innerAlgK 1).i a (weaken y)) P (aboveSAt r₀ i))

/-- **Upgraded `[1, B]` Band Elimination for `FStartAt r₀` up to `nextEps (psiN 2 1 0)`:**
Eliminates the ENTIRE closed degenerate band `[1, psiN 2 1 0]` (and any `[1, B]` with
`B < nextEps (psiN 2 1 0)`) in the family-measured tower `FTestAt r₀`. -/
theorem fStartAt_of_nodes_above_lt_nextEps_psiN_zero (r₀ : O) {B : O}
    (hB_lt : B < nextEps (psiN 2 1 0))
    (hB : ∀ i, B < i → i < ΩN 2 → FNodesBAt r₀ i)
    (hT : ∀ m, ∀ i, B < i → i < ΩN 2 → FNodesTAt r₀ m i) :
    FStartAt r₀ := by
  intro m
  cases m with
  | zero =>
    intro q v K _ hK d
    apply fBodiesAt_R_of_max_psiN_two_one_zero
    set q' : O := max q (psiN 2 1 0)
    have hq1 : psiN 2 1 0 ≤ q' := le_max_right q (psiN 2 1 0)
    have d' : (fBodiesAt r₀).R q' v K := (fBodiesAt r₀).weaken d (le_max_left q (psiN 2 1 0)) le_rfl
    rcases lt_or_ge q' (ΩN 2) with hq | hq
    swap
    · apply fBodiesAt_R_large hq
      rintro _ ⟨c, hc, _, rfl, rfl⟩
      exact ConeDownUnrestrictedPsi2.extStage0_zeroK_one (hK c hc)
    have sub0 : SPartAt r₀ (fBodiesAt r₀).r (fBodiesAt r₀).R
        (pair (readScoped (zeroK 1)) K (one .z)) q' (v + ω ^ (0 : O)) := by
      refine ⟨_, by simpa [opow_zero] using fBodiesAt_nodes_zero r₀ hK d', ?_⟩
      rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
      exact ⟨_, ⟨c, hc, x, trivial, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
    have sub (i : O) (hiB : B < i) (l : q' ≤ i) (hi2 : i < ΩN 2) :
        SPartAt r₀ (fBodiesAt r₀).r (fBodiesAt r₀).R
          (pair (readScoped (zeroK 1)) K (one .z)) i (v + ω ^ i) := by
      refine ⟨_, hB i hiB hi2 hK ((fBodiesAt r₀).weaken d' l le_rfl), ?_⟩
      rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
      exact ⟨_, ⟨c, hc, x, hx, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
    refine (fBodiesAt r₀).join ⟨q', le_rfl, _, sub0⟩ ?_
    intro a e qa ha_lt z hz c
    obtain ⟨y, hy, fy, b⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c (omegaN_pos 2) v hz
    have ya : y + 1 < a := plus e (oldHull_gen (N := 2) (k := 1) (by omega) e hy fy) (big e)
    have hBa : B + 1 < a := add_one_lt_of_lt_nextEps_psiN_two_one_zero hB_lt e (hq1.trans_lt qa)
    let i : O := max (B + 1) (max q' (y + 1))
    have hiB : B < i := (lt_add_one B).trans_le (le_max_left _ _)
    have hqi : q' ≤ i := (le_max_left _ _).trans (le_max_right _ _)
    have hia : i < a := max_lt hBa (max_lt qa ya)
    have hyi : y + 1 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨i, hia, v + ω ^ i,
      b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hyi)),
      sub i hiB hqi (hia.trans ha_lt)⟩
  | succ m =>
    intro q v G _ d
    apply ftTAt_R_of_max_psiN_two_one_zero r₀ m
    set q' : O := max q (psiN 2 1 0)
    have hq1 : psiN 2 1 0 ≤ q' := le_max_right q (psiN 2 1 0)
    have d' : (ftTAt r₀ m).R q' v G := (ftTAt r₀ m).weaken d (le_max_left q (psiN 2 1 0)) le_rfl
    rcases lt_or_ge q' (ΩN 2) with hq | hq
    swap
    · exact ftTAt_R_large r₀ m hq
    have sub0 : SPartAt r₀ (ftTAt r₀ m).r (ftTAt r₀ m).R
        (pair (algsK 2).i G (one .z)) q' (v + ω ^ (0 : O)) := by
      refine ⟨_, by simpa [opow_zero] using ftTAt_nodes_zero r₀ m d', ?_⟩
      rintro x _ _ ⟨a, ha, _, rfl, rfl⟩
      refine ⟨_, ⟨a, ha, x, trivial, rfl⟩, ?_⟩
      rw [ftTAt_r]
      intro ds c _ g _ _ w _
      change stageRel 0 w (evalStage 1 ds c g ((innerAlgK 1).i a (weaken x)) x)
        (evalStage 1 ds c g ((algsK 2).i a .z) x)
      rw [evalStage_algsK_i_zero]
      exact fun _ _ _ _ _ _ _ => le_rfl
    have sub (i : O) (hiB : B < i) (l : q' ≤ i) (hi2 : i < ΩN 2) :
        SPartAt r₀ (ftTAt r₀ m).r (ftTAt r₀ m).R
          (pair (algsK 2).i G (one .z)) i (v + ω ^ i) := by
      refine ⟨_, hT m i hiB hi2 ((ftTAt r₀ m).weaken d' l le_rfl), ?_⟩
      rintro x hx _ ⟨a, ha, _, rfl, rfl⟩
      refine ⟨_, ⟨a, ha, x, hx, rfl⟩, ?_⟩
      rw [ftTAt_r]
      intro ds c _ g _ _ w _
      change stageRel 0 w (evalStage 1 ds c g ((innerAlgK 1).i a (weaken x)) x)
        (evalStage 1 ds c g ((algsK 2).i a .z) x)
      rw [evalStage_algsK_i_zero]
      exact fun _ _ _ _ _ _ _ => le_rfl
    refine (ftTAt r₀ m).join ⟨q', le_rfl, _, sub0⟩ ?_
    intro a e qa ha_lt z hz c
    obtain ⟨y, hy, fy, b⟩ := interpolate_gen (N := 2) (k := 1) (by omega) e c (omegaN_pos 2) v hz
    have ya : y + 1 < a := plus e (oldHull_gen (N := 2) (k := 1) (by omega) e hy fy) (big e)
    have hBa : B + 1 < a := add_one_lt_of_lt_nextEps_psiN_two_one_zero hB_lt e (hq1.trans_lt qa)
    let i : O := max (B + 1) (max q' (y + 1))
    have hiB : B < i := (lt_add_one B).trans_le (le_max_left _ _)
    have hqi : q' ≤ i := (le_max_left _ _).trans (le_max_right _ _)
    have hia : i < a := max_lt hBa (max_lt qa ya)
    have hyi : y + 1 ≤ i := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨i, hia, v + ω ^ i,
      b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos hyi)),
      sub i hiB hqi (hia.trans ha_lt)⟩

/-- Direct `L 2 < H 5` reduction from `FNodesBAt r₀` / `FNodesTAt r₀` strictly above any
`B < nextEps (psiN 2 1 0)` (in particular `B = psiN 2 1 0`). -/
theorem level_two_of_fNodesAt_above_lt_nextEps_psiN_zero {r₀ B : O}
    (hr : r₀ < evalM 0 (nodeF (pendingK 0 4) .z .z))
    (hB_lt : B < nextEps (psiN 2 1 0))
    (hB : ∀ i, B < i → i < ΩN 2 → FNodesBAt r₀ i)
    (hT : ∀ m, ∀ i, B < i → i < ΩN 2 → FNodesTAt r₀ m i) :
    L 2 < H 5 :=
  level_two_of_fStartAt hr (fStartAt_of_nodes_above_lt_nextEps_psiN_zero r₀ hB_lt hB hT)

end ClosedPsi21ZeroCollapseAndBandElimination

/-! ### Section 3: Exact `GenHull` Collapse Below `psiN 2 1 (psiN 2 1 0)` & `floorJoin 2 0 p (psiN 2 1)` -/

section ExactFloorJoinPsi21

theorem psiN_two_one_mono {x y : O} (hxy : x ≤ y) : psiN 2 1 x ≤ psiN 2 1 y := by
  have hy := psiN_spec 2 1 y
  exact genPsi_le hy.1 (hy.2.2.down hxy)

/-- **Exact `GenHull` Collapse Below `psiN 2 1 (psiN 2 1 0)`:**
For every epsilon `a < ΩN 1` and every `y ∈ GenHull [baseN 2] (fsN 2 0) a`,
if `y < psiN 2 1 (psiN 2 1 0)` then there exists `q < a` with `y < psiN 2 1 q`. -/
theorem genHull_lt_psiN_two_one_self_imp {a y : O} (ha : E a) (ha_lt : a < ΩN 1)
    (hy : GenHull [baseN 2] (fsN 2 0) a y) (hylt : y < psiN 2 1 (psiN 2 1 0)) :
    ∃ q < a, y < psiN 2 1 q := by
  induction hy with
  | @old z hz =>
    refine ⟨0, ep ha, ?_⟩
    exact hz.trans (ha_lt.trans (psiN_spec 2 1 0).1)
  | @c c hc =>
    simp only [List.mem_singleton, baseN] at hc
    subst hc
    exact False.elim (hylt.not_ge (psiN_spec 2 1 (psiN 2 1 0)).2.1.le)
  | @add x₁ x₂ _ _ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁, hx₁⟩ := ih₁ (le_self_add.trans_lt hylt)
    obtain ⟨q₂, hq₂, hx₂⟩ := ih₂ (le_add_self.trans_lt hylt)
    refine ⟨max q₁ q₂, max_lt hq₁ hq₂, ?_⟩
    exact plus (psiN_E 2 1 (max q₁ q₂))
      (hx₁.trans_le (psiN_two_one_mono (le_max_left q₁ q₂)))
      (hx₂.trans_le (psiN_two_one_mono (le_max_right q₁ q₂)))
  | @exp x _ ih =>
    obtain ⟨q, hq, hx⟩ := ih ((right_le_opow x one_lt_omega0).trans_lt hylt)
    exact ⟨q, hq, pow (psiN_E 2 1 q) hx⟩
  | @app f x hf hx_hull _ =>
    have hf_eq : f = psiN 2 1 := by
      simp only [fsN, psiStack, List.mem_singleton] at hf
      exact hf
    subst hf_eq
    have hx_lt_psi0 : x < psiN 2 1 0 := by
      by_contra hge
      push Not at hge
      exact hylt.not_ge (psiN_two_one_mono hge)
    have hx_lt_a : x < a :=
      genHull_lt_psiN_succ_zero_imp_lt (N := 2) (k := 0) (by omega) ha hx_hull hx_lt_psi0
    have hq_lt_a : x + 1 < a := plus ha hx_lt_a (big ha)
    have hx_in_hull : GenHull [baseN 2] (fsN 2 1) (psiN 2 1 (x + 1)) x :=
      GenHull.old (hx_lt_a.trans (ha_lt.trans (psiN_spec 2 1 (x + 1)).1))
    exact ⟨x + 1, hq_lt_a, psiN_lt_of_hull (lt_add_one x) hx_in_hull⟩

/-- Any floor profile `f` satisfying `psiN 2 1 q ≤ f q` for all `q < ΩN 1` has
`psiN 2 1 (psiN 2 1 0) ≤ floorJoin 2 0 p f` at EVERY floor `p : O`. -/
theorem psiN_two_one_self_le_floorJoin (p : O) {f : O → O}
    (hf : ∀ q < ΩN 1, psiN 2 1 q ≤ f q) :
    psiN 2 1 (psiN 2 1 0) ≤ floorJoin 2 0 p f := by
  refine le_floorJoin ⟨(psiN_spec 2 1 (psiN 2 1 0)).2.1, ?_⟩
  intro a ea _ ha_lt z hz hc
  obtain ⟨q, hqa, hzq⟩ := genHull_lt_psiN_two_one_self_imp ea ha_lt hc hz
  exact ⟨q, hqa, hzq.trans_le (hf q (hqa.trans ha_lt))⟩

private theorem nextEps_lt_omegaN_one {p : O} (hp : p < ΩN 1) : nextEps p < ΩN 1 := by
  have hiter : ∀ n : ℕ, (fun x : O => ω ^ x)^[n] (p + 1) < ΩN 1 := by
    intro n
    induction n with
    | zero => exact omegaN_succ_succ hp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact omegaN_succ_pow ih
  have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((1 : ℕ) : Ordinal.{0})) := by
    rw [Cardinal.lift_id, Cardinal.mk_nat]
    exact aleph0_lt_aleph_succ 0
  exact (Ordinal.nfp_le fun n =>
    Ordinal.le_iSup (fun j => (fun x : O => ω ^ x)^[j] (p + 1)) n).trans_lt
    (iSup_lt_omegaN_succ hnat hiter)

/-- **Exact Evaluation of `floorJoin 2 0 p (psiN 2 1)`:**
For every countable floor `p < ΩN 1`, `floorJoin 2 0 p (psiN 2 1) = psiN 2 1 (psiN 2 1 0)`. -/
theorem floorJoin_psiN_two_one_eq {p : O} (hp : p < ΩN 1) :
    floorJoin 2 0 p (psiN 2 1) = psiN 2 1 (psiN 2 1 0) := by
  apply le_antisymm
  · refine csSup_le' fun γ hγ => ?_
    by_contra hlt
    push Not at hlt
    let a : O := nextEps p
    have ea : E a := nextEps_E p
    have pa : p < a := lt_nextEps p
    have ha_lt : a < ΩN 1 := nextEps_lt_omegaN_one hp
    have hmem : psiN 2 1 ∈ fsN 2 0 := psiN_mem_fsN (N := 2) (k := 0) (j := 1) (by omega) (by omega)
    have h0 : GenHull [baseN 2] (fsN 2 0) a 0 := GenHull.old (ep ea)
    have h1 : GenHull [baseN 2] (fsN 2 0) a (psiN 2 1 0) := GenHull.app hmem h0
    have h2 : GenHull [baseN 2] (fsN 2 0) a (psiN 2 1 (psiN 2 1 0)) := GenHull.app hmem h1
    obtain ⟨q, hqa, hqlt⟩ := hγ.2 a ea pa ha_lt (psiN 2 1 (psiN 2 1 0)) hlt h2
    have hq_le : q ≤ psiN 2 1 0 := ((hqa.trans ha_lt).trans (psiN_spec 2 1 0).1).le
    exact hqlt.not_ge (psiN_two_one_mono hq_le)
  · exact psiN_two_one_self_le_floorJoin p fun _ _ => le_rfl

end ExactFloorJoinPsi21

/-! ### Section 4: Family Orbit Reflection `fOrbit_reflectAt_fam`, `diagPsi21Orbit`, and `nextEpsTree` -/

section FamilyOrbitAndExplicitTrees

private def iterFamOrbit (P : Fam (U (sig 1))) (X : Fam (Tree (sig 1))) : ℕ → Fam (Tree (sig 1))
  | 0 => X
  | k + 1 => fun v => ∃ g, P g ∧ ∃ x, X x ∧ v = g^[k + 1] x

private theorem iterFamOrbit_succ_subset (P : Fam (U (sig 1))) (X : Fam (Tree (sig 1))) (k : ℕ) :
    ∀ u, iterFamOrbit P X (k + 1) u → imageG P (iterFamOrbit P X k) u := by
  cases k with
  | zero =>
    rintro _ ⟨g, hg, x, hx, rfl⟩
    exact ⟨g, hg, x, hx, rfl⟩
  | succ k =>
    rintro _ ⟨g, hg, x, hx, rfl⟩
    rw [Function.iterate_succ_apply']
    exact ⟨g, hg, g^[k + 1] x, ⟨g, hg, x, hx, rfl⟩, rfl⟩

/-- **Family-Level Orbit Reflection in `fGroundAt r₀`:**
For ANY operator family `P : Fam (U (sig 1))`, ANY floor `r₀ : O`, and ANY `t : O`,
`(fGroundAt r₀).R 0 t P` yields `MultiStrongKF 2 0 _ r₀ (psiN 2 1 t)` on the orbit family
`{ nodeF u .z .z | u ∈ P }`. -/
theorem fOrbit_reflectAt_fam {r₀ t : O} {P : Fam (U (sig 1))}
    (d : (fGroundAt r₀).R 0 t P) :
    MultiStrongKF 2 0 (by omega) r₀ (psiN 2 1 t) (fun v => ∃ u, P u ∧ v = nodeF u .z .z) := by
  let V : Fam (Tree (sig 1)) := fun v => ∃ u, P u ∧ v = nodeF u .z .z
  rw [multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega) (psiN_spec 2 1 t).2.1 V]
  change psiN 2 1 t ≤ nuF r₀ V
  by_cases hP : ∃ u, P u
  swap
  · have hVempty : V = emptyFam := by
      funext v
      exact propext ⟨fun ⟨u, hu, _⟩ => hP ⟨u, hu⟩, False.elim⟩
    rw [hVempty, nuF_empty_eq]
    exact (psiN_spec 2 1 t).2.1.le
  rcases eq_or_lt_of_le (nuF_le_omegaN r₀ V) with hVeq | hVlt
  · rw [hVeq]
    exact (psiN_spec 2 1 t).2.1.le
  let X : Fam (Tree (sig 1)) := one (.z : Tree (sig 1))
  have hiter_le_V : ∀ k : ℕ, nuF r₀ (iterFamOrbit P X k) ≤ nuF r₀ V := by
    intro k
    cases k with
    | zero =>
      refine nuF_le_of_dom ?_
      rintro _ ⟨g, hg, rfl⟩
      refine ⟨.z, rfl, fun w hw ds c₀ r hr hc₀ u₀ hu₀ => ?_⟩
      have h1 : evalM 0 (evalStage 0 ds c₀ u₀ .z w) < evalM 0 (evalStage 0 ds c₀ u₀ (g .z) w) :=
        d.1 hg (zero_le (a := _)) ds c₀ r w hw hr hc₀ u₀ hu₀
      have h2 : evalM 0 (evalStage 0 ds c₀ u₀ (g .z) w) <
          evalM 0 (evalStage 0 ds c₀ u₀ (g (g .z)) w) :=
        d.1 hg (zero_le (a := _)) ds c₀ r w hw hr hc₀ u₀ hu₀
      have hdy : dy g .z 1 = g (g .z) := rfl
      rw [nodeF, evalStage_lim, evalM_lim_tree]
      exact (h1.trans h2).le.trans
        (hdy ▸ Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy g .z (j + 1)) w)) 0)
    | succ k =>
      refine nuF_le_of_dom ?_
      rintro _ ⟨g, hg, rfl⟩
      refine ⟨g^[k + 1] .z, ⟨g, hg, .z, rfl, rfl⟩, fun w hw ds c₀ r hr hc₀ u₀ hu₀ => ?_⟩
      have hmono_iter : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ →
          evalM 0 (evalStage 0 ds c₀ u₀ (g^[m₁] .z) w) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (g^[m₂] .z) w) := by
        intro m₁ m₂ hm
        induction hm with
        | refl => exact le_rfl
        | @step m _ ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans (d.1 hg (zero_le (a := _)) ds c₀ r w hw hr hc₀ u₀ hu₀).le
      have hk_le : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt (Nat.lt_two_pow_self (n := k + 1))
      have hle_dy : evalM 0 (evalStage 0 ds c₀ u₀ (g^[k + 1] .z) w) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (dy g .z (k + 1)) w) :=
        hmono_iter (k + 1) (2 ^ (k + 1)) hk_le
      rw [nodeF, evalStage_lim, evalM_lim_tree]
      exact hle_dy.trans
        (Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy g .z (j + 1)) w)) k)
  have hiter_lt_om2 : ∀ k : ℕ, nuF r₀ (iterFamOrbit P X k) < ΩN 2 :=
    fun k => (hiter_le_V k).trans_lt hVlt
  have hiter_strict : StrictMono (fun k : ℕ => nuF r₀ (iterFamOrbit P X k)) := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact (d.2.1 (zero_le (a := _)) (hiter_lt_om2 k)).trans_le
      (nuF_antitone r₀ (iterFamOrbit_succ_subset P X k))
  let c : O := ⨆ k : ℕ, nuF r₀ (iterFamOrbit P X k)
  have hc_le_V : c ≤ nuF r₀ V := ciSup_le hiter_le_V
  have hc_lt_om2 : c < ΩN 2 := hc_le_V.trans_lt hVlt
  have hOm1_lt_c : ΩN 1 < c :=
    (omegaN_one_le_nuF r₀ X).trans_lt
      ((hiter_strict Nat.zero_lt_one).trans_le
        (Ordinal.le_iSup (fun k => nuF r₀ (iterFamOrbit P X k)) 1))
  have hcof_c : FCofAt r₀ P c := by
    intro y hy
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hy
    refine ⟨iterFamOrbit P X k, hk.le, ?_⟩
    calc nuF r₀ (imageG P (iterFamOrbit P X k))
        ≤ nuF r₀ (iterFamOrbit P X (k + 1)) := nuF_antitone r₀ (iterFamOrbit_succ_subset P X k)
      _ < nuF r₀ (iterFamOrbit P X (k + 2)) := hiter_strict (Nat.lt_succ_self (k + 1))
      _ ≤ c := Ordinal.le_iSup (fun j => nuF r₀ (iterFamOrbit P X j)) (k + 2)
  have hpos_c : (0 : O) < c := (zero_le (a := ΩN 1)).trans_lt hOm1_lt_c
  have href : GenReflect [baseN 2] (fsN 2 1) c t := d.2.2 hpos_c hc_lt_om2 hcof_c
  exact (genPsi_le (by simpa [baseN] using hOm1_lt_c) href).trans hc_le_V

/-- Explicit branch function mapping an `.ask 0` reply `x : Tree (sig 0)` to the `nodeF` orbit of
`(algsK 1).b (muK 1) (weaken x) (pendingK 1 0)`. -/
def orbitFn : (sig 1).get (newSlot (sig 0)) → Tree (sig 1) :=
  fun x =>
    nodeF ((algsK 1).b (muK 1) (weaken (cast (newSlot_get (sig 0)) x)) (pendingK 1 0)) .z .z

/-- Explicit single-`.ask 0` level-1 tree diagonalizing `psiN 2 1 q` across all `q < ΩN 1`. -/
def diagPsi21Orbit : Tree (sig 1) :=
  .ask (newSlot (sig 0)) orbitFn

/-- **Branch-Level `psiN 2 1 q` Lower Bound for `orbitFn`:**
For every floor `q : O`, `psiN 2 1 q ≤ nuF q (branchFam (one orbitFn) q)`. -/
theorem psiN_two_one_le_nuF_branch_orbitFn (q : O) :
    psiN 2 1 q ≤ nuF q (ConeDownFamilyUnionJoin.branchFam (one orbitFn) q) := by
  have hK : ∀ c, one (muK 1) c → GExt c := by
    rintro _ rfl; exact ConeDownUnrestrictedPsi2.extStage0_muK_one
  have hbody : (fBodiesAt q).R 0 (0 + ω ^ q)
      (pair (algsK 1).b (one (muK 1)) (AtLeastRank q 0 q)) :=
    fBodiesAt_nodes_atLeastRank (r₀ := q) (q' := q) le_rfl (lt_nextEps q) q 0 hK (fBodiesAt_muK_one q)
  have hG : ∀ g, one (pendingK 1 0) g → IncStage 0 g := by
    rintro _ rfl; exact incStage_pendingK 0 0
  have hground : (fGroundAt q).R 0 (bill 0 (0 + ω ^ q))
      (pair (fun g b => b g) (one (pendingK 1 0))
        (pair (algsK 1).b (one (muK 1)) (AtLeastRank q 0 q))) :=
    hbody le_rfl hG (fBaseAt_pendingK_zero q)
  have horb := fOrbit_reflectAt_fam hground
  have hle_nuF : psiN 2 1 (bill 0 (0 + ω ^ q)) ≤
      nuF q (fun v => ∃ u, pair (fun g b => b g) (one (pendingK 1 0))
        (pair (algsK 1).b (one (muK 1)) (AtLeastRank q 0 q)) u ∧ v = nodeF u .z .z) :=
    (multiStrongKF_iff_le_strAtF (N := 2) (k := 0) (by omega)
      (psiN_spec 2 1 (bill 0 (0 + ω ^ q))).2.1 _).mp horb
  have hq_le : q ≤ bill 0 (0 + ω ^ q) := by
    rw [zero_add, bill, zero_add]
    exact (right_le_opow q one_lt_omega0).trans (right_le_opow (ω ^ q) one_lt_omega0)
  refine (psiN_two_one_mono hq_le).trans (hle_nuF.trans (nuF_antitone q ?_))
  rintro v ⟨_, rfl, x₀, hx₀, rfl⟩
  refine ⟨(algsK 1).b (muK 1) (weaken x₀) (pendingK 1 0),
    ⟨pendingK 1 0, rfl, (algsK 1).b (muK 1) (weaken x₀),
      ⟨muK 1, rfl, weaken x₀,
        atLeastRank_mono_ord hx₀ (atLeastRank_of_weaken_zero (q' := q) (d := 0) x₀), rfl⟩, rfl⟩, ?_⟩
  change nodeF ((algsK 1).b (muK 1)
    (weaken (cast (newSlot_get (sig 0)) (cast (newSlot_get (sig 0)).symm x₀))) (pendingK 1 0)) .z .z = _
  rw [cast_cast, cast_eq]

/-- **Unconditional `psiN 2 1 (psiN 2 1 0)` Realization at Every Floor `p : O`:**
The single explicit `.ask 0` tree `diagPsi21Orbit` satisfies
`psiN 2 1 (psiN 2 1 0) ≤ sValAt p diagPsi21Orbit` at EVERY floor `p : O`
(strictly above both `psiN 2 1 0` and `psiN 2 1 (ΩN 1)`). -/
theorem psiN_two_one_self_le_sValAt_diagPsi21Orbit (p : O) :
    psiN 2 1 (psiN 2 1 0) ≤ sValAt p diagPsi21Orbit := by
  have h1 : psiN 2 1 (psiN 2 1 0) ≤
      floorJoin 2 0 p (fun q => nuF q (ConeDownFamilyUnionJoin.branchFam (one orbitFn) q)) :=
    psiN_two_one_self_le_floorJoin p fun q _ => psiN_two_one_le_nuF_branch_orbitFn q
  have h2 : floorJoin 2 0 p (fun q => nuF q (ConeDownFamilyUnionJoin.branchFam (one orbitFn) q)) ≤
      nuF p (ConeDownFamilyUnionJoin.askFam (one orbitFn)) :=
    floorJoin_le_strAtF_askFam (N := 2) (k := 0) (by omega) p (one orbitFn)
  have h3 : nuF p (ConeDownFamilyUnionJoin.askFam (one orbitFn)) ≤ sValAt p diagPsi21Orbit := by
    refine nuF_antitone p ?_
    rintro _ rfl
    exact ⟨orbitFn, rfl, rfl⟩
  exact h1.trans (h2.trans h3)

/-- Strict separation: `psiN 2 1 0 < psiN 2 1 (ΩN 1) < psiN 2 1 (psiN 2 1 0)`. -/
theorem psiN_two_one_zero_lt_omegaN_one_lt_self :
    psiN 2 1 0 < psiN 2 1 (ΩN 1) ∧ psiN 2 1 (ΩN 1) < psiN 2 1 (psiN 2 1 0) := by
  constructor
  · exact psiN_lt_of_hull (omegaN_pos 1)
      (GenHull.old ((zero_le (a := baseN 1)).trans_lt (psiN_spec 2 1 (ΩN 1)).1))
  · exact psiN_lt_of_hull (psiN_spec 2 1 0).1
      (GenHull.old (psiN_spec 2 1 (psiN 2 1 0)).1)

/-- Ask-free epsilon-step operator on level-1 trees: `nextEpsTree T := .lim (fun n => (seedK 1)^[n] T)`. -/
def nextEpsTree (T : Tree (sig 1)) : Tree (sig 1) :=
  .lim fun n => (seedK 1)^[n] T

private theorem sValAt_seedK_ge {p : O} {T : Tree (sig 1)} (hT : sValAt p T < ΩN 2) :
    bill (sValAt p T) (sValAt p T) ≤ sValAt p (seedK 1 T) := by
  have h := nuF_imageG_seedK_ge (r₀ := p) (X := one T) hT
  refine h.trans (nuF_antitone p ?_)
  rintro _ rfl
  exact ⟨seedK 1, rfl, T, rfl, rfl⟩

/-- **`nextEpsTree` Steps `sValAt p` Past `nextEps`:**
For every floor `p : O`, every `T : Tree (sig 1)`, and every `α < ΩN 2`,
if `α ≤ sValAt p T` then `nextEps α ≤ sValAt p (nextEpsTree T)`. -/
theorem nextEps_le_sValAt_nextEpsTree {p α : O} {T : Tree (sig 1)}
    (hα_lt : α < ΩN 2) (hα : α ≤ sValAt p T) :
    nextEps α ≤ sValAt p (nextEpsTree T) := by
  have hlim : ∀ n : ℕ, sValAt p ((seedK 1)^[n + 1] T) ≤ sValAt p (nextEpsTree T) := by
    intro n
    apply sValAt_mono_stageRelAt
    intro x _ ds c r _ _ u _
    change evalM 0 (evalStage 0 ds c u ((seedK 1)^[n + 1] T) x) ≤
      evalM 0 (evalStage 0 ds c u (.lim fun m => (seedK 1)^[m] T) x)
    rw [evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c u ((seedK 1)^[j + 1] T) x)) n
  have hmono_seed : ∀ n : ℕ, sValAt p T ≤ sValAt p ((seedK 1)^[n] T) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases eq_or_lt_of_le (strAt_le_omegaN (N := 2) (k := 0) (by omega) p ((seedK 1)^[n] T))
        with heq | hlt
      · have hle : sValAt p ((seedK 1)^[n] T) ≤ sValAt p (seedK 1 ((seedK 1)^[n] T)) :=
          sValAt_le_of_incStageAtR (incStageAtR_of_incStage (incStage_seedK 0)) (zero_le (a := _))
        exact ih.trans hle
      · exact ih.trans (le_self_add.trans (sValAt_seedK_ge hlt))
  have hiter : ∀ n : ℕ, (fun x : O => ω ^ x)^[n] (α + 1) ≤ sValAt p ((seedK 1)^[n + 1] T) := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply]
      rcases eq_or_lt_of_le (strAt_le_omegaN (N := 2) (k := 0) (by omega) p T) with heq | hlt
      · have h1 : α + 1 < ΩN 2 := plus (omegaN_succ_E 1) hα_lt (big (omegaN_succ_E 1))
        have h2 : sValAt p T ≤ sValAt p (seedK 1 T) :=
          sValAt_le_of_incStageAtR (incStageAtR_of_incStage (incStage_seedK 0)) (zero_le (a := _))
        exact h1.le.trans (heq ▸ h2)
      · have h1 : α + 1 ≤ bill (sValAt p T) (sValAt p T) := by
          rw [bill]
          exact add_le_add hα (zero_add (1 : O) ▸ Order.add_one_le_of_lt (opow_pos (sValAt p T) omega0_pos))
        exact h1.trans (sValAt_seedK_ge hlt)
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases eq_or_lt_of_le
          (strAt_le_omegaN (N := 2) (k := 0) (by omega) p ((seedK 1)^[n + 1] T))
        with heq | hlt
      · have hiter_lt : (fun x : O => ω ^ x)^[n] (α + 1) < ΩN 2 := by
          clear ih heq
          induction n with
          | zero => exact plus (omegaN_succ_E 1) hα_lt (big (omegaN_succ_E 1))
          | succ k ihk =>
            rw [Function.iterate_succ_apply']
            exact pow (omegaN_succ_E 1) ihk
        have h2 : sValAt p ((seedK 1)^[n + 1] T) ≤ sValAt p (seedK 1 ((seedK 1)^[n + 1] T)) :=
          sValAt_le_of_incStageAtR (incStageAtR_of_incStage (incStage_seedK 0)) (zero_le (a := _))
        exact (pow (omegaN_succ_E 1) hiter_lt).le.trans (heq ▸ h2)
      · exact ((opow_le_opow_right omega0_pos ih).trans le_add_self).trans (sValAt_seedK_ge hlt)
  exact Ordinal.nfp_le fun n => (hiter n).trans (hlim n)

/-- Even the ask-free tree `nextEpsTree .z` reaches `nextEps (psiN 2 1 0)` at EVERY floor `p : O`,
breaking the upgraded `[1, nextEps (psiN 2 1 0))` band without any `.ask` node. -/
theorem nextEps_psiN_two_one_zero_le_sValAt (p : O) :
    nextEps (psiN 2 1 0) ≤ sValAt p (nextEpsTree .z) :=
  nextEps_le_sValAt_nextEpsTree (psiN_spec 2 1 0).2.1 (psiN_two_one_zero_le_sValAt_z p)

/-- Explicit tree `nextEpsTree diagPsi21Orbit` reaches `nextEps (psiN 2 1 (psiN 2 1 0))`
at EVERY floor `p : O`. -/
theorem nextEps_psiN_two_one_self_le_sValAt (p : O) :
    nextEps (psiN 2 1 (psiN 2 1 0)) ≤ sValAt p (nextEpsTree diagPsi21Orbit) :=
  nextEps_le_sValAt_nextEpsTree (psiN_spec 2 1 (psiN 2 1 0)).2.1
    (psiN_two_one_self_le_sValAt_diagPsi21Orbit p)

/-- Nonemptiness of `aboveSAt p` at `nextEps (psiN 2 1 (psiN 2 1 0))` at EVERY floor `p : O`. -/
theorem aboveSAt_nextEps_psiN_two_one_self_nonempty (p : O) :
    ∃ T : Tree (sig 1), aboveSAt p (nextEps (psiN 2 1 (psiN 2 1 0))) T :=
  ⟨nextEpsTree diagPsi21Orbit, nextEps_psiN_two_one_self_le_sValAt p⟩

end FamilyOrbitAndExplicitTrees

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Verification & Axiom Audit -/

section R1ChecksAndAxioms

theorem r1_cone_down_psi21_floor_and_orbit_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint (ONote.ofNat 2) = ONote.ofNat 2 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 0) (NONote.ofNat 0) = true ∧
    R1Calculator.intervalCheck (NONote.ofNat 2) (NONote.ofNat 2) = true := by
  decide

end R1ChecksAndAxioms

end LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit

#print axioms LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit.genHull_lt_psiN_succ_zero_imp_lt
#print axioms LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit.multiStrongKF_psiN_succ_zero_all
#print axioms LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit.psiN_two_one_zero_le_sValAt_z
#print axioms LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit.sStartAt_of_nodes_above_lt_nextEps_psiN_zero
#print axioms LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit.fStartAt_of_nodes_above_lt_nextEps_psiN_zero
#print axioms LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit.level_two_of_fNodesAt_above_lt_nextEps_psiN_zero
#print axioms LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit.floorJoin_psiN_two_one_eq
#print axioms LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit.fOrbit_reflectAt_fam
#print axioms LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit.psiN_two_one_self_le_sValAt_diagPsi21Orbit
#print axioms LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit.nextEps_psiN_two_one_zero_le_sValAt
#print axioms LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit.nextEps_psiN_two_one_self_le_sValAt
#print axioms LogicUnity.CrossRepo.ConeDownPsi21FloorAndOrbit.r1_cone_down_psi21_floor_and_orbit_check
