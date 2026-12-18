import LogicUnity.CrossRepo.ConeBuchholzNCardinal
import LogicUnity.CrossRepo.DotConeCompactRankEndpoint
import LogicUnity.CrossRepo.O15Gain2Ceiling

/-!
# CONE (Down Direction): Uniform `N`-Cardinal Collapse Absorption, Base Cases, and `BranchD` Infrastructure

Advances `ROADMAP.md` Active target `CONE` (`DotBuchholzReferenceCompare.calibration_cut_iff`,
downward domination `∀ n, ∃ m, index (level n) < fundamentalGain m`) without touching any repo files:

1. **Enriched `N`-cardinal collapsing hierarchy (`psiD`, `nestD`) & Uniform `N`-level Collapse Absorption**:
   For every `N ≥ 1`, `k < N`, `u ≤ capN N`, and `b < ΩN (k + 1)`:
     `GenReflect (constD N) (fsD N k) b (nestD N (k + 1) (capN N * ((N - k : ℕ) : O) + u)) →`
     `  GenReflect [baseN N] (fsN N k) b u`.
   Consequently:
     `psiN N k (capN N) ≤ nestD N k (capN N * ((N - k + 1 : ℕ) : O))`
   and for every `N ≥ 1`:
     `index (level N) ≤ nestD N 0 (capN N * ((N + 1 : ℕ) : O))`.
   This yields the uniform reduction `cone_down_of_nestD_reflect` from nested reflection at
   `height (fundamentalTree m)` to the full `CONE` Down direction (`∀ n, ∃ m, index (level n) < fundamentalGain m`).
2. **Unconditional Base Cases (`n = 0, 1`)**:
     `index (level 0) < fundamentalGain 0` and `index (level 1) < fundamentalGain 0`.
3. **Uniform Scope-Indexed Dialogue Monotonicity (`Ctx`, `BranchD`)**:
   Monotonicity and extensiveness of `readScoped`, `foldReqI`, `foldReqF`, `foldReqB`, and `height`
   along context-resolved branches `BranchD ρ` at arbitrary depth `Γ`.
-/

namespace LogicUnity.CrossRepo.ConeDownUniformLower

open Ordinal Order
open O6Gain2 (E ep)
open LogicUnity.CrossRepo.DotBuchholzReferenceSource
open LogicUnity.CrossRepo.DotBuchholzReference
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.BOCalibrationEndpoint (fundamentalGain)
open LogicUnity.CrossRepo.DotConeCompactRank (height fundamentalTree fundamentalGain_exact mass mass_normal)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

/-! ### Section 1: Enriched `N`-Cardinal Collapsing Hierarchy (`psiD`) and `nestD` -/

section CollapseAbsorption

/-- Constants for the enriched `N`-cardinal system: `[baseN N, capN N]`. -/
noncomputable def constD (N : ℕ) : List O := [baseN N, capN N]

/-- Downward stack of enriched collapsing operators for an `N`-cardinal system. -/
noncomputable def psiStackD (N : ℕ) : ℕ → List (O → O)
  | 0 => []
  | d + 1 =>
    (fun γ => genPsi (constD N) (psiStackD N d ++ fsN N (N - 1 - d)) γ (baseN (N - 1 - d))) ::
      psiStackD N d

/-- Available operators at level `k` in the enriched `N`-cardinal system. -/
noncomputable def fsD (N k : ℕ) : List (O → O) :=
  psiStackD N (N - 1 - k) ++ fsN N k

/-- Enriched level-`k` collapsing function `psiD N k`, collapsing into `(baseN k, ΩN (k + 1))`. -/
noncomputable def psiD (N k : ℕ) (γ : O) : O :=
  genPsi (constD N) (fsD N k) γ (baseN k)

theorem psiStackD_subset {N d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    ∀ {f : O → O}, f ∈ psiStackD N d₁ → f ∈ psiStackD N d₂ := by
  induction h with
  | refl => exact fun hf => hf
  | step _ ih => exact fun hf => List.mem_cons_of_mem _ (ih hf)

theorem psiD_mem_fsD {N k j : ℕ} (hkj : k < j) (hjN : j < N) :
    psiD N j ∈ fsD N k := by
  have h1 : N - 1 - j + 1 ≤ N - 1 - k := by omega
  have h2 : N - 1 - (N - 1 - j) = j := by omega
  have hmem : psiD N j ∈ psiStackD N (N - 1 - j + 1) := by
    change psiD N j ∈ (fun γ => genPsi (constD N) (psiStackD N (N - 1 - j) ++ fsN N (N - 1 - (N - 1 - j))) γ (baseN (N - 1 - (N - 1 - j)))) :: psiStackD N (N - 1 - j)
    rw [h2]
    exact List.mem_cons_self ..
  exact List.mem_append_left _ (psiStackD_subset h1 hmem)

theorem psiN_mem_fsD {N k j : ℕ} (hkj : k < j) (hjN : j < N) :
    psiN N j ∈ fsD N k :=
  List.mem_append_right _ (psiN_mem_fsN hkj hjN)

theorem psiD_spec (N k : ℕ) (γ : O) :
    baseN k < psiD N k γ ∧ psiD N k γ < ΩN (k + 1) ∧
    GenReflect (constD N) (fsD N k) (psiD N k γ) γ :=
  genPsi_spec k (constD N) (fsD N k) γ (baseN_lt_omegaN_succ k)

theorem psiD_E (N k : ℕ) (γ : O) : E (psiD N k γ) := (psiD_spec N k γ).2.2.e

theorem psiD_lt_of_hull {N k : ℕ} {u t : O} (hut : u < t)
    (hu : GenHull (constD N) (fsD N k) (psiD N k t) u) :
    psiD N k u < psiD N k t :=
  genPsi_lt_of_hull k (constD N) (fsD N k) hut (baseN_lt_omegaN_succ k) hu

/-- Nested application of `psiD N k (psiD N (k + 1) (... (psiD N (N - 1) x)...))`. -/
noncomputable def nestD (N k : ℕ) (x : O) : O :=
  if h : k < N then psiD N k (nestD N (k + 1) x) else x
termination_by N - k

theorem nestD_of_lt {N k : ℕ} (h : k < N) (x : O) :
    nestD N k x = psiD N k (nestD N (k + 1) x) := by
  rw [nestD, dif_pos h]

theorem nestD_of_ge {N k : ℕ} (h : N ≤ k) (x : O) :
    nestD N k x = x := by
  rw [nestD, dif_neg (not_lt.mpr h)]

theorem genHull_natMul_capN {N k : ℕ} {b : O} (hb : (0 : O) < b) :
    ∀ m : ℕ, GenHull (constD N) (fsD N k) b (capN N * (m : O))
  | 0 => by simpa using GenHull.old hb
  | m + 1 => by
    rw [Nat.cast_succ, mul_add_one]
    exact .add (genHull_natMul_capN hb m) (.c (by simp [constD]))

theorem genHull_nestD {N k : ℕ} {b x : O}
    (hx : GenHull (constD N) (fsD N k) b x) :
    ∀ j : ℕ, k < j → GenHull (constD N) (fsD N k) b (nestD N j x) := by
  intro j
  induction hdiff : N - j using Nat.strong_induction_on generalizing j with
  | h m ihm =>
    intro hkj
    by_cases hjN : j < N
    · rw [nestD_of_lt hjN]
      exact .app (psiD_mem_fsD hkj hjN) (ihm (N - (j + 1)) (by omega) (j + 1) rfl (by omega))
    · rw [nestD_of_ge (not_lt.mp hjN)]
      exact hx

theorem nestD_strictMono_of_natMul {N : ℕ} {m : ℕ} {Y : O}
    (hY : capN N * (m : O) < Y) :
    ∀ r : ℕ, nestD N r (capN N * (m : O)) < nestD N r Y := by
  intro r
  induction hdiff : N - r using Nat.strong_induction_on generalizing r with
  | h d ihd =>
    by_cases hrN : r < N
    · rw [nestD_of_lt hrN, nestD_of_lt hrN]
      have hih := ihd (N - (r + 1)) (by omega) (r + 1) rfl
      have hpos : (0 : O) < psiD N r (nestD N (r + 1) Y) := ep (psiD_E N r _)
      have hmul : GenHull (constD N) (fsD N r) (psiD N r (nestD N (r + 1) Y)) (capN N * (m : O)) :=
        genHull_natMul_capN hpos m
      exact psiD_lt_of_hull hih (genHull_nestD hmul (r + 1) (Nat.lt_succ_self r))
    · rw [nestD_of_ge (not_lt.mp hrN), nestD_of_ge (not_lt.mp hrN)]
      exact hY

/-- Every operator in `psiStack N d` is `psiN N r` for some `N - d ≤ r < N`. -/
theorem mem_psiStack_iff {N : ℕ} :
    ∀ {d : ℕ} {f : O → O}, d ≤ N → f ∈ psiStack N d →
      ∃ r, N - d ≤ r ∧ r < N ∧ f = psiN N r := by
  intro d
  induction d with
  | zero => intro _ _ hf; simp [psiStack] at hf
  | succ d ih =>
    intro f hd hf
    rcases List.mem_cons.mp hf with rfl | htail
    · refine ⟨N - 1 - d, by omega, by omega, ?_⟩
      unfold psiN fsN
      have hsub : N - 1 - (N - 1 - d) = d := by omega
      rw [hsub]
    · obtain ⟨r, hr1, hr2, rfl⟩ := ih (by omega) htail
      exact ⟨r, by omega, hr2, rfl⟩

/-- Every operator in `fsN N k` (for `k < N`) is `psiN N r` for some `k < r < N`. -/
theorem mem_fsN_exists {N k : ℕ} (hkN : k < N) {f : O → O} (hf : f ∈ fsN N k) :
    ∃ r, k < r ∧ r < N ∧ f = psiN N r := by
  obtain ⟨r, hr1, hr2, rfl⟩ := mem_psiStack_iff (d := N - 1 - k) (by omega) hf
  exact ⟨r, by omega, hr2, rfl⟩

/-- Every element of `GenHull [baseN N] (fsN N k) b` (with `k < N` and `b < ΩN (k + 1)`)
lies strictly below `capN N`. -/
theorem genHull_N_lt_capN {N k : ℕ} (hN : 1 ≤ N) (hkN : k < N) {b w : O}
    (hb : b < ΩN (k + 1)) (hw : GenHull [baseN N] (fsN N k) b w) :
    w < capN N := by
  have hOmN_eq : ΩN N = baseN N := by
    cases N with
    | zero => omega
    | succ m => rfl
  have hOmN_lt : ΩN N < capN N := hOmN_eq ▸ baseN_lt_capN N
  have hE : E (capN N) := capN_E N
  induction hw with
  | old hx =>
    exact hx.trans (hb.trans ((omegaN_strictMono.monotone (by omega : k + 1 ≤ N)).trans_lt hOmN_lt))
  | c hc =>
    simp only [List.mem_singleton] at hc
    subst hc
    exact baseN_lt_capN N
  | add _ _ ihx ihy =>
    exact E_isPrincipal_add hE ihx ihy
  | exp _ ihx =>
    have hpow := (isNormal_opow one_lt_omega0).strictMono ihx
    simpa [hE] using hpow
  | app hf _ _ =>
    obtain ⟨r, _, hrN, rfl⟩ := mem_fsN_exists hkN hf
    exact (psiN_spec N r _).2.1.trans
      ((omegaN_strictMono.monotone (by omega : r + 1 ≤ N)).trans_lt hOmN_lt)

/-- Inclusion of the plain `N`-cardinal hull into the enriched `N`-cardinal hull. -/
theorem genHull_N_to_D {N k : ℕ} {b w : O}
    (hw : GenHull [baseN N] (fsN N k) b w) :
    GenHull (constD N) (fsD N k) b w := by
  induction hw with
  | old hx => exact .old hx
  | c hc =>
    simp only [List.mem_singleton] at hc
    subst hc
    exact .c (by simp [constD])
  | add _ _ ihx ihy => exact .add ihx ihy
  | exp _ ihx => exact .exp ihx
  | app hf _ ihx => exact .app (List.mem_append_right _ hf) ihx

/-- Monotonicity of `psiN N j` in its ordinal argument. -/
theorem psiN_mono (N j : ℕ) {u v : O} (huv : u ≤ v) :
    psiN N j u ≤ psiN N j v := by
  have hs := psiN_spec N j v
  exact genPsi_le hs.1 (hs.2.2.down huv)

/-- **Uniform `N`-Level Collapse Absorption Theorem**:
For all `N ≥ 1`, `k < N`, `u ≤ capN N`, and `b < ΩN (k + 1)`, enriched reflection at
`nestD N (k + 1) (capN N * (N - k) + u)` absorbs into plain `N`-cardinal reflection at `u`. -/
theorem collapse_absorption {N : ℕ} (hN : 1 ≤ N) :
    ∀ d : ℕ, d < N →
      ∀ {u b : O}, u ≤ capN N → b < ΩN (N - 1 - d + 1) →
        GenReflect (constD N) (fsD N (N - 1 - d)) b
          (nestD N (N - 1 - d + 1) (capN N * ((d + 1 : ℕ) : O) + u)) →
        GenReflect [baseN N] (fsN N (N - 1 - d)) b u := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ihd =>
    intro hdN u
    induction u using WellFoundedLT.induction with
    | ind u ihu =>
      intro b hu hb hR
      let k := N - 1 - d
      have hkN : k < N := by omega
      -- Derived level-j bound from outer strong induction for all k < j < N
      have h_psiN_le : ∀ j, k < j → j < N →
          psiN N j (capN N) ≤ nestD N j (capN N * ((N - j + 1 : ℕ) : O)) := by
        intro j hkj hjN
        let dj := N - 1 - j
        have hdj_lt : dj < d := by omega
        have hdjN : dj < N := by omega
        have hj_eq : N - 1 - dj = j := by omega
        have hdj1 : dj + 1 = N - j := by omega
        have hmul_eq : capN N * ((N - j + 1 : ℕ) : O) =
            capN N * ((dj + 1 : ℕ) : O) + capN N := by
          rw [← hdj1, Nat.cast_succ, mul_add_one]
        let B := nestD N j (capN N * ((N - j + 1 : ℕ) : O))
        have hB_eq : B = psiD N j (nestD N (j + 1) (capN N * ((dj + 1 : ℕ) : O) + capN N)) := by
          dsimp only [B]
          rw [nestD_of_lt hjN, hmul_eq]
        have hBspec := psiD_spec N j (nestD N (j + 1) (capN N * ((dj + 1 : ℕ) : O) + capN N))
        have hBref : GenReflect [baseN N] (fsN N j) B (capN N) := by
          have hcall := ihd dj hdj_lt hdjN (u := capN N) (b := B) le_rfl
            (by rw [hj_eq, hB_eq]; exact hBspec.2.1)
            (by rw [hj_eq, hB_eq]; exact hBspec.2.2)
          rwa [hj_eq] at hcall
        exact genPsi_le (show baseN j < B from hB_eq.symm ▸ hBspec.1) hBref
      rw [GenReflect]
      refine ⟨hR.e, fun v hvu hv x hxb => ?_⟩
      let Xv := capN N * ((d + 1 : ℕ) : O) + v
      let Xu := capN N * ((d + 1 : ℕ) : O) + u
      have hv_lt_cap : v < capN N := hvu.trans_le hu
      have hXv_lt_Xu : Xv < Xu := (add_lt_add_iff_left _).mpr hvu
      -- Helper: for any j with k < j < N, hv lifts into GenHull (constD N) (fsD N j) (nestD N j Xu)
      have h_lift_hull : ∀ j, k < j → j < N →
          ∀ w, GenHull [baseN N] (fsN N k) b w →
            GenHull (constD N) (fsD N j) (nestD N j Xu) w := by
        intro j hkj hjN w hw
        have hbase_j : baseN j = ΩN j := by
          cases j with
          | zero => omega
          | succ m => rfl
        have hBj_spec := psiD_spec N j (nestD N (j + 1) Xu)
        have hBj_eq : nestD N j Xu = psiD N j (nestD N (j + 1) Xu) := nestD_of_lt hjN Xu
        have hOmj_lt_Bj : ΩN j < nestD N j Xu := by
          rw [hBj_eq, ← hbase_j]; exact hBj_spec.1
        induction hw with
        | old hy =>
          have hy_lt : _ < ΩN j :=
            hy.trans (hb.trans_le (omegaN_strictMono.monotone (by omega : k + 1 ≤ j)))
          exact .old (hy_lt.trans hOmj_lt_Bj)
        | c hc =>
          simp only [List.mem_singleton] at hc
          subst hc
          exact .c (by simp [constD])
        | add _ _ ih1 ih2 => exact .add ih1 ih2
        | exp _ ih1 => exact .exp ih1
        | @app _ z hf hw_arg ih_arg =>
          obtain ⟨r, hkr, hrN, rfl⟩ := mem_fsN_exists hkN hf
          rcases lt_trichotomy r j with hrj | rfl | hjr
          · have hlt : psiN N r z < ΩN j :=
              (psiN_spec N r z).2.1.trans_le (omegaN_strictMono.monotone (by omega : r + 1 ≤ j))
            exact .old (hlt.trans hOmj_lt_Bj)
          · have hw_lt : z < capN N := genHull_N_lt_capN hN hkN hb hw_arg
            have h1 : psiN N r z ≤ psiN N r (capN N) := psiN_mono N r hw_lt.le
            have h2 : psiN N r (capN N) ≤ nestD N r (capN N * ((N - r + 1 : ℕ) : O)) :=
              h_psiN_le r hkj hjN
            have hle_mul : capN N * ((N - r + 1 : ℕ) : O) ≤ capN N * ((d + 1 : ℕ) : O) := by
              have hnat : ((N - r + 1 : ℕ) : O) ≤ ((d + 1 : ℕ) : O) := by
                exact_mod_cast (show N - r + 1 ≤ d + 1 by omega)
              exact mul_le_mul_right hnat (capN N)
            have hu_pos : (0 : O) < u := (zero_le : (0 : O) ≤ v).trans_lt hvu
            have hlt_Xu : capN N * ((N - r + 1 : ℕ) : O) < Xu :=
              hle_mul.trans_lt (by simpa only [add_zero] using (add_lt_add_iff_left (capN N * ((d + 1 : ℕ) : O))).mpr hu_pos)
            have h3 : nestD N r (capN N * ((N - r + 1 : ℕ) : O)) < nestD N r Xu :=
              nestD_strictMono_of_natMul hlt_Xu r
            exact .old ((h1.trans h2).trans_lt h3)
          · exact .app (psiN_mem_fsD hjr hrN) ih_arg
      -- Show nestD N j Xv < nestD N j Xu for all j > k by downward induction from N
      have h_nest_lt : ∀ j, k < j → nestD N j Xv < nestD N j Xu := by
        intro j
        induction hdiff : N - j using Nat.strong_induction_on generalizing j with
        | h m ihm =>
          intro hkj
          by_cases hjN : j < N
          · rw [nestD_of_lt hjN, nestD_of_lt hjN]
            have hih := ihm (N - (j + 1)) (by omega) (j + 1) rfl (by omega)
            have hpos : (0 : O) < psiD N j (nestD N (j + 1) Xu) := ep (psiD_E N j _)
            have hmul : GenHull (constD N) (fsD N j) (psiD N j (nestD N (j + 1) Xu))
                (capN N * ((d + 1 : ℕ) : O)) := genHull_natMul_capN hpos (d + 1)
            have hv_hull : GenHull (constD N) (fsD N j) (psiD N j (nestD N (j + 1) Xu)) v := by
              rw [← nestD_of_lt hjN]
              exact h_lift_hull j hkj hjN v hv
            have hXv_hull : GenHull (constD N) (fsD N j) (psiD N j (nestD N (j + 1) Xu)) Xv :=
              .add hmul hv_hull
            exact psiD_lt_of_hull hih (genHull_nestD hXv_hull (j + 1) (Nat.lt_succ_self j))
          · rw [nestD_of_ge (not_lt.mp hjN), nestD_of_ge (not_lt.mp hjN)]
            exact hXv_lt_Xu
      have ht_lt : nestD N (k + 1) Xv < nestD N (k + 1) Xu := h_nest_lt (k + 1) (Nat.lt_succ_self k)
      have hXv_hull_b : GenHull (constD N) (fsD N k) b Xv :=
        .add (genHull_natMul_capN (ep hR.e) (d + 1)) (genHull_N_to_D hv)
      have ht_hull_b : GenHull (constD N) (fsD N k) b (nestD N (k + 1) Xv) :=
        genHull_nestD hXv_hull_b (k + 1) (Nat.lt_succ_self k)
      obtain ⟨c, hxc, hcb, hRc⟩ := hR.sub ht_lt ht_hull_b hxb
      exact ⟨c, hxc, hcb, ihu v hvu hv_lt_cap.le (hcb.trans hb) hRc⟩

/-- Clean level-`k` statement of the uniform collapse absorption theorem. -/
theorem collapse_absorption_level {N k : ℕ} (hN : 1 ≤ N) (hkN : k < N)
    {u b : O} (hu : u ≤ capN N) (hb : b < ΩN (k + 1))
    (hR : GenReflect (constD N) (fsD N k) b
      (nestD N (k + 1) (capN N * ((N - k : ℕ) : O) + u))) :
    GenReflect [baseN N] (fsN N k) b u := by
  let d := N - 1 - k
  have hdN : d < N := by omega
  have hk_eq : N - 1 - d = k := by omega
  have hd1 : d + 1 = N - k := by omega
  have hcall := collapse_absorption hN d hdN (u := u) (b := b) hu
    (by rw [hk_eq]; exact hb)
    (by rw [hk_eq, hd1]; exact hR)
  rwa [hk_eq] at hcall

/-- **Uniform `N`-cardinal absorption bound**:
`psiN N k (capN N) ≤ nestD N k (capN N * (N - k + 1))` for all `1 ≤ N` and `k < N`. -/
theorem psiN_capN_le_nestD {N k : ℕ} (hN : 1 ≤ N) (hkN : k < N) :
    psiN N k (capN N) ≤ nestD N k (capN N * ((N - k + 1 : ℕ) : O)) := by
  have hmul : capN N * ((N - k + 1 : ℕ) : O) = capN N * ((N - k : ℕ) : O) + capN N := by
    rw [Nat.cast_succ, mul_add_one]
  let B := nestD N k (capN N * ((N - k + 1 : ℕ) : O))
  have hB_eq : B = psiD N k (nestD N (k + 1) (capN N * ((N - k : ℕ) : O) + capN N)) := by
    dsimp only [B]; rw [nestD_of_lt hkN, hmul]
  have hs := psiD_spec N k (nestD N (k + 1) (capN N * ((N - k : ℕ) : O) + capN N))
  have hR : GenReflect [baseN N] (fsN N k) B (capN N) :=
    collapse_absorption_level hN hkN le_rfl (by rw [hB_eq]; exact hs.2.1) (by rw [hB_eq]; exact hs.2.2)
  exact genPsi_le (show baseN k < B from hB_eq.symm ▸ hs.1) hR

/-- For every `N ≥ 1`, Carlson's `N`-th Buchholz cut level is bounded by the nested enriched
collapse `nestD N 0 (capN N * (N + 1))`. -/
theorem index_level_le_nestD {N : ℕ} (hN : 1 ≤ N) :
    index (level N) ≤ nestD N 0 (capN N * ((N + 1 : ℕ) : O)) := by
  have h1 := index_level_le_psiN hN
  have h2 := psiN_capN_le_nestD hN hN
  simpa using h1.trans h2

/-- Every closed dialogue tree `Tree []` has countable height `< ω₁ = ΩN 1`. -/
theorem height_lt_omegaN_one (t : Tree []) : height t < ΩN 1 := by
  induction t with
  | z => exact omegaN_pos 1
  | s t ih => exact omegaN_succ_succ ih
  | lim f ih =>
    have hnat : #ℕ < Cardinal.lift.{0, 0} (ℵ_ ((0 + 1 : ℕ) : Ordinal.{0})) := by
      rw [Cardinal.lift_id, Cardinal.mk_nat]
      exact aleph0_lt_aleph_succ 0
    exact iSup_lt_omegaN_succ hnat (fun n => ih (n + 1))
  | ask i _ => exact Fin.elim0 i

/-- `height t ≤ mass (height t)`. -/
theorem height_le_mass_height (t : Tree []) : height t ≤ mass (height t) :=
  mass_normal.strictMono.id_le (height t)

/-- `index (level n) < index (level (n + 1))` for all `n : ℕ`. -/
theorem index_level_strictMono_step (n : ℕ) :
    index (level n) < index (level (n + 1)) := by
  apply (Ordinal.typein_lt_typein CutLt).2
  change TLT [.D (.fin 0) [.D (.fin (n + 1)) []]] [.D (.fin 0) [.D (.fin (n + 2)) []]]
  exact (TLT_cons_cons _ _ _ _).2 (.inl ((PLT_iff _ _ _ _).2 (.inr ⟨rfl,
    (TLT_cons_cons _ _ _ _).2 (.inl ((PLT_iff _ _ _ _).2 (.inl ((OrdIdx.fin_lt_fin (n + 1) (n + 2)).2 (by omega)))))⟩)))

/-- **Uniform `CONE` Down-Direction Reduction**:
If for every `N ≥ 1`, some `fundamentalTree m` has height satisfying enriched reflection
at `nestD N 1 (capN N * (N + 1))`, then `∀ n, ∃ m, index (level n) < fundamentalGain m`. -/
theorem cone_down_of_nestD_reflect
    (href : ∀ N : ℕ, 1 ≤ N → ∃ m : ℕ,
      GenReflect (constD N) (fsD N 0) (height (fundamentalTree m))
        (nestD N 1 (capN N * ((N + 1 : ℕ) : O)))) :
    ∀ n : ℕ, ∃ m : ℕ, index (level n) < fundamentalGain m := by
  intro n
  let N := n + 1
  obtain ⟨m, hm⟩ := href N (Nat.succ_pos n)
  have hmul : capN N * ((N + 1 : ℕ) : O) = capN N * ((N - 0 : ℕ) : O) + capN N := by
    simp only [Nat.sub_zero, Nat.cast_succ, mul_add_one]
  rw [hmul] at hm
  have hR : GenReflect [baseN N] (fsN N 0) (height (fundamentalTree m)) (capN N) :=
    collapse_absorption_level (Nat.succ_pos n) (Nat.succ_pos n) le_rfl
      (height_lt_omegaN_one (fundamentalTree m)) hm
  have hpsi_le : psiN N 0 (capN N) ≤ height (fundamentalTree m) :=
    genPsi_le (ep hR.e) hR
  have hle_gain : index (level N) ≤ fundamentalGain m := by
    rw [fundamentalGain_exact m]
    exact ((index_level_le_psiN (Nat.succ_pos n)).trans hpsi_le).trans (height_le_mass_height _)
  exact ⟨m, (index_level_strictMono_step n).trans_le hle_gain⟩

end CollapseAbsorption

/-! ### Section 2: Unconditional Base Cases (`n = 0, 1`) -/

section BaseCases

/-- Unconditional `CONE` Down domination for `n = 1`:
`index (level 1) ≤ howardThreshold < fundamentalGain 0`. -/
theorem index_level_one_lt_fundamentalGain_zero :
    index (level 1) < fundamentalGain 0 := by
  have h1 := index_level_one_le_howard
  have h2 := O14Gain2.howard
  have h3 := O15Gain2.noPrice (O13Gain2.band 1)
  have h4 : fundamentalGain 0 = BOCutSeries.gain 2 := rfl
  rw [h4]
  exact h1.trans_lt (h2 ▸ h3)

/-- Unconditional `CONE` Down domination for `n = 0`:
`index (level 0) < index (level 1) < fundamentalGain 0`. -/
theorem index_level_zero_lt_fundamentalGain_zero :
    index (level 0) < fundamentalGain 0 :=
  (index_level_strictMono_step 0).trans index_level_one_lt_fundamentalGain_zero

end BaseCases

/-! ### Section 3: Uniform Scope-Indexed Dialogue Monotonicity (`Ctx`, `BranchD`) -/

section DialogueBranch

/-- An environment of concrete replies for every slot in scope `Γ`. -/
abbrev Ctx (Γ : List Type) := ∀ j : Fin Γ.length, Γ.get j

/-- Empty reply context for the closed scope `[]`. -/
def Ctx.empty : Ctx [] := fun j => Fin.elim0 j

/-- Extend a reply context `ρ : Ctx Γ` with a concrete reply `v : Tree Γ` for the newest slot. -/
def Ctx.push {Γ : List Type} (ρ : Ctx Γ) (v : Tree Γ) : Ctx (extend Γ) :=
  fun i =>
    if h : i.val < Γ.length then
      cast (oldSlot_get ⟨i.val, h⟩).symm (ρ ⟨i.val, h⟩)
    else
      cast ((congrArg (extend Γ).get (eq_newSlot_of_not_old i h)).trans (newSlot_get Γ)).symm v

theorem Ctx.push_oldSlot {Γ : List Type} (ρ : Ctx Γ) (v : Tree Γ) (j : Fin Γ.length) :
    ρ.push v (oldSlot j) = cast (oldSlot_get j).symm (ρ j) := by
  simp only [Ctx.push, oldSlot, j.isLt, dif_pos]

theorem Ctx.push_newSlot {Γ : List Type} (ρ : Ctx Γ) (v : Tree Γ) :
    ρ.push v (newSlot Γ) = cast (newSlot_get Γ).symm v := by
  simp only [Ctx.push, newSlot, lt_irrefl]
  rfl

/-- `BranchD ρ a b` holds when `a` appears as a reachable subtree of `b` along `.s`,
positive `.lim (n + 1)` branches, and `.ask` queries resolved by `ρ`. -/
inductive BranchD {Γ : List Type} (ρ : Ctx Γ) : Tree Γ → Tree Γ → Prop
  | refl (t : Tree Γ) : BranchD ρ t t
  | step {a b : Tree Γ} : BranchD ρ a b → BranchD ρ a (.s b)
  | lim {a : Tree Γ} {f : ℕ → Tree Γ} (n : ℕ) : BranchD ρ a (f (n + 1)) → BranchD ρ a (.lim f)
  | ask {a : Tree Γ} {j : Fin Γ.length} {f : Γ.get j → Tree Γ} :
      BranchD ρ a (f (ρ j)) → BranchD ρ a (.ask j f)

theorem BranchD.trans {Γ : List Type} {ρ : Ctx Γ} {a b c : Tree Γ}
    (hab : BranchD ρ a b) (hbc : BranchD ρ b c) : BranchD ρ a c := by
  induction hbc with
  | refl => exact hab
  | step _ ih => exact .step ih
  | lim n _ ih => exact .lim n ih
  | ask _ ih => exact .ask ih

theorem BranchD.height_le {a b : Tree []} (h : BranchD Ctx.empty a b) :
    height a ≤ height b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_self_add)
  | lim n _ ih =>
    rename_i f _
    exact ih.trans (Ordinal.le_iSup (fun k => height (f (k + 1))) n)
  | @ask j _ _ _ => exact Fin.elim0 j

theorem BranchD.height_lt_of_step {a b : Tree []} (h : BranchD Ctx.empty (.s a) b) :
    height a < height b :=
  (lt_add_one (height a)).trans_le (BranchD.height_le h)

/-- Uniform extensiveness of `readScoped` along `BranchD ρ`. -/
theorem BranchD.readScoped_ext {Γ : List Type} (ρ : Ctx Γ)
    (zero : C Γ → C Γ) (hzero : ∀ c u v, BranchD ρ (c u v) (zero c u v))
    (t : Tree (extend Γ)) :
    ∀ (c : C Γ) (u : U Γ) (v : Tree Γ), BranchD ρ (c u v) (readScoped zero c t u v) := by
  induction t with
  | z => intro c u v; exact hzero c u v
  | s t ih =>
    intro c u v
    refine .lim 0 ?_
    change BranchD ρ (c u v) (readScoped zero (readScoped zero c t) t u v)
    exact (ih c u v).trans (ih (readScoped zero c t) u v)
  | lim f ih =>
    intro c u v
    exact .lim 0 (ih 1 c u v)
  | ask i f ih =>
    intro c u v
    simp only [readScoped]
    by_cases hi : i.val < Γ.length
    · have heq : ownerEnv v i = .relay ⟨i.val, hi⟩ (cast (oldSlot_get ⟨i.val, hi⟩).symm) := by
        simp only [ownerEnv, hi, dif_pos]
      rw [heq]
      exact .ask (ih _ c u v)
    · have heq : ownerEnv v i =
          .supplied (cast ((congrArg (extend Γ).get (eq_newSlot_of_not_old i hi)).trans (newSlot_get Γ)).symm v) := by
        simp only [ownerEnv, dif_neg hi]
      rw [heq]
      exact ih _ c u v

/-- Uniform monotonicity of `readScoped` along `BranchD (ρ.push v)`. -/
theorem BranchD.readScoped_mono {Γ : List Type} (ρ : Ctx Γ)
    (zero : C Γ → C Γ) (hzero : ∀ c u v, BranchD ρ (c u v) (zero c u v))
    (c : C Γ) (u : U Γ) (v : Tree Γ)
    {s t : Tree (extend Γ)} (h : BranchD (ρ.push v) s t) :
    BranchD ρ (readScoped zero c s u v) (readScoped zero c t u v) := by
  induction h with
  | refl => exact .refl _
  | step _ ih =>
    rename_i b _
    refine ih.trans (.lim 0 ?_)
    change BranchD ρ (readScoped zero c b u v) (readScoped zero (readScoped zero c b) b u v)
    exact BranchD.readScoped_ext ρ zero hzero b (readScoped zero c b) u v
  | lim n _ ih => exact .lim n ih
  | @ask i f _ ih =>
    simp only [readScoped]
    by_cases hi : i.val < Γ.length
    · obtain ⟨j, rfl⟩ : ∃ j : Fin Γ.length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      rw [ownerEnv_oldSlot]
      refine .ask ?_
      rw [Ctx.push_oldSlot] at ih
      exact ih
    · have heq : ownerEnv v i =
          .supplied (cast ((congrArg (extend Γ).get (eq_newSlot_of_not_old i hi)).trans (newSlot_get Γ)).symm v) := by
        simp only [ownerEnv, dif_neg hi]
      rw [heq]
      have hctx : ρ.push v i =
          cast ((congrArg (extend Γ).get (eq_newSlot_of_not_old i hi)).trans (newSlot_get Γ)).symm v := by
        simp only [Ctx.push, dif_neg hi]
      rwa [← hctx]

/-- Uniform extensiveness of `foldReqI` along `BranchD ρ`. -/
theorem BranchD.foldReqI_ext {Γ : List Type} (ρ : Ctx Γ)
    (r : Fin Γ.length) (H : Γ.get r → Tree Γ → Tree Γ)
    (hH : ∀ d, BranchD ρ d (H (ρ r) d)) (t : Tree Γ) :
    ∀ d : Tree Γ, BranchD ρ d (foldReqI r H d t) := by
  induction t with
  | z => intro d; exact .ask (hH d)
  | s t ih =>
    intro d
    refine .lim 0 ?_
    change BranchD ρ d (foldReqI r H (foldReqI r H d t) t)
    exact (ih d).trans (ih (foldReqI r H d t))
  | lim f ih => intro d; exact .lim 0 (ih 1 d)
  | ask j f ih => intro d; exact .ask (ih (ρ j) d)

/-- Uniform monotonicity of `foldReqI` along `BranchD ρ`. -/
theorem BranchD.foldReqI_mono {Γ : List Type} (ρ : Ctx Γ)
    (r : Fin Γ.length) (H : Γ.get r → Tree Γ → Tree Γ)
    (hH : ∀ d, BranchD ρ d (H (ρ r) d)) (d : Tree Γ)
    {s t : Tree Γ} (h : BranchD ρ s t) :
    BranchD ρ (foldReqI r H d s) (foldReqI r H d t) := by
  induction h with
  | refl => exact .refl _
  | step _ ih =>
    rename_i b _
    refine ih.trans (.lim 0 ?_)
    change BranchD ρ (foldReqI r H d b) (foldReqI r H (foldReqI r H d b) b)
    exact BranchD.foldReqI_ext ρ r H hH b (foldReqI r H d b)
  | lim n _ ih => exact .lim n ih
  | ask _ ih => exact .ask ih

/-- Uniform extensiveness of `foldReqF` along `BranchD ρ`. -/
theorem BranchD.foldReqF_ext {Γ : List Type} (ρ : Ctx Γ)
    (r : Fin Γ.length) (H : Γ.get r → U Γ → U Γ)
    (hH : ∀ u v, BranchD ρ (u v) (H (ρ r) u v)) (t : Tree Γ) :
    ∀ (u : U Γ) (v : Tree Γ), BranchD ρ (u v) (foldReqF r H u t v) := by
  induction t with
  | z => intro u v; exact .ask (hH u v)
  | s t ih =>
    intro u v
    refine .lim 0 ?_
    change BranchD ρ (u v) (foldReqF r H (foldReqF r H u t) t v)
    exact (ih u v).trans (ih (foldReqF r H u t) v)
  | lim f ih => intro u v; exact .lim 0 (ih 1 u v)
  | ask j f ih => intro u v; exact .ask (ih (ρ j) u v)

/-- Uniform monotonicity of `foldReqF` along `BranchD ρ`. -/
theorem BranchD.foldReqF_mono {Γ : List Type} (ρ : Ctx Γ)
    (r : Fin Γ.length) (H : Γ.get r → U Γ → U Γ)
    (hH : ∀ u v, BranchD ρ (u v) (H (ρ r) u v)) (u : U Γ) (v : Tree Γ)
    {s t : Tree Γ} (h : BranchD ρ s t) :
    BranchD ρ (foldReqF r H u s v) (foldReqF r H u t v) := by
  induction h with
  | refl => exact .refl _
  | step _ ih =>
    rename_i b _
    refine ih.trans (.lim 0 ?_)
    change BranchD ρ (foldReqF r H u b v) (foldReqF r H (foldReqF r H u b) b v)
    exact BranchD.foldReqF_ext ρ r H hH b (foldReqF r H u b) v
  | lim n _ ih => exact .lim n ih
  | ask _ ih => exact .ask ih

/-- Uniform extensiveness of `foldReqB` along `BranchD ρ`. -/
theorem BranchD.foldReqB_ext {Γ : List Type} (ρ : Ctx Γ)
    (r : Fin Γ.length) (H : Γ.get r → C Γ → C Γ)
    (hH : ∀ c u v, BranchD ρ (c u v) (H (ρ r) c u v)) (t : Tree Γ) :
    ∀ (c : C Γ) (u : U Γ) (v : Tree Γ), BranchD ρ (c u v) (foldReqB r H c t u v) := by
  induction t with
  | z => intro c u v; exact .ask (hH c u v)
  | s t ih =>
    intro c u v
    refine .lim 0 ?_
    change BranchD ρ (c u v) (foldReqB r H (foldReqB r H c t) t u v)
    exact (ih c u v).trans (ih (foldReqB r H c t) u v)
  | lim f ih => intro c u v; exact .lim 0 (ih 1 c u v)
  | ask j f ih => intro c u v; exact .ask (ih (ρ j) c u v)

/-- Uniform monotonicity of `foldReqB` along `BranchD ρ`. -/
theorem BranchD.foldReqB_mono {Γ : List Type} (ρ : Ctx Γ)
    (r : Fin Γ.length) (H : Γ.get r → C Γ → C Γ)
    (hH : ∀ c u v, BranchD ρ (c u v) (H (ρ r) c u v)) (c : C Γ) (u : U Γ) (v : Tree Γ)
    {s t : Tree Γ} (h : BranchD ρ s t) :
    BranchD ρ (foldReqB r H c s u v) (foldReqB r H c t u v) := by
  induction h with
  | refl => exact .refl _
  | step _ ih =>
    rename_i b _
    refine ih.trans (.lim 0 ?_)
    change BranchD ρ (foldReqB r H c b u v) (foldReqB r H (foldReqB r H c b) b u v)
    exact BranchD.foldReqB_ext ρ r H hH b (foldReqB r H c b) u v
  | lim n _ ih => exact .lim n ih
  | ask _ ih => exact .ask ih

end DialogueBranch

#print axioms collapse_absorption_level
#print axioms psiN_capN_le_nestD
#print axioms index_level_le_nestD
#print axioms cone_down_of_nestD_reflect
#print axioms index_level_zero_lt_fundamentalGain_zero
#print axioms index_level_one_lt_fundamentalGain_zero
#print axioms BranchD.height_le
#print axioms BranchD.readScoped_ext
#print axioms BranchD.readScoped_mono
#print axioms BranchD.foldReqI_ext
#print axioms BranchD.foldReqI_mono
#print axioms BranchD.foldReqF_ext
#print axioms BranchD.foldReqF_mono
#print axioms BranchD.foldReqB_ext
#print axioms BranchD.foldReqB_mono

end LogicUnity.CrossRepo.ConeDownUniformLower
