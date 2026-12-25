import LogicUnity.CrossRepo.GeminiClosureEWallTower
import LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower

/-!
# Transfinite Agreement, Block-Reachability, and Limit-Rigidity Engine for CLOSURE on E

Provides general ordinal-level transfer lemmas on top of `GeminiClosureEWallTower` and
`GeminiClosureEOmegaAddKTower` that work uniformly for arbitrary ordinals `R : Ordinal.{0}`:

1. **`AgreeBelow.mono`** and **`agreeBelow_of_reach`**: For ANY two `ClosedUnderD` limits `A, B`
   and ANY ordinal `R`, `Reach A (A + R)` and `Reach B (B + R)` imply `AgreeBelow A B R`.
2. **`reach_of_blocks_transfinite`**: For ANY two `ClosedUnderD` limits `A, B` and ANY `R > 0`,
   if `Reach A (A + R)` and cofinally many walls `w < B` satisfy `(w + 1) + (A + R) < B`, then
   `Reach B (B + R + 1)` holds unconditionally.
3. **`wall_mul_add_iff`**, **`closedUnderD_mul_omega`**, **`closedUnderD_iSup`**: Generic
   periodicity and `ClosedUnderD` closure under `· * ω` and countable suprema.
4. **`E_pin_prefix_of_limit_eq`** and **`reach_succ_of_limit_eq`**: At any limit ordinal `T`
   where every `E`-row with flat roof `p k = q k = T` is reflexive, pinning any finite prefix
   `< T` and moving `T ↦ T + 1` is a valid `E`-row (in particular `Reach T (T + 1)`).
5. **`E_eq_of_lt_L_add_omega_of_resp`**: Public parameterized rigidity for any coordinate
   `v i < L + (ε₀ · ω + ω)` at any `ClosedUnderD L` given responses keeping `L` at or above `L`.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureTransfiniteEngine

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCoreHardWalls
  (HardWallE reach_refl reach_trans reach_le)
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration (eps0 omegaTower omegaTower_lt_eps0
  omegaTower_strictMono omega_opow_eps0)
open LogicUnity.CrossRepo.JointPinsEps0StageOneClosure (exists_isominimal_below E_of_reach_between)
open LogicUnity.CrossRepo.JointPinsEps0MulOmega
  (eps0_pos eps0_ne_zero lt_eps0_mul_omega_iff eps0_mul_add_lt_iff eps0_mul_nat_add_lt_eps0_mul_omega
   reachSpec_iff reach_lt_eps0_mul_omega_iff reach_eps0_mul_of_le reach_eps0_mul_omega)
open LogicUnity.CrossRepo.RoadELeast
open LogicUnity.CrossRepo.RoadClosureETwoPins
open LogicUnity.CrossRepo.RoadClosureEWalls
open LogicUnity.CrossRepo.GeminiClosureEWallTower
open LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower
  (E_lower_roof agreeBelow_iSup)
open scoped Ordinal

set_option linter.unusedSectionVars false

abbrev O := Ordinal.{0}

/-! ### Section 1: Transfinite `AgreeBelow` and `Reach` from blocks -/

/-- `AgreeBelow A B R` restricts downward to any `R' ≤ R`. -/
theorem agreeBelow_mono {A B R R' : O} (h : AgreeBelow A B R) (hle : R' ≤ R) :
    AgreeBelow A B R' where
  iff_E hsh hpos hlt := h.iff_E hsh hpos (hlt.trans_le hle)
  drop_eq_A hsh _ hj0 hjn hfix huj hvn_gt hvn_lt hE :=
    h.drop_eq_A hsh hj0 hjn hfix huj hvn_gt (hvn_lt.trans_le (add_le_add_right hle A)) hE
  drop_gt_A hsh _ hj0 hjn hfix huj hvn_lt hE p₀ hp₀ :=
    h.drop_gt_A hsh hj0 hjn hfix huj (hvn_lt.trans_le (add_le_add_right hle A)) hE p₀ hp₀
  drop_eq_B hsh _ hj0 hjn hfix huj hvn_gt hvn_lt hE :=
    h.drop_eq_B hsh hj0 hjn hfix huj hvn_gt (hvn_lt.trans_le (add_le_add_right hle B)) hE
  drop_gt_B hsh _ hj0 hjn hfix huj hvn_lt hE p₀ hp₀ :=
    h.drop_gt_B hsh hj0 hjn hfix huj (hvn_lt.trans_le (add_le_add_right hle B)) hE p₀ hp₀

/-- **General Transfinite Agreement Theorem:**
For ANY two `ClosedUnderD` limits `A, B` and ANY ordinal `R`, if `Reach A (A + R)` and
`Reach B (B + R)` both hold, then `AgreeBelow A B R` holds. -/
theorem agreeBelow_of_reach {A B : O} (hA : ClosedUnderD A) (hB : ClosedUnderD B) :
    ∀ R : O, Reach A (A + R) → Reach B (B + R) → AgreeBelow A B R := by
  intro R
  induction R using WellFoundedLT.induction with
  | _ R ih =>
    intro hRA hRB
    rcases le_or_gt R D with hRD | hDR
    · exact agreeBelow_mono (agreeBelow_base hA hB) hRD
    · by_cases hsucc : ∃ R' : O, R' + 1 = R
      · obtain ⟨R', rfl⟩ := hsucc
        have hR'_pos : 0 < R' := by
          by_contra h0
          push Not at h0
          have hR'0 : R' = 0 := le_antisymm h0 zero_le
          subst hR'0
          have h1_le_D : (1 : O) ≤ D := by
            rw [D_eq]
            have h1 : (1 : O) ≤ eps0 * ω := by
              have h01 : (0 : O) < eps0 * ω := by
                have := mul_pos eps0_pos Ordinal.omega0_pos; exact this
              exact Order.one_le_iff_pos.mpr h01
            exact h1.trans (le_self_add.trans (lt_add_one _).le)
          exact hDR.not_ge (by simpa using h1_le_D)
        have hRA' : Reach A (A + R') :=
          Reach.lower hRA le_self_add (add_le_add_right (lt_add_one R').le A)
        have hRB' : Reach B (B + R') :=
          Reach.lower hRB le_self_add (add_le_add_right (lt_add_one R').le B)
        have hAg' : AgreeBelow A B R' := ih R' (lt_add_one R') hRA' hRB'
        exact agreeBelow_succ hA hB hRA' hRB' hR'_pos hAg'
      · refine agreeBelow_iSup fun r hr => ?_
        have hrs_lt : r + 1 < R := by
          rcases (Order.add_one_le_of_lt hr).lt_or_eq with hlt | heq
          · exact hlt
          · exact absurd ⟨r, heq⟩ hsucc
        have hRAr : Reach A (A + (r + 1)) :=
          Reach.lower hRA le_self_add (add_le_add_right hrs_lt.le A)
        have hRBr : Reach B (B + (r + 1)) :=
          Reach.lower hRB le_self_add (add_le_add_right hrs_lt.le B)
        exact ⟨r + 1, hrs_lt, lt_add_one r, ih (r + 1) hrs_lt hRAr hRBr⟩

/-- **General Transfinite Block-Reachability Theorem:**
For ANY two `ClosedUnderD` limits `A, B` and ANY ordinal `R > 0`, if `Reach A (A + R)` and
cofinally many walls `w < B` satisfy `(w + 1) + (A + R) < B`, then `Reach B (B + R + 1)`. -/
theorem reach_of_blocks_transfinite {A B R : O} (hA : ClosedUnderD A) (hB : ClosedUnderD B)
    (hR_pos : 0 < R) (hRA : Reach A (A + R))
    (hBlocks : ∀ z < B, ∃ w : O, z < w + 1 ∧ Wall w ∧ (w + 1) + (A + R) < B) :
    Reach B (B + R + 1) := by
  classical
  have hstep : ∀ r : O, r ≤ R → Reach B (B + r) := by
    intro r
    induction r using WellFoundedLT.induction with
    | _ r ih =>
      intro hrR
      rcases le_or_gt r D with hrD | hDr
      · exact Reach.lower (reach_L_add_D hB) le_self_add (add_le_add_right hrD B)
      · by_cases hsucc : ∃ r' : O, r' + 1 = r
        · obtain ⟨r', rfl⟩ := hsucc
          have hr'_lt : r' < r' + 1 := lt_add_one r'
          have hr'_le : r' ≤ R := hr'_lt.le.trans hrR
          have hr'_pos : 0 < r' := by
            by_contra h0
            push Not at h0
            have hr'0 : r' = 0 := le_antisymm h0 zero_le
            subst hr'0
            have h1_le_D : (1 : O) ≤ D := by
              rw [D_eq]
              have h01 : (0 : O) < eps0 * ω := mul_pos eps0_pos Ordinal.omega0_pos
              exact (Order.one_le_iff_pos.mpr h01).trans (le_self_add.trans (lt_add_one _).le)
            exact hDr.not_ge (by simpa using h1_le_D)
          have hRBr' : Reach B (B + r') := ih r' hr'_lt hr'_le
          have hRAr' : Reach A (A + r') :=
            Reach.lower hRA le_self_add (add_le_add_right hr'_le A)
          have hAg' : AgreeBelow A B r' := agreeBelow_of_reach hA hB r' hRAr' hRBr'
          have hAg_s : AgreeBelow A B (r' + 1) := agreeBelow_succ hA hB hRAr' hRBr' hr'_pos hAg'
          have hBl' : ∀ z < B, ∃ w : O, z < w + 1 ∧ Wall w ∧ (w + 1) + (A + r') < B := by
            intro z hz
            obtain ⟨w, hzw, hW, hlt⟩ := hBlocks z hz
            exact ⟨w, hzw, hW,
              (add_le_add_right (add_le_add_right hr'_le A) (w + 1)).trans_lt hlt⟩
          simpa [add_assoc] using reach_of_blocks hA hB hRAr' hAg_s hBl'
        · have hsh : Shape 0 (fun _ => B) (fun _ => B + r) :=
            ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => le_self_add⟩
          refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
          have hF_bound : ∃ r' < r, ∀ z ∈ F, z < B + r' := by
            by_cases hne : F.Nonempty
            · set M := F.max' hne
              have hM_lt : M < B + r := hlow M (F.max'_mem hne)
              rcases lt_or_ge M B with hMB | hBM
              · exact ⟨D, hDr, fun z hz => (F.le_max' z hz).trans_lt
                  (hMB.trans (lt_add_of_pos_right B D_pos))⟩
              · set d := M - B
                have hd_lt : d < r := by
                  rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hBM]; exact hM_lt
                have hds_lt : d + 1 < r := by
                  rcases (Order.add_one_le_of_lt hd_lt).lt_or_eq with hlt | heq
                  · exact hlt
                  · exact absurd ⟨d, heq⟩ hsucc
                refine ⟨d + 1, hds_lt, fun z hz => ?_⟩
                have hzM : z ≤ B + d := by
                  rw [Ordinal.add_sub_cancel_of_le hBM]; exact F.le_max' z hz
                exact hzM.trans_lt (add_lt_add_right (lt_add_one d) B)
            · exact ⟨D, hDr, fun z hz => absurd ⟨z, hz⟩ hne⟩
          obtain ⟨r', hr'r, hFr'⟩ := hF_bound
          obtain ⟨f, rf⟩ := (ih r' hr'r (hr'r.le.trans hrR)).respond F hFr'
          exact ⟨f, rf.mono, rf.fix,
            fun i hi hy => by
              obtain rfl := Nat.le_zero.mp hi
              exact absurd (hlow _ hy) (lt_irrefl _),
            rf.bound, rf.keep⟩
  have hRB : Reach B (B + R) := hstep R le_rfl
  have hAg : AgreeBelow A B R := agreeBelow_of_reach hA hB R hRA hRB
  have hAg_s : AgreeBelow A B (R + 1) := agreeBelow_succ hA hB hRA hRB hR_pos hAg
  exact reach_of_blocks hA hB hRA hAg_s hBlocks

/-! ### Section 2: Periodicity, `ClosedUnderD` closure, and limit pinning -/

/-- Periodicity of `Wall` above any wall `W`: `Wall ((W + 1) * n + r) ↔ Wall r`. -/
theorem wall_mul_add_iff {W : O} (hW : Wall W) (n : ℕ) (r : O) :
    Wall ((W + 1) * (n : O) + r) ↔ Wall r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    have hmul : (W + 1) * ((n + 1 : ℕ) : O) + r = (W + 1) * (n : O) + ((W + 1) + r) := by
      push_cast; rw [mul_add, mul_one, add_assoc]
    rw [hmul, ih ((W + 1) + r)]
    exact wall_add hW

/-- For any wall `W` with `D ≤ W + 1`, `(W + 1) * ω` is `ClosedUnderD`. -/
theorem closedUnderD_mul_omega {W : O} (hW : Wall W) (hDW : D ≤ W + 1) :
    ClosedUnderD ((W + 1) * ω) := by
  have hpos : 0 < W + 1 := D_pos.trans_le hDW
  refine ⟨mul_pos hpos Ordinal.omega0_pos, fun e he => ?_⟩
  have hex : ∃ n : ℕ, e < (W + 1) * (n : O) := by
    have hdiv : e / (W + 1) < ω := (Ordinal.div_lt hpos.ne').mpr he
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiv
    refine ⟨n + 1, ?_⟩
    have hlt : e < (W + 1) * (e / (W + 1) + 1) := by
      rw [mul_add, mul_one]
      exact (Ordinal.div_add_mod e (W + 1)).symm.trans_lt
        (add_lt_add_right (Ordinal.mod_lt e hpos.ne') _)
    rw [hn] at hlt
    simpa [Nat.cast_add, Nat.cast_one] using hlt
  obtain ⟨n, hn⟩ := hex
  refine ⟨(W + 1) * (n : O) + W, (hn.trans_le le_self_add).le, (wall_mul_add_iff hW n W).mpr hW, ?_⟩
  have h1 : (W + 1) * (n : O) + W + 1 = (W + 1) * ((n + 1 : ℕ) : O) := by
    push_cast; rw [mul_add, mul_one, add_assoc]
  rw [h1]
  have h2 : (W + 1) * ((n + 1 : ℕ) : O) + (W + 1) = (W + 1) * ((n + 2 : ℕ) : O) := by
    have hcast : ((n + 2 : ℕ) : O) = ((n + 1 : ℕ) : O) + 1 := by norm_cast
    rw [hcast, mul_add, mul_one]
  calc (W + 1) * ((n + 1 : ℕ) : O) + D
      ≤ (W + 1) * ((n + 1 : ℕ) : O) + (W + 1) := add_le_add_right hDW _
    _ = (W + 1) * ((n + 2 : ℕ) : O) := h2
    _ < (W + 1) * ω :=
        (Ordinal.isNormal_mul_right hpos).strictMono (Ordinal.natCast_lt_omega0 (n + 2))

/-- A countable supremum of `ClosedUnderD` ordinals is `ClosedUnderD`. -/
theorem closedUnderD_iSup {L : ℕ → O} (hL : ∀ m : ℕ, ClosedUnderD (L m)) :
    ClosedUnderD (⨆ m : ℕ, L m) := by
  refine ⟨(hL 0).pos.trans_le (Ordinal.le_iSup L 0), fun e he => ?_⟩
  rw [Ordinal.lt_iSup_iff] at he
  obtain ⟨m, hm⟩ := he
  obtain ⟨w, hew, hW, hlt⟩ := (hL m).2 e hm
  exact ⟨w, hew, hW, hlt.trans_le (Ordinal.le_iSup L m)⟩

/-- **General Limit Pinning:**
At any limit ordinal `T` (`∀ x < T, ∃ c < T, x < c`) where every `E`-row with flat roof
`p k = q k = T` fixes all `i < k`, pinning any finite prefix `z 0 < ... < z (r - 1) < T` and
moving `T ↦ T + 1` is a valid `E`-row. -/
theorem E_pin_prefix_of_limit_eq {T : O}
    (hlim : ∀ x < T, ∃ c < T, x < c) (hT_pos : 0 < T)
    (heq_T : ∀ {k : ℕ} {p q : ℕ → O}, E k p q → p k = T → q k = T → ∀ i < k, p i = q i)
    {r : ℕ} {z : ℕ → O}
    (hz_mono : ∀ i j, i < j → j < r → z i < z j)
    (hz_lt : ∀ i < r, z i < T) :
    E r (fun i => if i < r then z i else T)
        (fun i => if i < r then z i else T + 1) := by
  classical
  let u : ℕ → O := fun i => if i < r then z i else T
  let v : ℕ → O := fun i => if i < r then z i else T + 1
  have hsh : Shape r u v := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      rcases hj.eq_or_lt with hjr | hjlt
      · have hir : i < r := hjr ▸ hij
        simp only [u, if_pos hir, hjr, lt_irrefl, ↓reduceIte]; exact hz_lt i hir
      · simp only [u, if_pos (hij.trans hjlt), if_pos hjlt]; exact hz_mono i j hij hjlt
    · intro i j hij hj
      rcases hj.eq_or_lt with hjr | hjlt
      · have hir : i < r := hjr ▸ hij
        simp only [v, if_pos hir, hjr, lt_irrefl, ↓reduceIte]; exact (hz_lt i hir).trans (lt_add_one T)
      · simp only [v, if_pos (hij.trans hjlt), if_pos hjlt]; exact hz_mono i j hij hjlt
    · intro i hi
      rcases hi.eq_or_lt with hir | hilt
      · simp only [u, v, hir, lt_irrefl, ↓reduceIte]; exact (lt_add_one T).le
      · simp only [u, v, if_pos hilt]; exact le_rfl
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  simp only [lt_irrefl, ↓reduceIte] at hlow
  have hc_exists : ∃ c < T, ∀ x ∈ F, x < T → x < c := by
    by_cases hne : (F.filter (· < T)).Nonempty
    · set M := (F.filter (· < T)).max' hne
      have hMT : M < T := (Finset.mem_filter.mp ((F.filter (· < T)).max'_mem hne)).2
      obtain ⟨c, hcT, hMc⟩ := hlim M hMT
      exact ⟨c, hcT, fun x hx hxT =>
        ((F.filter (· < T)).le_max' x (Finset.mem_filter.mpr ⟨hx, hxT⟩)).trans_lt hMc⟩
    · exact ⟨0, hT_pos, fun x hx hxT => absurd ⟨x, Finset.mem_filter.mpr ⟨hx, hxT⟩⟩ hne⟩
  obtain ⟨c, hcT, hc_bound⟩ := hc_exists
  let h : O → O := fun x => if x < T then x else c
  have hh_mono : ∀ a ∈ F, ∀ b ∈ F, a < b → h a < h b := fun a ha b hb hab => by
    have ha_le : a ≤ T := Order.le_of_lt_add_one (hlow a ha)
    have hb_le : b ≤ T := Order.le_of_lt_add_one (hlow b hb)
    dsimp only [h]
    split_ifs with hat hbt hbt
    · exact hab
    · exact hc_bound a ha hat
    · exact absurd (hab.trans hbt) hat
    · have ha_eq : a = T := le_antisymm ha_le (not_lt.mp hat)
      have hb_eq : b = T := le_antisymm hb_le (not_lt.mp hbt)
      exact absurd (by rwa [ha_eq, hb_eq] at hab) (lt_irrefl T)
  refine ⟨h, hh_mono, ?_, ?_, ?_, ?_⟩
  · intro x _ hxu
    have hu0 : u 0 ≤ T := by
      dsimp only [u]; split_ifs with h0
      · exact (hz_lt 0 h0).le
      · exact le_rfl
    exact if_pos (hxu.trans_le hu0)
  · intro i hi hmem
    rcases hi.eq_or_lt with hir | hilt
    · simp only [hir, lt_irrefl, ↓reduceIte] at hmem
      exact absurd (hlow (T + 1) hmem) (lt_irrefl (T + 1))
    · simp only [if_pos hilt]
      exact if_pos (hz_lt i hilt)
  · intro x _
    simp only [lt_irrefl, ↓reduceIte]
    dsimp only [h]
    split_ifs with hxt
    · exact hxt
    · exact hcT
  · intro k p q hEpq inF
    have hsh_h : Shape k (h ∘ p) (h ∘ q) := shape_map hh_mono hEpq.shape inF
    have hqk_le : q k ≤ T := Order.le_of_lt_add_one (hlow (q k) (inF k le_rfl).2)
    rcases hqk_le.lt_or_eq with hqk_lt | hqk_eq
    · have hlt_all : ∀ i ≤ k, p i < T ∧ q i < T := fun i hi => by
        have hqi : q i < T := by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hqk_lt
          · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
        exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
      exact hEpq.congr
        (fun i hi => (if_pos (hlt_all i hi).1).symm)
        (fun i hi => (if_pos (hlt_all i hi).2).symm)
    · rcases (hEpq.shape.le k le_rfl).lt_or_eq with hpk_lt | hpk_eq
      · have hpk_lt_c : p k < c := hc_bound (p k) (inF k le_rfl).1 (hqk_eq ▸ hpk_lt)
        have hqi_lt_c : ∀ i < k, q i < c := fun i hi =>
          hc_bound (q i) (inF i hi.le).2 (hqk_eq ▸ hEpq.shape.right i k hi le_rfl)
        let q' : ℕ → O := fun i => if i = k then c else q i
        have hEpq' : E k p q' := E_lower_roof hEpq hpk_lt_c.le (hqk_eq ▸ hcT.le) hqi_lt_c
        exact hEpq'.congr
          (fun i hi => by
            have hpi_lt : p i < T := by
              rcases hi.eq_or_lt with rfl | hlt
              · exact hqk_eq ▸ hpk_lt
              · exact (hEpq.shape.le i hi).trans_lt (hqk_eq ▸ hEpq.shape.right i k hlt le_rfl)
            exact (if_pos hpi_lt).symm)
          (fun i hi => by
            by_cases hik : i = k
            · subst hik; simp [q', h, hqk_eq]
            · have hqi_lt : q i < T := hqk_eq ▸ hEpq.shape.right i k (lt_of_le_of_ne hi hik) le_rfl
              simp [q', h, hik, hqi_lt])
      · have heq_all : ∀ i ≤ k, p i = q i := fun i hi => by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hpk_eq
          · exact heq_T hEpq (hpk_eq.trans hqk_eq) hqk_eq i hlt
        exact (refl_row ⟨hsh_h.left, hsh_h.left, fun _ _ => le_rfl⟩).congr
          (fun _ _ => rfl) (fun i hi => congrArg h (heq_all i hi))

/-- Special case `r = 0`: `Reach T (T + 1)` at any flat-roof-rigid limit ordinal `T > 0`. -/
theorem reach_succ_of_limit_eq {T : O}
    (hlim : ∀ x < T, ∃ c < T, x < c) (hT_pos : 0 < T)
    (heq_T : ∀ {k : ℕ} {p q : ℕ → O}, E k p q → p k = T → q k = T → ∀ i < k, p i = q i) :
    Reach T (T + 1) :=
  (E_pin_prefix_of_limit_eq hlim hT_pos heq_T (r := 0) (z := fun _ => 0)
    (fun _ _ _ hj => by omega) (fun _ hi => by omega)).congr
    (fun _ _ => by simp) (fun _ _ => by simp)

/-! ### Section 3: Public parameterized rigidity below `L + (ε₀ · ω + ω)` -/

private lemma pureR1_zero_right_eq {v : O} (h : R1Calculator.PureR1.R1 0 v) : v = 0 := by
  have h1 := (R1Calculator.PureR1.endpoint_semantic ⟨0, ONote.NF.zero⟩ v).mp
    (by simpa [NONote.repr] using h)
  have hep0 : (R1Calculator.endpointNF ⟨0, ONote.NF.zero⟩).repr = 0 := by
    simp [R1Calculator.endpointNF, R1Calculator.endpoint, NONote.repr]
  rw [hep0] at h1
  exact le_antisymm h1.2 zero_le

private noncomputable def mulL (L : O) (j : ℕ) : O := L + (eps0 * (j : O) - eps0)

private lemma eps0_le_eps0_mul_nat {j : ℕ} (hj : 1 ≤ j) : eps0 ≤ eps0 * (j : O) := by
  simpa using mul_le_mul_right (Nat.cast_le.mpr hj) eps0

private lemma eps0_add_mulL_sub {j : ℕ} (hj : 1 ≤ j) :
    eps0 + (eps0 * (j : O) - eps0) = eps0 * (j : O) :=
  Ordinal.add_sub_cancel_of_le (eps0_le_eps0_mul_nat hj)

private lemma mulL_one (L : O) : mulL L 1 = L := by simp [mulL]
private lemma mulL_ge_L (L : O) (j : ℕ) : L ≤ mulL L j := le_self_add

private lemma mulL_add_eps0 (L : O) {j : ℕ} (hj : 1 ≤ j) : mulL L j + eps0 = mulL L (j + 1) := by
  dsimp only [mulL]; rw [add_assoc]; congr 1
  apply (add_right_inj eps0).mp
  rw [← add_assoc, eps0_add_mulL_sub hj, eps0_add_mulL_sub (by omega : 1 ≤ j + 1)]
  push_cast; rw [mul_add, mul_one]

private lemma mulL_strictMono (L : O) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    mulL L j < mulL L k := by
  dsimp only [mulL]; apply add_lt_add_right
  rw [← add_lt_add_iff_left eps0, eps0_add_mulL_sub hj, eps0_add_mulL_sub (by omega : 1 ≤ k)]
  exact (Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr hjk)

private lemma mulL_le_mulL (L : O) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    mulL L j ≤ mulL L k := by
  rcases hjk.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (mulL_strictMono L hj hlt).le

private lemma mulL_add_lt_L_add_eps0_mul_omega (L : O) {j : ℕ} (hj : 1 ≤ j) {r : O}
    (hr : r < eps0) : mulL L j + r < L + eps0 * ω := by
  dsimp only [mulL]; rw [add_assoc]; apply add_lt_add_right
  rw [← add_lt_add_iff_left eps0, ← add_assoc, eps0_add_mulL_sub hj, eps0_add_eps0_mul_omega]
  exact eps0_mul_nat_add_lt_eps0_mul_omega j hr

private lemma eps0_add_sub_L_mulL_add (L : O) {j : ℕ} (hj : 1 ≤ j) (r : O) :
    eps0 + (mulL L j + r - L) = eps0 * (j : O) + r := by
  dsimp only [mulL]; rw [add_assoc, Ordinal.add_sub_cancel, ← add_assoc, eps0_add_mulL_sub hj]

private lemma lt_L_add_eps0_mul_omega_decomp {L z : O} (hl : L ≤ z) (hz : z < L + eps0 * ω) :
    ∃ q : ℕ, ∃ r : O, 1 ≤ q ∧ r < eps0 ∧ z = mulL L q + r := by
  have hsub_lt : z - L < eps0 * ω := by
    rw [← add_lt_add_iff_left L, Ordinal.add_sub_cancel_of_le hl]; exact hz
  have heps_lt : eps0 + (z - L) < eps0 * ω := by
    calc eps0 + (z - L) < eps0 + eps0 * ω := add_lt_add_right hsub_lt eps0
      _ = eps0 * ω := eps0_add_eps0_mul_omega
  obtain ⟨q, r, hr, heq⟩ := lt_eps0_mul_omega_iff.mp heps_lt
  have hq1 : 1 ≤ q := by
    by_contra! hq0
    have hqz : q = 0 := by omega
    rw [hqz] at heq; simp only [Nat.cast_zero, mul_zero, zero_add] at heq
    exact (le_self_add.trans_eq heq).not_gt hr
  refine ⟨q, r, hq1, hr, ?_⟩
  have hsub_eq : z - L = (eps0 * (q : O) - eps0) + r := by
    apply (add_right_inj eps0).mp; rw [heq, ← add_assoc, eps0_add_mulL_sub hq1]
  rw [← Ordinal.add_sub_cancel_of_le hl, hsub_eq, ← add_assoc]; rfl

private lemma reach_mulL {L : O} (hL : ClosedUnderD L) {j : ℕ} (hj : 1 ≤ j) {v : O}
    (hv_ge : mulL L j ≤ v) (hv_le : v ≤ L + eps0 * ω) : Reach (mulL L j) v := by
  rcases hv_ge.eq_or_lt with rfl | hlt
  · exact reach_refl _
  · have hv_gt_l : L < v := (mulL_ge_L L j).trans_lt hlt
    have hv_sub_pos : 0 < v - L := ord_sub_pos hv_gt_l
    have hv_sub_le : v - L ≤ eps0 * ω := by
      rw [← add_le_add_iff_left L, Ordinal.add_sub_cancel_of_le hv_gt_l.le]; exact hv_le
    have hsh : Shape 0 (fun _ => eps0 * (j : O) - eps0) (fun _ => v - L) :=
      ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => by
        rw [← add_le_add_iff_left L, Ordinal.add_sub_cancel_of_le hv_gt_l.le]; exact hv_ge⟩
    have hE_eps : Reach (eps0 * (j : O)) (eps0 + (v - L)) := by
      rcases hv_le.eq_or_lt with rfl | hv_lt
      · rw [Ordinal.add_sub_cancel, eps0_add_eps0_mul_omega]; exact reach_eps0_mul_omega hj
      · obtain ⟨qv, rv, hqv1, hrv, hv_eq⟩ := lt_L_add_eps0_mul_omega_decomp hv_gt_l.le hv_lt
        rw [hv_eq, eps0_add_sub_L_mulL_add L hqv1]
        have hj_le_qv : j ≤ qv := by
          by_contra! hlt_qv
          have h1 : mulL L qv + rv < mulL L (qv + 1) := by
            rw [← mulL_add_eps0 L hqv1]; exact add_lt_add_right hrv _
          have h2 : mulL L (qv + 1) ≤ mulL L j := mulL_le_mulL L (by omega) hlt_qv
          exact (h1.trans_le h2).not_gt (hv_eq ▸ hlt)
        exact reach_eps0_mul_of_le hj hj_le_qv hrv
    have hE_l := (E_L_iff_eps0 hL hsh hv_sub_pos
      (hv_sub_le.trans (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le))).mpr
      (hE_eps.congr (fun _ _ => (eps0_add_mulL_sub hj).symm) (fun _ _ => rfl))
    exact hE_l.congr (fun _ _ => rfl) (fun _ _ => Ordinal.add_sub_cancel_of_le hv_gt_l.le)

private lemma push_multiples_at_L {L : O} (hL : ClosedUnderD L) {F : Finset O} {f : O → O}
    (hf_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → f z < f w)
    (hf_keep : ∀ a ∈ F, ∀ b ∈ F, Reach a b → Reach (f a) (f b))
    {q₁ : ℕ} (_hq1 : 1 ≤ q₁) {u_target v_target : O}
    (hv_mem : v_target ∈ F) (hv_le : v_target ≤ L + eps0 * ω)
    (huv : u_target < v_target) (hu_ge : mulL L q₁ ≤ u_target)
    (hfu : f v_target = u_target) (hfl : L ≤ f L)
    (hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL L j ∈ F) :
    ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL L j ≤ f (mulL L j) := by
  have hu_lt : u_target < L + eps0 * ω := huv.trans_le hv_le
  have hu_ge_l : L ≤ u_target := (mulL_ge_L L q₁).trans hu_ge
  obtain ⟨qu, ru, hqu1, hru, hu_eq⟩ := lt_L_add_eps0_mul_omega_decomp hu_ge_l hu_lt
  have hq1_le_qu : q₁ ≤ qu := by
    by_contra! hlt_qu
    have h1 : mulL L qu + ru < mulL L (qu + 1) := by
      rw [← mulL_add_eps0 L hqu1]; exact add_lt_add_right hru _
    have h2 : mulL L (qu + 1) ≤ mulL L q₁ := mulL_le_mulL L (by omega) hlt_qu
    exact (h1.trans_le h2).not_ge (hu_eq ▸ hu_ge)
  intro j hj1 hjq
  induction j with
  | zero => omega
  | succ j ihj =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa [mulL_one] using hfl
    · have hprev : mulL L j ≤ f (mulL L j) := ihj hjpos (by omega)
      have hlt_step : f (mulL L j) < f (mulL L (j + 1)) :=
        hf_mono _ (hF_mul j hjpos (by omega)) _ (hF_mul (j + 1) (by omega) hjq)
          (mulL_strictMono L hjpos (Nat.lt_succ_self j))
      by_contra! hlt_next
      have hge_j : mulL L j < f (mulL L (j + 1)) := hprev.trans_lt hlt_step
      set s : O := f (mulL L (j + 1)) - mulL L j
      have hs_eq : f (mulL L (j + 1)) = mulL L j + s := (Ordinal.add_sub_cancel_of_le hge_j.le).symm
      have hs_pos : 0 < s := ord_sub_pos hge_j
      have hs_lt : s < eps0 := by
        rw [← add_lt_add_iff_left (mulL L j), ← hs_eq, mulL_add_eps0 L hjpos]; exact hlt_next
      have hR_mv : Reach (mulL L (j + 1)) v_target :=
        reach_mulL hL (by omega) ((mulL_le_mulL L (by omega) hjq).trans (hu_ge.trans huv.le)) hv_le
      have hRf : Reach (mulL L j + s) (mulL L qu + ru) := by
        rw [← hs_eq, ← hu_eq, ← hfu]
        exact hf_keep _ (hF_mul (j + 1) (by omega) hjq) _ hv_mem hR_mv
      have hsh : Shape 0 (fun _ => (eps0 * (j : O) - eps0) + s)
          (fun _ => (eps0 * (qu : O) - eps0) + ru) :=
        ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => by
          rw [← add_le_add_iff_left L, ← add_assoc, ← add_assoc]; exact reach_le hRf⟩
      have hru_top_pos : 0 < (eps0 * (qu : O) - eps0) + ru := by
        have h1 : mulL L j + s < mulL L qu + ru := by
          have hj_lt_qu : j < qu := by omega
          exact (add_lt_add_right hs_lt (mulL L j)).trans_le
            ((mulL_add_eps0 L hjpos).symm ▸ (mulL_le_mulL L (by omega) hj_lt_qu).trans le_self_add)
        have h2 : L < mulL L qu + ru := (mulL_ge_L L j).trans_lt (hge_j.trans (hs_eq ▸ h1))
        rw [← add_lt_add_iff_left L, add_zero, ← add_assoc]; exact h2
      have hru_top_le : (eps0 * (qu : O) - eps0) + ru ≤ eps0 * ω + 2 := by
        have h1 : mulL L qu + ru < L + eps0 * ω := mulL_add_lt_L_add_eps0_mul_omega L hqu1 hru
        rw [mulL, add_assoc] at h1
        exact ((add_lt_add_iff_left L).mp h1).le.trans
          (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le)
      have hRf_l : E 0 (fun _ => L + ((eps0 * (j : O) - eps0) + s))
          (fun _ => L + ((eps0 * (qu : O) - eps0) + ru)) :=
        hRf.congr (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
          (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
      have hRf_eps : Reach (eps0 * (j : O) + s) (eps0 * (qu : O) + ru) :=
        ((E_L_iff_eps0 hL hsh hru_top_pos hru_top_le).mp hRf_l).congr
          (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hjpos])
          (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hqu1])
      have hspec := (reach_lt_eps0_mul_omega_iff (eps0_mul_nat_add_lt_eps0_mul_omega qu hru)).mp hRf_eps
      rcases (reachSpec_iff hs_lt hru).mp hspec with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hs0⟩
      · omega
      · omega
      · exact hs_pos.ne' hs0

private lemma E_eq_of_L_lt_y_le_L_add_eps0_mul_omega_of_resp {L : O} (hL : ClosedUnderD L)
    {m : ℕ} {u v : ℕ → O} (hE : E m u v)
    (hresp : ∀ F : Finset O, (∀ z ∈ F, z < v m) → L ∈ F →
      ∃ f, Response m u v E E F f ∧ L ≤ f L)
    {i : ℕ} (hi : i < m) (hvi_gt : L < v i) (hvi_le : v i ≤ L + eps0 * ω) :
    u i = v i := by
  classical
  by_contra hne
  have hlt_uv : u i < v i := (hE.shape.le i hi.le).lt_of_ne hne
  have hL_le_ui : L ≤ u i := by
    by_contra! hlt_l
    obtain ⟨w, hwu, hwl, Ww⟩ := hL.walls_cofinal (u i) hlt_l
    exact hne ((Ww.split hE (hwl.trans (hvi_gt.trans (hE.shape.right i m hi le_rfl)))).2 i hi.le hwu)
  have hu_lt_om : u i < L + eps0 * ω := hlt_uv.trans_le hvi_le
  obtain ⟨q₁, r₁, hq1, hr₁, hu_eq⟩ := lt_L_add_eps0_mul_omega_decomp hL_le_ui hu_lt_om
  have hsplit : (∀ x < eps0, mulL L q₁ + x < v i) ∨
      ∃ r₂, r₁ < r₂ ∧ r₂ < eps0 ∧ v i = mulL L q₁ + r₂ := by
    rcases hvi_le.eq_or_lt with hvi_top | hvi_lt
    · exact Or.inl fun x hx => hvi_top.symm ▸ mulL_add_lt_L_add_eps0_mul_omega L hq1 hx
    · obtain ⟨q₂, r₂, hq2, hr₂, hv_eq⟩ := lt_L_add_eps0_mul_omega_decomp hvi_gt.le hvi_lt
      have hq_le : q₁ ≤ q₂ := by
        by_contra! hq_lt
        have h1 : mulL L q₂ + r₂ < mulL L (q₂ + 1) := by
          rw [← mulL_add_eps0 L hq2]; exact add_lt_add_right hr₂ _
        have h2 : mulL L (q₂ + 1) ≤ mulL L q₁ := mulL_le_mulL L (by omega) hq_lt
        exact (h1.trans_le (h2.trans le_self_add)).not_gt (hu_eq ▸ hv_eq ▸ hlt_uv)
      rcases hq_le.eq_or_lt with rfl | hq_lt
      · right; refine ⟨r₂, ?_, hr₂, hv_eq⟩
        rw [hu_eq, hv_eq] at hlt_uv; exact (add_lt_add_iff_left _).mp hlt_uv
      · left; intro x hx
        have h1 : mulL L q₁ + x < mulL L (q₁ + 1) := by
          rw [← mulL_add_eps0 L hq1]; exact add_lt_add_right hx _
        exact h1.trans_le ((mulL_le_mulL L (by omega) hq_lt).trans (hv_eq ▸ le_self_add))
  have hR1_to_E : ∀ {x y : O}, 0 < x → x < eps0 → y < eps0 →
      R1Calculator.PureR1.R1 x y → Reach (mulL L q₁ + x) (mulL L q₁ + y) := by
    intro x y hxpos hx hy hRxy
    have hRxy_E : Reach (eps0 * (q₁ : O) + x) (eps0 * (q₁ : O) + y) := by
      rw [reach_lt_eps0_mul_omega_iff (eps0_mul_nat_add_lt_eps0_mul_omega q₁ hy), reachSpec_iff hx hy]
      exact Or.inr (Or.inl ⟨hq1, rfl, Or.inr hRxy⟩)
    have hsh : Shape 0 (fun _ => (eps0 * (q₁ : O) - eps0) + x) (fun _ => (eps0 * (q₁ : O) - eps0) + y) :=
      ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ =>
        add_le_add_right (R1Calculator.PureR1.R1_le hRxy) _⟩
    have hy_pos : 0 < (eps0 * (q₁ : O) - eps0) + y :=
      (zero_le : (0 : O) ≤ eps0 * (q₁ : O) - eps0).trans_lt
        (by simpa using add_lt_add_right (hxpos.trans_le (R1Calculator.PureR1.R1_le hRxy)) (eps0 * (q₁ : O) - eps0))
    have hy_le : (eps0 * (q₁ : O) - eps0) + y ≤ eps0 * ω + 2 := by
      have h1 : mulL L q₁ + y < L + eps0 * ω := mulL_add_lt_L_add_eps0_mul_omega L hq1 hy
      rw [mulL, add_assoc] at h1
      exact ((add_lt_add_iff_left L).mp h1).le.trans
        (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le)
    have hE_l := (E_L_iff_eps0 hL hsh hy_pos hy_le).mpr
      (hRxy_E.congr (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hq1])
        (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hq1]))
    exact hE_l.congr (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
      (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
  have hE_to_R1 : ∀ {gx gy : O}, 0 < gx → gx < eps0 → gy < eps0 →
      Reach (mulL L q₁ + gx) (mulL L q₁ + gy) → R1Calculator.PureR1.R1 gx gy := by
    intro gx gy hgx_pos hgx hgy hRf
    have hsh : Shape 0 (fun _ => (eps0 * (q₁ : O) - eps0) + gx) (fun _ => (eps0 * (q₁ : O) - eps0) + gy) :=
      ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => by
        rw [← add_le_add_iff_left L, ← add_assoc, ← add_assoc]; exact reach_le hRf⟩
    have hgy_pos : 0 < (eps0 * (q₁ : O) - eps0) + gy := by
      have h1 : L < mulL L q₁ + gx := (mulL_ge_L L q₁).trans_lt (by simpa using add_lt_add_right hgx_pos (mulL L q₁))
      have h2 : L < mulL L q₁ + gy := h1.trans_le (reach_le hRf)
      rw [mulL, add_assoc] at h2; exact (add_lt_add_iff_left L).mp (by simpa using h2)
    have hgy_le : (eps0 * (q₁ : O) - eps0) + gy ≤ eps0 * ω + 2 := by
      have h1 : mulL L q₁ + gy < L + eps0 * ω := mulL_add_lt_L_add_eps0_mul_omega L hq1 hgy
      rw [mulL, add_assoc] at h1
      exact ((add_lt_add_iff_left L).mp h1).le.trans
        (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le)
    have hRf_l : E 0 (fun _ => L + ((eps0 * (q₁ : O) - eps0) + gx))
        (fun _ => L + ((eps0 * (q₁ : O) - eps0) + gy)) :=
      hRf.congr (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
        (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
    have hRf_eps : Reach (eps0 * (q₁ : O) + gx) (eps0 * (q₁ : O) + gy) :=
      ((E_L_iff_eps0 hL hsh hgy_pos hgy_le).mp hRf_l).congr
        (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hq1])
        (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hq1])
    have hspec := (reach_lt_eps0_mul_omega_iff (eps0_mul_nat_add_lt_eps0_mul_omega q₁ hgy)).mp hRf_eps
    rcases (reachSpec_iff hgx hgy).mp hspec with ⟨_, _, _⟩ | ⟨_, _, hgx0 | hR⟩ | ⟨_, _, _⟩
    · omega
    · exact absurd hgx0 hgx_pos.ne'
    · exact hR
    · omega
  rcases hsplit with hall_lt | ⟨r₂, hr_lt, hr₂, hv_eq⟩
  · have hr1s_lt : r₁ + 1 < eps0 := by
      rw [← omega_opow_eps0]
      exact Ordinal.isPrincipal_add_omega0_opow eps0 (by simpa [omega_opow_eps0] using hr₁)
        (by have h1 : (1 : O) < omegaTower 1 := by simp [omegaTower]
            simpa [omega_opow_eps0] using h1.trans (omegaTower_lt_eps0 1))
    obtain ⟨n, hn⟩ : ∃ n : ℕ, r₁ + 1 < omegaTower n := by
      by_contra! hall; exact not_le_of_gt hr1s_lt (Ordinal.iSup_le hall)
    let c : O := omegaTower (n + 1)
    have hc_lt : c < eps0 := omegaTower_lt_eps0 (n + 1)
    have hr1s_c : r₁ + 1 < c := hn.trans (omegaTower_strictMono (Nat.lt_succ_self n))
    have hend : ∀ s ≤ r₁ + 1, ∀ rn : NONote, rn.repr = s → (R1Calculator.endpointNF rn).repr < c := by
      intro s hs rn hrn
      have hs_lt : rn.repr < ω ^ omegaTower n := by
        rw [hrn]; exact (hs.trans_lt hn).trans (omegaTower_strictMono (Nat.lt_succ_self n))
      change (R1Calculator.endpoint rn.val).repr < ω ^ omegaTower n
      exact R1Calculator.endpoint_lt_principal_bound rn.2 hs_lt
    obtain ⟨U, hUc, hr1sU, hU⟩ := exists_isominimal_below hr1s_c hc_lt hend
    let Mset : Finset O := (Finset.Icc 1 q₁).image (mulL L)
    let F : Finset O := insert (v i) (Mset ∪ U.image (fun x => mulL L q₁ + x))
    have hlowF : ∀ p ∈ F, p < v m := by
      intro p hp
      have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hvi_lt
      · rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
          have hle : mulL L j ≤ u i :=
            (mulL_le_mulL L (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).trans (hu_eq ▸ le_self_add)
          exact (hle.trans_lt hlt_uv).trans hvi_lt
        · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
          exact (hall_lt x ((hUc x hx).trans hc_lt)).trans hvi_lt
    have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL L j ∈ F := fun j hj1 hjq =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩))
    have hlF : L ∈ F := mulL_one L ▸ hF_mul 1 le_rfl hq1
    obtain ⟨f, rf, hfl⟩ := hresp F hlowF hlF
    have hviF : v i ∈ F := Finset.mem_insert_self _ _
    have hF_U : ∀ x ∈ U, mulL L q₁ + x ∈ F := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
    have hf_q1 : mulL L q₁ ≤ f (mulL L q₁) :=
      push_multiples_at_L hL rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1 hviF hvi_le hlt_uv (hu_eq ▸ le_self_add) hf_vi hfl hF_mul q₁ hq1 le_rfl
    have hf_U_range : ∀ x ∈ U, mulL L q₁ ≤ f (mulL L q₁ + x) ∧ f (mulL L q₁ + x) < mulL L q₁ + r₁ := by
      intro x hx
      have hge : mulL L q₁ ≤ f (mulL L q₁ + x) := by
        rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
        · simpa [← h0] using hf_q1
        · exact hf_q1.trans (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_U x hx)
            (by simpa using add_lt_add_right hpos (mulL L q₁))).le
      have hlt : f (mulL L q₁ + x) < mulL L q₁ + r₁ := by
        rw [← hu_eq, ← hf_vi]; exact rf.mono _ (hF_U x hx) _ hviF (hall_lt x ((hUc x hx).trans hc_lt))
      exact ⟨hge, hlt⟩
    let g : O → O := fun x => f (mulL L q₁ + x) - mulL L q₁
    have hg_add : ∀ x ∈ U, mulL L q₁ + g x = f (mulL L q₁ + x) := fun x hx =>
      Ordinal.add_sub_cancel_of_le (hf_U_range x hx).1
    have hg_lt_r1 : ∀ x ∈ U, g x < r₁ := fun x hx => by
      have h := (hf_U_range x hx).2; rw [← hg_add x hx] at h; exact (add_lt_add_iff_left _).mp h
    have hg_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → g x < g y := fun x hx y hy hxy => by
      rw [← add_lt_add_iff_left (mulL L q₁), hg_add x hx, hg_add y hy]
      exact rf.mono _ (hF_U x hx) _ (hF_U y hy) (add_lt_add_right hxy _)
    have hg_keep : ∀ x ∈ U, ∀ y ∈ U,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
      intro x hx y hy hRxy
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
      · have hy0 : y = 0 := pureR1_zero_right_eq (hx0 ▸ hRxy)
        rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
      · have hRf : Reach (mulL L q₁ + g x) (mulL L q₁ + g y) := by
          rw [hg_add x hx, hg_add y hy]
          exact rf.keep 0 (fun _ => mulL L q₁ + x) (fun _ => mulL L q₁ + y)
            (hR1_to_E hxpos ((hUc x hx).trans hc_lt) ((hUc y hy).trans hc_lt) hRxy)
            (fun _ _ => ⟨hF_U x hx, hF_U y hy⟩)
        have hgx_pos : 0 < g x := by
          have h1 : mulL L q₁ < mulL L q₁ + g x := by
            rw [hg_add x hx]
            exact hf_q1.trans_lt (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_U x hx)
              (by simpa using add_lt_add_right hxpos (mulL L q₁)))
          exact (add_lt_add_iff_left (mulL L q₁)).mp (by simpa using h1)
        exact hE_to_R1 hgx_pos ((hg_lt_r1 x hx).trans hr₁) ((hg_lt_r1 y hy).trans hr₁) hRf
    exact not_lt_of_ge (hU g hg_mono hg_keep) ((hg_lt_r1 (r₁ + 1) hr1sU).trans (lt_add_one r₁))
  · obtain ⟨G, hGle, hr2G, hG⟩ := JointPinsEps0StageOneClosure.not_eq_of_R1_preserving hr_lt hr₂
    let Mset : Finset O := (Finset.Icc 1 q₁).image (mulL L)
    let F : Finset O := Mset ∪ G.image (fun x => mulL L q₁ + x)
    have hlowF : ∀ p ∈ F, p < v m := by
      intro p hp
      have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
        have hle : mulL L j ≤ v i :=
          (mulL_le_mulL L (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).trans (hv_eq ▸ le_self_add)
        exact hle.trans_lt hvi_lt
      · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        exact (hv_eq ▸ add_le_add_right (hGle x hx) (mulL L q₁)).trans_lt hvi_lt
    have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL L j ∈ F := fun j hj1 hjq =>
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩)
    have hlF : L ∈ F := mulL_one L ▸ hF_mul 1 le_rfl hq1
    obtain ⟨f, rf, hfl⟩ := hresp F hlowF hlF
    have hF_G : ∀ x ∈ G, mulL L q₁ + x ∈ F := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hviF : v i ∈ F := hv_eq ▸ hF_G r₂ hr2G
    have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
    have hf_q1 : mulL L q₁ ≤ f (mulL L q₁) :=
      push_multiples_at_L hL rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1 hviF hvi_le hlt_uv (hu_eq ▸ le_self_add) hf_vi hfl hF_mul q₁ hq1 le_rfl
    have hf_G_range : ∀ x ∈ G, mulL L q₁ ≤ f (mulL L q₁ + x) ∧ f (mulL L q₁ + x) ≤ mulL L q₁ + r₁ := by
      intro x hx
      have hge : mulL L q₁ ≤ f (mulL L q₁ + x) := by
        rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
        · simpa [← h0] using hf_q1
        · exact hf_q1.trans (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_G x hx)
            (by simpa using add_lt_add_right hpos (mulL L q₁))).le
      have hle : f (mulL L q₁ + x) ≤ mulL L q₁ + r₁ := by
        rw [← hu_eq, ← hf_vi]
        rcases (hGle x hx).eq_or_lt with rfl | hlt
        · rw [hv_eq]
        · exact (rf.mono _ (hF_G x hx) _ hviF (hv_eq ▸ add_lt_add_right hlt (mulL L q₁))).le
      exact ⟨hge, hle⟩
    let g : O → O := fun x => f (mulL L q₁ + x) - mulL L q₁
    have hg_add : ∀ x ∈ G, mulL L q₁ + g x = f (mulL L q₁ + x) := fun x hx =>
      Ordinal.add_sub_cancel_of_le (hf_G_range x hx).1
    have hg_le_r1 : ∀ x ∈ G, g x ≤ r₁ := fun x hx => by
      have h := (hf_G_range x hx).2; rw [← hg_add x hx] at h; exact (add_le_add_iff_left _).mp h
    have hg_mono : ∀ x ∈ G, ∀ y ∈ G, x < y → g x < g y := fun x hx y hy hxy => by
      rw [← add_lt_add_iff_left (mulL L q₁), hg_add x hx, hg_add y hy]
      exact rf.mono _ (hF_G x hx) _ (hF_G y hy) (add_lt_add_right hxy _)
    have hg_keep : ∀ x ∈ G, ∀ y ∈ G,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
      intro x hx y hy hRxy
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
      · have hy0 : y = 0 := pureR1_zero_right_eq (hx0 ▸ hRxy)
        rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
      · have hRf : Reach (mulL L q₁ + g x) (mulL L q₁ + g y) := by
          rw [hg_add x hx, hg_add y hy]
          exact rf.keep 0 (fun _ => mulL L q₁ + x) (fun _ => mulL L q₁ + y)
            (hR1_to_E hxpos ((hGle x hx).trans_lt hr₂) ((hGle y hy).trans_lt hr₂) hRxy)
            (fun _ _ => ⟨hF_G x hx, hF_G y hy⟩)
        have hgx_pos : 0 < g x := by
          have h1 : mulL L q₁ < mulL L q₁ + g x := by
            rw [hg_add x hx]
            exact hf_q1.trans_lt (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_G x hx)
              (by simpa using add_lt_add_right hxpos (mulL L q₁)))
          exact (add_lt_add_iff_left (mulL L q₁)).mp (by simpa using h1)
        exact hE_to_R1 hgx_pos ((hg_le_r1 x hx).trans_lt hr₁) ((hg_le_r1 y hy).trans_lt hr₁) hRf
    have hgr2 : g r₂ = r₁ := by
      apply (add_right_inj (mulL L q₁)).mp
      rw [hg_add r₂ hr2G, ← hv_eq, hf_vi, hu_eq]
    exact hG g hg_mono hg_keep hgr2

/-- Public parameterized rigidity for any coordinate `v i < L + (ε₀ · ω + ω)` at any
`ClosedUnderD L` given a roof `v m ≥ L + (ε₀ · ω + ω)` and responses keeping `L` at or above `L`. -/
theorem E_eq_of_lt_L_add_omega_of_resp {L : O} (hL : ClosedUnderD L)
    {m : ℕ} {u v : ℕ → O} (hE : E m u v)
    (htop : L + (eps0 * ω + ω) ≤ v m)
    (hresp : ∀ F : Finset O, (∀ z ∈ F, z < v m) → L ∈ F →
      ∃ f, Response m u v E E F f ∧ L ≤ f L)
    {i : ℕ} (hi : i < m) (hvi : v i < L + (eps0 * ω + ω)) :
    u i = v i := by
  classical
  have hdelta_lt_top : ∀ t : ℕ, L + delta t < v m := fun t => by
    refine lt_of_lt_of_le ?_ htop
    apply add_lt_add_right
    unfold delta
    rw [add_assoc]
    apply add_lt_add_right
    have : (2 : O) + (t : O) = ((t + 2 : ℕ) : O) := by norm_cast; omega
    rw [this]
    exact Ordinal.natCast_lt_omega0 (t + 2)
  rcases lt_trichotomy (v i) L with hlt_l | heq_l | hgt_l
  · obtain ⟨w, hwy, hwl, Ww⟩ := hL.walls_cofinal (v i) hlt_l
    exact Ww.still m u v hE ((hwl.trans (lt_add_of_pos_right L (delta_pos 0))).trans (hdelta_lt_top 0)) i hi hwy
  · by_contra hne
    have hxi_lt : u i < L := heq_l ▸ (hE.shape.le i hi.le).lt_of_ne hne
    obtain ⟨w, hwx, hwl, Ww⟩ := hL.walls_cofinal (u i) hxi_lt
    exact hne ((Ww.split hE ((hwl.trans (lt_add_of_pos_right L (delta_pos 0))).trans (hdelta_lt_top 0))).2 i hi.le hwx)
  · rcases le_or_gt (v i) (L + eps0 * ω) with hle_om | hgt_om
    · exact E_eq_of_L_lt_y_le_L_add_eps0_mul_omega_of_resp hL hE hresp hi hgt_l hle_om
    · let p0 : O := L
      let p1 : O := L + eps0 * ω
      let p2 : O := L + (eps0 * ω + 1)
      let p3 : O := L + (eps0 * ω + 2)
      have h01 : p0 < p1 := by simpa [p0, p1] using add_lt_add_right eps0_mul_omega_pos L
      have h12 : p1 < p2 := add_lt_add_right (lt_add_one _) L
      have h23 : p2 < p3 := add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) L
      have hp3_lt_top : p3 < v m := by simpa [p3, delta_zero] using hdelta_lt_top 0
      have hp2_le : p2 ≤ v i := by
        have : p1 + 1 ≤ v i := Order.add_one_le_of_lt hgt_om
        simpa [p1, p2, add_assoc] using this
      rcases hp2_le.eq_or_lt with hp2_eq | hp2_lt
      · by_contra hne
        have hui_le : u i ≤ p1 := by
          have : u i < p1 + 1 := by
            have hlt := (hE.shape.le i hi.le).lt_of_ne hne
            rwa [← hp2_eq, show p2 = p1 + 1 by simp [p1, p2, add_assoc]] at hlt
          exact Order.le_of_lt_add_one this
        let F : Finset O := {p0, p1, p2, p3}
        have hlowF : ∀ z ∈ F, z < v m := fun z hz => by
          simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact (h01.trans (h12.trans h23)).trans hp3_lt_top
          · exact (h12.trans h23).trans hp3_lt_top
          · exact h23.trans hp3_lt_top
          · exact hp3_lt_top
        obtain ⟨f, rf, hfl⟩ := hresp F hlowF (by simp [F, p0])
        have hp0F : p0 ∈ F := by simp [F]
        have hp1F : p1 ∈ F := by simp [F]
        have hp2F : p2 ∈ F := by simp [F]
        have hp3F : p3 ∈ F := by simp [F]
        have hf_p2 : f p2 = u i := by rw [hp2_eq]; exact rf.pin i hi.le (hp2_eq ▸ hp2F)
        have hS_f : E 1 (fun s => if s = 0 then f p1 else f p2)
            (fun s => if s = 0 then f p2 else f p3) :=
          (rf.keep 1 (fun s => if s = 0 then p1 else p2) (fun s => if s = 0 then p2 else p3)
            (shiftRow_L hL) (fun s hs => by
              rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
              · exact ⟨hp1F, hp2F⟩
              · exact ⟨hp2F, hp3F⟩)).congr
            (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
            (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
        have hl_lt_fp1 : L < f p1 := hfl.trans_lt (rf.mono _ hp0F _ hp1F h01)
        have hl_lt_fp2 : L < f p2 := hl_lt_fp1.trans (rf.mono _ hp1F _ hp2F h12)
        have hresp_S : ∀ G : Finset O, (∀ z ∈ G, z < f p3) → L ∈ G →
            ∃ g, Response 1 (fun s => if s = 0 then f p1 else f p2)
              (fun s => if s = 0 then f p2 else f p3) E E G g ∧ L ≤ g L := by
          intro G hlowG hlG
          obtain ⟨g, rg⟩ := hS_f.respond G (by simpa using hlowG)
          exact ⟨g, rg, (rg.fix L hlG (by simpa using hl_lt_fp1)).symm.le⟩
        have heq_f := E_eq_of_L_lt_y_le_L_add_eps0_mul_omega_of_resp hL hS_f hresp_S (by omega : 0 < 1)
          (by simpa using hl_lt_fp2) (by simpa [hf_p2] using hui_le)
        simp only [↓reduceIte] at heq_f; exact (rf.mono _ hp1F _ hp2F h12).ne heq_f
      · have hp3_le : p3 ≤ v i := by
          have : p2 + 1 ≤ v i := Order.add_one_le_of_lt hp2_lt
          simpa [p2, p3, add_assoc, add_two_eq] using this
        have hvi_sub : v i - (L + eps0 * ω) < ω := by
          rw [← add_lt_add_iff_left (L + eps0 * ω), Ordinal.add_sub_cancel_of_le hgt_om.le, add_assoc]
          exact hvi
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hvi_sub
        have hn2 : 2 ≤ n := by
          by_contra! hlt2
          have h1 : v i < p3 := by
            rw [← Ordinal.add_sub_cancel_of_le hgt_om.le, hn]
            dsimp only [p3]; rw [← add_assoc]
            exact add_lt_add_right (by norm_cast) (L + eps0 * ω)
          exact h1.not_ge hp3_le
        set j : ℕ := n - 2
        have hvi_eq : v i = L + delta j := by
          rw [← Ordinal.add_sub_cancel_of_le hgt_om.le, hn]
          unfold delta; rw [add_assoc (eps0 * ω) 2 (j : O), ← add_assoc]
          congr 1; norm_cast; omega
        let Dset : Finset O := (Finset.range (j + 1)).image (fun t => L + delta t)
        let F : Finset O := insert p0 (insert p1 (insert p2 Dset))
        have hlowF : ∀ z ∈ F, z < v m := fun z hz => by
          simp only [F, Finset.mem_insert] at hz
          rcases hz with rfl | rfl | rfl | hz
          · exact (h01.trans (h12.trans h23)).trans hp3_lt_top
          · exact (h12.trans h23).trans hp3_lt_top
          · exact h23.trans hp3_lt_top
          · rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
            exact hdelta_lt_top t
        have hp0F : p0 ∈ F := by simp [F]
        have hp1F : p1 ∈ F := by simp [F]
        have hp2F : p2 ∈ F := by simp [F]
        have hF_del : ∀ t ≤ j, L + delta t ∈ F := fun t ht =>
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)))
        have hp3F : p3 ∈ F := by simpa [p3, delta_zero] using hF_del 0 (Nat.zero_le j)
        obtain ⟨f, rf, hfl⟩ := hresp F hlowF hp0F
        have hS_f : E 1 (fun s => if s = 0 then f p1 else f p2)
            (fun s => if s = 0 then f p2 else f p3) :=
          (rf.keep 1 (fun s => if s = 0 then p1 else p2) (fun s => if s = 0 then p2 else p3)
            (shiftRow_L hL) (fun s hs => by
              rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
              · exact ⟨hp1F, hp2F⟩
              · exact ⟨hp2F, hp3F⟩)).congr
            (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
            (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
        have hL_le_fp1 : L ≤ f p1 := hfl.trans (rf.mono _ hp0F _ hp1F h01).le
        have hge_p3 : L + delta 0 ≤ f (L + delta 0) := by
          have := shiftRow_ge_above_L hL hS_f (by simpa using hL_le_fp1) (by simp)
          simpa [p3, delta_zero] using this
        have hstep : ∀ t ≤ j, L + delta t ≤ f (L + delta t) := by
          intro t ht
          induction t with
          | zero => exact hge_p3
          | succ t iht =>
            have hprev := iht (by omega)
            have hlt_f := rf.mono _ (hF_del t (by omega)) _ (hF_del (t + 1) ht)
              (add_lt_add_right (delta_strictMono (Nat.lt_succ_self t)) L)
            have : (L + delta t) + 1 ≤ f (L + delta (t + 1)) :=
              Order.add_one_le_of_lt (hprev.trans_lt hlt_f)
            simpa [delta_succ, add_assoc] using this
        have hge_vi : v i ≤ u i := by
          have h1 := hstep j le_rfl
          rw [← hvi_eq] at h1
          have hpin : f (v i) = u i := rf.pin i hi.le (hvi_eq ▸ hF_del j le_rfl)
          rwa [hpin] at h1
        exact le_antisymm (hE.shape.le i hi.le) hge_vi

#print axioms agreeBelow_of_reach
#print axioms reach_of_blocks_transfinite
#print axioms wall_mul_add_iff
#print axioms closedUnderD_mul_omega
#print axioms closedUnderD_iSup
#print axioms E_pin_prefix_of_limit_eq
#print axioms reach_succ_of_limit_eq
#print axioms E_eq_of_lt_L_add_omega_of_resp

end LogicUnity.CrossRepo.JointPinsClosureTransfiniteEngine
