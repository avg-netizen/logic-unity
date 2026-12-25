import LogicUnity.CrossRepo.GeminiClosureEWallTower

/-!
# CLOSURE on E: Exact Wall Tower at `ε₀ · ω^(ω + k)` for All `k : ℕ` and Extension to `ε₀ · ω^(ω · 2)`

Advances Rows 5 & 26 of `BLOCKED-OPUS56.md` (`CLOSURE on E`, `S_E = C_E`) unconditionally in ZFC
directly against `GeminiClosureEWallTower` (in the repo), extending the wall-tower classification
past `ε₀ · ω^ω` (`GeminiClosureEOmegaPowOmega`) through every `ε₀ · ω^(ω + k)` (`k : ℕ`) and
through the next limit of walls `ε₀ · ω^(ω · 2)`:

1. **Base level `L_ω = ε₀ · ω^ω` and general `PumpTuple` machinery:**
   - `PumpTuple` abstracts the 6-point pumping argument from `guard_six_points_WOm`: any
     `PumpTuple a0 a1 a2 a3 b c` forces `L_ω ≤ a0`, and for ANY `ClosedUnderD L` with `L ≤ a0`,
     forces `L + (ε₀ · ω + ω) ≤ b` and `L + (ε₀ · ω + ω + 1) ≤ c`.
2. **Exact wall tower at `L_{ω+k} = ε₀ · ω^(ω + k)` for every `k : ℕ`:**
   - `LOmK_eq`: `LOmK k = ε₀ · ω^(ω + k)` and `closedUnderD_LOmK`: `ClosedUnderD (LOmK k)`.
   - `reach_LOmK_WOmK`: `Reach (LOmK k) (WOmK k)` where `WOmK k = LOmK k + (ε₀ · ω + ω + 1 + k)`.
   - `not_guard_LOmK_lt_WOmK` & `not_wall_LOmK_lt_WOmK`: no ordinal in `[LOmK k, WOmK k)` is guarded or a wall.
   - `wall_WOmK`: `Wall (WOmK k)` unconditionally in ZFC (via the `(6 + k)`-point `PumpChain k` guard).
   - `wall_DOmK_mul_add_iff`: periodicity `Wall (DOmK k * n + r) ↔ Wall r` for all `k, n : ℕ`, `r : O`.
3. **Next limit `L_{ω·2} = ε₀ · ω^(ω · 2)`, refutation of `Guard` at `T_{ω·2}`, and exact first wall `W_{ω·2}`:**
   - `LOm2_eq`: `LOm2 = ε₀ · ω^(ω · 2)` and `closedUnderD_LOm2`: `ClosedUnderD LOm2`.
   - `reach_LOm2_WOm2`: `Reach LOm2 (LOm2 + (ε₀ · ω + ω · 2) + 1)`, refuting `Guard`, `Wall`, and `HardWallE` at `T_{ω·2} = LOm2 + (ε₀ · ω + ω · 2)`.
   - `wall_WOm2`: `Wall (ε₀ · ω^(ω · 2) + (ε₀ · ω + ω · 2) + 1)` unconditionally in ZFC (via an 8-point self-pumping guard generating `PumpChain (m + 1)` for all `m : ℕ`).
   - `wall_DOm2_mul_add_iff`, `LOm2Succ_eq`, `closedUnderD_LOm2Succ`: periodicity above `W_{ω·2}` and `ClosedUnderD (ε₀ · ω^(ω · 2 + 1))`.
-/

namespace LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower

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
open scoped Ordinal

set_option linter.unusedSectionVars false

abbrev O := Ordinal.{0}

noncomputable def LOm : O := LOmTower
noncomputable def TOm : O := LOm + (eps0 * ω + ω)
noncomputable def WOm : O := TOm + 1
noncomputable def DOm : O := WOm + 1
noncomputable def LOmSucc : O := DOm * ω

/-! ### Section 1: Roof-lowering and parameterized rigidity below `L + (ε₀ · ω + ω)` -/

/-- Downward closure of `E` in the roof coordinate `q k`. -/
theorem E_lower_roof {k : ℕ} {p q : ℕ → O} (hE : E k p q) {c : O}
    (hp : p k ≤ c) (hc : c ≤ q k) (hq : ∀ i < k, q i < c) :
    E k p (fun i => if i = k then c else q i) := by
  classical
  have hsh : Shape k p (fun i => if i = k then c else q i) := by
    refine ⟨hE.shape.left, ?_, ?_⟩
    · intro i j hij hj
      rcases hj.eq_or_lt with hjk | hjlt
      · have hik : i ≠ k := by omega
        simp only [if_neg hik, hjk, ↓reduceIte]
        exact hq i (hjk ▸ hij)
      · have hik : i ≠ k := by omega
        have hjk : j ≠ k := by omega
        simp only [if_neg hik, if_neg hjk]
        exact hE.shape.right i j hij hj
    · intro i hi
      by_cases hik : i = k
      · simp only [if_pos hik]; exact hik ▸ hp
      · simp only [if_neg hik]; exact hE.shape.le i hi
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  simp only [↓reduceIte] at hlow
  have hlow' : ∀ z ∈ F, z < q k := fun z hz => (hlow z hz).trans_le hc
  obtain ⟨f, rf⟩ := hE.respond F hlow'
  refine ⟨f, rf.mono, rf.fix, ?_, rf.bound, rf.keep⟩
  intro i hi hmem
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte] at hmem
    exact absurd (hlow c hmem) (lt_irrefl c)
  · simp only [if_neg hik] at hmem ⊢
    exact rf.pin i hi hmem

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

/-- Parameterized rigidity on `(L, L + ε₀ · ω]` given a response hypothesis keeping `L` at or above `L`. -/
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

/-- Parameterized rigidity for any coordinate `v i < L + (ε₀ · ω + ω)` given a roof `v m ≥ L + (ε₀ · ω + ω)`
and a response hypothesis keeping `L` at or above `L`. -/
private lemma E_eq_of_lt_L_add_omega_of_resp {L : O} (hL : ClosedUnderD L)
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

/-! ### Section 2: Rigidity at `T_ω`, `Reach L_ω (T_ω + 1)`, and refutation of `Guard T_ω T_ω` -/

private lemma delta_lt_eps0_mul_omega_add_omega (k : ℕ) : delta k < eps0 * ω + ω := by
  unfold delta
  rw [add_assoc]
  apply add_lt_add_right
  have : (2 : O) + (k : O) = ((k + 2 : ℕ) : O) := by norm_cast; omega
  rw [this]
  exact Ordinal.natCast_lt_omega0 (k + 2)

lemma LOm_add_delta_lt_TOm (k : ℕ) : LOm + delta k < TOm :=
  add_lt_add_right (delta_lt_eps0_mul_omega_add_omega k) LOm

lemma LOm_lt_TOm : LOm < TOm :=
  (lt_add_of_pos_right LOm (delta_pos 0)).trans (LOm_add_delta_lt_TOm 0)

/-- Any `E`-row with roof `q m = T_ω = ε₀ · ω^ω + ε₀ · ω + ω` fixes every coordinate `i < m`. -/
theorem E_eq_at_TOm {m : ℕ} {p q : ℕ → O} (hE : E m p q) (htop : q m = TOm)
    {i : ℕ} (hi : i < m) : p i = q i := by
  classical
  have hL : ClosedUnderD LOm := closedUnderD_LOmTower
  have hqi_lt : q i < TOm := htop ▸ hE.shape.right i m hi le_rfl
  by_contra hne
  have hlt_pq : p i < q i := (hE.shape.le i hi.le).lt_of_ne hne
  have hL_lt_pi : LOm < p i := by
    rcases lt_trichotomy (p i) LOm with hlt | heq | hgt
    · obtain ⟨w, hwp, hwl, Ww⟩ := hL.walls_cofinal (p i) hlt
      exact absurd ((Ww.split hE (hwl.trans (LOm_lt_TOm.trans_eq htop.symm))).2 i hi.le hwp) hne
    · have hR_L_qi : Reach LOm (q i) :=
        Reach.lower reach_LOmTower_add_omega (heq ▸ hlt_pq.le) hqi_lt.le
      exfalso
      let F : Finset O := {LOm, q i}
      have hlowF : ∀ z ∈ F, z < q m := fun z hz => by
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact htop ▸ LOm_lt_TOm
        · exact hE.shape.right i m hi le_rfl
      obtain ⟨f, rf⟩ := hE.respond F hlowF
      have hf_qi : f (q i) = LOm := by
        rw [← heq]; exact rf.pin i hi.le (by simp [F])
      have hf_L_lt : f LOm < LOm :=
        hf_qi ▸ rf.mono LOm (by simp [F]) (q i) (by simp [F]) (heq ▸ hlt_pq)
      have hR_f : Reach (f LOm) LOm := by
        have h1 := rf.keep 0 (fun _ => LOm) (fun _ => q i) hR_L_qi
          (fun _ _ => ⟨by simp [F], by simp [F]⟩)
        exact h1.congr (fun _ _ => rfl) (fun _ _ => hf_qi)
      exact not_reach_lt_of_cofinal_walls hL.walls_cofinal hf_L_lt hR_f
    · exact hgt
  have hresp : ∀ F : Finset O, (∀ z ∈ F, z < q m) → LOm ∈ F →
      ∃ f, Response m p q E E F f ∧ LOm ≤ f LOm := by
    intro F hlowF hLF
    let F' : Finset O := insert (q i) F
    have hlowF' : ∀ z ∈ F', z < q m := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hE.shape.right i m hi le_rfl
      · exact hlowF z hz
    obtain ⟨f, rf'⟩ := hE.respond F' hlowF'
    have hLF' : LOm ∈ F' := Finset.mem_insert_of_mem hLF
    have hqiF' : q i ∈ F' := Finset.mem_insert_self _ _
    have hR_L_qi : Reach LOm (q i) :=
      Reach.lower reach_LOmTower_add_omega (hL_lt_pi.trans hlt_pq).le hqi_lt.le
    have hL_le_fL : LOm ≤ f LOm := by
      by_contra! hlt_fL
      have hR_f : Reach (f LOm) (p i) := by
        have hpin : f (q i) = p i := rf'.pin i hi.le hqiF'
        rw [← hpin]
        exact rf'.keep 0 (fun _ => LOm) (fun _ => q i) hR_L_qi (fun _ _ => ⟨hLF', hqiF'⟩)
      obtain ⟨w, hwf, hwl, Ww⟩ := hL.walls_cofinal (f LOm) hlt_fL
      exact (Ww.split hR_f (hwl.trans hL_lt_pi)).1.not_ge hwf
    have rf : Response m p q E E F f :=
      ⟨fun a ha b hb hab => rf'.mono a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab,
       fun z hz hzl => rf'.fix z (Finset.mem_insert_of_mem hz) hzl,
       fun j hj hmem => rf'.pin j hj (Finset.mem_insert_of_mem hmem),
       fun z hz => rf'.bound z (Finset.mem_insert_of_mem hz),
       fun k a b hEab inF => rf'.keep k a b hEab fun s hs =>
         ⟨Finset.mem_insert_of_mem (inF s hs).1, Finset.mem_insert_of_mem (inF s hs).2⟩⟩
    exact ⟨f, rf, hL_le_fL⟩
  exact hne (E_eq_of_lt_L_add_omega_of_resp hL hE htop.ge hresp hi hqi_lt)

/-- `AgreeBelow (LT k) LOm (delta (k + 1))` holds for every `k : ℕ`. -/
theorem agreeBelow_LT_LOm (k : ℕ) : AgreeBelow (LT k) LOm (delta (k + 1)) := by
  have hA : ClosedUnderD (LT k) := closedUnderD_LT (wall_WT k)
  have hB : ClosedUnderD LOm := closedUnderD_LOmTower
  have hstep : ∀ r : ℕ, r ≤ k → AgreeBelow (LT k) LOm (delta (r + 1)) := by
    intro r hr
    induction r with
    | zero =>
      simpa [delta_one] using agreeBelow_base hA hB
    | succ r ihr =>
      have hAg : AgreeBelow (LT k) LOm (delta (r + 1)) := ihr (by omega)
      have hRA : Reach (LT k) (LT k + delta (r + 1)) :=
        Reach.lower (reach_LT_WT k) le_self_add (add_le_add_right (delta_mono (by omega)) (LT k))
      have hRB : Reach LOm (LOm + delta (r + 1)) := reach_LOmTower_add_delta r
      have hnext := agreeBelow_succ hA hB hRA hRB (delta_pos (r + 1)) hAg
      simpa [delta_succ] using hnext
  exact hstep k le_rfl

/-- **Main Theorem 1 (Reachability past `T_ω = ε₀ · ω^ω + ε₀ · ω + ω`):**
`Reach (ε₀ · ω^ω) (ε₀ · ω^ω + ε₀ · ω + ω + 1)` holds unconditionally in ZFC. -/
theorem reach_LOm_WOm : Reach LOm WOm := by
  classical
  have hB : ClosedUnderD LOm := closedUnderD_LOmTower
  have hsh : Shape 0 (fun _ => LOm) (fun _ => WOm) :=
    ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega,
     fun _ _ => LOm_lt_TOm.le.trans (lt_add_one TOm).le⟩
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  -- Find `N ≥ 1` such that every `z ∈ F` with `z < TOm` satisfies `z < LOm + delta N`.
  have hN_exists : ∃ N : ℕ, 1 ≤ N ∧ ∀ z ∈ F, z < TOm → z < LOm + delta N := by
    by_cases hne : (F.filter (· < TOm)).Nonempty
    · have hmax : (F.filter (· < TOm)).max' hne < LOmTower + (eps0 * ω + ω) :=
        (Finset.mem_filter.mp ((F.filter (· < TOm)).max'_mem hne)).2
      rw [LOmTower_add_omega_eq_iSup, Ordinal.lt_iSup_iff] at hmax
      obtain ⟨K, hK⟩ := hmax
      refine ⟨K + 1, by omega, fun z hz hzlt => ?_⟩
      exact ((F.filter (· < TOm)).le_max' z (Finset.mem_filter.mpr ⟨hz, hzlt⟩)).trans_lt hK
    · exact ⟨1, le_rfl, fun z hz hzlt => absurd ⟨z, Finset.mem_filter.mpr ⟨hz, hzlt⟩⟩ hne⟩
  obtain ⟨N, hN1, hN_bound⟩ := hN_exists
  -- Find a wall `w < LOm` above `F ∩ [0, LOm)` with `(w + 1) + (LT N + delta N) < LOm`.
  have hBlocks : ∀ z < LOm, ∃ w : O, z < w + 1 ∧ Wall w ∧ (w + 1) + (LT N + delta N) < LOm := by
    intro z hz
    rw [show LOm = LOmTower from rfl, LOmTower_eq_iSup_LT, Ordinal.lt_iSup_iff] at hz
    obtain ⟨m, hm⟩ := hz
    set M : ℕ := max m N
    have hzm : z < LT M := hm.trans_le (LT_strictMono.monotone (le_max_left m N))
    have hNM : N ≤ M := le_max_right m N
    refine ⟨WT (M + 1), hzm.trans (le_self_add.trans_lt (lt_add_one _)), wall_WT (M + 1), ?_⟩
    have hWT_le : LT N + delta N ≤ WT (M + 1) := by
      rw [WT_succ]
      exact (add_le_add_right (delta_mono (by omega : N ≤ M + 1)) (LT N)).trans
        (add_le_add_left (LT_strictMono.monotone hNM) _)
    have hsum : (WT (M + 1) + 1) + (LT N + delta N) < DT (M + 1) * (2 : O) := by
      rw [show DT (M + 1) * (2 : O) = DT (M + 1) + DT (M + 1) from by
        have : (2 : O) = 1 + 1 := by norm_num
        rw [this, mul_add, mul_one]]
      exact add_lt_add_right (hWT_le.trans_lt (lt_add_one (WT (M + 1)))) (DT (M + 1))
    exact (hsum.trans (DT_mul_nat_lt_LT (M + 1) 2)).trans (LT_lt_LOmTower (M + 1))
  have hw_exists : ∃ w : O, (∀ z ∈ F.filter (· < LOm), z < w + 1) ∧ Wall w ∧
      (w + 1) + (LT N + delta N) < LOm := by
    by_cases hne : (F.filter (· < LOm)).Nonempty
    · obtain ⟨w, hzw, hW, hltB⟩ := hBlocks _ (Finset.mem_filter.mp ((F.filter (· < LOm)).max'_mem hne)).2
      exact ⟨w, fun z hz => ((F.filter (· < LOm)).le_max' z hz).trans_lt hzw, hW, hltB⟩
    · obtain ⟨w, _, hW, hltB⟩ := hBlocks 0 hB.pos
      exact ⟨w, fun z hz => absurd ⟨z, hz⟩ hne, hW, hltB⟩
  obtain ⟨w, hw_bound, hW, hltB⟩ := hw_exists
  set base : O := w + 1
  have hshW := wall_shift hW
  have hA : ClosedUnderD (LT N) := closedUnderD_LT (wall_WT N)
  have hAg : AgreeBelow (LT N) LOm (delta (N + 1)) := agreeBelow_LT_LOm N
  have hRA : Reach (LT N) (LT N + delta N) :=
    Reach.lower (reach_LT_WT N) le_self_add (add_le_add_right (delta_mono (Nat.le_succ N)) (LT N))
  let f : O → O := fun z =>
    if z < LOm then z
    else if z < TOm then base + (LT N + (z - LOm))
    else base + (LT N + delta N)
  have hf_mono : ∀ z ∈ F, ∀ w' ∈ F, z < w' → f z < f w' := fun z hz w' hw' hzw => by
    have hz_le_T : z ≤ TOm := Order.le_of_lt_add_one (hlow z hz)
    have hw'_le_T : w' ≤ TOm := Order.le_of_lt_add_one (hlow w' hw')
    dsimp only [f]
    by_cases hzl : z < LOm
    · rw [if_pos hzl]
      by_cases hwl : w' < LOm
      · rw [if_pos hwl]; exact hzw
      · rw [if_neg hwl]
        by_cases hwt : w' < TOm
        · rw [if_pos hwt]; exact (hw_bound z (Finset.mem_filter.mpr ⟨hz, hzl⟩)).trans_le le_self_add
        · rw [if_neg hwt]; exact (hw_bound z (Finset.mem_filter.mpr ⟨hz, hzl⟩)).trans_le le_self_add
    · rw [if_neg hzl]
      have hwl : ¬ w' < LOm := fun h => hzl (hzw.trans h)
      rw [if_neg hwl]
      have hz_ge := not_lt.mp hzl
      have hw_ge := not_lt.mp hwl
      by_cases hzt : z < TOm
      · rw [if_pos hzt]
        by_cases hwt : w' < TOm
        · rw [if_pos hwt]
          have hsub : z - LOm < w' - LOm := by
            rw [← add_lt_add_iff_left LOm, Ordinal.add_sub_cancel_of_le hz_ge,
              Ordinal.add_sub_cancel_of_le hw_ge]; exact hzw
          exact add_lt_add_right (add_lt_add_right hsub (LT N)) base
        · rw [if_neg hwt]
          have hsub : z - LOm < delta N := by
            rw [← add_lt_add_iff_left LOm, Ordinal.add_sub_cancel_of_le hz_ge]
            exact hN_bound z hz hzt
          exact add_lt_add_right (add_lt_add_right hsub (LT N)) base
      · have hwt : ¬ w' < TOm := fun h => hzt (hzw.trans h)
        have hz_eq : z = TOm := le_antisymm hz_le_T (not_lt.mp hzt)
        have hw'_eq : w' = TOm := le_antisymm hw'_le_T (not_lt.mp hwt)
        exact absurd (by rwa [hz_eq, hw'_eq] at hzw) (lt_irrefl TOm)
  -- Block-map preservation for any `E k p q` with `p i, q i < LOm + delta N` (using `f_sub`)
  let f_sub : O → O := fun z => if z < LOm then z else base + (LT N + (z - LOm))
  have hf_sub_eq_f : ∀ z < TOm, f z = f_sub z := fun z hz => by
    dsimp only [f, f_sub]; split_ifs <;> rfl
  have hkeep_sub : ∀ {k : ℕ} {p q : ℕ → O}, E k p q →
      (∀ i ≤ k, p i < LOm → p i < base) →
      (∀ i ≤ k, q i < LOm → q i < base) →
      q k ≤ LOm + delta N →
      Shape k (f_sub ∘ p) (f_sub ∘ q) →
      E k (f_sub ∘ p) (f_sub ∘ q) := by
    intro k p q hEpq hp_base hq_base hqk_le hsh_f
    rcases lt_trichotomy (q k) LOm with hqk_lt | hqk_eq | hqk_gt
    · have hlt_all : ∀ i ≤ k, p i < LOm ∧ q i < LOm := fun i hi => by
        have hqi : q i < LOm := by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hqk_lt
          · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
        exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
      exact hEpq.congr (fun i hi => (if_pos (hlt_all i hi).1).symm)
        (fun i hi => (if_pos (hlt_all i hi).2).symm)
    · have heq := row_eq_at_limit_of_walls hB.walls_cofinal hEpq hqk_eq
      exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => congrArg f_sub (heq i hi))
    · have hpk_ge : LOm ≤ p k := by
        by_contra! hlt
        obtain ⟨w', pw, wl, W'⟩ := hB.walls_cofinal (p k) hlt
        exact (W'.split hEpq (wl.trans hqk_gt)).1.not_ge pw
      have hfix_lt : ∀ i ≤ k, p i < LOm → p i = q i := fun i hi hpi => by
        obtain ⟨w', pw, wl, W'⟩ := hB.walls_cofinal (p i) hpi
        exact (W'.split hEpq (wl.trans hqk_gt)).2 i hi pw
      have hqk_sub_pos : 0 < q k - LOm := ord_sub_pos hqk_gt
      have hqk_sub_le : q k - LOm ≤ delta N := by
        rw [← add_le_add_iff_left LOm, Ordinal.add_sub_cancel_of_le hqk_gt.le]; exact hqk_le
      have hqk_sub_lt : q k - LOm < delta (N + 1) := by
        rw [delta_succ]; exact Order.lt_add_one_iff.mpr hqk_sub_le
      have hqk_lt_R1 : q k < LOm + delta (N + 1) := by
        rw [← Ordinal.add_sub_cancel_of_le hqk_gt.le]; exact add_lt_add_right hqk_sub_lt LOm
      have hex : ∃ j', j' ≤ k ∧ LOm ≤ p j' := ⟨k, le_rfl, hpk_ge⟩
      set j' := Nat.find hex
      have hj'_spec : j' ≤ k ∧ LOm ≤ p j' := Nat.find_spec hex
      have hj'_min : ∀ i < j', p i = q i ∧ q i < LOm := fun i hi => by
        have hpi_lt : p i < LOm := by
          by_contra! hge; exact Nat.find_min hex hi ⟨hi.le.trans hj'_spec.1, hge⟩
        have heq := hfix_lt i (hi.le.trans hj'_spec.1) hpi_lt
        exact ⟨heq, heq ▸ hpi_lt⟩
      rcases (Nat.zero_le j').eq_or_lt with hj'0 | hj'_pos
      · have hp0_ge : LOm ≤ p 0 := hj'0 ▸ hj'_spec.2
        have hge_all : ∀ s ≤ k, LOm ≤ p s ∧ LOm ≤ q s := fun s hs => by
          have hps : LOm ≤ p s := by
            rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
            · exact h0' ▸ hp0_ge
            · exact hp0_ge.trans (hEpq.shape.left 0 s hpos hs).le
          exact ⟨hps, hps.trans (hEpq.shape.le s hs)⟩
        let a' : ℕ → O := fun s => p s - LOm
        let b' : ℕ → O := fun s => q s - LOm
        have hsh' : Shape k a' b' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left LOm, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).1,
               Ordinal.add_sub_cancel_of_le (hge_all t ht).1]; exact hEpq.shape.left s t hst ht,
           fun s t hst ht => by
             rw [← add_lt_add_iff_left LOm, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).2,
               Ordinal.add_sub_cancel_of_le (hge_all t ht).2]; exact hEpq.shape.right s t hst ht,
           fun s hs => by
             rw [← add_le_add_iff_left LOm, Ordinal.add_sub_cancel_of_le (hge_all s hs).1,
               Ordinal.add_sub_cancel_of_le (hge_all s hs).2]; exact hEpq.shape.le s hs⟩
        have hE_B : E k (fun s => LOm + a' s) (fun s => LOm + b' s) :=
          hEpq.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).1).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).2).symm)
        have hE_A := (hAg.iff_E hsh' hqk_sub_pos hqk_sub_lt).mpr hE_B
        have hE_sh := (hshW k (fun s => LT N + a' s) (fun s => LT N + b' s)).mpr hE_A
        exact hE_sh.congr
          (fun s hs => by simp [Function.comp, f_sub, base, not_lt_of_ge (hge_all s hs).1, a'])
          (fun s hs => by simp [Function.comp, f_sub, base, not_lt_of_ge (hge_all s hs).2, b'])
      · rcases hj'_spec.1.eq_or_lt with hj'_eq | hj'_lt
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have hR_base : Reach (base + LT N) (base + (LT N + (q (k' + 1) - LOm))) := by
            have hR := Reach.lower hRA le_self_add (add_le_add_right hqk_sub_le (LT N))
            exact (hshW 0 (fun _ => LT N) (fun _ => LT N + (q (k' + 1) - LOm))).mpr hR
          have hqk'_lt : q k' < LOm := (hj'_min k' (by omega)).2
          exact E_of_reach_between (r := base + LT N) hsh_f
            (fun i hi => by simp [Function.comp, (hj'_min i (by omega)).1])
            (by
              simp only [Function.comp, f_sub, if_pos hqk'_lt]
              exact (hq_base k' (Nat.le_succ k') hqk'_lt).trans_le le_self_add)
            (by simp only [Function.comp, f_sub, if_neg (not_lt_of_ge hpk_ge)]; exact add_le_add_right le_self_add base)
            (by simp only [Function.comp, f_sub, if_neg (not_lt_of_ge hqk_gt.le)]; exact hR_base)
        · have hge_tail : ∀ s ≤ k - j', LOm ≤ p (j' + s) ∧ LOm ≤ q (j' + s) := fun s hs => by
            have hps : LOm ≤ p (j' + s) := by
              rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
              · simpa [← h0'] using hj'_spec.2
              · exact hj'_spec.2.trans (hEpq.shape.left j' (j' + s) (by omega) (by omega)).le
            exact ⟨hps, hps.trans (hEpq.shape.le (j' + s) (by omega))⟩
          rcases hj'_spec.2.lt_or_eq with hpj'_gt | hpj'_eq
          · have hE_cons := hAg.drop_gt_B hEpq.shape hj'_pos hj'_lt hj'_min hpj'_gt hqk_lt_R1 hEpq 0 hA.pos
            have hE_sh := (hshW (k - j' + 1)
              (cons 0 (fun s => LT N + (p (j' + s) - LOm)))
              (cons 0 (fun s => LT N + (q (j' + s) - LOm)))).mpr hE_cons
            refine E_replace_fixed_prefix_with_lower (j := j') (p := base) hsh_f hj'_pos hj'_lt.le
              (fun i hi => ?_) ?_
            · obtain ⟨heq, hlt⟩ := hj'_min i hi
              exact ⟨by simp [Function.comp, heq],
                by
                  simp only [Function.comp, f_sub, if_pos hlt]
                  exact (hq_base i (hi.le.trans hj'_lt.le) hlt).le⟩
            · exact hE_sh.congr
                (fun s hs => by
                  cases s with
                  | zero => simp [cons, base]
                  | succ s' => simp [cons, Function.comp, f_sub, base, not_lt_of_ge (hge_tail s' (by omega)).1])
                (fun s hs => by
                  cases s with
                  | zero => simp [cons, base]
                  | succ s' => simp [cons, Function.comp, f_sub, base, not_lt_of_ge (hge_tail s' (by omega)).2])
          · have hE_A := hAg.drop_eq_B hEpq.shape hj'_pos hj'_lt hj'_min hpj'_eq.symm hqk_gt hqk_lt_R1 hEpq
            have hE_sh := (hshW (k - j')
              (fun s => LT N + (p (j' + s) - LOm))
              (fun s => LT N + (q (j' + s) - LOm))).mpr hE_A
            refine E_params_prefix j' k (f_sub ∘ p) (f_sub ∘ q) hsh_f hj'_lt.le
              (fun i hi => by simp [Function.comp, (hj'_min i hi).1]) ?_
            exact hE_sh.congr
              (fun s hs => by simp [Function.comp, f_sub, base, not_lt_of_ge (hge_tail s hs).1])
              (fun s hs => by simp [Function.comp, f_sub, base, not_lt_of_ge (hge_tail s hs).2])
  refine ⟨f, hf_mono, fun z _ hzl => if_pos hzl,
    fun i hi hmem => by obtain rfl := Nat.le_zero.mp hi; exact absurd (hlow _ hmem) (lt_irrefl _),
    ?_, ?_⟩
  · intro z hz
    dsimp only [f]
    split_ifs with hzl hzt
    · exact hzl
    · have hz_ge := not_lt.mp hzl
      have hsub : z - LOm < delta N := by
        rw [← add_lt_add_iff_left LOm, Ordinal.add_sub_cancel_of_le hz_ge]
        exact hN_bound z hz hzt
      exact (add_lt_add_right (add_lt_add_right hsub (LT N)) base).trans hltB
    · exact hltB
  · intro k p q hEpq inF
    have hsh_f : Shape k (f ∘ p) (f ∘ q) := shape_map hf_mono hEpq.shape inF
    have hqk_le_T : q k ≤ TOm := Order.le_of_lt_add_one (hlow (q k) (inF k le_rfl).2)
    rcases hqk_le_T.lt_or_eq with hqk_lt | hqk_eq
    · have hlt_all : ∀ i ≤ k, p i < TOm ∧ q i < TOm := fun i hi => by
        have hqi : q i < TOm := by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hqk_lt
          · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
        exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
      have hqk_le_N : q k ≤ LOm + delta N := (hN_bound (q k) (inF k le_rfl).2 hqk_lt).le
      have hsh_sub : Shape k (f_sub ∘ p) (f_sub ∘ q) :=
        ⟨fun i j hij hj => by simpa [Function.comp, (hf_sub_eq_f _ (hlt_all i (hij.le.trans hj)).1),
            (hf_sub_eq_f _ (hlt_all j hj).1)] using hsh_f.left i j hij hj,
         fun i j hij hj => by simpa [Function.comp, (hf_sub_eq_f _ (hlt_all i (hij.le.trans hj)).2),
            (hf_sub_eq_f _ (hlt_all j hj).2)] using hsh_f.right i j hij hj,
         fun i hi => by simpa [Function.comp, (hf_sub_eq_f _ (hlt_all i hi).1),
            (hf_sub_eq_f _ (hlt_all i hi).2)] using hsh_f.le i hi⟩
      have hE_sub := hkeep_sub hEpq
        (fun i hi hpi => hw_bound (p i) (Finset.mem_filter.mpr ⟨(inF i hi).1, hpi⟩))
        (fun i hi hqi => hw_bound (q i) (Finset.mem_filter.mpr ⟨(inF i hi).2, hqi⟩))
        hqk_le_N hsh_sub
      exact hE_sub.congr
        (fun i hi => (hf_sub_eq_f (p i) (hlt_all i hi).1).symm)
        (fun i hi => (hf_sub_eq_f (q i) (hlt_all i hi).2).symm)
    · -- `q k = TOm`
      rcases (hEpq.shape.le k le_rfl).lt_or_eq with hpk_lt | hpk_eq
      · -- `p k < TOm`: lower roof to `LOm + delta N` and apply `hkeep_sub`
        have hpk_lt_N : p k < LOm + delta N := hN_bound (p k) (inF k le_rfl).1 (hqk_eq ▸ hpk_lt)
        have hqi_lt_N : ∀ i < k, q i < LOm + delta N := fun i hi =>
          hN_bound (q i) (inF i hi.le).2 (hqk_eq ▸ hEpq.shape.right i k hi le_rfl)
        let q' : ℕ → O := fun i => if i = k then LOm + delta N else q i
        have hEpq' : E k p q' := E_lower_roof hEpq hpk_lt_N.le (hqk_eq ▸ (LOm_add_delta_lt_TOm N).le) hqi_lt_N
        have hf_sub_p : ∀ i ≤ k, f_sub (p i) = f (p i) := fun i hi =>
          (hf_sub_eq_f (p i) (by
            rcases hi.eq_or_lt with rfl | hlt
            · exact hqk_eq ▸ hpk_lt
            · exact (hEpq.shape.le i hi).trans_lt (hqk_eq ▸ hEpq.shape.right i k hlt le_rfl))).symm
        have hf_sub_q' : ∀ i ≤ k, f_sub (q' i) = f (q i) := fun i hi => by
          by_cases hik : i = k
          · subst hik
            have hL_le : LOm ≤ LOm + delta N := le_self_add
            simp [q', f_sub, f, hqk_eq, not_lt_of_ge hL_le, not_lt_of_ge LOm_lt_TOm.le]
          · have hqi_lt : q i < TOm := hqk_eq ▸ hEpq.shape.right i k (lt_of_le_of_ne hi hik) le_rfl
            simp only [q', if_neg hik]
            exact (hf_sub_eq_f (q i) hqi_lt).symm
        have hsh_sub : Shape k (f_sub ∘ p) (f_sub ∘ q') :=
          ⟨fun i j hij hj => by
             simp only [Function.comp, hf_sub_p i (hij.le.trans hj), hf_sub_p j hj]
             exact hsh_f.left i j hij hj,
           fun i j hij hj => by
             simp only [Function.comp, hf_sub_q' i (hij.le.trans hj), hf_sub_q' j hj]
             exact hsh_f.right i j hij hj,
           fun i hi => by
             simp only [Function.comp, hf_sub_p i hi, hf_sub_q' i hi]
             exact hsh_f.le i hi⟩
        have hE_sub := hkeep_sub hEpq'
          (fun i hi hpi => hw_bound (p i) (Finset.mem_filter.mpr ⟨(inF i hi).1, hpi⟩))
          (fun i hi hqi' => by
            by_cases hik : i = k
            · subst hik; simp only [q', if_pos rfl] at hqi'; exact absurd hqi' (not_lt_of_ge le_self_add)
            · simp only [q', if_neg hik] at hqi' ⊢
              exact hw_bound (q i) (Finset.mem_filter.mpr ⟨(inF i hi).2, hqi'⟩))
          (by simp [q']) hsh_sub
        exact hE_sub.congr (fun i hi => hf_sub_p i hi) (fun i hi => hf_sub_q' i hi)
      · -- `p k = q k = TOm`: `E_eq_at_TOm` fixes all `i < k`, so `p = q` on `≤ k`
        have heq_all : ∀ i ≤ k, p i = q i := fun i hi => by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hpk_eq
          · exact E_eq_at_TOm hEpq hqk_eq hlt
        exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => congrArg f (heq_all i hi))

/-- **Main Theorem 2 (Refutation of `Guard` at `T_ω = ε₀ · ω^ω + ε₀ · ω + ω`):**
`T_ω` is NOT guarded, NOT a `HardWallE`, and NOT a `Wall`. -/
theorem not_guard_TOm : ¬ Guard TOm TOm := by
  rintro ⟨V, tV, hV, gd⟩
  obtain ⟨f, rf⟩ := reach_LOm_WOm.respond V (fun z hz => (hV z hz).trans_lt (lt_add_one TOm))
  exact ((gd f (posMap_of_response rf)).trans_lt (rf.bound TOm tV)).not_ge LOm_lt_TOm.le

theorem not_wall_TOm : ¬ Wall TOm := fun hW => not_guard_TOm hW.top

theorem not_hardWallE_TOm : ¬ HardWallE TOm :=
  fun hH => hH LOm LOm_lt_TOm.le WOm (lt_add_one TOm) reach_LOm_WOm

theorem not_guard_LOm_le_TOm {t : O} (hlo : LOm ≤ t) (hhi : t ≤ TOm) : ¬ Guard t t := by
  rcases hhi.lt_or_eq with hlt | rfl
  · exact not_guard_LOmTower_lt_add_omega hlo hlt
  · exact not_guard_TOm

/-! ### Section 3: Exact first wall `W_ω = ε₀ · ω^ω + ε₀ · ω + ω + 1` -/

/-- For any strictly increasing finite prefix `z 0 < ... < z (r - 1) < T_ω`,
the row pinning `z 0, ..., z (r - 1)` and moving `T_ω ↦ W_ω = T_ω + 1` is in `E`. -/
theorem E_pin_prefix_TOm_WOm {r : ℕ} {z : ℕ → O}
    (hz_mono : ∀ i j, i < j → j < r → z i < z j)
    (hz_lt : ∀ i < r, z i < TOm) :
    E r (fun i => if i < r then z i else TOm)
        (fun i => if i < r then z i else WOm) := by
  classical
  let u : ℕ → O := fun i => if i < r then z i else TOm
  let v : ℕ → O := fun i => if i < r then z i else WOm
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
        simp only [v, if_pos hir, hjr, lt_irrefl, ↓reduceIte]; exact (hz_lt i hir).trans (lt_add_one TOm)
      · simp only [v, if_pos (hij.trans hjlt), if_pos hjlt]; exact hz_mono i j hij hjlt
    · intro i hi
      rcases hi.eq_or_lt with hir | hilt
      · simp only [u, v, hir, lt_irrefl, ↓reduceIte]; exact (lt_add_one TOm).le
      · simp only [u, v, if_pos hilt]; exact le_rfl
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  simp only [lt_irrefl, ↓reduceIte] at hlow
  -- Pick `N : ℕ` so that every `x ∈ F` with `x < TOm` satisfies `x < LOm + delta N`.
  have hN_exists : ∃ N : ℕ, ∀ x ∈ F, x < TOm → x < LOm + delta N := by
    by_cases hne : (F.filter (· < TOm)).Nonempty
    · have hmax : (F.filter (· < TOm)).max' hne < LOmTower + (eps0 * ω + ω) :=
        (Finset.mem_filter.mp ((F.filter (· < TOm)).max'_mem hne)).2
      rw [LOmTower_add_omega_eq_iSup, Ordinal.lt_iSup_iff] at hmax
      obtain ⟨K, hK⟩ := hmax
      exact ⟨K + 1, fun x hx hxlt =>
        ((F.filter (· < TOm)).le_max' x (Finset.mem_filter.mpr ⟨hx, hxlt⟩)).trans_lt hK⟩
    · exact ⟨0, fun x hx hxlt => absurd ⟨x, Finset.mem_filter.mpr ⟨hx, hxlt⟩⟩ hne⟩
  obtain ⟨N, hN_bound⟩ := hN_exists
  let h : O → O := fun x => if x < TOm then x else LOm + delta N
  have hh_mono : ∀ a ∈ F, ∀ b ∈ F, a < b → h a < h b := fun a ha b hb hab => by
    have ha_le : a ≤ TOm := Order.le_of_lt_add_one (hlow a ha)
    have hb_le : b ≤ TOm := Order.le_of_lt_add_one (hlow b hb)
    dsimp only [h]
    split_ifs with hat hbt hbt
    · exact hab
    · exact hN_bound a ha hat
    · exact absurd (hab.trans hbt) hat
    · have ha_eq : a = TOm := le_antisymm ha_le (not_lt.mp hat)
      have hb_eq : b = TOm := le_antisymm hb_le (not_lt.mp hbt)
      exact absurd (by rwa [ha_eq, hb_eq] at hab) (lt_irrefl TOm)
  refine ⟨h, hh_mono, ?_, ?_, ?_, ?_⟩
  · intro x _ hxu
    have hu0 : u 0 ≤ TOm := by
      dsimp only [u]; split_ifs with h0
      · exact (hz_lt 0 h0).le
      · exact le_rfl
    exact if_pos (hxu.trans_le hu0)
  · intro i hi hmem
    rcases hi.eq_or_lt with hir | hilt
    · simp only [hir, lt_irrefl, ↓reduceIte] at hmem
      exact absurd (hlow WOm hmem) (lt_irrefl WOm)
    · simp only [if_pos hilt]
      exact if_pos (hz_lt i hilt)
  · intro x hx
    simp only [lt_irrefl, ↓reduceIte]
    dsimp only [h]
    split_ifs with hxt
    · exact hxt
    · exact LOm_add_delta_lt_TOm N
  · intro k p q hEpq inF
    have hsh_h : Shape k (h ∘ p) (h ∘ q) := shape_map hh_mono hEpq.shape inF
    have hqk_le : q k ≤ TOm := Order.le_of_lt_add_one (hlow (q k) (inF k le_rfl).2)
    rcases hqk_le.lt_or_eq with hqk_lt | hqk_eq
    · have hlt_all : ∀ i ≤ k, p i < TOm ∧ q i < TOm := fun i hi => by
        have hqi : q i < TOm := by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hqk_lt
          · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
        exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
      exact hEpq.congr (fun i hi => (if_pos (hlt_all i hi).1).symm)
        (fun i hi => (if_pos (hlt_all i hi).2).symm)
    · rcases (hEpq.shape.le k le_rfl).lt_or_eq with hpk_lt | hpk_eq
      · have hpk_lt_N : p k < LOm + delta N := hN_bound (p k) (inF k le_rfl).1 (hqk_eq ▸ hpk_lt)
        have hqi_lt_N : ∀ i < k, q i < LOm + delta N := fun i hi =>
          hN_bound (q i) (inF i hi.le).2 (hqk_eq ▸ hEpq.shape.right i k hi le_rfl)
        have hlow_E := E_lower_roof hEpq hpk_lt_N.le (hqk_eq ▸ (LOm_add_delta_lt_TOm N).le) hqi_lt_N
        exact hlow_E.congr
          (fun i hi => by
            have hpi_lt : p i < TOm := by
              rcases hi.eq_or_lt with rfl | hlt
              · exact hqk_eq ▸ hpk_lt
              · exact (hEpq.shape.le i hi).trans_lt (hqk_eq ▸ hEpq.shape.right i k hlt le_rfl)
            exact (if_pos hpi_lt).symm)
          (fun i hi => by
            by_cases hik : i = k
            · subst hik; simp [Function.comp, h, hqk_eq]
            · have hqi_lt : q i < TOm := hqk_eq ▸ hEpq.shape.right i k (lt_of_le_of_ne hi hik) le_rfl
              simp [Function.comp, h, hik, hqi_lt])
      · have heq_all : ∀ i ≤ k, p i = q i := fun i hi => by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hpk_eq
          · exact E_eq_at_TOm hEpq hqk_eq hlt
        exact (E.refl hsh_h.left).congr (fun _ _ => rfl) (fun i hi => congrArg h (heq_all i hi))

private lemma shiftChain_lower_all (k : ℕ) :
    ∀ a : ℕ → O, ShiftChain k a → WT k ≤ a (k + 3) := by
  induction k with
  | zero => exact fun _ h => shiftChain_zero_ge h
  | succ k ih => exact fun _ h => (shiftChain_step_lower (wall_WT k) ih h).2

private lemma shiftChain_LT_le (k : ℕ) {a : ℕ → O} (h : ShiftChain (k + 1) a) : LT k ≤ a 0 :=
  (shiftChain_step_lower (wall_WT k) (shiftChain_lower_all k) h).1

/-- The 6-point witness set `{L_ω, L_ω + ε₀·ω, L_ω + ε₀·ω + 1, L_ω + ε₀·ω + 2, T_ω, W_ω}`
simultaneously guards `L_ω`, `T_ω`, and `W_ω` under every `PosMap`. -/
theorem guard_six_points_WOm :
    let V : Finset O := {LOm, LOm + eps0 * ω, LOm + (eps0 * ω + 1), LOm + (eps0 * ω + 2), TOm, WOm}
    ∀ g, PosMap V g → LOm ≤ g LOm ∧ TOm ≤ g TOm ∧ WOm ≤ g WOm := by
  classical
  intro V g hg
  let p0 : O := LOm
  let p1 : O := LOm + eps0 * ω
  let p2 : O := LOm + (eps0 * ω + 1)
  let p3 : O := LOm + (eps0 * ω + 2)
  have h01 : p0 < p1 := by simpa [p0, p1] using add_lt_add_right eps0_mul_omega_pos LOm
  have h12 : p1 < p2 := add_lt_add_right (lt_add_one _) LOm
  have h23 : p2 < p3 := add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) LOm
  have h3T : p3 < TOm := by simpa [p3, delta_zero] using LOm_add_delta_lt_TOm 0
  have hTW : TOm < WOm := lt_add_one TOm
  have hp0V : p0 ∈ V := by simp [V, p0]
  have hp1V : p1 ∈ V := by simp [V, p1]
  have hp2V : p2 ∈ V := by simp [V, p2]
  have hp3V : p3 ∈ V := by simp [V, p3]
  have hTV : TOm ∈ V := by simp [V]
  have hWV : WOm ∈ V := by simp [V]
  set a0 : O := g p0
  set a1 : O := g p1
  set a2 : O := g p2
  set a3 : O := g p3
  set b : O := g TOm
  set c : O := g WOm
  have ha01 : a0 < a1 := hg.mono _ hp0V _ hp1V h01
  have ha12 : a1 < a2 := hg.mono _ hp1V _ hp2V h12
  have ha23 : a2 < a3 := hg.mono _ hp2V _ hp3V h23
  have ha3b : a3 < b := hg.mono _ hp3V _ hTV h3T
  have hbc : b < c := hg.mono _ hTV _ hWV hTW
  have hS : E 1 (fun s => if s = 0 then a1 else a2) (fun s => if s = 0 then a2 else a3) :=
    (hg.keep 1 (fun s => if s = 0 then p1 else p2) (fun s => if s = 0 then p2 else p3)
      (shiftRow_L closedUnderD_LOmTower) (fun s hs => by
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · exact ⟨hp1V, hp2V⟩
        · exact ⟨hp2V, hp3V⟩)).congr
      (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [a1, a2])
      (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [a2, a3])
  have hR : Reach a0 c :=
    (hg.keep 0 (fun _ => p0) (fun _ => WOm) reach_LOm_WOm (fun _ _ => ⟨hp0V, hWV⟩)).congr
      (fun _ _ => rfl) (fun _ _ => rfl)
  let z4 : ℕ → O := fun i => if i = 0 then p0 else if i = 1 then p1 else if i = 2 then p2 else p3
  have hPin0 : E 4 (fun i => if i < 4 then z4 i else TOm) (fun i => if i < 4 then z4 i else WOm) :=
    E_pin_prefix_TOm_WOm
      (fun i j hij hj => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;>
        first | omega | exact h01 | exact h12 | exact h23 | exact h01.trans h12
              | exact h12.trans h23 | exact h01.trans (h12.trans h23))
      (fun i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        · exact (h01.trans (h12.trans h23)).trans h3T
        · exact (h12.trans h23).trans h3T
        · exact h23.trans h3T
        · exact h3T)
  let u4 : ℕ → O := fun i =>
    if i = 0 then a0 else if i = 1 then a1 else if i = 2 then a2 else if i = 3 then a3 else b
  let v4 : ℕ → O := fun i =>
    if i = 0 then a0 else if i = 1 then a1 else if i = 2 then a2 else if i = 3 then a3 else c
  have hPin : E 4 u4 v4 :=
    (hg.keep 4 (fun i => if i < 4 then z4 i else TOm) (fun i => if i < 4 then z4 i else WOm)
      hPin0 (fun i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hp0V, hp0V⟩
        · exact ⟨hp1V, hp1V⟩
        · exact ⟨hp2V, hp2V⟩
        · exact ⟨hp3V, hp3V⟩
        · exact ⟨hTV, hWV⟩)).congr
      (fun i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [Function.comp, z4, u4, a0, a1, a2, a3, b])
      (fun i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [Function.comp, z4, v4, a0, a1, a2, a3, c])
  -- By iterated responses to `hPin`, there are arbitrarily long strictly increasing chains in `[a3, b)`.
  have hchain : ∀ m : ℕ, ∃ seq : ℕ → O, seq 0 = a3 ∧
      (∀ i j, i < j → j ≤ m → seq i < seq j) ∧ seq m < b := by
    intro m
    induction m with
    | zero =>
      exact ⟨fun _ => a3, rfl, fun _ _ hij hj => by omega, ha3b⟩
    | succ m ihm =>
      obtain ⟨seq, hseq0, hseq_mono, hseq_lt⟩ := ihm
      let F : Finset O := insert b ((Finset.range (m + 1)).image seq)
      have hseq_mem : ∀ t ≤ m, seq t ∈ F := fun t ht =>
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)
      have hb_mem : b ∈ F := Finset.mem_insert_self _ _
      have hlowF : ∀ x ∈ F, x < v4 4 := fun x hx => by
        simp only [v4, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
          show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hbc
        · rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          have htm : t ≤ m := by have := Finset.mem_range.mp ht; omega
          have hseq_le : seq t ≤ seq m := by
            rcases htm.eq_or_lt with rfl | hlt
            · exact le_rfl
            · exact (hseq_mono t m hlt le_rfl).le
          exact (hseq_le.trans_lt hseq_lt).trans hbc
      obtain ⟨f, rf⟩ := hPin.respond F hlowF
      have hfa3 : f a3 = a3 := by
        have h := rf.pin 3 (by omega) (by simpa [v4, ← hseq0] using hseq_mem 0 (Nat.zero_le m))
        simpa [u4, v4] using h
      let seq' : ℕ → O := fun t => if t ≤ m then f (seq t) else f b
      refine ⟨seq', ?_, ?_, ?_⟩
      · simp [seq', hseq0, hfa3]
      · intro i j hij hj
        rcases hj.eq_or_lt with rfl | hjlt
        · have him : i ≤ m := by omega
          simp only [seq', if_pos him, if_neg (by omega : ¬ m + 1 ≤ m)]
          have hseq_lt_b : seq i < b := by
            rcases him.eq_or_lt with rfl | hlt
            · exact hseq_lt
            · exact (hseq_mono i m hlt le_rfl).trans hseq_lt
          exact rf.mono _ (hseq_mem i him) _ hb_mem hseq_lt_b
        · have hjm : j ≤ m := by omega
          simp only [seq', if_pos (hij.le.trans hjm), if_pos hjm]
          exact rf.mono _ (hseq_mem i (hij.le.trans hjm)) _ (hseq_mem j hjm) (hseq_mono i j hij hjm)
      · simp only [seq', if_neg (by omega : ¬ m + 1 ≤ m)]
        simpa [u4] using rf.bound b hb_mem
  -- Deduce `LT k ≤ a0` for every `k : ℕ`, hence `LOm ≤ a0`.
  have hLOm_le : LOm ≤ a0 := by
    rw [show LOm = LOmTower from rfl, LOmTower_eq_iSup_LT]
    refine Ordinal.iSup_le fun k => ?_
    obtain ⟨seq, hseq0, hseq_mono, hseq_lt⟩ := hchain (k + 1)
    let ch : ℕ → O := fun i =>
      if i = 0 then a0 else if i = 1 then a1 else if i = 2 then a2 else seq (i - 3)
    have hSC : ShiftChain (k + 1) ch := by
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij hj
        have hch_ge3 : ∀ t, 3 ≤ t → t ≤ k + 4 → ch t = seq (t - 3) := fun t ht _ => by
          dsimp only [ch]; split_ifs <;> first | omega | rfl
        by_cases hi3 : i < 3
        · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · by_cases hj3 : j < 3
            · rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
              · simpa [ch] using ha01
              · simpa [ch] using ha01.trans ha12
            · rw [hch_ge3 j (by omega) hj]
              have hle : a3 ≤ seq (j - 3) := by
                rcases (Nat.zero_le (j - 3)).eq_or_lt with h0 | hpos
                · rw [← h0, hseq0]
                · rw [← hseq0]; exact (hseq_mono 0 (j - 3) hpos (by omega)).le
              simpa [ch] using (ha01.trans (ha12.trans ha23)).trans_le hle
          · by_cases hj3 : j < 3
            · have hj2 : j = 2 := by omega
              subst hj2
              simpa [ch] using ha12
            · rw [hch_ge3 j (by omega) hj]
              have hle : a3 ≤ seq (j - 3) := by
                rcases (Nat.zero_le (j - 3)).eq_or_lt with h0 | hpos
                · rw [← h0, hseq0]
                · rw [← hseq0]; exact (hseq_mono 0 (j - 3) hpos (by omega)).le
              simpa [ch] using (ha12.trans ha23).trans_le hle
          · rw [hch_ge3 j (by omega) hj]
            have hle : a3 ≤ seq (j - 3) := by
              rcases (Nat.zero_le (j - 3)).eq_or_lt with h0 | hpos
              · rw [← h0, hseq0]
              · rw [← hseq0]; exact (hseq_mono 0 (j - 3) hpos (by omega)).le
            simpa [ch] using ha23.trans_le hle
        · rw [hch_ge3 i (by omega) (hij.le.trans hj), hch_ge3 j (by omega) hj]
          exact hseq_mono (i - 3) (j - 3) (by omega) (by omega)
      · exact hS.congr
          (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [ch])
          (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [ch, hseq0])
      · have hseq_le_c : seq (k + 1) ≤ c := hseq_lt.le.trans hbc.le
        have h0_le : a0 ≤ seq (k + 1) := by
          have hle : a3 ≤ seq (k + 1) := by
            rw [← hseq0]; exact (hseq_mono 0 (k + 1) (by omega) le_rfl).le
          exact (ha01.trans (ha12.trans ha23)).le.trans hle
        have hR' := Reach.lower hR h0_le hseq_le_c
        simpa [ch, show k + 1 + 3 ≠ 0 by omega, show k + 1 + 3 ≠ 1 by omega,
          show k + 1 + 3 ≠ 2 by omega] using hR'
    exact shiftChain_LT_le k hSC
  -- From `LOm ≤ a0`, deduce `LOm + delta m < b` for every `m : ℕ`, hence `TOm ≤ b` and `WOm ≤ c`.
  have ha3_ge : LOm + delta 0 ≤ a3 := by
    have hL_le_a1 : LOmTower ≤ a1 := hLOm_le.trans ha01.le
    have h := shiftRow_ge_above_L closedUnderD_LOmTower hS (by simpa using hL_le_a1) (by simp)
    simpa [LOm, delta_zero] using h
  have hTOm_le : TOm ≤ b := by
    rw [show TOm = LOmTower + (eps0 * ω + ω) from rfl, LOmTower_add_omega_eq_iSup]
    refine Ordinal.iSup_le fun k => ?_
    obtain ⟨seq, hseq0, hseq_mono, hseq_lt⟩ := hchain (k + 1)
    have hstep : ∀ t ≤ k + 1, LOm + delta t ≤ seq t := by
      intro t ht
      induction t with
      | zero => simpa [hseq0] using ha3_ge
      | succ t iht =>
        have hprev := iht (by omega)
        have hlt := hseq_mono t (t + 1) (Nat.lt_succ_self t) ht
        have : (LOm + delta t) + 1 ≤ seq (t + 1) := Order.add_one_le_of_lt (hprev.trans_lt hlt)
        simpa [delta_succ, add_assoc] using this
    exact (hstep (k + 1) le_rfl).trans hseq_lt.le
  have hWOm_le : WOm ≤ c := Order.add_one_le_of_lt (hTOm_le.trans_lt hbc)
  exact ⟨hLOm_le, hTOm_le, hWOm_le⟩

theorem guardBoth_LOm_WOm : GuardBoth LOm WOm := by
  let V : Finset O := {LOm, LOm + eps0 * ω, LOm + (eps0 * ω + 1), LOm + (eps0 * ω + 2), TOm, WOm}
  have h01 : LOm < LOm + eps0 * ω := by simpa using add_lt_add_right eps0_mul_omega_pos LOm
  have h12 : LOm + eps0 * ω < LOm + (eps0 * ω + 1) := add_lt_add_right (lt_add_one _) LOm
  have h23 : LOm + (eps0 * ω + 1) < LOm + (eps0 * ω + 2) :=
    add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) LOm
  have h3T : LOm + (eps0 * ω + 2) < TOm := by simpa [delta_zero] using LOm_add_delta_lt_TOm 0
  have hTW : TOm < WOm := lt_add_one TOm
  refine ⟨V, by simp [V], by simp [V], fun z hz => ?_, fun g hg => ?_⟩
  · simp only [V, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ((h01.trans (h12.trans h23)).trans (h3T.trans hTW)).le
    · exact ((h12.trans h23).trans (h3T.trans hTW)).le
    · exact (h23.trans (h3T.trans hTW)).le
    · exact (h3T.trans hTW).le
    · exact hTW.le
    · exact le_rfl
  · obtain ⟨hL, _, hW⟩ := guard_six_points_WOm g hg
    exact ⟨hW, hL⟩

/-- **Main Theorem 3 (Exact First Wall above `L_ω = ε₀ · ω^ω`):**
`Wall (ε₀ · ω^ω + ε₀ · ω + ω + 1)` holds unconditionally in ZFC. -/
theorem wall_WOm : Wall WOm where
  top := guardBoth_LOm_WOm.guard
  still := by
    classical
    intro n x y hE htop i hi hyi
    let V : Finset O := {LOm, LOm + eps0 * ω, LOm + (eps0 * ω + 1), LOm + (eps0 * ω + 2), TOm, WOm}
    have hV_le : ∀ z ∈ V, z ≤ WOm := by
      have h01 : LOm < LOm + eps0 * ω := by simpa using add_lt_add_right eps0_mul_omega_pos LOm
      have h12 : LOm + eps0 * ω < LOm + (eps0 * ω + 1) := add_lt_add_right (lt_add_one _) LOm
      have h23 : LOm + (eps0 * ω + 1) < LOm + (eps0 * ω + 2) :=
        add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) LOm
      have h3T : LOm + (eps0 * ω + 2) < TOm := by simpa [delta_zero] using LOm_add_delta_lt_TOm 0
      have hTW : TOm < WOm := lt_add_one TOm
      intro z hz
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ((h01.trans (h12.trans h23)).trans (h3T.trans hTW)).le
      · exact ((h12.trans h23).trans (h3T.trans hTW)).le
      · exact (h23.trans (h3T.trans hTW)).le
      · exact (h3T.trans hTW).le
      · exact hTW.le
      · exact le_rfl
    have hresp : ∀ F : Finset O, (∀ z ∈ F, z < y n) → LOm ∈ F →
        ∃ f, Response n x y E E F f ∧ LOm ≤ f LOm := by
      intro F hlowF _
      let F' : Finset O := F ∪ V
      have hlowF' : ∀ z ∈ F', z < y n := fun z hz => by
        rcases Finset.mem_union.mp hz with hz | hz
        · exact hlowF z hz
        · exact (hV_le z hz).trans_lt htop
      obtain ⟨f, rf'⟩ := hE.respond F' hlowF'
      have hpm : PosMap V f :=
        ⟨fun a ha b hb hab => rf'.mono a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb) hab,
         fun k a b hEab inV => rf'.keep k a b hEab fun s hs =>
           ⟨Finset.mem_union_right _ (inV s hs).1, Finset.mem_union_right _ (inV s hs).2⟩⟩
      have hL_le := (guard_six_points_WOm f hpm).1
      have rf : Response n x y E E F f :=
        ⟨fun a ha b hb hab => rf'.mono a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb) hab,
         fun z hz hzl => rf'.fix z (Finset.mem_union_left _ hz) hzl,
         fun j hj hmem => rf'.pin j hj (Finset.mem_union_left _ hmem),
         fun z hz => rf'.bound z (Finset.mem_union_left _ hz),
         fun k a b hEab inF => rf'.keep k a b hEab fun s hs =>
           ⟨Finset.mem_union_left _ (inF s hs).1, Finset.mem_union_left _ (inF s hs).2⟩⟩
      exact ⟨f, rf, hL_le⟩
    rcases hyi.lt_or_eq with hyi_lt_W | hyi_eq_W
    · have hyi_le_T : y i ≤ TOm := Order.le_of_lt_add_one hyi_lt_W
      rcases hyi_le_T.lt_or_eq with hyi_lt | hyi_eq
      · exact E_eq_of_lt_L_add_omega_of_resp closedUnderD_LOmTower hE
          ((lt_add_one TOm).trans htop).le hresp hi hyi_lt
      · obtain ⟨f, rf⟩ := hE.respond V (fun z hz => (hV_le z hz).trans_lt htop)
        have hT_le : TOm ≤ f TOm := (guard_six_points_WOm f (posMap_of_response rf)).2.1
        have hpin : f TOm = x i := by rw [← hyi_eq]; exact rf.pin i hi.le (by rw [hyi_eq]; simp [V])
        exact le_antisymm (hE.shape.le i hi.le) (hyi_eq ▸ hpin ▸ hT_le)
    · obtain ⟨f, rf⟩ := hE.respond V (fun z hz => (hV_le z hz).trans_lt htop)
      have hW_le : WOm ≤ f WOm := (guard_six_points_WOm f (posMap_of_response rf)).2.2
      have hpin : f WOm = x i := by rw [← hyi_eq_W]; exact rf.pin i hi.le (by rw [hyi_eq_W]; simp [V])
      exact le_antisymm (hE.shape.le i hi.le) (hyi_eq_W ▸ hpin ▸ hW_le)


/-! ### Section 4: `PumpTuple`, `AgreeBelow` limit lemmas, and the `ω + k` Wall Tower -/

/-- Limit step for `AgreeBelow`: if `A` and `B` agree below cofinally many `r' < R`, they agree
below `R`. -/
theorem agreeBelow_iSup {A B R : O}
    (h : ∀ r < R, ∃ r' < R, r < r' ∧ AgreeBelow A B r') : AgreeBelow A B R where
  iff_E := by
    intro m a b hsh hpos hlt
    obtain ⟨r', _, hbr', hAg⟩ := h (b m) hlt
    exact hAg.iff_E hsh hpos hbr'
  drop_eq_A := by
    intro n u v hsh j hj_pos hj_lt hmin huj hvn_gt hvn_lt hE
    have hsub_lt : v n - A < R := by
      rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact hvn_lt
    obtain ⟨r', _, hr', hAg⟩ := h (v n - A) hsub_lt
    have hvn_lt' : v n < A + r' := by
      rw [← Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact add_lt_add_right hr' A
    exact hAg.drop_eq_A hsh hj_pos hj_lt hmin huj hvn_gt hvn_lt' hE
  drop_gt_A := by
    intro n u v hsh j hj_pos hj_lt hmin huj hvn_lt hE p₀ hp₀
    have hvn_gt : A < v n := huj.trans ((hsh.left j n hj_lt le_rfl).trans_le (hsh.le n le_rfl))
    have hsub_lt : v n - A < R := by
      rw [← add_lt_add_iff_left A, Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact hvn_lt
    obtain ⟨r', _, hr', hAg⟩ := h (v n - A) hsub_lt
    have hvn_lt' : v n < A + r' := by
      rw [← Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact add_lt_add_right hr' A
    exact hAg.drop_gt_A hsh hj_pos hj_lt hmin huj hvn_lt' hE p₀ hp₀
  drop_eq_B := by
    intro n u v hsh j hj_pos hj_lt hmin huj hvn_gt hvn_lt hE
    have hsub_lt : v n - B < R := by
      rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact hvn_lt
    obtain ⟨r', _, hr', hAg⟩ := h (v n - B) hsub_lt
    have hvn_lt' : v n < B + r' := by
      rw [← Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact add_lt_add_right hr' B
    exact hAg.drop_eq_B hsh hj_pos hj_lt hmin huj hvn_gt hvn_lt' hE
  drop_gt_B := by
    intro n u v hsh j hj_pos hj_lt hmin huj hvn_lt hE p₀ hp₀
    have hvn_gt : B < v n := huj.trans ((hsh.left j n hj_lt le_rfl).trans_le (hsh.le n le_rfl))
    have hsub_lt : v n - B < R := by
      rw [← add_lt_add_iff_left B, Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact hvn_lt
    obtain ⟨r', _, hr', hAg⟩ := h (v n - B) hsub_lt
    have hvn_lt' : v n < B + r' := by
      rw [← Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact add_lt_add_right hr' B
    exact hAg.drop_gt_B hsh hj_pos hj_lt hmin huj hvn_lt' hE p₀ hp₀

/-- For any ordinal `L`, `L + (ε₀ · ω + ω) = ⨆ k : ℕ, (L + delta (k + 1))`. -/
lemma L_add_omega_eq_iSup (L : O) :
    L + (eps0 * ω + ω) = ⨆ k : ℕ, (L + delta (k + 1)) := by
  apply le_antisymm
  · rw [← add_assoc]
    have h1 : (L + eps0 * ω) + ω = ⨆ n : ℕ, ((L + eps0 * ω) + (n : O)) := by
      rw [← Ordinal.iSup_natCast, Ordinal.add_iSup]
    rw [h1]
    refine Ordinal.iSup_le fun n => ?_
    refine le_trans ?_ (Ordinal.le_iSup (fun k : ℕ => L + delta (k + 1)) n)
    have hR : L + delta (n + 1) = (L + eps0 * ω) + ((2 : O) + ((n + 1 : ℕ) : O)) := by
      unfold delta
      simp only [add_assoc]
    rw [hR]
    apply add_le_add_right
    have hle : (n : O) ≤ (2 : O) + ((n + 1 : ℕ) : O) := by
      have : (2 : O) + ((n + 1 : ℕ) : O) = ((n + 3 : ℕ) : O) := by norm_cast; omega
      rw [this]; exact Nat.cast_le.mpr (by omega)
    exact hle
  · refine Ordinal.iSup_le fun k => ?_
    exact (add_lt_add_right (delta_lt_eps0_mul_omega_add_omega (k + 1)) L).le

/-- Abstract 6-point pumping tuple: a strictly increasing 6-tuple `(a0, a1, a2, a3, b, c)`
carrying the shift row `E 1 (a1, a2) (a2, a3)`, `Reach a0 c`, and the 4-pin row
`E 4 (a0, a1, a2, a3, b) (a0, a1, a2, a3, c)`. -/
structure PumpTuple (a0 a1 a2 a3 b c : O) : Prop where
  lt01 : a0 < a1
  lt12 : a1 < a2
  lt23 : a2 < a3
  lt3b : a3 < b
  ltbc : b < c
  shift : E 1 (fun s => if s = 0 then a1 else a2) (fun s => if s = 0 then a2 else a3)
  reach : Reach a0 c
  pin : E 4
    (fun i => if i = 0 then a0 else if i = 1 then a1 else if i = 2 then a2 else if i = 3 then a3 else b)
    (fun i => if i = 0 then a0 else if i = 1 then a1 else if i = 2 then a2 else if i = 3 then a3 else c)

lemma PumpTuple.chain {a0 a1 a2 a3 b c : O} (pt : PumpTuple a0 a1 a2 a3 b c) :
    ∀ m : ℕ, ∃ seq : ℕ → O, seq 0 = a3 ∧
      (∀ i j, i < j → j ≤ m → seq i < seq j) ∧ seq m < b := by
  classical
  intro m
  induction m with
  | zero => exact ⟨fun _ => a3, rfl, fun _ _ hij hj => by omega, pt.lt3b⟩
  | succ m ihm =>
    obtain ⟨seq, hseq0, hseq_mono, hseq_lt⟩ := ihm
    let F : Finset O := insert b ((Finset.range (m + 1)).image seq)
    have hseq_mem : ∀ t ≤ m, seq t ∈ F := fun t ht =>
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)
    have hb_mem : b ∈ F := Finset.mem_insert_self _ _
    have hlowF : ∀ x ∈ F, x < c := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact pt.ltbc
      · rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        have htm : t ≤ m := by have := Finset.mem_range.mp ht; omega
        have hseq_le : seq t ≤ seq m := by
          rcases htm.eq_or_lt with rfl | hlt
          · exact le_rfl
          · exact (hseq_mono t m hlt le_rfl).le
        exact (hseq_le.trans_lt hseq_lt).trans pt.ltbc
    obtain ⟨f, rf⟩ := pt.pin.respond F (fun x hx => by simpa using hlowF x hx)
    have hfa3 : f a3 = a3 := by
      have h := rf.pin 3 (by omega) (by simpa [← hseq0] using hseq_mem 0 (Nat.zero_le m))
      simpa using h
    let seq' : ℕ → O := fun t => if t ≤ m then f (seq t) else f b
    refine ⟨seq', by simp [seq', hseq0, hfa3], ?_, ?_⟩
    · intro i j hij hj
      rcases hj.eq_or_lt with rfl | hjlt
      · have him : i ≤ m := by omega
        simp only [seq', if_pos him, if_neg (by omega : ¬ m + 1 ≤ m)]
        have hseq_lt_b : seq i < b := by
          rcases him.eq_or_lt with rfl | hlt
          · exact hseq_lt
          · exact (hseq_mono i m hlt le_rfl).trans hseq_lt
        exact rf.mono _ (hseq_mem i him) _ hb_mem hseq_lt_b
      · have hjm : j ≤ m := by omega
        simp only [seq', if_pos (hij.le.trans hjm), if_pos hjm]
        exact rf.mono _ (hseq_mem i (hij.le.trans hjm)) _ (hseq_mem j hjm) (hseq_mono i j hij hjm)
    · simp only [seq', if_neg (by omega : ¬ m + 1 ≤ m)]
      simpa using rf.bound b hb_mem

lemma PumpTuple.LOm_le {a0 a1 a2 a3 b c : O} (pt : PumpTuple a0 a1 a2 a3 b c) : LOm ≤ a0 := by
  rw [show LOm = LOmTower from rfl, LOmTower_eq_iSup_LT]
  refine Ordinal.iSup_le fun k => ?_
  obtain ⟨seq, hseq0, hseq_mono, hseq_lt⟩ := pt.chain (k + 1)
  let ch : ℕ → O := fun i =>
    if i = 0 then a0 else if i = 1 then a1 else if i = 2 then a2 else seq (i - 3)
  have hSC : ShiftChain (k + 1) ch := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      have hch_ge3 : ∀ t, 3 ≤ t → t ≤ k + 4 → ch t = seq (t - 3) := fun t ht _ => by
        dsimp only [ch]; split_ifs <;> first | omega | rfl
      by_cases hi3 : i < 3
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · by_cases hj3 : j < 3
          · rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
            · simpa [ch] using pt.lt01
            · simpa [ch] using pt.lt01.trans pt.lt12
          · rw [hch_ge3 j (by omega) hj]
            have hle : a3 ≤ seq (j - 3) := by
              rcases (Nat.zero_le (j - 3)).eq_or_lt with h0 | hpos
              · rw [← h0, hseq0]
              · rw [← hseq0]; exact (hseq_mono 0 (j - 3) hpos (by omega)).le
            simpa [ch] using (pt.lt01.trans (pt.lt12.trans pt.lt23)).trans_le hle
        · by_cases hj3 : j < 3
          · have hj2 : j = 2 := by omega
            subst hj2; simpa [ch] using pt.lt12
          · rw [hch_ge3 j (by omega) hj]
            have hle : a3 ≤ seq (j - 3) := by
              rcases (Nat.zero_le (j - 3)).eq_or_lt with h0 | hpos
              · rw [← h0, hseq0]
              · rw [← hseq0]; exact (hseq_mono 0 (j - 3) hpos (by omega)).le
            simpa [ch] using (pt.lt12.trans pt.lt23).trans_le hle
        · rw [hch_ge3 j (by omega) hj]
          have hle : a3 ≤ seq (j - 3) := by
            rcases (Nat.zero_le (j - 3)).eq_or_lt with h0 | hpos
            · rw [← h0, hseq0]
            · rw [← hseq0]; exact (hseq_mono 0 (j - 3) hpos (by omega)).le
          simpa [ch] using pt.lt23.trans_le hle
      · rw [hch_ge3 i (by omega) (hij.le.trans hj), hch_ge3 j (by omega) hj]
        exact hseq_mono (i - 3) (j - 3) (by omega) (by omega)
    · exact pt.shift.congr
        (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [ch])
        (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [ch, hseq0])
    · have hseq_le_c : seq (k + 1) ≤ c := hseq_lt.le.trans pt.ltbc.le
      have h0_le : a0 ≤ seq (k + 1) := by
        have hle : a3 ≤ seq (k + 1) := by
          rw [← hseq0]; exact (hseq_mono 0 (k + 1) (by omega) le_rfl).le
        exact (pt.lt01.trans (pt.lt12.trans pt.lt23)).le.trans hle
      have hR' := Reach.lower pt.reach h0_le hseq_le_c
      simpa [ch, show k + 1 + 3 ≠ 0 by omega, show k + 1 + 3 ≠ 1 by omega,
        show k + 1 + 3 ≠ 2 by omega] using hR'
  exact shiftChain_LT_le k hSC

lemma PumpTuple.above_L {a0 a1 a2 a3 b c L : O} (pt : PumpTuple a0 a1 a2 a3 b c)
    (hL : ClosedUnderD L) (hLa : L ≤ a0) :
    L + (eps0 * ω + ω) ≤ b ∧ L + (eps0 * ω + ω) + 1 ≤ c := by
  have ha3_ge : L + delta 0 ≤ a3 := by
    have h := shiftRow_ge_above_L hL pt.shift (by simpa using hLa.trans pt.lt01.le) (by simp)
    simpa [delta_zero] using h
  have hb_ge : L + (eps0 * ω + ω) ≤ b := by
    rw [L_add_omega_eq_iSup L]
    refine Ordinal.iSup_le fun k => ?_
    obtain ⟨seq, hseq0, hseq_mono, hseq_lt⟩ := pt.chain (k + 1)
    have hstep : ∀ t ≤ k + 1, L + delta t ≤ seq t := by
      intro t ht
      induction t with
      | zero => simpa [hseq0] using ha3_ge
      | succ t iht =>
        have hprev := iht (by omega)
        have hlt := hseq_mono t (t + 1) (Nat.lt_succ_self t) ht
        have : (L + delta t) + 1 ≤ seq (t + 1) := Order.add_one_le_of_lt (hprev.trans_lt hlt)
        simpa [delta_succ, add_assoc] using this
    exact (hstep (k + 1) le_rfl).trans hseq_lt.le
  exact ⟨hb_ge, Order.add_one_le_of_lt (hb_ge.trans_lt pt.ltbc)⟩

/-- For any two `ClosedUnderD` limits `A, B` that both reach `+ (ε₀ · ω + ω)`,
`AgreeBelow A B (ε₀ · ω + ω)` holds. -/
theorem agreeBelow_omega_of_reach {A B : O} (hA : ClosedUnderD A) (hB : ClosedUnderD B)
    (hRA : Reach A (A + (eps0 * ω + ω))) (hRB : Reach B (B + (eps0 * ω + ω))) :
    AgreeBelow A B (eps0 * ω + ω) := by
  have hdelta : ∀ k : ℕ, AgreeBelow A B (delta (k + 1)) := by
    intro k
    induction k with
    | zero => simpa [delta_one] using agreeBelow_base hA hB
    | succ k ih =>
      have hRAk : Reach A (A + delta (k + 1)) :=
        Reach.lower hRA le_self_add (add_le_add_right (delta_lt_eps0_mul_omega_add_omega (k + 1)).le A)
      have hRBk : Reach B (B + delta (k + 1)) :=
        Reach.lower hRB le_self_add (add_le_add_right (delta_lt_eps0_mul_omega_add_omega (k + 1)).le B)
      simpa [delta_succ] using agreeBelow_succ hA hB hRAk hRBk (delta_pos (k + 1)) ih
  refine agreeBelow_iSup fun r hr => ?_
  have hr' : 0 + r < 0 + (eps0 * ω + ω) := by simpa using hr
  rw [L_add_omega_eq_iSup 0, Ordinal.lt_iSup_iff] at hr'
  obtain ⟨k, hk⟩ := hr'
  have hrk : r < delta (k + 1) := by simpa using hk
  exact ⟨delta (k + 1), delta_lt_eps0_mul_omega_add_omega (k + 1), hrk, hdelta k⟩

/-- Any `ClosedUnderD` limit `B` with cofinal walls `w` satisfying `(w + 1) + LOm < B`
reaches `B + delta (j + 1)` for all `j : ℕ`, and hence reaches `B + (ε₀ · ω + ω)`. -/
theorem reach_of_above_LOm_delta {B : O} (hB : ClosedUnderD B)
    (hAbove : ∀ z < B, ∃ w : O, z < w + 1 ∧ Wall w ∧ (w + 1) + LOm < B) (j : ℕ) :
    Reach B (B + delta (j + 1)) := by
  induction j with
  | zero => simpa [delta_one] using reach_L_add_D hB
  | succ j ih =>
    have hA : ClosedUnderD (GeminiClosureEWallTower.LT (j + 1)) := closedUnderD_LT (wall_WT (j + 1))
    have hstep : ∀ r : ℕ, r ≤ j + 1 → AgreeBelow (GeminiClosureEWallTower.LT (j + 1)) B (delta (r + 1)) := by
      intro r hr
      induction r with
      | zero => simpa [delta_one] using agreeBelow_base hA hB
      | succ r ihr =>
        have hAg := ihr (by omega)
        have hRA : Reach (GeminiClosureEWallTower.LT (j + 1)) (GeminiClosureEWallTower.LT (j + 1) + delta (r + 1)) :=
          Reach.lower (reach_LT_WT (j + 1)) le_self_add
            (add_le_add_right (delta_mono (by omega)) (GeminiClosureEWallTower.LT (j + 1)))
        have hRB : Reach B (B + delta (r + 1)) :=
          Reach.lower ih le_self_add (add_le_add_right (delta_mono (by omega)) B)
        simpa [delta_succ] using agreeBelow_succ hA hB hRA hRB (delta_pos (r + 1)) hAg
    have hAg : AgreeBelow (GeminiClosureEWallTower.LT (j + 1)) B (delta (j + 1) + 1) := by
      simpa [delta_succ] using hstep (j + 1) le_rfl
    have hRA : Reach (GeminiClosureEWallTower.LT (j + 1)) (GeminiClosureEWallTower.LT (j + 1) + delta (j + 1)) :=
      Reach.lower (reach_LT_WT (j + 1)) le_self_add
        (add_le_add_right (delta_mono (by omega)) (GeminiClosureEWallTower.LT (j + 1)))
    have hLT_lt_LOm : GeminiClosureEWallTower.LT (j + 1) + delta (j + 1) < LOm := by
      have h1 : GeminiClosureEWallTower.LT (j + 1) + delta (j + 1) < GeminiClosureEWallTower.LT (j + 2) := by
        have hle : GeminiClosureEWallTower.LT (j + 1) + delta (j + 1) ≤ WT (j + 2) :=
          add_le_add_right (delta_mono (by omega)) (GeminiClosureEWallTower.LT (j + 1))
        have h2 : WT (j + 2) < DT (j + 2) := lt_add_one _
        have h3 : DT (j + 2) < DT (j + 2) * ω := by
          have hpos : 0 < DT (j + 2) :=
            (zero_le : (0 : O) ≤ WT (j + 2)).trans_lt (lt_add_one _)
          have := (Ordinal.isNormal_mul_right hpos).strictMono (Ordinal.natCast_lt_omega0 1)
          simpa using this
        exact (hle.trans_lt h2).trans h3
      exact h1.trans_le (by rw [show LOm = LOmTower from rfl, LOmTower_eq_iSup_LT]; exact Ordinal.le_iSup GeminiClosureEWallTower.LT (j + 2))
    have hBlocks : ∀ z < B, ∃ w : O, z < w + 1 ∧ Wall w ∧
        (w + 1) + (GeminiClosureEWallTower.LT (j + 1) + delta (j + 1)) < B := fun z hz => by
      obtain ⟨w, hzw, hW, hlt⟩ := hAbove z hz
      exact ⟨w, hzw, hW, (add_lt_add_right hLT_lt_LOm (w + 1)).trans hlt⟩
    simpa [delta_succ, add_assoc] using reach_of_blocks hA hB hRA hAg hBlocks

theorem reach_of_above_LOm_omega {B : O} (hB : ClosedUnderD B)
    (hAbove : ∀ z < B, ∃ w : O, z < w + 1 ∧ Wall w ∧ (w + 1) + LOm < B) :
    Reach B (B + (eps0 * ω + ω)) := by
  classical
  have hsh : Shape 0 (fun _ => B) (fun _ => B + (eps0 * ω + ω)) :=
    ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => le_self_add⟩
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  have hF_bound : ∃ k : ℕ, ∀ z ∈ F, z < B + delta (k + 1) := by
    by_cases hne : F.Nonempty
    · have hmax := hlow (F.max' hne) (F.max'_mem hne)
      rw [L_add_omega_eq_iSup B, Ordinal.lt_iSup_iff] at hmax
      obtain ⟨k, hk⟩ := hmax
      exact ⟨k, fun z hz => (F.le_max' z hz).trans_lt hk⟩
    · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hne⟩
  obtain ⟨k, hk⟩ := hF_bound
  obtain ⟨f, rf⟩ := (reach_of_above_LOm_delta hB hAbove k).respond F hk
  exact ⟨f, rf.mono, rf.fix,
    fun i hi hmem => by obtain rfl := Nat.le_zero.mp hi; exact absurd (hlow _ hmem) (lt_irrefl _),
    rf.bound, rf.keep⟩

/-! #### Definitions of the `ω + k` Wall Tower -/

/-- Offset of the first wall at level `ω + k`: `ε₀ · ω + ω + 1 + k`. -/
noncomputable def deltaOm (k : ℕ) : O := (eps0 * ω + ω) + 1 + (k : O)

lemma deltaOm_zero : deltaOm 0 = (eps0 * ω + ω) + 1 := by simp [deltaOm]

lemma deltaOm_succ (k : ℕ) : deltaOm (k + 1) = deltaOm k + 1 := by
  unfold deltaOm; push_cast; simp only [add_assoc]

lemma deltaOm_pos (k : ℕ) : 0 < deltaOm k :=
  (eps0_mul_omega_pos.trans_le le_self_add).trans_le (le_self_add.trans le_self_add)

lemma deltaOm_mono {j k : ℕ} (h : j ≤ k) : deltaOm j ≤ deltaOm k :=
  add_le_add_right (Nat.cast_le.mpr h) _

lemma deltaOm_lt_eps0_mul_opow (k : ℕ) : deltaOm k < eps0 * (ω ^ (ω + (k : O))) := by
  have h1 : deltaOm k < eps0 * (ω ^ (3 : O)) := by
    unfold deltaOm
    have hlt_om : ω < eps0 * ω := by
      have h1' : ω < eps0 := by simpa [omegaTower] using omegaTower_lt_eps0 1
      have h2' : (2 : O) ≤ ω := (Ordinal.natCast_lt_omega0 2).le
      calc ω < ω * (2 : O) := by
              have h := (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (by norm_num : (1 : O) < 2)
              rwa [mul_one] at h
        _ = ω + ω := by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
        _ ≤ eps0 + eps0 := add_le_add h1'.le h1'.le
        _ = eps0 * (2 : O) := by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
        _ ≤ eps0 * ω := mul_le_mul_right h2' eps0
    have hlt1 : eps0 * ω + ω < eps0 * (ω ^ (2 : O)) := by
      calc eps0 * ω + ω
          < eps0 * ω + eps0 * ω := add_lt_add_right hlt_om (eps0 * ω)
        _ = eps0 * (ω * (2 : O)) := by
            rw [← mul_assoc, show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
        _ < eps0 * (ω * ω) :=
            (Ordinal.isNormal_mul_right eps0_pos).strictMono
              ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (Ordinal.natCast_lt_omega0 2))
        _ = eps0 * (ω ^ (2 : O)) := by
            rw [show (2 : O) = (1 : O) + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
    have h1k : (1 : O) + (k : O) < eps0 * (ω ^ (2 : O)) := by
      have hnat : (1 : O) + (k : O) = ((k + 1 : ℕ) : O) := by norm_cast; omega
      rw [hnat]
      exact (Ordinal.natCast_lt_omega0 (k + 1)).trans (hlt_om.trans (le_self_add.trans_lt hlt1))
    calc (eps0 * ω + ω) + 1 + (k : O)
        = (eps0 * ω + ω) + (1 + (k : O)) := add_assoc _ _ _
      _ < (eps0 * ω + ω) + eps0 * (ω ^ (2 : O)) := add_lt_add_right h1k _
      _ ≤ eps0 * (ω ^ (2 : O)) + eps0 * (ω ^ (2 : O)) := add_le_add_left hlt1.le _
      _ = eps0 * (ω ^ (2 : O) * (2 : O)) := by
          rw [← mul_assoc, show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
      _ < eps0 * (ω ^ (2 : O) * ω) :=
          (Ordinal.isNormal_mul_right eps0_pos).strictMono
            ((Ordinal.isNormal_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)).strictMono
              (Ordinal.natCast_lt_omega0 2))
      _ = eps0 * (ω ^ (3 : O)) := by
          rw [show (3 : O) = (2 : O) + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
  have h2 : eps0 * (ω ^ (3 : O)) < eps0 * (ω ^ (ω + (k : O))) :=
    (Ordinal.isNormal_mul_right eps0_pos).strictMono
      ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
        ((Ordinal.natCast_lt_omega0 3).trans_le le_self_add))
  exact h1.trans h2

/-- The `ω + k` tower of wall limits `LOmK k = ε₀ · ω^(ω + k)`. -/
noncomputable def LOmK : ℕ → O
  | 0 => LOm
  | k + 1 => (LOmK k + deltaOm k + 1) * ω

/-- The exact first wall above `LOmK k`: `WOmK k = LOmK k + (ε₀ · ω + ω + 1 + k)`. -/
noncomputable def WOmK (k : ℕ) : O := LOmK k + deltaOm k

/-- The period above `WOmK k`: `DOmK k = WOmK k + 1`. -/
noncomputable def DOmK (k : ℕ) : O := WOmK k + 1

lemma LOmK_succ (k : ℕ) : LOmK (k + 1) = DOmK k * ω := rfl

lemma WOmK_zero : WOmK 0 = WOm := by
  unfold WOmK LOmK deltaOm WOm TOm; simp [add_assoc]

/-- Exact Cantor normal form `LOmK k = ε₀ · ω^(ω + k)` for every `k : ℕ`. -/
theorem LOmK_eq (k : ℕ) : LOmK k = eps0 * (ω ^ (ω + (k : O))) := by
  induction k with
  | zero => simp [LOmK, LOm, LOmTower]
  | succ k ih =>
    rw [LOmK_succ, DOmK, WOmK, ih]
    have h1 : eps0 * (ω ^ (ω + (k : O))) ≤ eps0 * (ω ^ (ω + (k : O))) + deltaOm k + 1 :=
      le_self_add.trans (lt_add_one _).le
    have hdelta1 : deltaOm k + 1 < eps0 * (ω ^ (ω + (k : O))) := by
      have h1' : deltaOm k + 1 < eps0 * (ω ^ (3 : O)) := by
        rw [← deltaOm_succ]
        -- Use 3 < ω directly from `deltaOm (k+1) < eps0 * ω^3`
        have hlt_om : ω < eps0 * ω := by
          have h1'' : ω < eps0 := by simpa [omegaTower] using omegaTower_lt_eps0 1
          have h2'' : (2 : O) ≤ ω := (Ordinal.natCast_lt_omega0 2).le
          calc ω < ω * (2 : O) := by
                  have h := (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (by norm_num : (1 : O) < 2)
                  rwa [mul_one] at h
            _ = ω + ω := by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
            _ ≤ eps0 + eps0 := add_le_add h1''.le h1''.le
            _ = eps0 * (2 : O) := by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
            _ ≤ eps0 * ω := mul_le_mul_right h2'' eps0
        have hlt1 : eps0 * ω + ω < eps0 * (ω ^ (2 : O)) := by
          calc eps0 * ω + ω
              < eps0 * ω + eps0 * ω := add_lt_add_right hlt_om (eps0 * ω)
            _ = eps0 * (ω * (2 : O)) := by
                rw [← mul_assoc, show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
            _ < eps0 * (ω * ω) :=
                (Ordinal.isNormal_mul_right eps0_pos).strictMono
                  ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (Ordinal.natCast_lt_omega0 2))
            _ = eps0 * (ω ^ (2 : O)) := by
                rw [show (2 : O) = (1 : O) + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
        have h1k : (1 : O) + ((k + 1 : ℕ) : O) < eps0 * (ω ^ (2 : O)) := by
          have hnat : (1 : O) + ((k + 1 : ℕ) : O) = ((k + 2 : ℕ) : O) := by norm_cast; omega
          rw [hnat]
          exact (Ordinal.natCast_lt_omega0 (k + 2)).trans (hlt_om.trans (le_self_add.trans_lt hlt1))
        unfold deltaOm
        calc (eps0 * ω + ω) + 1 + ((k + 1 : ℕ) : O)
            = (eps0 * ω + ω) + (1 + ((k + 1 : ℕ) : O)) := add_assoc _ _ _
          _ < (eps0 * ω + ω) + eps0 * (ω ^ (2 : O)) := add_lt_add_right h1k _
          _ ≤ eps0 * (ω ^ (2 : O)) + eps0 * (ω ^ (2 : O)) := add_le_add_left hlt1.le _
          _ = eps0 * (ω ^ (2 : O) * (2 : O)) := by
              rw [← mul_assoc, show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
          _ < eps0 * (ω ^ (2 : O) * ω) :=
              (Ordinal.isNormal_mul_right eps0_pos).strictMono
                ((Ordinal.isNormal_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)).strictMono
                  (Ordinal.natCast_lt_omega0 2))
          _ = eps0 * (ω ^ (3 : O)) := by
              rw [show (3 : O) = (2 : O) + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
      exact h1'.trans ((Ordinal.isNormal_mul_right eps0_pos).strictMono
        ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
          ((Ordinal.natCast_lt_omega0 3).trans_le le_self_add)))
    have h2' : eps0 * (ω ^ (ω + (k : O))) + deltaOm k + 1 < eps0 * (ω ^ (ω + (k : O))) * (2 : O) := by
      have hmul2 : eps0 * (ω ^ (ω + (k : O))) * (2 : O) =
          eps0 * (ω ^ (ω + (k : O))) + eps0 * (ω ^ (ω + (k : O))) := by
        rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
      rw [hmul2, add_assoc]
      exact add_lt_add_right hdelta1 _
    have hle := mul_le_mul_left h1 ω
    have hge : (eps0 * (ω ^ (ω + (k : O))) + deltaOm k + 1) * ω ≤ eps0 * (ω ^ (ω + (k : O))) * ω := by
      calc (eps0 * (ω ^ (ω + (k : O))) + deltaOm k + 1) * ω
          ≤ (eps0 * (ω ^ (ω + (k : O))) * (2 : O)) * ω := mul_le_mul_left h2'.le ω
        _ = eps0 * (ω ^ (ω + (k : O))) * ((2 : O) * ω) := mul_assoc _ _ _
        _ = eps0 * (ω ^ (ω + (k : O))) * ω := by
            have h2w : ((2 : ℕ) : O) * ω = ω := Ordinal.natCast_mul_omega0 (by norm_num : 0 < 2)
            simpa using congrArg (eps0 * (ω ^ (ω + (k : O))) * ·) h2w
    calc (eps0 * (ω ^ (ω + (k : O))) + deltaOm k + 1) * ω
        = eps0 * (ω ^ (ω + (k : O))) * ω := le_antisymm hge hle
      _ = eps0 * (ω ^ (ω + (k : O)) * ω) := mul_assoc _ _ _
      _ = eps0 * (ω ^ ((ω + (k : O)) + 1)) := by
          rw [show ω ^ ((ω + (k : O)) + 1) = ω ^ (ω + (k : O)) * ω by
            rw [Ordinal.opow_add, Ordinal.opow_one]]
      _ = eps0 * (ω ^ (ω + ((k + 1 : ℕ) : O))) := by push_cast; rw [add_assoc]

/-- `PumpChain k a`: the `(6 + k)`-point chain witnessing `LOmK k ≤ a 0` and `WOmK k ≤ a (5 + k)`. -/
structure PumpChain (k : ℕ) (a : ℕ → O) : Prop where
  strict : ∀ i j, i < j → j ≤ 5 + k → a i < a j
  shift : E 1 (fun s => if s = 0 then a 1 else a 2) (fun s => if s = 0 then a 2 else a 3)
  pin : E 4
    (fun i => if i = 0 then a 0 else if i = 1 then a 1 else if i = 2 then a 2 else if i = 3 then a 3 else a 4)
    (fun i => if i = 0 then a 0 else if i = 1 then a 1 else if i = 2 then a 2 else if i = 3 then a 3 else a 5)
  reach : Reach (a 0) (a (5 + k))

lemma PumpChain.toTuple {k : ℕ} {a : ℕ → O} (hc : PumpChain k a) :
    PumpTuple (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) where
  lt01 := hc.strict 0 1 (by omega) (by omega)
  lt12 := hc.strict 1 2 (by omega) (by omega)
  lt23 := hc.strict 2 3 (by omega) (by omega)
  lt3b := hc.strict 3 4 (by omega) (by omega)
  ltbc := hc.strict 4 5 (by omega) (by omega)
  shift := hc.shift
  reach := Reach.lower hc.reach (hc.strict 0 5 (by omega) (by omega)).le (by
    rcases (Nat.zero_le k).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact (hc.strict 5 (5 + k) (by omega) le_rfl).le)
  pin := hc.pin

lemma PumpChain.sub_wall {k : ℕ} {a : ℕ → O} (hc : PumpChain k a) {w : O} (hW : Wall w)
    (hge : w + 1 ≤ a 0) : PumpChain k (fun i => a i - (w + 1)) := by
  have hge_all : ∀ i ≤ 5 + k, w + 1 ≤ a i := fun i hi => by
    rcases (Nat.zero_le i).eq_or_lt with h0 | hpos
    · simpa [← h0] using hge
    · exact hge.trans (hc.strict 0 i hpos hi).le
  have hshW := wall_shift hW
  have hadd_cancel : ∀ i ≤ 5 + k, (w + 1) + (a i - (w + 1)) = a i := fun i hi =>
    Ordinal.add_sub_cancel_of_le (hge_all i hi)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    rw [← add_lt_add_iff_left (w + 1), hadd_cancel i (hij.le.trans hj), hadd_cancel j hj]
    exact hc.strict i j hij hj
  · exact (hshW 1
      (fun s => if s = 0 then a 1 - (w + 1) else a 2 - (w + 1))
      (fun s => if s = 0 then a 2 - (w + 1) else a 3 - (w + 1))).mp
      (hc.shift.congr
        (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
          simp [hadd_cancel 1 (by omega), hadd_cancel 2 (by omega)])
        (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
          simp [hadd_cancel 2 (by omega), hadd_cancel 3 (by omega)]))
  · exact (hshW 4
      (fun i => if i = 0 then a 0 - (w + 1) else if i = 1 then a 1 - (w + 1)
        else if i = 2 then a 2 - (w + 1) else if i = 3 then a 3 - (w + 1) else a 4 - (w + 1))
      (fun i => if i = 0 then a 0 - (w + 1) else if i = 1 then a 1 - (w + 1)
        else if i = 2 then a 2 - (w + 1) else if i = 3 then a 3 - (w + 1) else a 5 - (w + 1))).mp
      (hc.pin.congr
        (fun i hi => by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
          simp [hadd_cancel 0 (by omega), hadd_cancel 1 (by omega), hadd_cancel 2 (by omega),
                hadd_cancel 3 (by omega), hadd_cancel 4 (by omega)])
        (fun i hi => by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
          simp [hadd_cancel 0 (by omega), hadd_cancel 1 (by omega), hadd_cancel 2 (by omega),
                hadd_cancel 3 (by omega), hadd_cancel 5 (by omega)]))
  · exact (hshW 0 (fun _ => a 0 - (w + 1)) (fun _ => a (5 + k) - (w + 1))).mp
      (hc.reach.congr
        (fun _ _ => (hadd_cancel 0 (by omega)).symm)
        (fun _ _ => (hadd_cancel (5 + k) le_rfl).symm))

/-- Inductive invariant for the `ω + k` wall tower. -/
structure TowerOmInv (k : ℕ) : Prop where
  closed : ClosedUnderD (LOmK k)
  reach : Reach (LOmK k) (WOmK k)
  pin4 : E 4
    (fun i => if i = 0 then LOmK k else if i = 1 then LOmK k + eps0 * ω
      else if i = 2 then LOmK k + (eps0 * ω + 1) else if i = 3 then LOmK k + (eps0 * ω + 2)
      else LOmK k + (eps0 * ω + ω))
    (fun i => if i = 0 then LOmK k else if i = 1 then LOmK k + eps0 * ω
      else if i = 2 then LOmK k + (eps0 * ω + 1) else if i = 3 then LOmK k + (eps0 * ω + 2)
      else LOmK k + (eps0 * ω + ω) + 1)
  wall : Wall (WOmK k)
  pump_lower : ∀ a : ℕ → O, PumpChain k a → LOmK k ≤ a 0 ∧ WOmK k ≤ a (5 + k)

private lemma wall_DOmK_mul_add_iff_of {k : ℕ} (hW : Wall (WOmK k)) (n : ℕ) (r : O) :
    Wall (DOmK k * (n : O) + r) ↔ Wall r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    have hmul : DOmK k * ((n + 1 : ℕ) : O) + r = DOmK k * (n : O) + (DOmK k + r) := by
      push_cast; rw [mul_add, mul_one, add_assoc]
    rw [hmul, ih (DOmK k + r)]
    exact wall_add hW

/-- Full inductive proof of the `ω + k` wall tower for every `k : ℕ`. -/
theorem towerOm_inv (k : ℕ) : TowerOmInv k := by
  induction k with
  | zero =>
    have hpin4 : E 4
        (fun i => if i = 0 then LOm else if i = 1 then LOm + eps0 * ω
          else if i = 2 then LOm + (eps0 * ω + 1) else if i = 3 then LOm + (eps0 * ω + 2)
          else TOm)
        (fun i => if i = 0 then LOm else if i = 1 then LOm + eps0 * ω
          else if i = 2 then LOm + (eps0 * ω + 1) else if i = 3 then LOm + (eps0 * ω + 2)
          else WOm) := by
      let z4 : ℕ → O := fun i =>
        if i = 0 then LOm else if i = 1 then LOm + eps0 * ω
        else if i = 2 then LOm + (eps0 * ω + 1) else LOm + (eps0 * ω + 2)
      have h01 : LOm < LOm + eps0 * ω := by simpa using add_lt_add_right eps0_mul_omega_pos LOm
      have h12 : LOm + eps0 * ω < LOm + (eps0 * ω + 1) := add_lt_add_right (lt_add_one _) LOm
      have h23 : LOm + (eps0 * ω + 1) < LOm + (eps0 * ω + 2) :=
        add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) LOm
      have h3T : LOm + (eps0 * ω + 2) < TOm := by simpa [delta_zero] using LOm_add_delta_lt_TOm 0
      exact (E_pin_prefix_TOm_WOm (r := 4) (z := z4)
        (fun i j hij hj => by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;>
          first | omega | exact h01 | exact h12 | exact h23 | exact h01.trans h12
                | exact h12.trans h23 | exact h01.trans (h12.trans h23))
        (fun i hi => by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
          · exact (h01.trans (h12.trans h23)).trans h3T
          · exact (h12.trans h23).trans h3T
          · exact h23.trans h3T
          · exact h3T)).congr
        (fun i hi => by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> simp [z4])
        (fun i hi => by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> simp [z4])
    refine ⟨closedUnderD_LOmTower, ?_, ?_, ?_, ?_⟩
    · simpa [WOmK_zero, LOmK] using reach_LOm_WOm
    · simpa [LOmK, TOm, WOm] using hpin4
    · simpa [WOmK_zero] using wall_WOm
    · intro a hc
      have pt := hc.toTuple
      have hL := pt.LOm_le
      have hW := (pt.above_L closedUnderD_LOmTower hL).2
      exact ⟨hL, by simpa [WOmK_zero, WOm, TOm, LOm] using hW⟩
  | succ k ih =>
    have hDOmK_pos : 0 < DOmK k :=
      (zero_le : (0 : O) ≤ LOmK k).trans_lt
        ((lt_add_of_pos_right _ (deltaOm_pos k)).trans (lt_add_one _))
    have hD_lt_DOmK : D < DOmK k := by
      have h1 : D < deltaOm k :=
        (delta_one ▸ delta_lt_eps0_mul_omega_add_omega 1).trans
          ((lt_add_one _).trans_le le_self_add)
      exact (h1.trans_le le_add_self).trans (lt_add_one _)
    -- 1. `ClosedUnderD (LOmK (k + 1))`
    have hclosed : ClosedUnderD (LOmK (k + 1)) := by
      refine ⟨mul_pos hDOmK_pos Ordinal.omega0_pos, ?_⟩
      intro α hα
      rw [LOmK_succ, ← Ordinal.iSup_natCast, Ordinal.mul_iSup, Ordinal.lt_iSup_iff] at hα
      obtain ⟨n, hn⟩ := hα
      refine ⟨DOmK k * (n : O) + WOmK k, hn.le.trans le_self_add,
        (wall_DOmK_mul_add_iff_of ih.wall n (WOmK k)).mpr ih.wall, ?_⟩
      have h1 : DOmK k * (n : O) + WOmK k + 1 + D < DOmK k * ((n + 2 : ℕ) : O) := by
        have hmul : DOmK k * ((n + 2 : ℕ) : O) = DOmK k * (n : O) + DOmK k + DOmK k := by
          have hcast : ((n + 2 : ℕ) : O) = (n : O) + 1 + 1 := by norm_cast
          rw [hcast, mul_add, mul_add, mul_one]
        rw [hmul, show DOmK k * (n : O) + WOmK k + 1 = DOmK k * (n : O) + DOmK k from by rw [add_assoc]; rfl]
        exact add_lt_add_right hD_lt_DOmK _
      exact h1.trans ((Ordinal.isNormal_mul_right hDOmK_pos).strictMono (Ordinal.natCast_lt_omega0 (n + 2)))
    -- 2. Cofinal block property for `LOmK (k + 1)`
    have hBlocks_W : ∀ z < LOmK (k + 1), ∃ w : O, z < w + 1 ∧ Wall w ∧ (w + 1) + WOmK k < LOmK (k + 1) := by
      intro z hz
      rw [LOmK_succ, ← Ordinal.iSup_natCast, Ordinal.mul_iSup, Ordinal.lt_iSup_iff] at hz
      obtain ⟨n, hn⟩ := hz
      refine ⟨DOmK k * (n : O) + WOmK k, ?_,
        (wall_DOmK_mul_add_iff_of ih.wall n (WOmK k)).mpr ih.wall, ?_⟩
      · exact hn.trans ((lt_add_of_pos_right _ (by
          have : 0 < WOmK k := (zero_le : (0 : O) ≤ LOmK k).trans_lt (lt_add_of_pos_right _ (deltaOm_pos k))
          exact this)).trans (lt_add_one _))
      · have h1 : (DOmK k * (n : O) + WOmK k + 1) + WOmK k < DOmK k * ((n + 2 : ℕ) : O) := by
          have hmul : DOmK k * ((n + 2 : ℕ) : O) = DOmK k * (n : O) + DOmK k + DOmK k := by
            have hcast : ((n + 2 : ℕ) : O) = (n : O) + 1 + 1 := by norm_cast
            rw [hcast, mul_add, mul_add, mul_one]
          rw [hmul, show DOmK k * (n : O) + WOmK k + 1 = DOmK k * (n : O) + DOmK k from by rw [add_assoc]; rfl]
          exact add_lt_add_right (lt_add_one (WOmK k)) _
        exact h1.trans ((Ordinal.isNormal_mul_right hDOmK_pos).strictMono (Ordinal.natCast_lt_omega0 (n + 2)))
    have hLOm_le_LOmK : LOm ≤ LOmK k := by
      rw [LOmK_eq k, show LOm = eps0 * (ω ^ ω) from rfl]
      exact mul_le_mul_right ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone le_self_add) eps0
    have hAbove_LOm : ∀ z < LOmK (k + 1), ∃ w : O, z < w + 1 ∧ Wall w ∧ (w + 1) + LOm < LOmK (k + 1) := by
      intro z hz
      obtain ⟨w, hzw, hW, hlt⟩ := hBlocks_W z hz
      exact ⟨w, hzw, hW, (add_lt_add_right (hLOm_le_LOmK.trans_lt (lt_add_of_pos_right _ (deltaOm_pos k))) (w + 1)).trans hlt⟩
    -- 3. Bootstrap `AgreeBelow (LOmK k) (LOmK (k + 1))` and `Reach (LOmK (k + 1))` up to `deltaOm (k + 1)`
    have hR_om_k : Reach (LOmK k) (LOmK k + (eps0 * ω + ω)) :=
      Reach.lower ih.reach le_self_add (add_le_add_right ((lt_add_one _).le.trans le_self_add) (LOmK k))
    have hR_om_next : Reach (LOmK (k + 1)) (LOmK (k + 1) + (eps0 * ω + ω)) :=
      reach_of_above_LOm_omega hclosed hAbove_LOm
    have hAg_om : AgreeBelow (LOmK k) (LOmK (k + 1)) (eps0 * ω + ω) :=
      agreeBelow_omega_of_reach ih.closed hclosed hR_om_k hR_om_next
    have hstep_om : ∀ r : ℕ, r ≤ k + 1 →
        AgreeBelow (LOmK k) (LOmK (k + 1)) ((eps0 * ω + ω) + (r : O) + 1) ∧
        Reach (LOmK (k + 1)) (LOmK (k + 1) + ((eps0 * ω + ω) + (r : O) + 1)) := by
      intro r hr
      induction r with
      | zero =>
        have hAg1 : AgreeBelow (LOmK k) (LOmK (k + 1)) ((eps0 * ω + ω) + 1) :=
          agreeBelow_succ ih.closed hclosed hR_om_k hR_om_next (eps0_mul_omega_pos.trans_le le_self_add) hAg_om
        have hBlk0 : ∀ z < LOmK (k + 1), ∃ w : O, z < w + 1 ∧ Wall w ∧
            (w + 1) + (LOmK k + (eps0 * ω + ω)) < LOmK (k + 1) := fun z hz => by
          obtain ⟨w, hzw, hW, hlt⟩ := hBlocks_W z hz
          have hltW : LOmK k + (eps0 * ω + ω) < WOmK k :=
            add_lt_add_right ((lt_add_one _).trans_le le_self_add) (LOmK k)
          exact ⟨w, hzw, hW, (add_lt_add_right hltW (w + 1)).trans hlt⟩
        have hR1 : Reach (LOmK (k + 1)) (LOmK (k + 1) + ((eps0 * ω + ω) + 1)) := by
          simpa [add_assoc] using reach_of_blocks ih.closed hclosed hR_om_k hAg1 hBlk0
        simpa using ⟨hAg1, hR1⟩
      | succ r ihr =>
        obtain ⟨hAg_prev, hR_prev⟩ := ihr (by omega)
        have hle_delta : (eps0 * ω + ω) + (r : O) + 1 ≤ deltaOm k := by
          unfold deltaOm
          rw [add_assoc (eps0 * ω + ω), add_assoc (eps0 * ω + ω)]
          apply add_le_add_right
          have h1 : (r : O) + 1 = ((r + 1 : ℕ) : O) := by norm_cast
          have h2 : (1 : O) + (k : O) = ((k + 1 : ℕ) : O) := by norm_cast; omega
          rw [h1, h2]; exact Nat.cast_le.mpr (by omega)
        have hRA_r : Reach (LOmK k) (LOmK k + ((eps0 * ω + ω) + (r : O) + 1)) :=
          Reach.lower ih.reach le_self_add (add_le_add_right hle_delta (LOmK k))
        have hpos_r : 0 < (eps0 * ω + ω) + (r : O) + 1 :=
          (eps0_mul_omega_pos.trans_le le_self_add).trans_le (le_self_add.trans (lt_add_one _).le)
        have hAg_next : AgreeBelow (LOmK k) (LOmK (k + 1)) ((eps0 * ω + ω) + ((r + 1 : ℕ) : O) + 1) := by
          have h := agreeBelow_succ ih.closed hclosed hRA_r hR_prev hpos_r hAg_prev
          have heq : (eps0 * ω + ω) + (r : O) + 1 + 1 = (eps0 * ω + ω) + ((r + 1 : ℕ) : O) + 1 := by
            push_cast; simp only [add_assoc]
          rwa [heq] at h
        have hBlk_r : ∀ z < LOmK (k + 1), ∃ w : O, z < w + 1 ∧ Wall w ∧
            (w + 1) + (LOmK k + ((eps0 * ω + ω) + (r : O) + 1)) < LOmK (k + 1) := fun z hz => by
          obtain ⟨w, hzw, hW, hlt⟩ := hBlocks_W z hz
          have hleW : LOmK k + ((eps0 * ω + ω) + (r : O) + 1) ≤ WOmK k :=
            add_le_add_right hle_delta (LOmK k)
          exact ⟨w, hzw, hW, (add_le_add_right hleW (w + 1)).trans_lt hlt⟩
        have hR_next : Reach (LOmK (k + 1)) (LOmK (k + 1) + ((eps0 * ω + ω) + ((r + 1 : ℕ) : O) + 1)) := by
          have hAg_eq : AgreeBelow (LOmK k) (LOmK (k + 1)) (((eps0 * ω + ω) + (r : O) + 1) + 1) := by
            have heq : (eps0 * ω + ω) + (r : O) + 1 + 1 = (eps0 * ω + ω) + ((r + 1 : ℕ) : O) + 1 := by
              push_cast; simp only [add_assoc]
            rwa [heq]
          have h := reach_of_blocks ih.closed hclosed hRA_r hAg_eq hBlk_r
          have heq : LOmK (k + 1) + ((eps0 * ω + ω) + (r : O) + 1) + 1 =
              LOmK (k + 1) + ((eps0 * ω + ω) + ((r + 1 : ℕ) : O) + 1) := by
            push_cast; simp only [add_assoc]
          rwa [heq] at h
        exact ⟨hAg_next, hR_next⟩
    have heq_delta : (eps0 * ω + ω) + ((k + 1 : ℕ) : O) + 1 = deltaOm (k + 1) := by
      unfold deltaOm
      rw [add_assoc (eps0 * ω + ω), add_assoc (eps0 * ω + ω)]
      congr 1
      have h1 : ((k + 1 : ℕ) : O) + (1 : O) = ((k + 2 : ℕ) : O) := by norm_cast
      have h2 : (1 : O) + ((k + 1 : ℕ) : O) = ((k + 2 : ℕ) : O) := by norm_cast; omega
      rw [h1, h2]
    have hAg_full : AgreeBelow (LOmK k) (LOmK (k + 1)) (deltaOm (k + 1)) := by
      have h := (hstep_om (k + 1) le_rfl).1
      rwa [heq_delta] at h
    have hreach : Reach (LOmK (k + 1)) (WOmK (k + 1)) := by
      have h := (hstep_om (k + 1) le_rfl).2
      unfold WOmK; rwa [heq_delta] at h
    -- 4. Transfer `pin4` from `LOmK k` to `LOmK (k + 1)` via `hAg_full.iff_E`
    have hpin4 : E 4
        (fun i => if i = 0 then LOmK (k + 1) else if i = 1 then LOmK (k + 1) + eps0 * ω
          else if i = 2 then LOmK (k + 1) + (eps0 * ω + 1) else if i = 3 then LOmK (k + 1) + (eps0 * ω + 2)
          else LOmK (k + 1) + (eps0 * ω + ω))
        (fun i => if i = 0 then LOmK (k + 1) else if i = 1 then LOmK (k + 1) + eps0 * ω
          else if i = 2 then LOmK (k + 1) + (eps0 * ω + 1) else if i = 3 then LOmK (k + 1) + (eps0 * ω + 2)
          else LOmK (k + 1) + (eps0 * ω + ω) + 1) := by
      let a_off : ℕ → O := fun i =>
        if i = 0 then 0 else if i = 1 then eps0 * ω else if i = 2 then eps0 * ω + 1
        else if i = 3 then eps0 * ω + 2 else eps0 * ω + ω
      let b_off : ℕ → O := fun i =>
        if i = 0 then 0 else if i = 1 then eps0 * ω else if i = 2 then eps0 * ω + 1
        else if i = 3 then eps0 * ω + 2 else (eps0 * ω + ω) + 1
      have h01 : (0 : O) < eps0 * ω := eps0_mul_omega_pos
      have h12 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
      have h23 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
      have h34 : eps0 * ω + 2 < eps0 * ω + ω :=
        add_lt_add_right (Ordinal.natCast_lt_omega0 2) (eps0 * ω)
      have h45 : eps0 * ω + ω < (eps0 * ω + ω) + 1 := lt_add_one _
      have hsh : Shape 4 a_off b_off := by
        refine ⟨?_, ?_, ?_⟩
        · intro i j hij hj
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl <;>
          simp only [a_off, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] <;>
          first | omega | exact h01 | exact h12 | exact h23 | exact h34
                | exact h01.trans h12 | exact h01.trans (h12.trans h23)
                | exact h01.trans (h12.trans (h23.trans h34))
                | exact h12.trans h23 | exact h12.trans (h23.trans h34)
                | exact h23.trans h34
        · intro i j hij hj
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl <;>
          simp only [b_off, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] <;>
          first | omega | exact h01 | exact h12 | exact h23 | exact h34.trans h45
                | exact h01.trans h12 | exact h01.trans (h12.trans h23)
                | exact h01.trans (h12.trans (h23.trans (h34.trans h45)))
                | exact h12.trans h23 | exact h12.trans (h23.trans (h34.trans h45))
                | exact h23.trans (h34.trans h45)
        · intro i hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
          simp only [a_off, b_off, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
          · exact le_rfl
          · exact le_rfl
          · exact le_rfl
          · exact le_rfl
          · exact h45.le
      have hlt_top : b_off 4 < deltaOm (k + 1) := by
        simp only [b_off, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, deltaOm]
        exact lt_add_of_pos_right _ (by norm_cast; omega)
      have hE_k : E 4 (fun i => LOmK k + a_off i) (fun i => LOmK k + b_off i) :=
        ih.pin4.congr
          (fun i hi => by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
            simp [a_off])
          (fun i hi => by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
            simp [b_off, add_assoc])
      have hE_next := (hAg_full.iff_E hsh (by
        simp only [b_off, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
        exact (eps0_mul_omega_pos.trans_le le_self_add).trans (lt_add_one _)) hlt_top).mp hE_k
      exact hE_next.congr
        (fun i hi => by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
          simp [a_off])
        (fun i hi => by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
          simp [b_off, add_assoc])
    -- 5. `pump_lower` for `PumpChain (k + 1)`
    have hpump_lower : ∀ a : ℕ → O, PumpChain (k + 1) a →
        LOmK (k + 1) ≤ a 0 ∧ WOmK (k + 1) ≤ a (5 + (k + 1)) := by
      intro a hc
      have hstep_DOmK : ∀ b : ℕ → O, PumpChain (k + 1) b → DOmK k ≤ b 0 := by
        intro b hcb
        have hcb_k : PumpChain k b :=
          ⟨fun i j hij hj => hcb.strict i j hij (by omega), hcb.shift, hcb.pin,
           Reach.lower hcb.reach (hcb.strict 0 (5 + k) (by omega) (by omega)).le
             (hcb.strict (5 + k) (5 + (k + 1)) (by omega) le_rfl).le⟩
        have hWk_le : WOmK k ≤ b (5 + k) := (ih.pump_lower b hcb_k).2
        have hWk_lt : WOmK k < b (5 + (k + 1)) :=
          hWk_le.trans_lt (hcb.strict (5 + k) (5 + (k + 1)) (by omega) le_rfl)
        obtain ⟨V, hmem, hleV, hguard⟩ := ih.wall.top
        obtain ⟨f, rf⟩ := hcb.reach.respond V (fun z hz => (hleV z hz).trans_lt hWk_lt)
        have hWk_lt_b0 : WOmK k < b 0 :=
          (hguard f (posMap_of_response rf)).trans_lt (rf.bound (WOmK k) hmem)
        exact Order.add_one_le_of_lt hWk_lt_b0
      have hmul_le : ∀ n : ℕ, DOmK k * (n : O) ≤ a 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          cases n with
          | zero => simpa using hstep_DOmK a hc
          | succ m =>
            have hW_m : Wall (DOmK k * (m : O) + WOmK k) :=
              (wall_DOmK_mul_add_iff_of ih.wall m (WOmK k)).mpr ih.wall
            have heq_m : DOmK k * (m : O) + WOmK k + 1 = DOmK k * ((m + 1 : ℕ) : O) := by
              push_cast; rw [mul_add, mul_one, add_assoc]; rfl
            have hge : DOmK k * (m : O) + WOmK k + 1 ≤ a 0 := heq_m ▸ ihn
            have hc_sub := hc.sub_wall hW_m hge
            have hDOmK_sub : DOmK k ≤ a 0 - (DOmK k * (m : O) + WOmK k + 1) := hstep_DOmK _ hc_sub
            have hsum := add_le_add_right hDOmK_sub (DOmK k * (m : O) + WOmK k + 1)
            rw [Ordinal.add_sub_cancel_of_le hge, heq_m] at hsum
            have heq_m2 : DOmK k * ((m + 1 : ℕ) : O) + DOmK k = DOmK k * ((m + 1 + 1 : ℕ) : O) := by
              rw [Nat.cast_add (m + 1) 1, Nat.cast_one, mul_add, mul_one]
            rwa [heq_m2] at hsum
      have hL_le : LOmK (k + 1) ≤ a 0 := by
        rw [LOmK_succ, ← Ordinal.iSup_natCast, Ordinal.mul_iSup]
        exact Ordinal.iSup_le hmul_le
      have h5_le : LOmK (k + 1) + (eps0 * ω + ω) + 1 ≤ a 5 :=
        (hc.toTuple.above_L hclosed hL_le).2
      have hstep_j : ∀ j ≤ k + 1, LOmK (k + 1) + (eps0 * ω + ω) + 1 + (j : O) ≤ a (5 + j) := by
        intro j hj
        induction j with
        | zero => simpa using h5_le
        | succ j ihj =>
          have hprev := ihj (by omega)
          have hlt := hc.strict (5 + j) (5 + (j + 1)) (by omega) (by omega)
          have h1 := Order.add_one_le_of_lt (hprev.trans_lt hlt)
          simpa [Nat.cast_add, add_assoc] using h1
      have hW_le : WOmK (k + 1) ≤ a (5 + (k + 1)) := by
        simpa [WOmK, deltaOm, add_assoc] using hstep_j (k + 1) le_rfl
      exact ⟨hL_le, hW_le⟩
    -- 6. `Wall (WOmK (k + 1))`
    let pts : ℕ → O := fun i =>
      if i = 0 then LOmK (k + 1)
      else if i = 1 then LOmK (k + 1) + eps0 * ω
      else if i = 2 then LOmK (k + 1) + (eps0 * ω + 1)
      else if i = 3 then LOmK (k + 1) + (eps0 * ω + 2)
      else if i = 4 then LOmK (k + 1) + (eps0 * ω + ω)
      else LOmK (k + 1) + (eps0 * ω + ω) + 1 + ((i - 5 : ℕ) : O)
    have hpts_strict : ∀ i j, i < j → pts i < pts j := by
      have h01 : pts 0 < pts 1 := by simp [pts, eps0_mul_omega_pos]
      have h12 : pts 1 < pts 2 := by
        simp only [pts, one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
        exact add_lt_add_right (lt_add_one (eps0 * ω)) (LOmK (k + 1))
      have h23 : pts 2 < pts 3 := by
        simp only [pts, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
        exact add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) (LOmK (k + 1))
      have h34 : pts 3 < pts 4 := by
        simp only [pts, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
        exact add_lt_add_right (add_lt_add_right (Ordinal.natCast_lt_omega0 2) (eps0 * ω)) (LOmK (k + 1))
      have h45 : pts 4 < pts 5 := by
        simp only [pts, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.sub_self, Nat.cast_zero, add_zero]
        exact lt_add_one (LOmK (k + 1) + (eps0 * ω + ω))
      have hstep_pts : ∀ i, pts i < pts (i + 1) := fun i => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i) with
          rfl | rfl | rfl | rfl | rfl | hi
        · exact h01
        · exact h12
        · exact h23
        · exact h34
        · exact h45
        · simp only [pts, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
            show i ≠ 3 by omega, show i ≠ 4 by omega, show i + 1 ≠ 0 by omega,
            show i + 1 ≠ 1 by omega, show i + 1 ≠ 2 by omega, show i + 1 ≠ 3 by omega,
            show i + 1 ≠ 4 by omega, ↓reduceIte]
          rw [show i + 1 - 5 = (i - 5) + 1 by omega, Nat.cast_add, Nat.cast_one]
          exact add_lt_add_right (lt_add_one _) _
      exact strictMono_nat_of_lt_succ hstep_pts
    have hpts_top : pts (5 + (k + 1)) = WOmK (k + 1) := by
      simp only [pts, show 5 + (k + 1) ≠ 0 by omega, show 5 + (k + 1) ≠ 1 by omega,
        show 5 + (k + 1) ≠ 2 by omega, show 5 + (k + 1) ≠ 3 by omega,
        show 5 + (k + 1) ≠ 4 by omega, ↓reduceIte, show 5 + (k + 1) - 5 = k + 1 by omega]
      unfold WOmK deltaOm; simp only [add_assoc]
    let V : Finset O := (Finset.range (6 + (k + 1))).image pts
    have hpts_mem : ∀ i ≤ 5 + (k + 1), pts i ∈ V := fun i hi =>
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
    have hV_le : ∀ z ∈ V, z ≤ WOmK (k + 1) := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_range] at hi
      rw [← hpts_top]
      rcases (by omega : i = 5 + (k + 1) ∨ i < 5 + (k + 1)) with rfl | hlt
      · exact le_rfl
      · exact (hpts_strict i (5 + (k + 1)) hlt).le
    have hV_pin : ∀ g : O → O, PosMap V g →
        LOmK (k + 1) ≤ g (LOmK (k + 1)) ∧
        LOmK (k + 1) + (eps0 * ω + ω) ≤ g (LOmK (k + 1) + (eps0 * ω + ω)) ∧
        ∀ j ≤ k + 1, pts (5 + j) ≤ g (pts (5 + j)) := by
      intro g hg
      have hpc : PumpChain (k + 1) (fun i => g (pts i)) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i j hij hj
          exact hg.mono (pts i) (hpts_mem i (by omega)) (pts j) (hpts_mem j hj) (hpts_strict i j hij)
        · exact (hg.keep 1 _ _ (shiftRow_L hclosed) (fun s hs => by
            rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
            · exact ⟨by simpa [pts] using hpts_mem 1 (by omega), by simpa [pts] using hpts_mem 2 (by omega)⟩
            · exact ⟨by simpa [pts] using hpts_mem 2 (by omega), by simpa [pts] using hpts_mem 3 (by omega)⟩)).congr
            (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [pts])
            (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [pts])
        · exact (hg.keep 4 _ _ hpin4 (fun i hi => by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by simpa [pts] using hpts_mem 0 (by omega), by simpa [pts] using hpts_mem 0 (by omega)⟩
            · exact ⟨by simpa [pts] using hpts_mem 1 (by omega), by simpa [pts] using hpts_mem 1 (by omega)⟩
            · exact ⟨by simpa [pts] using hpts_mem 2 (by omega), by simpa [pts] using hpts_mem 2 (by omega)⟩
            · exact ⟨by simpa [pts] using hpts_mem 3 (by omega), by simpa [pts] using hpts_mem 3 (by omega)⟩
            · exact ⟨by simpa [pts] using hpts_mem 4 (by omega), by simpa [pts] using hpts_mem 5 (by omega)⟩)).congr
            (fun i hi => by
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
              simp [pts])
            (fun i hi => by
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
              simp [pts])
        · exact (hg.keep 0 (fun _ => pts 0) (fun _ => pts (5 + (k + 1)))
            (hreach.congr (fun _ _ => rfl) (fun _ _ => hpts_top.symm))
            (fun _ _ => ⟨hpts_mem 0 (by omega), hpts_mem (5 + (k + 1)) le_rfl⟩)).congr
            (fun _ _ => rfl) (fun _ _ => rfl)
      have hL_le : LOmK (k + 1) ≤ g (LOmK (k + 1)) := by
        simpa [pts] using (hpump_lower _ hpc).1
      have h45_le := hpc.toTuple.above_L hclosed hL_le
      have h4_le : LOmK (k + 1) + (eps0 * ω + ω) ≤ g (LOmK (k + 1) + (eps0 * ω + ω)) := by
        simpa [pts] using h45_le.1
      have h5j : ∀ j ≤ k + 1, pts (5 + j) ≤ g (pts (5 + j)) := by
        intro j hj
        induction j with
        | zero => simpa [pts] using h45_le.2
        | succ j ihj =>
          have hprev := ihj (by omega)
          have hlt := hpc.strict (5 + j) (5 + (j + 1)) (by omega) (by omega)
          have h1 := Order.add_one_le_of_lt (hprev.trans_lt hlt)
          have hstep_eq : pts (5 + j) + 1 = pts (5 + (j + 1)) := by
            simp only [pts, show 5 + j ≠ 0 by omega, show 5 + j ≠ 1 by omega,
              show 5 + j ≠ 2 by omega, show 5 + j ≠ 3 by omega, show 5 + j ≠ 4 by omega,
              show 5 + (j + 1) ≠ 0 by omega, show 5 + (j + 1) ≠ 1 by omega,
              show 5 + (j + 1) ≠ 2 by omega, show 5 + (j + 1) ≠ 3 by omega,
              show 5 + (j + 1) ≠ 4 by omega, ↓reduceIte,
              show 5 + j - 5 = j by omega, show 5 + (j + 1) - 5 = j + 1 by omega]
            rw [Nat.cast_add, Nat.cast_one, add_assoc]
          rwa [hstep_eq] at h1
      exact ⟨hL_le, h4_le, h5j⟩
    have hwall : Wall (WOmK (k + 1)) := by
      refine ⟨?_, ?_⟩
      · refine ⟨V, hpts_top ▸ hpts_mem (5 + (k + 1)) le_rfl, hV_le, fun g hg => ?_⟩
        simpa [hpts_top] using (hV_pin g hg).2.2 (k + 1) le_rfl
      · classical
        intro n x y hE htop i hi hyi
        have hresp : ∀ F : Finset O, (∀ z ∈ F, z < y n) → LOmK (k + 1) ∈ F →
            ∃ f, Response n x y E E F f ∧ LOmK (k + 1) ≤ f (LOmK (k + 1)) := by
          intro F hlowF _
          let F' : Finset O := F ∪ V
          have hlowF' : ∀ z ∈ F', z < y n := fun z hz => by
            rcases Finset.mem_union.mp hz with hz | hz
            · exact hlowF z hz
            · exact (hV_le z hz).trans_lt htop
          obtain ⟨f, rf'⟩ := hE.respond F' hlowF'
          have hpm : PosMap V f :=
            ⟨fun a ha b hb hab => rf'.mono a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb) hab,
             fun m a b hEab inV => rf'.keep m a b hEab fun s hs =>
               ⟨Finset.mem_union_right _ (inV s hs).1, Finset.mem_union_right _ (inV s hs).2⟩⟩
          have hL_le := (hV_pin f hpm).1
          have rf : Response n x y E E F f :=
            ⟨fun a ha b hb hab => rf'.mono a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb) hab,
             fun z hz hzl => rf'.fix z (Finset.mem_union_left _ hz) hzl,
             fun j hj hmem => rf'.pin j hj (Finset.mem_union_left _ hmem),
             fun z hz => rf'.bound z (Finset.mem_union_left _ hz),
             fun m a b hEab inF => rf'.keep m a b hEab fun s hs =>
               ⟨Finset.mem_union_left _ (inF s hs).1, Finset.mem_union_left _ (inF s hs).2⟩⟩
          exact ⟨f, rf, hL_le⟩
        by_cases hlt_om : y i < LOmK (k + 1) + (eps0 * ω + ω)
        · have htop_ge : LOmK (k + 1) + (eps0 * ω + ω) ≤ y n :=
            (add_le_add_right ((lt_add_one _).le.trans le_self_add) (LOmK (k + 1))).trans htop.le
          exact E_eq_of_lt_L_add_omega_of_resp hclosed hE htop_ge hresp hi hlt_om
        · push Not at hlt_om
          set d := y i - (LOmK (k + 1) + (eps0 * ω + ω))
          have hyd : LOmK (k + 1) + (eps0 * ω + ω) + d = y i := Ordinal.add_sub_cancel_of_le hlt_om
          have hd_le : d ≤ ((k + 2 : ℕ) : O) := by
            rw [← add_le_add_iff_left (LOmK (k + 1) + (eps0 * ω + ω)), hyd]
            have heq : LOmK (k + 1) + (eps0 * ω + ω) + ((k + 2 : ℕ) : O) = WOmK (k + 1) := by
              unfold WOmK deltaOm
              have hcast : ((k + 2 : ℕ) : O) = 1 + ((k + 1 : ℕ) : O) := by norm_cast; omega
              rw [hcast]; simp only [add_assoc]
            rwa [heq]
          obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp (hd_le.trans_lt (Ordinal.natCast_lt_omega0 (k + 2)))
          have hm_le : m ≤ k + 2 := Nat.cast_le.mp (hm ▸ hd_le)
          obtain ⟨f, rf⟩ := hE.respond V (fun z hz => (hV_le z hz).trans_lt htop)
          have hpin_res := hV_pin f (posMap_of_response rf)
          cases m with
          | zero =>
            have hyi_eq : y i = LOmK (k + 1) + (eps0 * ω + ω) := by simpa [hm] using hyd.symm
            have hpin_eq : f (y i) = x i := rf.pin i hi.le (by rw [hyi_eq]; simpa [pts] using hpts_mem 4 (by omega))
            exact le_antisymm (hE.shape.le i hi.le) (by rw [← hpin_eq, hyi_eq]; exact hpin_res.2.1)
          | succ j =>
            have hj_le : j ≤ k + 1 := by omega
            have hyi_eq : y i = pts (5 + j) := by
              rw [← hyd, hm]
              simp only [pts, show 5 + j ≠ 0 by omega, show 5 + j ≠ 1 by omega,
                show 5 + j ≠ 2 by omega, show 5 + j ≠ 3 by omega, show 5 + j ≠ 4 by omega,
                ↓reduceIte, show 5 + j - 5 = j by omega]
              have hcast : ((j + 1 : ℕ) : O) = 1 + (j : O) := by norm_cast; omega
              rw [hcast, ← add_assoc]
            have hpin_eq : f (y i) = x i := rf.pin i hi.le (by rw [hyi_eq]; exact hpts_mem (5 + j) (by omega))
            exact le_antisymm (hE.shape.le i hi.le) (by rw [← hpin_eq, hyi_eq]; exact hpin_res.2.2 j hj_le)
    exact ⟨hclosed, hreach, hpin4, hwall, hpump_lower⟩

/-! ### Public Theorems for the `ω + k` Wall Tower -/

/-- `LOmK k = ε₀ · ω^(ω + k)` is closed under `D` for every `k : ℕ`. -/
theorem closedUnderD_LOmK (k : ℕ) : ClosedUnderD (LOmK k) := (towerOm_inv k).closed

/-- `Reach (LOmK k) (WOmK k)` holds for every `k : ℕ`. -/
theorem reach_LOmK_WOmK (k : ℕ) : Reach (LOmK k) (WOmK k) := (towerOm_inv k).reach

/-- **Main Theorem (Exact Wall Tower at `ε₀ · ω^(ω + k)`):**
`Wall (ε₀ · ω^(ω + k) + ε₀ · ω + ω + 1 + k)` holds unconditionally in ZFC for every `k : ℕ`. -/
theorem wall_WOmK (k : ℕ) : Wall (WOmK k) := (towerOm_inv k).wall

/-- **Main Theorem (Periodicity above `WOmK k`):**
For every `k, n : ℕ` and `r : O`, `Wall (DOmK k * n + r) ↔ Wall r`. -/
theorem wall_DOmK_mul_add_iff (k n : ℕ) (r : O) :
    Wall (DOmK k * (n : O) + r) ↔ Wall r :=
  wall_DOmK_mul_add_iff_of (wall_WOmK k) n r

/-- No ordinal strictly between `LOmK k` and `WOmK k` has a `Guard`. -/
theorem not_guard_LOmK_lt_WOmK (k : ℕ) {α : O} (hL : LOmK k ≤ α) (hW : α < WOmK k) : ¬ Guard α α := by
  intro ⟨V, hmem, hleV, hguard⟩
  obtain ⟨f, rf⟩ := (reach_LOmK_WOmK k).respond V (fun z hz => (hleV z hz).trans_lt hW)
  exact not_lt_of_ge (hL.trans (hguard f (posMap_of_response rf))) (rf.bound α hmem)

/-- No ordinal strictly between `LOmK k` and `WOmK k` is a `Wall`. -/
theorem not_wall_LOmK_lt_WOmK (k : ℕ) {α : O} (hL : LOmK k ≤ α) (hW : α < WOmK k) : ¬ Wall α :=
  fun h => not_guard_LOmK_lt_WOmK k hL hW h.top

/-- Exact Cantor normal form for `WOmK k`. -/
theorem WOmK_eq (k : ℕ) :
    WOmK k = eps0 * (ω ^ (ω + (k : O))) + ((eps0 * ω + ω) + 1 + (k : O)) := by
  rw [WOmK, LOmK_eq, deltaOm]


/-! ### Section 5: The Next Limit `L_{ω·2} = ε₀ · ω^(ω · 2)`, Refutation at `T_{ω·2}`, and Exact First Wall `W_{ω·2}` -/

/-- The limit of the `ω + k` wall tower: `L_{ω·2} = ⨆ k, LOmK k = ε₀ · ω^(ω · 2)`. -/
noncomputable def LOm2 : O := ⨆ k : ℕ, LOmK k

/-- The natural limit offset above `L_{ω·2}`: `T_{ω·2} = L_{ω·2} + ε₀ · ω + ω · 2`. -/
noncomputable def TOm2 : O := LOm2 + (eps0 * ω + ω * (2 : O))

/-- The exact first wall above `L_{ω·2}`: `W_{ω·2} = T_{ω·2} + 1`. -/
noncomputable def WOm2 : O := TOm2 + 1

/-- The period above `W_{ω·2}`: `D_{ω·2} = W_{ω·2} + 1`. -/
noncomputable def DOm2 : O := WOm2 + 1

/-- The next limit ordinal `L_{ω·2 + 1} = D_{ω·2} · ω = ε₀ · ω^(ω · 2 + 1)`. -/
noncomputable def LOm2Succ : O := DOm2 * ω

lemma LOmK_strictMono : StrictMono LOmK := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [LOmK_eq k, LOmK_eq (k + 1)]
  apply (Ordinal.isNormal_mul_right eps0_pos).strictMono
  apply (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
  exact add_lt_add_right (Nat.cast_lt.mpr (Nat.lt_succ_self k)) ω

lemma LOmK_lt_LOm2 (k : ℕ) : LOmK k < LOm2 :=
  (LOmK_strictMono (Nat.lt_succ_self k)).trans_le (Ordinal.le_iSup LOmK (k + 1))

lemma LOm_lt_LOm2 : LOm < LOm2 := LOmK_lt_LOm2 0

/-- Exact Cantor normal form `LOm2 = ε₀ · ω^(ω · 2)`. -/
theorem LOm2_eq : LOm2 = eps0 * (ω ^ (ω * (2 : O))) := by
  have h2 : ω * (2 : O) = ⨆ k : ℕ, (ω + (k : O)) := by
    rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one, ← Ordinal.iSup_natCast, Ordinal.add_iSup]
  have hop : ω ^ (ω * (2 : O)) = ⨆ k : ℕ, ω ^ (ω + (k : O)) := by
    rw [h2]
    exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup
      Ordinal.bddAbove_of_small
  calc LOm2 = ⨆ k : ℕ, eps0 * (ω ^ (ω + (k : O))) := by simp only [LOm2, LOmK_eq]
    _ = eps0 * (⨆ k : ℕ, ω ^ (ω + (k : O))) := (Ordinal.mul_iSup eps0 _).symm
    _ = eps0 * (ω ^ (ω * (2 : O))) := by rw [hop]

lemma TOm2_eq_iSup_deltaOm : TOm2 = ⨆ k : ℕ, (LOm2 + deltaOm k) := by
  have h2 : ω * (2 : O) = ω + ω := by
    rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
  have hdelta_sup : (eps0 * ω + ω) + ω = ⨆ k : ℕ, deltaOm k := by
    apply le_antisymm
    · have h_om : (eps0 * ω + ω) + ω = ⨆ n : ℕ, ((eps0 * ω + ω) + (n : O)) := by
        rw [← Ordinal.add_iSup, Ordinal.iSup_natCast]
      rw [h_om]
      refine Ordinal.iSup_le fun n => ?_
      refine le_trans ?_ (Ordinal.le_iSup deltaOm n)
      unfold deltaOm
      rw [add_assoc (eps0 * ω + ω)]
      apply add_le_add_right
      have h1 : (1 : O) + (n : O) = ((n + 1 : ℕ) : O) := by norm_cast; omega
      rw [h1]; exact Nat.cast_le.mpr (by omega)
    · refine Ordinal.iSup_le fun k => ?_
      unfold deltaOm
      rw [add_assoc (eps0 * ω + ω)]
      apply add_le_add_right
      have h1 : (1 : O) + (k : O) = ((k + 1 : ℕ) : O) := by norm_cast; omega
      rw [h1]; exact (Ordinal.natCast_lt_omega0 (k + 1)).le
  unfold TOm2
  rw [h2, ← add_assoc (eps0 * ω), hdelta_sup, Ordinal.add_iSup]

lemma LOm2_add_deltaOm_lt_TOm2 (k : ℕ) : LOm2 + deltaOm k < TOm2 := by
  rw [TOm2_eq_iSup_deltaOm]
  have hlt : LOm2 + deltaOm k < LOm2 + deltaOm (k + 1) :=
    add_lt_add_right (by rw [deltaOm_succ]; exact lt_add_one _) LOm2
  exact hlt.trans_le (Ordinal.le_iSup (fun j : ℕ => LOm2 + deltaOm j) (k + 1))

lemma LOm2_lt_TOm2 : LOm2 < TOm2 :=
  (lt_add_of_pos_right LOm2 (deltaOm_pos 0)).trans (LOm2_add_deltaOm_lt_TOm2 0)

/-- `L_{ω·2} = ε₀ · ω^(ω · 2)` is closed under `D`. -/
theorem closedUnderD_LOm2 : ClosedUnderD LOm2 :=
  ⟨(closedUnderD_LOmK 0).1.trans_le (Ordinal.le_iSup LOmK 0), by
    intro α hα
    rw [LOm2, Ordinal.lt_iSup_iff] at hα
    obtain ⟨k, hk⟩ := hα
    obtain ⟨w, haw, hW, hlt⟩ := (closedUnderD_LOmK k).2 α hk
    exact ⟨w, haw, hW, hlt.trans_le (Ordinal.le_iSup LOmK k)⟩⟩

private lemma hBlocks_LOm2 (k : ℕ) :
    ∀ z < LOm2, ∃ w : O, z < w + 1 ∧ Wall w ∧ (w + 1) + WOmK k < LOm2 := by
  intro z hz
  rw [LOm2, Ordinal.lt_iSup_iff] at hz
  obtain ⟨m, hm⟩ := hz
  let j := max m k
  have hzj : z < LOmK j := hm.trans_le (LOmK_strictMono.monotone (le_max_left m k))
  have hWk_le_Wj : WOmK k ≤ WOmK j :=
    add_le_add (LOmK_strictMono.monotone (le_max_right m k)) (deltaOm_mono (le_max_right m k))
  have hDOmK_pos : 0 < DOmK j :=
    (zero_le : (0 : O) ≤ LOmK j).trans_lt ((lt_add_of_pos_right _ (deltaOm_pos j)).trans (lt_add_one _))
  refine ⟨WOmK j, hzj.trans ((lt_add_of_pos_right _ (deltaOm_pos j)).trans (lt_add_one _)),
    wall_WOmK j, ?_⟩
  have h1 : (WOmK j + 1) + WOmK k < DOmK j * (2 : O) := by
    have hmul2 : DOmK j * (2 : O) = DOmK j + DOmK j := by
      rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
    rw [hmul2]
    exact add_lt_add_right (hWk_le_Wj.trans_lt (lt_add_one _)) (DOmK j)
  have h2 : DOmK j * (2 : O) < LOmK (j + 1) :=
    (Ordinal.isNormal_mul_right hDOmK_pos).strictMono (Ordinal.natCast_lt_omega0 2)
  exact (h1.trans h2).trans_le (Ordinal.le_iSup LOmK (j + 1))

private lemma reach_LOm2_omega : Reach LOm2 (LOm2 + (eps0 * ω + ω)) :=
  reach_of_above_LOm_omega closedUnderD_LOm2 fun z hz => by
    obtain ⟨w, hzw, hW, hlt⟩ := hBlocks_LOm2 0 z hz
    have hLOm_lt : LOm < WOmK 0 := by
      simp [WOmK_zero, WOm, TOm]
    exact ⟨w, hzw, hW, (add_lt_add_right hLOm_lt (w + 1)).trans hlt⟩

private lemma agreeBelow_LOmK_LOm2_of_reach {k r : ℕ} (hr : r ≤ k)
    (hR : Reach LOm2 (LOm2 + deltaOm r)) :
    AgreeBelow (LOmK k) LOm2 (deltaOm r + 1) := by
  have hRk_om : Reach (LOmK k) (LOmK k + (eps0 * ω + ω)) :=
    Reach.lower (reach_LOmK_WOmK k) le_self_add
      (add_le_add_right ((lt_add_one _).le.trans le_self_add) (LOmK k))
  have hAg_om : AgreeBelow (LOmK k) LOm2 (eps0 * ω + ω) :=
    agreeBelow_omega_of_reach (closedUnderD_LOmK k) closedUnderD_LOm2 hRk_om reach_LOm2_omega
  induction r with
  | zero =>
    have hAg0 : AgreeBelow (LOmK k) LOm2 (deltaOm 0) := by
      simpa [deltaOm_zero] using agreeBelow_succ (closedUnderD_LOmK k) closedUnderD_LOm2
        hRk_om reach_LOm2_omega (eps0_mul_omega_pos.trans_le le_self_add) hAg_om
    have hRk0 : Reach (LOmK k) (LOmK k + deltaOm 0) :=
      Reach.lower (reach_LOmK_WOmK k) le_self_add (add_le_add_right (deltaOm_mono (Nat.zero_le k)) (LOmK k))
    exact agreeBelow_succ (closedUnderD_LOmK k) closedUnderD_LOm2 hRk0 hR (deltaOm_pos 0) hAg0
  | succ r ihr =>
    have hR_prev : Reach LOm2 (LOm2 + deltaOm r) :=
      Reach.lower hR le_self_add (add_le_add_right (deltaOm_mono (Nat.le_succ r)) LOm2)
    have hAg_prev : AgreeBelow (LOmK k) LOm2 (deltaOm (r + 1)) := by
      simpa [deltaOm_succ] using ihr (by omega) hR_prev
    have hRk_next : Reach (LOmK k) (LOmK k + deltaOm (r + 1)) :=
      Reach.lower (reach_LOmK_WOmK k) le_self_add (add_le_add_right (deltaOm_mono hr) (LOmK k))
    exact agreeBelow_succ (closedUnderD_LOmK k) closedUnderD_LOm2 hRk_next hR (deltaOm_pos (r + 1)) hAg_prev

/-- `L_{ω·2}` reaches `L_{ω·2} + deltaOm k` for every `k : ℕ`. -/
theorem reach_LOm2_add_deltaOm (k : ℕ) : Reach LOm2 (LOm2 + deltaOm k) := by
  induction k with
  | zero =>
    have hRk_om : Reach (LOmK 0) (LOmK 0 + (eps0 * ω + ω)) :=
      Reach.lower (reach_LOmK_WOmK 0) le_self_add
        (add_le_add_right ((lt_add_one _).le.trans le_self_add) (LOmK 0))
    have hAg0 : AgreeBelow (LOmK 0) LOm2 ((eps0 * ω + ω) + 1) :=
      agreeBelow_succ (closedUnderD_LOmK 0) closedUnderD_LOm2 hRk_om reach_LOm2_omega
        (eps0_mul_omega_pos.trans_le le_self_add)
        (agreeBelow_omega_of_reach (closedUnderD_LOmK 0) closedUnderD_LOm2 hRk_om reach_LOm2_omega)
    have hBlk : ∀ z < LOm2, ∃ w : O, z < w + 1 ∧ Wall w ∧ (w + 1) + (LOmK 0 + (eps0 * ω + ω)) < LOm2 := by
      intro z hz
      obtain ⟨w, hzw, hW, hlt⟩ := hBlocks_LOm2 0 z hz
      have hltW : LOmK 0 + (eps0 * ω + ω) < WOmK 0 := by
        unfold WOmK deltaOm; simp only [Nat.cast_zero, add_zero]
        exact add_lt_add_right (lt_add_one _) (LOmK 0)
      exact ⟨w, hzw, hW, (add_lt_add_right hltW (w + 1)).trans hlt⟩
    simpa [deltaOm_zero, add_assoc] using reach_of_blocks (closedUnderD_LOmK 0) closedUnderD_LOm2 hRk_om hAg0 hBlk
  | succ k ih =>
    have hAg : AgreeBelow (LOmK (k + 1)) LOm2 (deltaOm k + 1) :=
      agreeBelow_LOmK_LOm2_of_reach (Nat.le_succ k) ih
    have hRA : Reach (LOmK (k + 1)) (LOmK (k + 1) + deltaOm k) :=
      Reach.lower (reach_LOmK_WOmK (k + 1)) le_self_add
        (add_le_add_right (deltaOm_mono (Nat.le_succ k)) (LOmK (k + 1)))
    have hBlk : ∀ z < LOm2, ∃ w : O, z < w + 1 ∧ Wall w ∧
        (w + 1) + (LOmK (k + 1) + deltaOm k) < LOm2 := fun z hz => by
      obtain ⟨w, hzw, hW, hlt⟩ := hBlocks_LOm2 (k + 1) z hz
      have hle : LOmK (k + 1) + deltaOm k ≤ WOmK (k + 1) :=
        add_le_add_right (deltaOm_mono (Nat.le_succ k)) (LOmK (k + 1))
      exact ⟨w, hzw, hW, (add_le_add_right hle (w + 1)).trans_lt hlt⟩
    simpa [deltaOm_succ, add_assoc] using
      reach_of_blocks (closedUnderD_LOmK (k + 1)) closedUnderD_LOm2 hRA hAg hBlk

/-- `AgreeBelow (LOmK k) LOm2 (deltaOm k + 1)` holds for every `k : ℕ`. -/
theorem agreeBelow_LOmK_LOm2 (k : ℕ) : AgreeBelow (LOmK k) LOm2 (deltaOm k + 1) :=
  agreeBelow_LOmK_LOm2_of_reach le_rfl (reach_LOm2_add_deltaOm k)

/-- `L_{ω·2}` reaches `T_{ω·2} = L_{ω·2} + ε₀ · ω + ω · 2`. -/
theorem reach_LOm2_TOm2 : Reach LOm2 TOm2 := by
  classical
  have hsh : Shape 0 (fun _ => LOm2) (fun _ => TOm2) :=
    ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => LOm2_lt_TOm2.le⟩
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  have hF_bound : ∃ k : ℕ, ∀ z ∈ F, z < LOm2 + deltaOm k := by
    by_cases hne : F.Nonempty
    · have hmax := hlow (F.max' hne) (F.max'_mem hne)
      rw [TOm2_eq_iSup_deltaOm, Ordinal.lt_iSup_iff] at hmax
      obtain ⟨k, hk⟩ := hmax
      exact ⟨k, fun z hz => (F.le_max' z hz).trans_lt hk⟩
    · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hne⟩
  obtain ⟨k, hk⟩ := hF_bound
  obtain ⟨f, rf⟩ := (reach_LOm2_add_deltaOm k).respond F hk
  exact ⟨f, rf.mono, rf.fix,
    fun i hi hmem => by obtain rfl := Nat.le_zero.mp hi; exact absurd (hlow _ hmem) (lt_irrefl _),
    rf.bound, rf.keep⟩

/-- The 4-pin row holds at `L_{ω·2}` (transferred from `LOmK 1` via `agreeBelow_LOmK_LOm2 1`). -/
private lemma pin4_LOm2 : E 4
    (fun i => if i = 0 then LOm2 else if i = 1 then LOm2 + eps0 * ω
      else if i = 2 then LOm2 + (eps0 * ω + 1) else if i = 3 then LOm2 + (eps0 * ω + 2)
      else LOm2 + (eps0 * ω + ω))
    (fun i => if i = 0 then LOm2 else if i = 1 then LOm2 + eps0 * ω
      else if i = 2 then LOm2 + (eps0 * ω + 1) else if i = 3 then LOm2 + (eps0 * ω + 2)
      else LOm2 + (eps0 * ω + ω) + 1) := by
  let a_off : ℕ → O := fun i =>
    if i = 0 then 0 else if i = 1 then eps0 * ω else if i = 2 then eps0 * ω + 1
    else if i = 3 then eps0 * ω + 2 else eps0 * ω + ω
  let b_off : ℕ → O := fun i =>
    if i = 0 then 0 else if i = 1 then eps0 * ω else if i = 2 then eps0 * ω + 1
    else if i = 3 then eps0 * ω + 2 else (eps0 * ω + ω) + 1
  have h01 : (0 : O) < eps0 * ω := eps0_mul_omega_pos
  have h12 : eps0 * ω < eps0 * ω + 1 := lt_add_one _
  have h23 : eps0 * ω + 1 < eps0 * ω + 2 := by rw [add_two_eq]; exact lt_add_one _
  have h34 : eps0 * ω + 2 < eps0 * ω + ω := add_lt_add_right (Ordinal.natCast_lt_omega0 2) (eps0 * ω)
  have h45 : eps0 * ω + ω < (eps0 * ω + ω) + 1 := lt_add_one _
  have hsh : Shape 4 a_off b_off := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl <;>
      simp only [a_off, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] <;>
      first | omega | exact h01 | exact h12 | exact h23 | exact h34
            | exact h01.trans h12 | exact h01.trans (h12.trans h23)
            | exact h01.trans (h12.trans (h23.trans h34))
            | exact h12.trans h23 | exact h12.trans (h23.trans h34) | exact h23.trans h34
    · intro i j hij hj
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl <;>
      simp only [b_off, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] <;>
      first | omega | exact h01 | exact h12 | exact h23 | exact h34.trans h45
            | exact h01.trans h12 | exact h01.trans (h12.trans h23)
            | exact h01.trans (h12.trans (h23.trans (h34.trans h45)))
            | exact h12.trans h23 | exact h12.trans (h23.trans (h34.trans h45))
            | exact h23.trans (h34.trans h45)
    · intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp only [a_off, b_off, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · exact h45.le
  have hlt_top : b_off 4 < deltaOm 0 + 1 := by
    simp only [b_off, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, deltaOm_zero]
    exact lt_add_one _
  have hE0 : E 4 (fun i => LOmK 0 + a_off i) (fun i => LOmK 0 + b_off i) :=
    (towerOm_inv 0).pin4.congr
      (fun i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [a_off])
      (fun i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [b_off, add_assoc])
  have hE2 := ((agreeBelow_LOmK_LOm2 0).iff_E hsh (by
    simp only [b_off, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    exact (eps0_mul_omega_pos.trans_le le_self_add).trans (lt_add_one _)) hlt_top).mp hE0
  exact hE2.congr
    (fun i hi => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [a_off])
    (fun i hi => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [b_off, add_assoc])

/-- Helper: the `(6 + k)`-point chain at `L_{ω·2}` ending at `L_{ω·2} + deltaOm k`. -/
private noncomputable def ptsLOm2 (i : ℕ) : O :=
  if i = 0 then LOm2
  else if i = 1 then LOm2 + eps0 * ω
  else if i = 2 then LOm2 + (eps0 * ω + 1)
  else if i = 3 then LOm2 + (eps0 * ω + 2)
  else if i = 4 then LOm2 + (eps0 * ω + ω)
  else LOm2 + (eps0 * ω + ω) + 1 + ((i - 5 : ℕ) : O)

private lemma ptsLOm2_strict : StrictMono ptsLOm2 := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i) with
    rfl | rfl | rfl | rfl | rfl | hi
  · simp [ptsLOm2, eps0_mul_omega_pos]
  · simp only [ptsLOm2, one_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    exact add_lt_add_right (lt_add_one _) LOm2
  · simp only [ptsLOm2, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    exact add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) LOm2
  · simp only [ptsLOm2, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    exact add_lt_add_right (add_lt_add_right (Ordinal.natCast_lt_omega0 2) (eps0 * ω)) LOm2
  · simp only [ptsLOm2, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.sub_self, Nat.cast_zero, add_zero]
    exact lt_add_one _
  · simp only [ptsLOm2, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
      show i ≠ 3 by omega, show i ≠ 4 by omega, show i + 1 ≠ 0 by omega,
      show i + 1 ≠ 1 by omega, show i + 1 ≠ 2 by omega, show i + 1 ≠ 3 by omega,
      show i + 1 ≠ 4 by omega, ↓reduceIte]
    rw [show i + 1 - 5 = (i - 5) + 1 by omega, Nat.cast_add, Nat.cast_one]
    exact add_lt_add_right (lt_add_one _) _

private lemma ptsLOm2_top (k : ℕ) : ptsLOm2 (5 + k) = LOm2 + deltaOm k := by
  simp only [ptsLOm2, show 5 + k ≠ 0 by omega, show 5 + k ≠ 1 by omega,
    show 5 + k ≠ 2 by omega, show 5 + k ≠ 3 by omega, show 5 + k ≠ 4 by omega,
    ↓reduceIte, show 5 + k - 5 = k by omega]
  unfold deltaOm; simp only [add_assoc]

private lemma pumpChain_of_posMap_ptsLOm2 (k : ℕ) {V : Finset O}
    (hsub : ∀ i ≤ 5 + k, ptsLOm2 i ∈ V) {g : O → O} (hg : PosMap V g) :
    PumpChain k (fun i => g (ptsLOm2 i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    exact hg.mono (ptsLOm2 i) (hsub i (by omega)) (ptsLOm2 j) (hsub j hj) (ptsLOm2_strict hij)
  · exact (hg.keep 1 _ _ (shiftRow_L closedUnderD_LOm2) (fun s hs => by
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · exact ⟨by simpa [ptsLOm2] using hsub 1 (by omega), by simpa [ptsLOm2] using hsub 2 (by omega)⟩
      · exact ⟨by simpa [ptsLOm2] using hsub 2 (by omega), by simpa [ptsLOm2] using hsub 3 (by omega)⟩)).congr
      (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [ptsLOm2])
      (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [ptsLOm2])
  · exact (hg.keep 4 _ _ pin4_LOm2 (fun i hi => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by simpa [ptsLOm2] using hsub 0 (by omega), by simpa [ptsLOm2] using hsub 0 (by omega)⟩
      · exact ⟨by simpa [ptsLOm2] using hsub 1 (by omega), by simpa [ptsLOm2] using hsub 1 (by omega)⟩
      · exact ⟨by simpa [ptsLOm2] using hsub 2 (by omega), by simpa [ptsLOm2] using hsub 2 (by omega)⟩
      · exact ⟨by simpa [ptsLOm2] using hsub 3 (by omega), by simpa [ptsLOm2] using hsub 3 (by omega)⟩
      · exact ⟨by simpa [ptsLOm2] using hsub 4 (by omega), by simpa [ptsLOm2] using hsub 5 (by omega)⟩)).congr
      (fun i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [ptsLOm2])
      (fun i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [ptsLOm2])
  · exact (hg.keep 0 (fun _ => ptsLOm2 0) (fun _ => ptsLOm2 (5 + k))
      ((reach_LOm2_add_deltaOm k).congr (fun _ _ => rfl) (fun _ _ => (ptsLOm2_top k).symm))
      (fun _ _ => ⟨hsub 0 (by omega), hsub (5 + k) le_rfl⟩)).congr
      (fun _ _ => rfl) (fun _ _ => rfl)

/-- Every `E`-row with roof `q m = T_{ω·2}` fixes every coordinate below `m`. -/
theorem E_eq_at_TOm2 {m : ℕ} {p q : ℕ → O} (hE : E m p q) (htop : q m = TOm2) :
    ∀ {i : ℕ}, i < m → p i = q i := by
  classical
  intro i hi
  by_contra hne
  have hlt_pq : p i < q i := lt_of_le_of_ne (hE.shape.le i hi.le) hne
  have hqi_lt : q i < TOm2 := htop ▸ hE.shape.right i m hi le_rfl
  have hL : ClosedUnderD LOm2 := closedUnderD_LOm2
  -- Step 1: `LOm2 ≤ q i`, else a wall below `LOm2` fixes `i`.
  have hL_le_qi : LOm2 ≤ q i := by
    by_contra hlt_L
    push Not at hlt_L
    obtain ⟨w, hqw, hW, hlt_w⟩ := hL.2 (q i) hlt_L
    have hw_lt : w < q m := htop ▸ ((lt_add_one w).trans ((le_self_add.trans_lt hlt_w).trans LOm2_lt_TOm2))
    exact hne (hW.still m p q hE hw_lt i hi hqw)
  -- Step 2: `LOm2 < p i`.
  have hL_lt_pi : LOm2 < p i := by
    rcases lt_trichotomy (p i) LOm2 with hlt | heq | hgt
    · -- `p i < LOm2`: `p i < LOmK k` for some `k`, contradicted by `PumpChain (k + 1)` at `LOm2`.
      rw [LOm2, Ordinal.lt_iSup_iff] at hlt
      obtain ⟨k, hk⟩ := hlt
      let Vk : Finset O := insert (q i) ((Finset.range (6 + (k + 1))).image ptsLOm2)
      have hlowVk : ∀ z ∈ Vk, z < q m := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact htop ▸ hqi_lt
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
          rw [Finset.mem_range] at ht
          have hle : ptsLOm2 t ≤ LOm2 + deltaOm (k + 1) := by
            rw [← ptsLOm2_top (k + 1)]
            exact ptsLOm2_strict.monotone (by omega)
          exact htop ▸ (hle.trans_lt (LOm2_add_deltaOm_lt_TOm2 (k + 1)))
      obtain ⟨f, rf⟩ := hE.respond Vk hlowVk
      have hsub : ∀ t ≤ 5 + (k + 1), ptsLOm2 t ∈ Vk := fun t ht =>
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)
      have hpc := pumpChain_of_posMap_ptsLOm2 (k + 1) hsub (posMap_of_response rf)
      have hLk1_le : LOmK (k + 1) ≤ f LOm2 := by
        simpa [ptsLOm2] using ((towerOm_inv (k + 1)).pump_lower _ hpc).1
      have hfL_le_pi : f LOm2 ≤ p i := by
        have hpin : f (q i) = p i := rf.pin i hi.le (Finset.mem_insert_self _ _)
        rw [← hpin]
        rcases hL_le_qi.eq_or_lt with heqL | hltL
        · rw [heqL]
        · exact (rf.mono LOm2 (by simpa [ptsLOm2] using hsub 0 (by omega)) (q i)
            (Finset.mem_insert_self _ _) hltL).le
      exact absurd ((hLk1_le.trans hfL_le_pi).trans_lt hk) (not_lt_of_ge (LOmK_strictMono (Nat.lt_succ_self k)).le)
    · -- `p i = LOm2 < q i`: `Reach (f LOm2) LOm2` contradicts cofinal walls below `LOm2`.
      let F : Finset O := {LOm2, q i}
      have hlowF : ∀ z ∈ F, z < q m := fun z hz => by
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact htop ▸ LOm2_lt_TOm2
        · exact htop ▸ hqi_lt
      obtain ⟨f, rf⟩ := hE.respond F hlowF
      have hR_L_qi : Reach LOm2 (q i) := Reach.lower reach_LOm2_TOm2 hL_le_qi hqi_lt.le
      have hf_qi : f (q i) = LOm2 := heq ▸ rf.pin i hi.le (by simp [F])
      have hf_L_lt : f LOm2 < LOm2 :=
        hf_qi ▸ rf.mono LOm2 (by simp [F]) (q i) (by simp [F]) (heq ▸ hlt_pq)
      have hR_f : Reach (f LOm2) LOm2 :=
        (rf.keep 0 (fun _ => LOm2) (fun _ => q i) hR_L_qi
          (fun _ _ => ⟨by simp [F], by simp [F]⟩)).congr (fun _ _ => rfl) (fun _ _ => hf_qi)
      exact False.elim (not_reach_lt_of_cofinal_walls hL.walls_cofinal hf_L_lt hR_f)
    · exact hgt
  -- Step 3: Build `hresp` ensuring `LOm2 ≤ f LOm2` for every finite `F < q m` containing `LOm2`.
  have hresp : ∀ F : Finset O, (∀ z ∈ F, z < q m) → LOm2 ∈ F →
      ∃ f, Response m p q E E F f ∧ LOm2 ≤ f LOm2 := by
    intro F hlowF hLF
    let F' : Finset O := insert (q i) F
    have hlowF' : ∀ z ∈ F', z < q m := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hE.shape.right i m hi le_rfl
      · exact hlowF z hz
    obtain ⟨f, rf'⟩ := hE.respond F' hlowF'
    have hLF' : LOm2 ∈ F' := Finset.mem_insert_of_mem hLF
    have hqiF' : q i ∈ F' := Finset.mem_insert_self _ _
    have hR_L_qi : Reach LOm2 (q i) := Reach.lower reach_LOm2_TOm2 hL_le_qi hqi_lt.le
    have hL_le_fL : LOm2 ≤ f LOm2 := by
      by_contra hlt_fL
      push Not at hlt_fL
      have hR_f : Reach (f LOm2) (p i) := by
        have hpin : f (q i) = p i := rf'.pin i hi.le hqiF'
        rw [← hpin]
        exact rf'.keep 0 (fun _ => LOm2) (fun _ => q i) hR_L_qi (fun _ _ => ⟨hLF', hqiF'⟩)
      obtain ⟨w, hwf, hwl, Ww⟩ := hL.walls_cofinal (f LOm2) hlt_fL
      exact (Ww.split hR_f (hwl.trans hL_lt_pi)).1.not_ge hwf
    have rf : Response m p q E E F f :=
      ⟨fun a ha b hb hab => rf'.mono a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab,
       fun z hz hzl => rf'.fix z (Finset.mem_insert_of_mem hz) hzl,
       fun j hj hmem => rf'.pin j hj (Finset.mem_insert_of_mem hmem),
       fun z hz => rf'.bound z (Finset.mem_insert_of_mem hz),
       fun k a b hEab inF => rf'.keep k a b hEab fun s hs =>
         ⟨Finset.mem_insert_of_mem (inF s hs).1, Finset.mem_insert_of_mem (inF s hs).2⟩⟩
    exact ⟨f, rf, hL_le_fL⟩
  -- Step 4: Rule out both `q i < LOm2 + (eps0 * ω + ω)` and `LOm2 + (eps0 * ω + ω) ≤ q i < TOm2`.
  by_cases hlt_om : q i < LOm2 + (eps0 * ω + ω)
  · have htop_ge : LOm2 + (eps0 * ω + ω) ≤ q m := by
      rw [htop]
      exact (add_le_add_right (by rw [deltaOm_zero]; exact (lt_add_one _).le) LOm2).trans
        (LOm2_add_deltaOm_lt_TOm2 0).le
    exact hne (E_eq_of_lt_L_add_omega_of_resp hL hE htop_ge hresp hi hlt_om)
  · push Not at hlt_om
    set d := q i - (LOm2 + (eps0 * ω + ω))
    have hqd : LOm2 + (eps0 * ω + ω) + d = q i := Ordinal.add_sub_cancel_of_le hlt_om
    have hd_lt_om : d < ω := by
      rw [← add_lt_add_iff_left (LOm2 + (eps0 * ω + ω)), hqd]
      have h2 : LOm2 + (eps0 * ω + ω) + ω = TOm2 := by
        unfold TOm2
        rw [show ω * (2 : O) = ω + ω by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]]
        simp only [add_assoc]
      rwa [h2]
    obtain ⟨r, hr⟩ := Ordinal.lt_omega0.mp hd_lt_om
    let Vr : Finset O := (Finset.range (6 + r)).image ptsLOm2
    have hsub : ∀ t ≤ 5 + r, ptsLOm2 t ∈ Vr := fun t ht =>
      Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
    have hlowVr : ∀ z ∈ Vr, z < q m := fun z hz => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_range] at ht
      have hle : ptsLOm2 t ≤ LOm2 + deltaOm r := by
        rw [← ptsLOm2_top r]; exact ptsLOm2_strict.monotone (by omega)
      exact htop ▸ (hle.trans_lt (LOm2_add_deltaOm_lt_TOm2 r))
    obtain ⟨f, rf, hL_le⟩ := hresp Vr hlowVr (by simpa [ptsLOm2] using hsub 0 (by omega))
    have hpc := pumpChain_of_posMap_ptsLOm2 r hsub (posMap_of_response rf)
    have h45 := hpc.toTuple.above_L hL (by simpa [ptsLOm2] using hL_le)
    have h5j : ∀ j ≤ r, ptsLOm2 (5 + j) ≤ f (ptsLOm2 (5 + j)) := by
      intro j hj
      induction j with
      | zero => simpa [ptsLOm2] using h45.2
      | succ j ihj =>
        have hprev := ihj (by omega)
        have hlt := hpc.strict (5 + j) (5 + (j + 1)) (by omega) (by omega)
        have h1 := Order.add_one_le_of_lt (hprev.trans_lt hlt)
        have hstep_eq : ptsLOm2 (5 + j) + 1 = ptsLOm2 (5 + (j + 1)) := by
          simp only [ptsLOm2, show 5 + j ≠ 0 by omega, show 5 + j ≠ 1 by omega,
            show 5 + j ≠ 2 by omega, show 5 + j ≠ 3 by omega, show 5 + j ≠ 4 by omega,
            show 5 + (j + 1) ≠ 0 by omega, show 5 + (j + 1) ≠ 1 by omega,
            show 5 + (j + 1) ≠ 2 by omega, show 5 + (j + 1) ≠ 3 by omega,
            show 5 + (j + 1) ≠ 4 by omega, ↓reduceIte,
            show 5 + j - 5 = j by omega, show 5 + (j + 1) - 5 = j + 1 by omega]
          rw [Nat.cast_add, Nat.cast_one, add_assoc]
        rwa [hstep_eq] at h1
    cases r with
    | zero =>
      have hqi_eq : q i = LOm2 + (eps0 * ω + ω) := by simpa [hr] using hqd.symm
      have hpin : f (q i) = p i := rf.pin i hi.le (by rw [hqi_eq]; simpa [ptsLOm2] using hsub 4 (by omega))
      exact hlt_pq.not_ge (by rw [← hpin, hqi_eq]; simpa [ptsLOm2] using h45.1)
    | succ j =>
      have hqi_eq : q i = ptsLOm2 (5 + j) := by
        rw [← hqd, hr]
        simp only [ptsLOm2, show 5 + j ≠ 0 by omega, show 5 + j ≠ 1 by omega,
          show 5 + j ≠ 2 by omega, show 5 + j ≠ 3 by omega, show 5 + j ≠ 4 by omega,
          ↓reduceIte, show 5 + j - 5 = j by omega]
        have hcast : ((j + 1 : ℕ) : O) = 1 + (j : O) := by norm_cast; omega
        rw [hcast, ← add_assoc]
      have hpin : f (q i) = p i := rf.pin i hi.le (by rw [hqi_eq]; exact hsub (5 + j) (by omega))
      exact hlt_pq.not_ge (by rw [← hpin, hqi_eq]; exact h5j j (by omega))

/-- **Main Theorem (Reachability past `T_{ω·2} = ε₀ · ω^(ω · 2) + ε₀ · ω + ω · 2`):**
`Reach L_{ω·2} W_{ω·2}` holds unconditionally in ZFC. -/
theorem reach_LOm2_WOm2 : Reach LOm2 WOm2 := by
  classical
  have hB : ClosedUnderD LOm2 := closedUnderD_LOm2
  have hsh : Shape 0 (fun _ => LOm2) (fun _ => WOm2) :=
    ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega,
     fun _ _ => LOm2_lt_TOm2.le.trans (lt_add_one TOm2).le⟩
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  -- Pick `N : ℕ` so that every `z ∈ F` with `z < TOm2` satisfies `z < LOm2 + deltaOm N`.
  have hN_exists : ∃ N : ℕ, ∀ z ∈ F, z < TOm2 → z < LOm2 + deltaOm N := by
    by_cases hne : (F.filter (· < TOm2)).Nonempty
    · have hmax : (F.filter (· < TOm2)).max' hne < ⨆ k : ℕ, (LOm2 + deltaOm k) :=
        TOm2_eq_iSup_deltaOm ▸ (Finset.mem_filter.mp ((F.filter (· < TOm2)).max'_mem hne)).2
      rw [Ordinal.lt_iSup_iff] at hmax
      obtain ⟨N, hN⟩ := hmax
      exact ⟨N, fun z hz hzlt =>
        ((F.filter (· < TOm2)).le_max' z (Finset.mem_filter.mpr ⟨hz, hzlt⟩)).trans_lt hN⟩
    · exact ⟨0, fun z hz hzlt => absurd ⟨z, Finset.mem_filter.mpr ⟨hz, hzlt⟩⟩ hne⟩
  obtain ⟨N, hN_bound⟩ := hN_exists
  -- Pick a wall `w < LOm2` above `F ∩ [0, LOm2)` with `(w + 1) + WOmK N < LOm2`.
  have hw_exists : ∃ w : O, (∀ z ∈ F.filter (· < LOm2), z < w + 1) ∧
      Wall w ∧ (w + 1) + WOmK N < LOm2 := by
    by_cases hne : (F.filter (· < LOm2)).Nonempty
    · have hmax : (F.filter (· < LOm2)).max' hne < LOm2 :=
        (Finset.mem_filter.mp ((F.filter (· < LOm2)).max'_mem hne)).2
      obtain ⟨w, hzw, hW, hltB⟩ := hBlocks_LOm2 N _ hmax
      exact ⟨w, fun z hz => ((F.filter (· < LOm2)).le_max' z hz).trans_lt hzw, hW, hltB⟩
    · obtain ⟨w, _, hW, hltB⟩ := hBlocks_LOm2 N 0 hB.pos
      exact ⟨w, fun z hz => absurd ⟨z, hz⟩ hne, hW, hltB⟩
  obtain ⟨w, hw_bound, hW, hltB⟩ := hw_exists
  set base : O := w + 1
  have hshW := wall_shift hW
  have hA : ClosedUnderD (LOmK N) := closedUnderD_LOmK N
  have hAg : AgreeBelow (LOmK N) LOm2 (deltaOm N + 1) := agreeBelow_LOmK_LOm2 N
  have hRA : Reach (LOmK N) (LOmK N + deltaOm N) := reach_LOmK_WOmK N
  let f : O → O := fun z =>
    if z < LOm2 then z
    else if z < TOm2 then base + (LOmK N + (z - LOm2))
    else base + (LOmK N + deltaOm N)
  have hf_mono : ∀ z ∈ F, ∀ w' ∈ F, z < w' → f z < f w' := fun z hz w' hw' hzw => by
    have hz_le_T : z ≤ TOm2 := Order.le_of_lt_add_one (hlow z hz)
    have hw'_le_T : w' ≤ TOm2 := Order.le_of_lt_add_one (hlow w' hw')
    dsimp only [f]
    by_cases hzl : z < LOm2
    · rw [if_pos hzl]
      by_cases hwl : w' < LOm2
      · rw [if_pos hwl]; exact hzw
      · rw [if_neg hwl]
        by_cases hwt : w' < TOm2
        · rw [if_pos hwt]; exact (hw_bound z (Finset.mem_filter.mpr ⟨hz, hzl⟩)).trans_le le_self_add
        · rw [if_neg hwt]; exact (hw_bound z (Finset.mem_filter.mpr ⟨hz, hzl⟩)).trans_le le_self_add
    · rw [if_neg hzl]
      have hwl : ¬ w' < LOm2 := fun h => hzl (hzw.trans h)
      rw [if_neg hwl]
      have hz_ge := not_lt.mp hzl
      have hw_ge := not_lt.mp hwl
      by_cases hzt : z < TOm2
      · rw [if_pos hzt]
        by_cases hwt : w' < TOm2
        · rw [if_pos hwt]
          have hsub : z - LOm2 < w' - LOm2 := by
            rw [← add_lt_add_iff_left LOm2, Ordinal.add_sub_cancel_of_le hz_ge,
              Ordinal.add_sub_cancel_of_le hw_ge]; exact hzw
          exact add_lt_add_right (add_lt_add_right hsub (LOmK N)) base
        · rw [if_neg hwt]
          have hsub : z - LOm2 < deltaOm N := by
            rw [← add_lt_add_iff_left LOm2, Ordinal.add_sub_cancel_of_le hz_ge]
            exact hN_bound z hz hzt
          exact add_lt_add_right (add_lt_add_right hsub (LOmK N)) base
      · have hwt : ¬ w' < TOm2 := fun h => hzt (hzw.trans h)
        have hz_eq : z = TOm2 := le_antisymm hz_le_T (not_lt.mp hzt)
        have hw'_eq : w' = TOm2 := le_antisymm hw'_le_T (not_lt.mp hwt)
        exact absurd (by rwa [hz_eq, hw'_eq] at hzw) (lt_irrefl TOm2)
  let f_sub : O → O := fun z => if z < LOm2 then z else base + (LOmK N + (z - LOm2))
  have hf_sub_eq_f : ∀ z < TOm2, f z = f_sub z := fun z hz => by
    dsimp only [f, f_sub]; split_ifs <;> rfl
  have hkeep_sub : ∀ {k : ℕ} {p q : ℕ → O}, E k p q →
      (∀ i ≤ k, p i < LOm2 → p i < base) →
      (∀ i ≤ k, q i < LOm2 → q i < base) →
      q k ≤ LOm2 + deltaOm N →
      Shape k (f_sub ∘ p) (f_sub ∘ q) →
      E k (f_sub ∘ p) (f_sub ∘ q) := by
    intro k p q hEpq _hq_p hq_base hqk_le hsh_f
    rcases lt_trichotomy (q k) LOm2 with hqk_lt | hqk_eq | hqk_gt
    · have hlt_all : ∀ i ≤ k, p i < LOm2 ∧ q i < LOm2 := fun i hi => by
        have hqi : q i < LOm2 := by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hqk_lt
          · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
        exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
      exact hEpq.congr (fun i hi => (if_pos (hlt_all i hi).1).symm)
        (fun i hi => (if_pos (hlt_all i hi).2).symm)
    · have heq := row_eq_at_limit_of_walls hB.walls_cofinal hEpq hqk_eq
      exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => congrArg f_sub (heq i hi))
    · have hpk_ge : LOm2 ≤ p k := by
        by_contra hlt
        push Not at hlt
        obtain ⟨w', pw, wl, W'⟩ := hB.walls_cofinal (p k) hlt
        exact (W'.split hEpq (wl.trans hqk_gt)).1.not_ge pw
      have hfix_lt : ∀ i ≤ k, p i < LOm2 → p i = q i := fun i hi hpi => by
        obtain ⟨w', pw, wl, W'⟩ := hB.walls_cofinal (p i) hpi
        exact (W'.split hEpq (wl.trans hqk_gt)).2 i hi pw
      have hqk_sub_pos : 0 < q k - LOm2 := ord_sub_pos hqk_gt
      have hqk_sub_le : q k - LOm2 ≤ deltaOm N := by
        rw [← add_le_add_iff_left LOm2, Ordinal.add_sub_cancel_of_le hqk_gt.le]; exact hqk_le
      have hqk_sub_lt : q k - LOm2 < deltaOm N + 1 := Order.lt_add_one_iff.mpr hqk_sub_le
      have hqk_lt_R1 : q k < LOm2 + (deltaOm N + 1) := by
        rw [← Ordinal.add_sub_cancel_of_le hqk_gt.le]; exact add_lt_add_right hqk_sub_lt LOm2
      have hex : ∃ j', j' ≤ k ∧ LOm2 ≤ p j' := ⟨k, le_rfl, hpk_ge⟩
      set j' := Nat.find hex
      have hj'_spec : j' ≤ k ∧ LOm2 ≤ p j' := Nat.find_spec hex
      have hj'_min : ∀ i < j', p i = q i ∧ q i < LOm2 := fun i hi => by
        have hpi_lt : p i < LOm2 := by
          by_contra hge; push Not at hge; exact Nat.find_min hex hi ⟨hi.le.trans hj'_spec.1, hge⟩
        have heq := hfix_lt i (hi.le.trans hj'_spec.1) hpi_lt
        exact ⟨heq, heq ▸ hpi_lt⟩
      rcases (Nat.zero_le j').eq_or_lt with hj'0 | hj'_pos
      · have hp0_ge : LOm2 ≤ p 0 := hj'0 ▸ hj'_spec.2
        have hge_all : ∀ s ≤ k, LOm2 ≤ p s ∧ LOm2 ≤ q s := fun s hs => by
          have hps : LOm2 ≤ p s := by
            rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
            · exact h0' ▸ hp0_ge
            · exact hp0_ge.trans (hEpq.shape.left 0 s hpos hs).le
          exact ⟨hps, hps.trans (hEpq.shape.le s hs)⟩
        let a' : ℕ → O := fun s => p s - LOm2
        let b' : ℕ → O := fun s => q s - LOm2
        have hsh' : Shape k a' b' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left LOm2, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).1,
               Ordinal.add_sub_cancel_of_le (hge_all t ht).1]; exact hEpq.shape.left s t hst ht,
           fun s t hst ht => by
             rw [← add_lt_add_iff_left LOm2, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).2,
               Ordinal.add_sub_cancel_of_le (hge_all t ht).2]; exact hEpq.shape.right s t hst ht,
           fun s hs => by
             rw [← add_le_add_iff_left LOm2, Ordinal.add_sub_cancel_of_le (hge_all s hs).1,
               Ordinal.add_sub_cancel_of_le (hge_all s hs).2]; exact hEpq.shape.le s hs⟩
        have hE_B : E k (fun s => LOm2 + a' s) (fun s => LOm2 + b' s) :=
          hEpq.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).1).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).2).symm)
        have hE_A := (hAg.iff_E hsh' hqk_sub_pos hqk_sub_lt).mpr hE_B
        have hE_sh := (hshW k (fun s => LOmK N + a' s) (fun s => LOmK N + b' s)).mpr hE_A
        exact hE_sh.congr
          (fun s hs => by simp [Function.comp, f_sub, base, not_lt_of_ge (hge_all s hs).1, a'])
          (fun s hs => by simp [Function.comp, f_sub, base, not_lt_of_ge (hge_all s hs).2, b'])
      · rcases hj'_spec.1.eq_or_lt with hj'_eq | hj'_lt
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have hR_base : Reach (base + LOmK N) (base + (LOmK N + (q (k' + 1) - LOm2))) := by
            have hR := Reach.lower hRA le_self_add (add_le_add_right hqk_sub_le (LOmK N))
            exact (hshW 0 (fun _ => LOmK N) (fun _ => LOmK N + (q (k' + 1) - LOm2))).mpr hR
          have hqk'_lt : q k' < LOm2 := (hj'_min k' (by omega)).2
          exact E_of_reach_between (r := base + LOmK N) hsh_f
            (fun i hi => by simp [Function.comp, (hj'_min i (by omega)).1])
            (by
              simp only [Function.comp, f_sub, if_pos hqk'_lt]
              exact (hq_base k' (Nat.le_succ k') hqk'_lt).trans_le le_self_add)
            (by simp only [Function.comp, f_sub, if_neg (not_lt_of_ge hpk_ge)]; exact add_le_add_right le_self_add base)
            (by simp only [Function.comp, f_sub, if_neg (not_lt_of_ge hqk_gt.le)]; exact hR_base)
        · have hge_tail : ∀ s ≤ k - j', LOm2 ≤ p (j' + s) ∧ LOm2 ≤ q (j' + s) := fun s hs => by
            have hps : LOm2 ≤ p (j' + s) := by
              rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
              · simpa [← h0'] using hj'_spec.2
              · exact hj'_spec.2.trans (hEpq.shape.left j' (j' + s) (by omega) (by omega)).le
            exact ⟨hps, hps.trans (hEpq.shape.le (j' + s) (by omega))⟩
          rcases hj'_spec.2.lt_or_eq with hpj'_gt | hpj'_eq
          · have hE_cons := hAg.drop_gt_B hEpq.shape hj'_pos hj'_lt hj'_min hpj'_gt hqk_lt_R1 hEpq 0 hA.pos
            have hE_sh := (hshW (k - j' + 1)
              (cons 0 (fun s => LOmK N + (p (j' + s) - LOm2)))
              (cons 0 (fun s => LOmK N + (q (j' + s) - LOm2)))).mpr hE_cons
            refine E_replace_fixed_prefix_with_lower (j := j') (p := base) hsh_f hj'_pos hj'_lt.le
              (fun i hi => ?_) ?_
            · obtain ⟨heq, hlt⟩ := hj'_min i hi
              exact ⟨by simp [Function.comp, heq],
                by
                  simp only [Function.comp, f_sub, if_pos hlt]
                  exact (hq_base i (hi.le.trans hj'_lt.le) hlt).le⟩
            · exact hE_sh.congr
                (fun s hs => by
                  cases s with
                  | zero => simp [cons, base]
                  | succ s' => simp [cons, Function.comp, f_sub, base, not_lt_of_ge (hge_tail s' (by omega)).1])
                (fun s hs => by
                  cases s with
                  | zero => simp [cons, base]
                  | succ s' => simp [cons, Function.comp, f_sub, base, not_lt_of_ge (hge_tail s' (by omega)).2])
          · have hE_A := hAg.drop_eq_B hEpq.shape hj'_pos hj'_lt hj'_min hpj'_eq.symm hqk_gt hqk_lt_R1 hEpq
            have hE_sh := (hshW (k - j')
              (fun s => LOmK N + (p (j' + s) - LOm2))
              (fun s => LOmK N + (q (j' + s) - LOm2))).mpr hE_A
            refine E_params_prefix j' k (f_sub ∘ p) (f_sub ∘ q) hsh_f hj'_lt.le
              (fun i hi => by simp [Function.comp, (hj'_min i hi).1]) ?_
            exact hE_sh.congr
              (fun s hs => by simp [Function.comp, f_sub, base, not_lt_of_ge (hge_tail s hs).1])
              (fun s hs => by simp [Function.comp, f_sub, base, not_lt_of_ge (hge_tail s hs).2])
  refine ⟨f, hf_mono, ?_, ?_, ?_, ?_⟩
  · intro z _ hzl; exact if_pos hzl
  · intro i hi hmem; obtain rfl := Nat.le_zero.mp hi; exact absurd (hlow _ hmem) (lt_irrefl _)
  · intro z hz
    dsimp only [f]
    split_ifs with hzl hzt
    · exact hzl
    · have hz_ge := not_lt.mp hzl
      have hsub : z - LOm2 < deltaOm N := by
        rw [← add_lt_add_iff_left LOm2, Ordinal.add_sub_cancel_of_le hz_ge]
        exact hN_bound z hz hzt
      exact (add_lt_add_right (add_lt_add_right hsub (LOmK N)) base).trans hltB
    · exact hltB
  · intro k p q hEpq inF
    have hsh_f : Shape k (f ∘ p) (f ∘ q) := shape_map hf_mono hEpq.shape inF
    have hqk_le_T : q k ≤ TOm2 := Order.le_of_lt_add_one (hlow (q k) (inF k le_rfl).2)
    rcases hqk_le_T.lt_or_eq with hqk_lt | hqk_eq
    · have hlt_all : ∀ i ≤ k, p i < TOm2 ∧ q i < TOm2 := fun i hi => by
        have hqi : q i < TOm2 := by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hqk_lt
          · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
        exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
      have hqk_le_N : q k ≤ LOm2 + deltaOm N := (hN_bound (q k) (inF k le_rfl).2 hqk_lt).le
      have hsh_sub : Shape k (f_sub ∘ p) (f_sub ∘ q) :=
        ⟨fun i j hij hj => by simpa [Function.comp, (hf_sub_eq_f _ (hlt_all i (hij.le.trans hj)).1),
            (hf_sub_eq_f _ (hlt_all j hj).1)] using hsh_f.left i j hij hj,
         fun i j hij hj => by simpa [Function.comp, (hf_sub_eq_f _ (hlt_all i (hij.le.trans hj)).2),
            (hf_sub_eq_f _ (hlt_all j hj).2)] using hsh_f.right i j hij hj,
         fun i hi => by simpa [Function.comp, (hf_sub_eq_f _ (hlt_all i hi).1),
            (hf_sub_eq_f _ (hlt_all i hi).2)] using hsh_f.le i hi⟩
      have hE_sub := hkeep_sub hEpq
        (fun i hi hpi => hw_bound (p i) (Finset.mem_filter.mpr ⟨(inF i hi).1, hpi⟩))
        (fun i hi hqi => hw_bound (q i) (Finset.mem_filter.mpr ⟨(inF i hi).2, hqi⟩))
        hqk_le_N hsh_sub
      exact hE_sub.congr
        (fun i hi => (hf_sub_eq_f (p i) (hlt_all i hi).1).symm)
        (fun i hi => (hf_sub_eq_f (q i) (hlt_all i hi).2).symm)
    · rcases (hEpq.shape.le k le_rfl).lt_or_eq with hpk_lt | hpk_eq
      · have hpk_lt_N : p k < LOm2 + deltaOm N := hN_bound (p k) (inF k le_rfl).1 (hqk_eq ▸ hpk_lt)
        have hqi_lt_N : ∀ i < k, q i < LOm2 + deltaOm N := fun i hi =>
          hN_bound (q i) (inF i hi.le).2 (hqk_eq ▸ hEpq.shape.right i k hi le_rfl)
        let q' : ℕ → O := fun i => if i = k then LOm2 + deltaOm N else q i
        have hEpq' : E k p q' := E_lower_roof hEpq hpk_lt_N.le (hqk_eq ▸ (LOm2_add_deltaOm_lt_TOm2 N).le) hqi_lt_N
        have hf_sub_p : ∀ i ≤ k, f_sub (p i) = f (p i) := fun i hi =>
          (hf_sub_eq_f (p i) (by
            rcases hi.eq_or_lt with rfl | hlt
            · exact hqk_eq ▸ hpk_lt
            · exact (hEpq.shape.le i hi).trans_lt (hqk_eq ▸ hEpq.shape.right i k hlt le_rfl))).symm
        have hf_sub_q' : ∀ i ≤ k, f_sub (q' i) = f (q i) := fun i hi => by
          by_cases hik : i = k
          · subst hik
            have hL_le : LOm2 ≤ LOm2 + deltaOm N := le_self_add
            simp [q', f_sub, f, hqk_eq, not_lt_of_ge hL_le, not_lt_of_ge LOm2_lt_TOm2.le]
          · have hqi_lt : q i < TOm2 := hqk_eq ▸ hEpq.shape.right i k (lt_of_le_of_ne hi hik) le_rfl
            simp only [q', if_neg hik]
            exact (hf_sub_eq_f (q i) hqi_lt).symm
        have hsh_sub : Shape k (f_sub ∘ p) (f_sub ∘ q') :=
          ⟨fun i j hij hj => by
             simp only [Function.comp, hf_sub_p i (hij.le.trans hj), hf_sub_p j hj]
             exact hsh_f.left i j hij hj,
           fun i j hij hj => by
             simp only [Function.comp, hf_sub_q' i (hij.le.trans hj), hf_sub_q' j hj]
             exact hsh_f.right i j hij hj,
           fun i hi => by
             simp only [Function.comp, hf_sub_p i hi, hf_sub_q' i hi]
             exact hsh_f.le i hi⟩
        have hE_sub := hkeep_sub hEpq'
          (fun i hi hpi => hw_bound (p i) (Finset.mem_filter.mpr ⟨(inF i hi).1, hpi⟩))
          (fun i hi hqi' => by
            by_cases hik : i = k
            · subst hik; simp only [q', if_pos rfl] at hqi'; exact absurd hqi' (not_lt_of_ge le_self_add)
            · simp only [q', if_neg hik] at hqi' ⊢
              exact hw_bound (q i) (Finset.mem_filter.mpr ⟨(inF i hi).2, hqi'⟩))
          (by simp [q']) hsh_sub
        exact hE_sub.congr (fun i hi => hf_sub_p i hi) (fun i hi => hf_sub_q' i hi)
      · have heq_all : ∀ i ≤ k, p i = q i := fun i hi => by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hpk_eq
          · exact E_eq_at_TOm2 hEpq hqk_eq hlt
        exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => congrArg f (heq_all i hi))

/-- **Main Theorem (Refutation of `Guard` at `T_{ω·2} = ε₀ · ω^(ω · 2) + ε₀ · ω + ω · 2`):** -/
theorem not_guard_TOm2 : ¬ Guard TOm2 TOm2 := by
  rintro ⟨V, tV, hV, gd⟩
  obtain ⟨f, rf⟩ := reach_LOm2_WOm2.respond V (fun z hz => (hV z hz).trans_lt (lt_add_one TOm2))
  exact ((gd f (posMap_of_response rf)).trans_lt (rf.bound TOm2 tV)).not_ge LOm2_lt_TOm2.le

/-- `T_{ω·2}` is NOT a `Wall`. -/
theorem not_wall_TOm2 : ¬ Wall TOm2 := fun h => not_guard_TOm2 h.top

/-- `T_{ω·2}` is NOT a `HardWallE`. -/
theorem not_hardWallE_TOm2 : ¬ HardWallE TOm2 := fun h =>
  h LOm2 LOm2_lt_TOm2.le WOm2 (lt_add_one TOm2) reach_LOm2_WOm2

/-- No ordinal `α` with `L_{ω·2} ≤ α ≤ T_{ω·2}` has a `Guard`. -/
theorem not_guard_LOm2_le_TOm2 {α : O} (hL : LOm2 ≤ α) (hT : α ≤ TOm2) : ¬ Guard α α := by
  rintro ⟨V, aV, hV, gd⟩
  obtain ⟨f, rf⟩ := reach_LOm2_WOm2.respond V
    (fun z hz => ((hV z hz).trans hT).trans_lt (lt_add_one TOm2))
  exact ((gd f (posMap_of_response rf)).trans_lt (rf.bound α aV)).not_ge hL

/-- For any strictly increasing finite prefix `z 0 < ... < z (r - 1) < T_{ω·2}`,
the row pinning `z 0, ..., z (r - 1)` and moving `T_{ω·2} ↦ W_{ω·2} = T_{ω·2} + 1` is in `E`. -/
theorem E_pin_prefix_TOm2_WOm2 {r : ℕ} {z : ℕ → O}
    (hz_mono : ∀ i j, i < j → j < r → z i < z j)
    (hz_lt : ∀ i < r, z i < TOm2) :
    E r (fun i => if i < r then z i else TOm2)
        (fun i => if i < r then z i else WOm2) := by
  classical
  let u : ℕ → O := fun i => if i < r then z i else TOm2
  let v : ℕ → O := fun i => if i < r then z i else WOm2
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
        simp only [v, if_pos hir, hjr, lt_irrefl, ↓reduceIte]; exact (hz_lt i hir).trans (lt_add_one TOm2)
      · simp only [v, if_pos (hij.trans hjlt), if_pos hjlt]; exact hz_mono i j hij hjlt
    · intro i hi
      rcases hi.eq_or_lt with hir | hilt
      · simp only [u, v, hir, lt_irrefl, ↓reduceIte]; exact (lt_add_one TOm2).le
      · simp only [u, v, if_pos hilt]; exact le_rfl
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  simp only [lt_irrefl, ↓reduceIte] at hlow
  have hN_exists : ∃ N : ℕ, ∀ x ∈ F, x < TOm2 → x < LOm2 + deltaOm N := by
    by_cases hne : (F.filter (· < TOm2)).Nonempty
    · have hmax : (F.filter (· < TOm2)).max' hne < ⨆ k : ℕ, (LOm2 + deltaOm k) :=
        TOm2_eq_iSup_deltaOm ▸ (Finset.mem_filter.mp ((F.filter (· < TOm2)).max'_mem hne)).2
      rw [Ordinal.lt_iSup_iff] at hmax
      obtain ⟨N, hN⟩ := hmax
      exact ⟨N, fun x hx hxlt =>
        ((F.filter (· < TOm2)).le_max' x (Finset.mem_filter.mpr ⟨hx, hxlt⟩)).trans_lt hN⟩
    · exact ⟨0, fun x hx hxlt => absurd ⟨x, Finset.mem_filter.mpr ⟨hx, hxlt⟩⟩ hne⟩
  obtain ⟨N, hN_bound⟩ := hN_exists
  let h : O → O := fun x => if x < TOm2 then x else LOm2 + deltaOm N
  have hh_mono : ∀ a ∈ F, ∀ b ∈ F, a < b → h a < h b := fun a ha b hb hab => by
    have ha_le : a ≤ TOm2 := Order.le_of_lt_add_one (hlow a ha)
    have hb_le : b ≤ TOm2 := Order.le_of_lt_add_one (hlow b hb)
    dsimp only [h]
    split_ifs with hat hbt hbt
    · exact hab
    · exact hN_bound a ha hat
    · exact absurd (hab.trans hbt) hat
    · have ha_eq : a = TOm2 := le_antisymm ha_le (not_lt.mp hat)
      have hb_eq : b = TOm2 := le_antisymm hb_le (not_lt.mp hbt)
      exact absurd (by rwa [ha_eq, hb_eq] at hab) (lt_irrefl TOm2)
  refine ⟨h, hh_mono, ?_, ?_, ?_, ?_⟩
  · intro x _ hxu
    have hu0 : u 0 ≤ TOm2 := by
      dsimp only [u]; split_ifs with h0
      · exact (hz_lt 0 h0).le
      · exact le_rfl
    exact if_pos (hxu.trans_le hu0)
  · intro i hi hmem
    rcases hi.eq_or_lt with hir | hilt
    · simp only [hir, lt_irrefl, ↓reduceIte] at hmem
      exact absurd (hlow WOm2 hmem) (lt_irrefl WOm2)
    · simp only [if_pos hilt]
      exact if_pos (hz_lt i hilt)
  · intro x hx
    simp only [lt_irrefl, ↓reduceIte]
    dsimp only [h]
    split_ifs with hxt
    · exact hxt
    · exact LOm2_add_deltaOm_lt_TOm2 N
  · intro k p q hEpq inF
    have hsh_h : Shape k (h ∘ p) (h ∘ q) := shape_map hh_mono hEpq.shape inF
    have hqk_le : q k ≤ TOm2 := Order.le_of_lt_add_one (hlow (q k) (inF k le_rfl).2)
    rcases hqk_le.lt_or_eq with hqk_lt | hqk_eq
    · have hlt_all : ∀ i ≤ k, p i < TOm2 ∧ q i < TOm2 := fun i hi => by
        have hqi : q i < TOm2 := by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hqk_lt
          · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
        exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
      exact hEpq.congr
        (fun i hi => (if_pos (hlt_all i hi).1).symm)
        (fun i hi => (if_pos (hlt_all i hi).2).symm)
    · rcases (hEpq.shape.le k le_rfl).lt_or_eq with hpk_lt | hpk_eq
      · have hpk_lt_N : p k < LOm2 + deltaOm N := hN_bound (p k) (inF k le_rfl).1 (hqk_eq ▸ hpk_lt)
        have hqi_lt_N : ∀ i < k, q i < LOm2 + deltaOm N := fun i hi =>
          hN_bound (q i) (inF i hi.le).2 (hqk_eq ▸ hEpq.shape.right i k hi le_rfl)
        let q' : ℕ → O := fun i => if i = k then LOm2 + deltaOm N else q i
        have hEpq' : E k p q' := E_lower_roof hEpq hpk_lt_N.le (hqk_eq ▸ (LOm2_add_deltaOm_lt_TOm2 N).le) hqi_lt_N
        exact hEpq'.congr
          (fun i hi => by
            have hpi_lt : p i < TOm2 := by
              rcases hi.eq_or_lt with rfl | hlt
              · exact hqk_eq ▸ hpk_lt
              · exact (hEpq.shape.le i hi).trans_lt (hqk_eq ▸ hEpq.shape.right i k hlt le_rfl)
            exact (if_pos hpi_lt).symm)
          (fun i hi => by
            by_cases hik : i = k
            · subst hik; simp [q', h, hqk_eq]
            · have hqi_lt : q i < TOm2 := hqk_eq ▸ hEpq.shape.right i k (lt_of_le_of_ne hi hik) le_rfl
              simp [q', h, hik, hqi_lt])
      · have heq_all : ∀ i ≤ k, p i = q i := fun i hi => by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hpk_eq
          · exact E_eq_at_TOm2 hEpq hqk_eq hlt
        exact (E.refl hsh_h.left).congr (fun _ _ => rfl) (fun i hi => congrArg h (heq_all i hi))

/-- The 8-point self-pumping guard set at `W_{ω·2} = T_{ω·2} + 1`. -/
private noncomputable def ptsWOm2 (i : ℕ) : O :=
  if i = 0 then LOm2
  else if i = 1 then LOm2 + eps0 * ω
  else if i = 2 then LOm2 + (eps0 * ω + 1)
  else if i = 3 then LOm2 + (eps0 * ω + 2)
  else if i = 4 then LOm2 + (eps0 * ω + ω)
  else if i = 5 then LOm2 + (eps0 * ω + ω) + 1
  else if i = 6 then TOm2
  else WOm2

private lemma ptsWOm2_strict : ∀ i j, i < j → j ≤ 7 → ptsWOm2 i < ptsWOm2 j := by
  have h01 : ptsWOm2 0 < ptsWOm2 1 := by simp [ptsWOm2, eps0_mul_omega_pos]
  have h12 : ptsWOm2 1 < ptsWOm2 2 := by
    simp only [ptsWOm2, one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    exact add_lt_add_right (lt_add_one _) LOm2
  have h23 : ptsWOm2 2 < ptsWOm2 3 := by
    simp only [ptsWOm2, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    exact add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) LOm2
  have h34 : ptsWOm2 3 < ptsWOm2 4 := by
    simp only [ptsWOm2, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    exact add_lt_add_right (add_lt_add_right (Ordinal.natCast_lt_omega0 2) (eps0 * ω)) LOm2
  have h45 : ptsWOm2 4 < ptsWOm2 5 := by
    simp only [ptsWOm2, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    exact lt_add_one _
  have h56 : ptsWOm2 5 < ptsWOm2 6 := by
    simp only [ptsWOm2, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    simpa [deltaOm_zero, add_assoc] using LOm2_add_deltaOm_lt_TOm2 0
  have h67 : ptsWOm2 6 < ptsWOm2 7 := by
    simp only [ptsWOm2, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    exact lt_add_one TOm2
  have hstep : ∀ i < 7, ptsWOm2 i < ptsWOm2 (i + 1) := fun i hi => by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h56
    · exact h67
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (by omega : i = j ∨ i < j) with rfl | hlt
    · exact hstep i (by omega)
    · exact (ih hlt (by omega)).trans (hstep j (by omega))

private noncomputable def VWOm2 : Finset O := (Finset.range 8).image ptsWOm2

private lemma ptsWOm2_mem (i : ℕ) (hi : i ≤ 7) : ptsWOm2 i ∈ VWOm2 :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

private lemma VWOm2_le : ∀ z ∈ VWOm2, z ≤ WOm2 := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  rw [Finset.mem_range] at hi
  rcases (by omega : i = 7 ∨ i < 7) with rfl | hlt
  · simp [ptsWOm2]
  · exact (ptsWOm2_strict i 7 hlt le_rfl).le

/-- **8-Point Self-Pumping Guard at `W_{ω·2} = T_{ω·2} + 1`:**
Any `PosMap` on `VWOm2` fixes `LOm2`, `TOm2`, and `WOm2` upward. -/
theorem guard_eight_points_WOm2 (g : O → O) (hg : PosMap VWOm2 g) :
    LOm2 ≤ g LOm2 ∧ TOm2 ≤ g TOm2 ∧ WOm2 ≤ g WOm2 := by
  classical
  let a : ℕ → O := fun i => g (ptsWOm2 i)
  have ha_strict : ∀ i j, i < j → j ≤ 7 → a i < a j := fun i j hij hj =>
    hg.mono (ptsWOm2 i) (ptsWOm2_mem i (by omega)) (ptsWOm2 j) (ptsWOm2_mem j hj) (ptsWOm2_strict i j hij hj)
  have hshift : E 1 (fun s => if s = 0 then a 1 else a 2) (fun s => if s = 0 then a 2 else a 3) :=
    (hg.keep 1 _ _ (shiftRow_L closedUnderD_LOm2) (fun s hs => by
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · exact ⟨by simpa [ptsWOm2] using ptsWOm2_mem 1 (by omega), by simpa [ptsWOm2] using ptsWOm2_mem 2 (by omega)⟩
      · exact ⟨by simpa [ptsWOm2] using ptsWOm2_mem 2 (by omega), by simpa [ptsWOm2] using ptsWOm2_mem 3 (by omega)⟩)).congr
      (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [a, ptsWOm2])
      (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [a, ptsWOm2])
  have hpin4 : E 4
      (fun i => if i = 0 then a 0 else if i = 1 then a 1 else if i = 2 then a 2 else if i = 3 then a 3 else a 4)
      (fun i => if i = 0 then a 0 else if i = 1 then a 1 else if i = 2 then a 2 else if i = 3 then a 3 else a 5) :=
    (hg.keep 4 _ _ pin4_LOm2 (fun i hi => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by simpa [ptsWOm2] using ptsWOm2_mem 0 (by omega), by simpa [ptsWOm2] using ptsWOm2_mem 0 (by omega)⟩
      · exact ⟨by simpa [ptsWOm2] using ptsWOm2_mem 1 (by omega), by simpa [ptsWOm2] using ptsWOm2_mem 1 (by omega)⟩
      · exact ⟨by simpa [ptsWOm2] using ptsWOm2_mem 2 (by omega), by simpa [ptsWOm2] using ptsWOm2_mem 2 (by omega)⟩
      · exact ⟨by simpa [ptsWOm2] using ptsWOm2_mem 3 (by omega), by simpa [ptsWOm2] using ptsWOm2_mem 3 (by omega)⟩
      · exact ⟨by simpa [ptsWOm2] using ptsWOm2_mem 4 (by omega), by simpa [ptsWOm2] using ptsWOm2_mem 5 (by omega)⟩)).congr
      (fun i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [a, ptsWOm2])
      (fun i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [a, ptsWOm2])
  have hreach : Reach (a 0) (a 7) :=
    (hg.keep 0 (fun _ => ptsWOm2 0) (fun _ => ptsWOm2 7)
      (reach_LOm2_WOm2.congr (fun _ _ => rfl) (fun _ _ => by simp [ptsWOm2]))
      (fun _ _ => ⟨ptsWOm2_mem 0 (by omega), ptsWOm2_mem 7 le_rfl⟩)).congr
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hpin6_src : E 6 (fun i => if i < 6 then ptsWOm2 i else TOm2)
      (fun i => if i < 6 then ptsWOm2 i else WOm2) :=
    E_pin_prefix_TOm2_WOm2 (r := 6) (z := ptsWOm2)
      (fun i j hij hj => ptsWOm2_strict i j hij (by omega))
      (fun i hi => by simpa [ptsWOm2] using ptsWOm2_strict i 6 hi (by omega))
  have hpin6 : E 6 (fun i => if i < 6 then a i else a 6) (fun i => if i < 6 then a i else a 7) :=
    (hg.keep 6 _ _ hpin6_src (fun i hi => by
      by_cases hlt : i < 6
      · simp only [if_pos hlt]; exact ⟨ptsWOm2_mem i (by omega), ptsWOm2_mem i (by omega)⟩
      · simp only [if_neg hlt]
        exact ⟨by simpa [ptsWOm2] using ptsWOm2_mem 6 (by omega), by simpa [ptsWOm2] using ptsWOm2_mem 7 le_rfl⟩)).congr
      (fun i hi => by by_cases hlt : i < 6 <;> simp [a, ptsWOm2, hlt])
      (fun i hi => by by_cases hlt : i < 6 <;> simp [a, ptsWOm2, hlt])
  -- Pump arbitrarily long strictly increasing chains `a 5 = seq 0 < seq 1 < ... < seq m < a 6`.
  have hchain : ∀ m : ℕ, ∃ seq : ℕ → O,
      seq 0 = a 5 ∧ (∀ i j, i < j → j ≤ m → seq i < seq j) ∧ seq m < a 6 := by
    intro m
    induction m with
    | zero => exact ⟨fun _ => a 5, rfl, fun _ _ hij hj => by omega, ha_strict 5 6 (by omega) (by omega)⟩
    | succ m ihm =>
      obtain ⟨seq, hseq0, hseq_mono, hseq_lt⟩ := ihm
      let F : Finset O := insert (a 6) ((Finset.range (m + 1)).image seq)
      have hlowF : ∀ z ∈ F, z < (fun i => if i < 6 then a i else a 7) 6 := fun z hz => by
        simp only [lt_irrefl, ↓reduceIte]
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ha_strict 6 7 (by omega) le_rfl
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
          rw [Finset.mem_range] at ht
          have hle : seq t ≤ seq m := by
            rcases (by omega : t = m ∨ t < m) with rfl | hlt
            · exact le_rfl
            · exact (hseq_mono t m hlt le_rfl).le
          exact (hle.trans_lt hseq_lt).trans (ha_strict 6 7 (by omega) le_rfl)
      obtain ⟨f, rf⟩ := hpin6.respond F hlowF
      have ha5_mem : a 5 ∈ F := Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hseq0⟩)
      have ha6_mem : a 6 ∈ F := Finset.mem_insert_self _ _
      have hf5 : f (a 5) = a 5 := by
        have h := rf.pin 5 (by omega) (by simpa using ha5_mem)
        simpa using h
      let seq' : ℕ → O := fun t => if t ≤ m then f (seq t) else f (a 6)
      refine ⟨seq', ?_, ?_, ?_⟩
      · simp [seq', hseq0, hf5]
      · intro i j hij hj
        by_cases hjm : j ≤ m
        · simp only [seq', if_pos (by omega : i ≤ m), if_pos hjm]
          exact rf.mono (seq i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩))
            (seq j) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩))
            (hseq_mono i j hij hjm)
        · have hj_eq : j = m + 1 := by omega
          have hi_le : i ≤ m := by omega
          simp only [seq', if_pos hi_le, if_neg hjm]
          have hlt_a6 : seq i < a 6 := by
            rcases hi_le.eq_or_lt with rfl | hlt
            · exact hseq_lt
            · exact (hseq_mono i m hlt le_rfl).trans hseq_lt
          exact rf.mono (seq i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩))
            (a 6) ha6_mem hlt_a6
      · simp only [seq', show ¬ (m + 1 ≤ m) by omega, ↓reduceIte]
        simpa using rf.bound (a 6) ha6_mem
  -- For every `m : ℕ`, build a `PumpChain m` from `a 0..a 4` and `seq 0..seq m`, yielding `LOmK m ≤ a 0`.
  have hLOm2_le : LOm2 ≤ a 0 := by
    refine Ordinal.iSup_le fun m => ?_
    obtain ⟨seq, hseq0, hseq_mono, hseq_lt⟩ := hchain m
    let b : ℕ → O := fun i => if i < 5 then a i else seq (i - 5)
    have hb_pc : PumpChain m b := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j hij hj
        by_cases hj5 : j < 5
        · simp only [b, if_pos (hij.trans hj5), if_pos hj5]
          exact ha_strict i j hij (by omega)
        · by_cases hi5 : i < 5
          · simp only [b, if_pos hi5, if_neg hj5]
            have hle : a 5 ≤ seq (j - 5) := by
              rw [← hseq0]
              rcases (Nat.zero_le (j - 5)).eq_or_lt with h0 | hpos
              · rw [← h0]
              · exact (hseq_mono 0 (j - 5) hpos (by omega)).le
            exact (ha_strict i 5 hi5 (by omega)).trans_le hle
          · simp only [b, if_neg hi5, if_neg hj5]
            exact hseq_mono (i - 5) (j - 5) (by omega) (by omega)
      · exact hshift.congr
          (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [b])
          (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [b])
      · exact hpin4.congr
          (fun i hi => by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
            simp [b])
          (fun i hi => by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
            simp [b, hseq0])
      · have hseq_le : seq m ≤ a 7 := (hseq_lt.trans (ha_strict 6 7 (by omega) le_rfl)).le
        have h0_le : a 0 ≤ seq m := by
          have h5_le : a 5 ≤ seq m := by
            rw [← hseq0]
            rcases (Nat.zero_le m).eq_or_lt with h0 | hpos
            · rw [← h0]
            · exact (hseq_mono 0 m hpos le_rfl).le
          exact (ha_strict 0 5 (by omega) (by omega)).le.trans h5_le
        have hR := Reach.lower hreach h0_le hseq_le
        simpa [b] using hR
    simpa [b] using ((towerOm_inv m).pump_lower b hb_pc).1
  -- From `LOm2 ≤ a 0`, deduce `LOm2 + deltaOm m < a 6` for every `m`, hence `TOm2 ≤ a 6` and `WOm2 ≤ a 7`.
  have hpt : PumpTuple (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) :=
    ⟨ha_strict 0 1 (by omega) (by omega), ha_strict 1 2 (by omega) (by omega),
     ha_strict 2 3 (by omega) (by omega), ha_strict 3 4 (by omega) (by omega),
     ha_strict 4 5 (by omega) (by omega), hshift,
     Reach.lower hreach (ha_strict 0 5 (by omega) (by omega)).le (ha_strict 5 7 (by omega) le_rfl).le,
     hpin4⟩
  have h5_ge : LOm2 + (eps0 * ω + ω) + 1 ≤ a 5 := (hpt.above_L closedUnderD_LOm2 hLOm2_le).2
  have hTOm2_le : TOm2 ≤ a 6 := by
    rw [TOm2_eq_iSup_deltaOm]
    refine Ordinal.iSup_le fun m => ?_
    obtain ⟨seq, hseq0, hseq_mono, hseq_lt⟩ := hchain m
    have hstep : ∀ t ≤ m, LOm2 + deltaOm t ≤ seq t := by
      intro t ht
      induction t with
      | zero => simpa [hseq0, deltaOm_zero, add_assoc] using h5_ge
      | succ t iht =>
        have hprev := iht (by omega)
        have hlt := hseq_mono t (t + 1) (Nat.lt_succ_self t) ht
        have h1 := Order.add_one_le_of_lt (hprev.trans_lt hlt)
        simpa [deltaOm_succ, add_assoc] using h1
    exact (hstep m le_rfl).trans hseq_lt.le
  have hWOm2_le : WOm2 ≤ a 7 := Order.add_one_le_of_lt (hTOm2_le.trans_lt (ha_strict 6 7 (by omega) le_rfl))
  exact ⟨by simpa [a, ptsWOm2] using hLOm2_le,
         by simpa [a, ptsWOm2] using hTOm2_le,
         by simpa [a, ptsWOm2] using hWOm2_le⟩

/-- **Main Theorem (Exact First Wall above `L_{ω·2} = ε₀ · ω^(ω · 2)`):**
`Wall (ε₀ · ω^(ω · 2) + ε₀ · ω + ω · 2 + 1)` holds unconditionally in ZFC. -/
theorem wall_WOm2 : Wall WOm2 where
  top := ⟨VWOm2, by simpa [ptsWOm2] using ptsWOm2_mem 7 le_rfl, VWOm2_le,
    fun g hg => (guard_eight_points_WOm2 g hg).2.2⟩
  still := by
    classical
    intro n x y hE htop i hi hyi
    have hresp : ∀ F : Finset O, (∀ z ∈ F, z < y n) → LOm2 ∈ F →
        ∃ f, Response n x y E E F f ∧ LOm2 ≤ f LOm2 := by
      intro F hlowF _
      let F' : Finset O := F ∪ VWOm2
      have hlowF' : ∀ z ∈ F', z < y n := fun z hz => by
        rcases Finset.mem_union.mp hz with hz | hz
        · exact hlowF z hz
        · exact (VWOm2_le z hz).trans_lt htop
      obtain ⟨f, rf'⟩ := hE.respond F' hlowF'
      have hpm : PosMap VWOm2 f :=
        ⟨fun a ha b hb hab => rf'.mono a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb) hab,
         fun k a b hEab inV => rf'.keep k a b hEab fun s hs =>
           ⟨Finset.mem_union_right _ (inV s hs).1, Finset.mem_union_right _ (inV s hs).2⟩⟩
      have hL_le := (guard_eight_points_WOm2 f hpm).1
      have rf : Response n x y E E F f :=
        ⟨fun a ha b hb hab => rf'.mono a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb) hab,
         fun z hz hzl => rf'.fix z (Finset.mem_union_left _ hz) hzl,
         fun j hj hmem => rf'.pin j hj (Finset.mem_union_left _ hmem),
         fun z hz => rf'.bound z (Finset.mem_union_left _ hz),
         fun k a b hEab inF => rf'.keep k a b hEab fun s hs =>
           ⟨Finset.mem_union_left _ (inF s hs).1, Finset.mem_union_left _ (inF s hs).2⟩⟩
      exact ⟨f, rf, hL_le⟩
    rcases hyi.lt_or_eq with hyi_lt_W | hyi_eq_W
    · have hyi_le_T : y i ≤ TOm2 := Order.le_of_lt_add_one hyi_lt_W
      rcases hyi_le_T.lt_or_eq with hyi_lt_T | hyi_eq_T
      · by_cases hlt_om : y i < LOm2 + (eps0 * ω + ω)
        · have htop_ge : LOm2 + (eps0 * ω + ω) ≤ y n :=
            ((add_le_add_right (by rw [deltaOm_zero]; exact (lt_add_one _).le) LOm2).trans
              (LOm2_add_deltaOm_lt_TOm2 0).le).trans ((lt_add_one TOm2).trans htop).le
          exact E_eq_of_lt_L_add_omega_of_resp closedUnderD_LOm2 hE htop_ge hresp hi hlt_om
        · push Not at hlt_om
          set d := y i - (LOm2 + (eps0 * ω + ω))
          have hyd : LOm2 + (eps0 * ω + ω) + d = y i := Ordinal.add_sub_cancel_of_le hlt_om
          have hd_lt_om : d < ω := by
            rw [← add_lt_add_iff_left (LOm2 + (eps0 * ω + ω)), hyd]
            have h2 : LOm2 + (eps0 * ω + ω) + ω = TOm2 := by
              unfold TOm2
              rw [show ω * (2 : O) = ω + ω by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]]
              simp only [add_assoc]
            rwa [h2]
          obtain ⟨r, hr⟩ := Ordinal.lt_omega0.mp hd_lt_om
          let Vr : Finset O := (Finset.range (6 + r)).image ptsLOm2
          have hsub : ∀ t ≤ 5 + r, ptsLOm2 t ∈ Vr := fun t ht =>
            Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
          have hlowVr : ∀ z ∈ Vr, z < y n := fun z hz => by
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
            rw [Finset.mem_range] at ht
            have hle : ptsLOm2 t ≤ LOm2 + deltaOm r := by
              rw [← ptsLOm2_top r]; exact ptsLOm2_strict.monotone (by omega)
            exact ((hle.trans_lt (LOm2_add_deltaOm_lt_TOm2 r)).trans (lt_add_one TOm2)).trans htop
          obtain ⟨f, rf, hL_le⟩ := hresp Vr hlowVr (by simpa [ptsLOm2] using hsub 0 (by omega))
          have hpc := pumpChain_of_posMap_ptsLOm2 r hsub (posMap_of_response rf)
          have h45 := hpc.toTuple.above_L closedUnderD_LOm2 (by simpa [ptsLOm2] using hL_le)
          have h5j : ∀ j ≤ r, ptsLOm2 (5 + j) ≤ f (ptsLOm2 (5 + j)) := by
            intro j hj
            induction j with
            | zero => simpa [ptsLOm2] using h45.2
            | succ j ihj =>
              have hprev := ihj (by omega)
              have hlt := hpc.strict (5 + j) (5 + (j + 1)) (by omega) (by omega)
              have h1 := Order.add_one_le_of_lt (hprev.trans_lt hlt)
              have hstep_eq : ptsLOm2 (5 + j) + 1 = ptsLOm2 (5 + (j + 1)) := by
                simp only [ptsLOm2, show 5 + j ≠ 0 by omega, show 5 + j ≠ 1 by omega,
                  show 5 + j ≠ 2 by omega, show 5 + j ≠ 3 by omega, show 5 + j ≠ 4 by omega,
                  show 5 + (j + 1) ≠ 0 by omega, show 5 + (j + 1) ≠ 1 by omega,
                  show 5 + (j + 1) ≠ 2 by omega, show 5 + (j + 1) ≠ 3 by omega,
                  show 5 + (j + 1) ≠ 4 by omega, ↓reduceIte,
                  show 5 + j - 5 = j by omega, show 5 + (j + 1) - 5 = j + 1 by omega]
                rw [Nat.cast_add, Nat.cast_one, add_assoc]
              rwa [hstep_eq] at h1
          cases r with
          | zero =>
            have hyi_eq : y i = LOm2 + (eps0 * ω + ω) := by simpa [hr] using hyd.symm
            have hpin : f (y i) = x i := rf.pin i hi.le (by rw [hyi_eq]; simpa [ptsLOm2] using hsub 4 (by omega))
            exact le_antisymm (hE.shape.le i hi.le) (by rw [← hpin, hyi_eq]; simpa [ptsLOm2] using h45.1)
          | succ j =>
            have hyi_eq : y i = ptsLOm2 (5 + j) := by
              rw [← hyd, hr]
              simp only [ptsLOm2, show 5 + j ≠ 0 by omega, show 5 + j ≠ 1 by omega,
                show 5 + j ≠ 2 by omega, show 5 + j ≠ 3 by omega, show 5 + j ≠ 4 by omega,
                ↓reduceIte, show 5 + j - 5 = j by omega]
              have hcast : ((j + 1 : ℕ) : O) = 1 + (j : O) := by norm_cast; omega
              rw [hcast, ← add_assoc]
            have hpin : f (y i) = x i := rf.pin i hi.le (by rw [hyi_eq]; exact hsub (5 + j) (by omega))
            exact le_antisymm (hE.shape.le i hi.le) (by rw [← hpin, hyi_eq]; exact h5j j (by omega))
      · obtain ⟨f, rf⟩ := hE.respond VWOm2 (fun z hz => (VWOm2_le z hz).trans_lt htop)
        have hT_le : TOm2 ≤ f TOm2 := (guard_eight_points_WOm2 f (posMap_of_response rf)).2.1
        have hpin : f TOm2 = x i := by
          rw [← hyi_eq_T]; exact rf.pin i hi.le (by rw [hyi_eq_T]; simpa [ptsWOm2] using ptsWOm2_mem 6 (by omega))
        exact le_antisymm (hE.shape.le i hi.le) (hyi_eq_T ▸ hpin ▸ hT_le)
    · obtain ⟨f, rf⟩ := hE.respond VWOm2 (fun z hz => (VWOm2_le z hz).trans_lt htop)
      have hW_le : WOm2 ≤ f WOm2 := (guard_eight_points_WOm2 f (posMap_of_response rf)).2.2
      have hpin : f WOm2 = x i := by
        rw [← hyi_eq_W]; exact rf.pin i hi.le (by rw [hyi_eq_W]; simpa [ptsWOm2] using ptsWOm2_mem 7 le_rfl)
      exact le_antisymm (hE.shape.le i hi.le) (hyi_eq_W ▸ hpin ▸ hW_le)

/-- **Main Theorem (Periodicity above `W_{ω·2}`):**
For every `n : ℕ` and `r : O`, `Wall (D_{ω·2} * n + r) ↔ Wall r`. -/
theorem wall_DOm2_mul_add_iff (n : ℕ) (r : O) :
    Wall (DOm2 * (n : O) + r) ↔ Wall r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    have hmul : DOm2 * ((n + 1 : ℕ) : O) + r = DOm2 * (n : O) + (DOm2 + r) := by
      push_cast; rw [mul_add, mul_one, add_assoc]
    rw [hmul, ih (DOm2 + r)]
    exact wall_add wall_WOm2

/-- Exact Cantor normal form `LOm2Succ = ε₀ · ω^(ω · 2 + 1)`. -/
theorem LOm2Succ_eq : LOm2Succ = eps0 * (ω ^ (ω * (2 : O) + 1)) := by
  unfold LOm2Succ DOm2 WOm2 TOm2
  rw [LOm2_eq]
  have h1 : eps0 * (ω ^ (ω * (2 : O))) ≤
      eps0 * (ω ^ (ω * (2 : O))) + (eps0 * ω + ω * (2 : O)) + 1 + 1 :=
    ((le_self_add.trans (lt_add_one _).le).trans (lt_add_one _).le)
  have htail : (eps0 * ω + ω * (2 : O)) + 1 + 1 < eps0 * (ω ^ (ω * (2 : O))) := by
    have hlt_om : ω < eps0 * ω := by
      have h1' : ω < eps0 := by simpa [omegaTower] using omegaTower_lt_eps0 1
      have h2' : (2 : O) ≤ ω := (Ordinal.natCast_lt_omega0 2).le
      calc ω < ω * (2 : O) := by
              have h := (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (by norm_num : (1 : O) < 2)
              rwa [mul_one] at h
        _ = ω + ω := by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
        _ ≤ eps0 + eps0 := add_le_add h1'.le h1'.le
        _ = eps0 * (2 : O) := by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
        _ ≤ eps0 * ω := mul_le_mul_right h2' eps0
    have h2lt : ω * (2 : O) + 1 + 1 < eps0 * ω := by
      have hmul2 : ω * (2 : O) = ω + ω := by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
      have h3w : ω * (2 : O) + 1 + 1 < ω * (3 : O) := by
        rw [show (3 : O) = (2 : O) + 1 by norm_num, mul_add, mul_one, add_assoc]
        apply add_lt_add_right
        have h2o : (1 : O) + 1 = ((2 : ℕ) : O) := by norm_cast
        rw [h2o]; exact Ordinal.natCast_lt_omega0 2
      have h3lt : ω * (3 : O) < eps0 * ω := by
        have h1' : ω < eps0 := by simpa [omegaTower] using omegaTower_lt_eps0 1
        calc ω * (3 : O) ≤ eps0 * (3 : O) := mul_le_mul_left h1'.le (3 : O)
          _ < eps0 * ω := (Ordinal.isNormal_mul_right eps0_pos).strictMono (Ordinal.natCast_lt_omega0 3)
      exact h3w.trans h3lt
    have hsum : (eps0 * ω + ω * (2 : O)) + 1 + 1 < eps0 * (ω ^ (2 : O)) := by
      calc (eps0 * ω + ω * (2 : O)) + 1 + 1
          = eps0 * ω + (ω * (2 : O) + 1 + 1) := by simp only [add_assoc]
        _ < eps0 * ω + eps0 * ω := add_lt_add_right h2lt (eps0 * ω)
        _ = eps0 * (ω * (2 : O)) := by
            rw [← mul_assoc, show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
        _ < eps0 * (ω * ω) :=
            (Ordinal.isNormal_mul_right eps0_pos).strictMono
              ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (Ordinal.natCast_lt_omega0 2))
        _ = eps0 * (ω ^ (2 : O)) := by
            rw [show (2 : O) = (1 : O) + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
    have h2_lt : (2 : O) < ω * (2 : O) := by
      calc (2 : O) < ω := Ordinal.natCast_lt_omega0 2
        _ ≤ ω * (2 : O) := by
            have h := (Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone (by norm_num : (1 : O) ≤ 2)
            rwa [mul_one] at h
    exact hsum.trans ((Ordinal.isNormal_mul_right eps0_pos).strictMono
      ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h2_lt))
  have h2 : eps0 * (ω ^ (ω * (2 : O))) + (eps0 * ω + ω * (2 : O)) + 1 + 1 <
      eps0 * (ω ^ (ω * (2 : O))) * (2 : O) := by
    have hmul2 : eps0 * (ω ^ (ω * (2 : O))) * (2 : O) =
        eps0 * (ω ^ (ω * (2 : O))) + eps0 * (ω ^ (ω * (2 : O))) := by
      rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
    have heq : eps0 * (ω ^ (ω * (2 : O))) + (eps0 * ω + ω * (2 : O)) + 1 + 1 =
        eps0 * (ω ^ (ω * (2 : O))) + ((eps0 * ω + ω * (2 : O)) + 1 + 1) := by
      simp only [add_assoc]
    rw [hmul2, heq]
    exact add_lt_add_right htail _
  have hle := mul_le_mul_left h1 ω
  have hge : (eps0 * (ω ^ (ω * (2 : O))) + (eps0 * ω + ω * (2 : O)) + 1 + 1) * ω ≤
      eps0 * (ω ^ (ω * (2 : O))) * ω := by
    calc (eps0 * (ω ^ (ω * (2 : O))) + (eps0 * ω + ω * (2 : O)) + 1 + 1) * ω
        ≤ (eps0 * (ω ^ (ω * (2 : O))) * (2 : O)) * ω := mul_le_mul_left h2.le ω
      _ = eps0 * (ω ^ (ω * (2 : O))) * ((2 : O) * ω) := mul_assoc _ _ _
      _ = eps0 * (ω ^ (ω * (2 : O))) * ω := by
          have h2w : ((2 : ℕ) : O) * ω = ω := Ordinal.natCast_mul_omega0 (by norm_num : 0 < 2)
          simpa using congrArg (eps0 * (ω ^ (ω * (2 : O))) * ·) h2w
  calc (eps0 * (ω ^ (ω * (2 : O))) + (eps0 * ω + ω * (2 : O)) + 1 + 1) * ω
      = eps0 * (ω ^ (ω * (2 : O))) * ω := le_antisymm hge hle
    _ = eps0 * (ω ^ (ω * (2 : O)) * ω) := mul_assoc _ _ _
    _ = eps0 * (ω ^ (ω * (2 : O) + 1)) := by
        rw [show ω ^ (ω * (2 : O) + 1) = ω ^ (ω * (2 : O)) * ω by
          rw [Ordinal.opow_add, Ordinal.opow_one]]

/-- `L_{ω·2 + 1} = ε₀ · ω^(ω · 2 + 1)` is closed under `D`. -/
theorem closedUnderD_LOm2Succ : ClosedUnderD LOm2Succ := by
  have hDOm2_pos : 0 < DOm2 :=
    (closedUnderD_LOm2.pos.trans LOm2_lt_TOm2).trans ((lt_add_one TOm2).trans (lt_add_one WOm2))
  have hD_lt_DOm2 : D < DOm2 := by
    have h1 : D < deltaOm 0 :=
      (delta_one ▸ delta_lt_eps0_mul_omega_add_omega 1).trans (by rw [deltaOm_zero]; exact lt_add_one _)
    exact ((h1.trans_le le_add_self).trans (LOm2_add_deltaOm_lt_TOm2 0)).trans
      ((lt_add_one TOm2).trans (lt_add_one WOm2))
  refine ⟨mul_pos hDOm2_pos Ordinal.omega0_pos, ?_⟩
  intro α hα
  rw [LOm2Succ, ← Ordinal.iSup_natCast, Ordinal.mul_iSup, Ordinal.lt_iSup_iff] at hα
  obtain ⟨n, hn⟩ := hα
  refine ⟨DOm2 * (n : O) + WOm2, hn.le.trans le_self_add,
    (wall_DOm2_mul_add_iff n WOm2).mpr wall_WOm2, ?_⟩
  have h1 : DOm2 * (n : O) + WOm2 + 1 + D < DOm2 * ((n + 2 : ℕ) : O) := by
    have hmul : DOm2 * ((n + 2 : ℕ) : O) = DOm2 * (n : O) + DOm2 + DOm2 := by
      have hcast : ((n + 2 : ℕ) : O) = (n : O) + 1 + 1 := by norm_cast
      rw [hcast, mul_add, mul_add, mul_one]
    rw [hmul, show DOm2 * (n : O) + WOm2 + 1 = DOm2 * (n : O) + DOm2 from by rw [add_assoc]; rfl]
    exact add_lt_add_right hD_lt_DOm2 _
  exact h1.trans ((Ordinal.isNormal_mul_right hDOm2_pos).strictMono (Ordinal.natCast_lt_omega0 (n + 2)))

/-- `Reach L_{ω·2 + 1} (L_{ω·2 + 1} + D)` holds unconditionally in ZFC. -/
theorem reach_LOm2Succ_add_D : Reach LOm2Succ (LOm2Succ + D) :=
  reach_L_add_D closedUnderD_LOm2Succ

#print axioms LOmK_eq
#print axioms WOmK_eq
#print axioms closedUnderD_LOmK
#print axioms reach_LOmK_WOmK
#print axioms wall_WOmK
#print axioms wall_DOmK_mul_add_iff
#print axioms not_guard_LOmK_lt_WOmK
#print axioms not_wall_LOmK_lt_WOmK
#print axioms LOm2_eq
#print axioms closedUnderD_LOm2
#print axioms reach_LOm2_add_deltaOm
#print axioms reach_LOm2_TOm2
#print axioms E_eq_at_TOm2
#print axioms reach_LOm2_WOm2
#print axioms not_guard_TOm2
#print axioms not_wall_TOm2
#print axioms not_hardWallE_TOm2
#print axioms not_guard_LOm2_le_TOm2
#print axioms wall_WOm2
#print axioms wall_DOm2_mul_add_iff
#print axioms LOm2Succ_eq
#print axioms closedUnderD_LOm2Succ
#print axioms reach_LOm2Succ_add_D

end LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower
