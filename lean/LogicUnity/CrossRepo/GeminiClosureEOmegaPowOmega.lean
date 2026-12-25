import LogicUnity.CrossRepo.GeminiClosureEWallTower

/-!
# CLOSURE on E: Refutation of `Guard` at `ε₀ · ω^ω + ε₀ · ω + ω`, Exact First Wall `ε₀ · ω^ω + ε₀ · ω + ω + 1`, and Extension to `ε₀ · ω^(ω + 1)`

Advances Rows 5 & 26 of `BLOCKED-OPUS56.md` (`CLOSURE on E`, `S_E = C_E`) unconditionally in ZFC
immediately beyond `GeminiClosureEWallTower`:

1. **Roof-lowering and no-move rigidity at `T_ω = ε₀ · ω^ω + ε₀ · ω + ω`:**
   - `E_lower_roof`: any `E`-row `E k p q` remains valid when its roof `q k` is lowered to any
     `c` with `p k ≤ c ≤ q k` and `∀ i < k, q i < c`.
   - `E_eq_at_TOm`: any `E`-row `E m p q` with roof `q m = T_ω` fixes every coordinate `i < m`
     (`p i = q i`).

2. **Refutation of guardedness at `T_ω = ε₀ · ω^ω + ε₀ · ω + ω`:**
   - `reach_LOm_WOm`: `Reach (ε₀ · ω^ω) (ε₀ · ω^ω + ε₀ · ω + ω + 1)` holds unconditionally in ZFC.
   - `not_guard_TOm`, `not_wall_TOm`, `not_hardWallE_TOm`: `T_ω = ε₀ · ω^ω + ε₀ · ω + ω` is
     **not guarded**, not a `HardWallE`, and not a `Wall`.
   - `not_guard_LOm_le_TOm`: no ordinal in `[ε₀ · ω^ω, ε₀ · ω^ω + ε₀ · ω + ω]` is guarded.

3. **Exact first wall above `L_ω = ε₀ · ω^ω`:**
   - `E_pin_prefix_TOm_WOm`: for every strictly increasing finite prefix `z 0 < ... < z (r - 1) < T_ω`,
     `E r (z_0, ..., z_{r-1}, T_ω) (z_0, ..., z_{r-1}, T_ω + 1)` holds.
   - `guard_six_points_WOm` & `guardBoth_LOm_WOm`: a 6-point witness set
     `{L_ω, L_ω + ε₀ · ω, L_ω + ε₀ · ω + 1, L_ω + ε₀ · ω + 2, T_ω, T_ω + 1}` forces
     `L_ω ≤ g L_ω`, `T_ω ≤ g T_ω`, and `T_ω + 1 ≤ g (T_ω + 1)` for every `PosMap g`,
     by generating `ShiftChain (m + 1)` for every `m : ℕ` via iterated responses to the 4-pin row.
   - `wall_WOm`: `Wall (ε₀ · ω^ω + ε₀ · ω + ω + 1)` holds unconditionally in ZFC.
     Thus `W_ω = ε₀ · ω^ω + ε₀ · ω + ω + 1` is the **exact first wall** above `L_ω = ε₀ · ω^ω`.

4. **Periodicity and the next limit `ε₀ · ω^(ω + 1)`:**
   - `wall_DOm_mul_add_iff`: `∀ n : ℕ, ∀ r : O, Wall (D_ω * n + r) ↔ Wall r`, where `D_ω = W_ω + 1`.
   - `LOmSucc_eq`: `D_ω * ω = ε₀ · ω^(ω + 1)`.
   - `closedUnderD_LOmSucc`: `ClosedUnderD (ε₀ · ω^(ω + 1))`.
   - `reach_LOmSucc_add_D` & `not_guard_LOmSucc_lt_add_D`: `Reach (ε₀ · ω^(ω+1)) (ε₀ · ω^(ω+1) + D)`
     and no ordinal in `[ε₀ · ω^(ω+1), ε₀ · ω^(ω+1) + D)` is guarded or a wall.
-/

namespace LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega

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

/-! ### Section 4: Periodicity above `W_ω` and extension to `L_{ω+1} = ε₀ · ω^(ω + 1)` -/

/-- **Main Theorem 4 (Periodicity above `W_ω`):**
For every `n : ℕ` and `r : O`, `Wall (D_ω · n + r) ↔ Wall r`, where `D_ω = W_ω + 1`. -/
theorem wall_DOm_mul_add_iff (n : ℕ) (r : O) : Wall (DOm * (n : O) + r) ↔ Wall r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    have hmul : DOm * ((n + 1 : ℕ) : O) + r = DOm * (n : O) + (DOm + r) := by
      push_cast; rw [mul_add, mul_one, add_assoc]
    rw [hmul, ih (DOm + r)]
    exact wall_add wall_WOm

/-- Exact Cantor normal form of `D_ω · ω = ε₀ · ω^(ω + 1)`. -/
theorem LOmSucc_eq : LOmSucc = eps0 * (ω ^ (ω + 1 : O)) := by
  unfold LOmSucc DOm WOm TOm LOm LOmTower
  have h1 : eps0 * (ω ^ ω) ≤ (eps0 * (ω ^ ω) + (eps0 * ω + ω)) + 1 + 1 :=
    le_self_add.trans ((lt_add_one _).le.trans (lt_add_one _).le)
  have h2 : (eps0 * (ω ^ ω) + (eps0 * ω + ω)) + 1 + 1 < eps0 * (ω ^ ω) * (2 : O) := by
    have hmul2 : eps0 * (ω ^ ω) * (2 : O) = eps0 * (ω ^ ω) + eps0 * (ω ^ ω) := by
      have : (2 : O) = 1 + 1 := by norm_num
      rw [this, mul_add, mul_one]
    rw [hmul2, add_assoc, add_assoc]
    apply add_lt_add_right
    have hlt_om : ω < eps0 * ω := by
      have h1' : ω < eps0 := by simpa [omegaTower] using omegaTower_lt_eps0 1
      have h2' : (2 : O) ≤ ω := (Ordinal.natCast_lt_omega0 2).le
      calc ω < ω * (2 : O) := by
              have h12 : (1 : O) < (2 : O) := by norm_num
              have h := (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono h12
              rwa [mul_one] at h
        _ = ω + ω := by
              have : (2 : O) = 1 + 1 := by norm_num
              rw [this, mul_add, mul_one]
        _ ≤ eps0 + eps0 := add_le_add h1'.le h1'.le
        _ = eps0 * (2 : O) := by
              have : (2 : O) = 1 + 1 := by norm_num
              rw [this, mul_add, mul_one]
        _ ≤ eps0 * ω := mul_le_mul_right h2' eps0
    have hlt1 : eps0 * ω + ω < eps0 * (ω ^ (2 : O)) := by
      calc eps0 * ω + ω
          < eps0 * ω + eps0 * ω := add_lt_add_right hlt_om (eps0 * ω)
        _ = eps0 * ω * (2 : O) := by
            have : (2 : O) = 1 + 1 := by norm_num
            rw [this, mul_add, mul_one]
        _ = eps0 * (ω * (2 : O)) := mul_assoc _ _ _
        _ < eps0 * (ω * ω) :=
            (Ordinal.isNormal_mul_right eps0_pos).strictMono
              ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (Ordinal.natCast_lt_omega0 2))
        _ = eps0 * (ω ^ (2 : O)) := by
            rw [show (2 : O) = (1 : O) + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
    have hlt_om3 : eps0 * ω + ω + (1 + 1) < eps0 * (ω ^ (3 : O)) := by
      have h11 : (1 : O) + 1 < eps0 * (ω ^ (2 : O)) := by
        have h2_lt_om : (2 : O) < ω := Ordinal.natCast_lt_omega0 2
        have : (1 : O) + 1 = (2 : O) := by norm_num
        rw [this]
        exact h2_lt_om.trans (hlt_om.trans (le_self_add.trans_lt hlt1))
      calc eps0 * ω + ω + (1 + 1)
          < eps0 * ω + ω + eps0 * (ω ^ (2 : O)) := add_lt_add_right h11 _
        _ ≤ eps0 * (ω ^ (2 : O)) + eps0 * (ω ^ (2 : O)) := add_le_add_left hlt1.le _
        _ = eps0 * (ω ^ (2 : O)) * (2 : O) := by
            have : (2 : O) = 1 + 1 := by norm_num
            rw [this, mul_add, mul_one]
        _ = eps0 * (ω ^ (2 : O) * (2 : O)) := mul_assoc _ _ _
        _ < eps0 * (ω ^ (2 : O) * ω) :=
            (Ordinal.isNormal_mul_right eps0_pos).strictMono
              ((Ordinal.isNormal_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)).strictMono
                (Ordinal.natCast_lt_omega0 2))
        _ = eps0 * (ω ^ (3 : O)) := by
            rw [show (3 : O) = (2 : O) + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
    have hlt_omw : eps0 * (ω ^ (3 : O)) < eps0 * (ω ^ ω) :=
      (Ordinal.isNormal_mul_right eps0_pos).strictMono
        ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 3))
    simpa [add_assoc] using hlt_om3.trans hlt_omw
  have hle : eps0 * (ω ^ ω) * ω ≤ ((eps0 * (ω ^ ω) + (eps0 * ω + ω)) + 1 + 1) * ω :=
    mul_le_mul_left h1 ω
  have hge : ((eps0 * (ω ^ ω) + (eps0 * ω + ω)) + 1 + 1) * ω ≤ eps0 * (ω ^ ω) * ω := by
    calc ((eps0 * (ω ^ ω) + (eps0 * ω + ω)) + 1 + 1) * ω
        ≤ (eps0 * (ω ^ ω) * (2 : O)) * ω := mul_le_mul_left h2.le ω
      _ = eps0 * (ω ^ ω) * ((2 : O) * ω) := mul_assoc _ _ _
      _ = eps0 * (ω ^ ω) * ω := by
          have h2w : ((2 : ℕ) : O) * ω = ω := Ordinal.natCast_mul_omega0 (by norm_num : 0 < 2)
          simpa using congrArg (eps0 * (ω ^ ω) * ·) h2w
  calc ((eps0 * (ω ^ ω) + (eps0 * ω + ω)) + 1 + 1) * ω
      = eps0 * (ω ^ ω) * ω := le_antisymm hge hle
    _ = eps0 * (ω ^ ω * ω) := mul_assoc _ _ _
    _ = eps0 * (ω ^ (ω + 1 : O)) := by rw [Ordinal.opow_add, Ordinal.opow_one]

/-- `L_{ω+1} = ε₀ · ω^(ω + 1)` is `ClosedUnderD` unconditionally in ZFC. -/
theorem closedUnderD_LOmSucc : ClosedUnderD LOmSucc := by
  have hDOm_pos : 0 < DOm := (zero_le : (0 : O) ≤ LOm).trans_lt
    (LOm_lt_TOm.trans ((lt_add_one TOm).trans (lt_add_one WOm)))
  have hD_lt_DOm : D < DOm := by
    unfold DOm WOm TOm
    have h1 : D < eps0 * ω + ω := delta_one ▸ delta_lt_eps0_mul_omega_add_omega 1
    exact (h1.trans_le le_add_self).trans ((lt_add_one _).trans (lt_add_one _))
  refine ⟨mul_pos hDOm_pos Ordinal.omega0_pos, ?_⟩
  intro α hα
  rw [LOmSucc, ← Ordinal.iSup_natCast, Ordinal.mul_iSup, Ordinal.lt_iSup_iff] at hα
  obtain ⟨n, hn⟩ := hα
  refine ⟨DOm * (n : O) + WOm, hn.le.trans le_self_add, (wall_DOm_mul_add_iff n WOm).mpr wall_WOm, ?_⟩
  have h1 : DOm * (n : O) + WOm + 1 + D < DOm * ((n + 2 : ℕ) : O) := by
    have hmul : DOm * ((n + 2 : ℕ) : O) = DOm * (n : O) + DOm + DOm := by
      have hcast : ((n + 2 : ℕ) : O) = (n : O) + 1 + 1 := by norm_cast
      rw [hcast, mul_add, mul_add, mul_one]
    rw [hmul, show DOm * (n : O) + WOm + 1 = DOm * (n : O) + DOm from by rw [add_assoc]; rfl]
    exact add_lt_add_right hD_lt_DOm _
  exact h1.trans ((Ordinal.isNormal_mul_right hDOm_pos).strictMono (Ordinal.natCast_lt_omega0 (n + 2)))

/-- **Main Theorem 5 (Reachability and Unguarded Gap at `ε₀ · ω^(ω + 1)`):**
`Reach (ε₀ · ω^(ω + 1)) (ε₀ · ω^(ω + 1) + D)` holds, and no ordinal in
`[ε₀ · ω^(ω + 1), ε₀ · ω^(ω + 1) + D)` is guarded or a wall. -/
theorem reach_LOmSucc_add_D : Reach (eps0 * (ω ^ (ω + 1 : O))) (eps0 * (ω ^ (ω + 1 : O)) + D) := by
  rw [← LOmSucc_eq]
  exact reach_L_add_D closedUnderD_LOmSucc

theorem not_guard_LOmSucc_lt_add_D {t : O} (hlo : eps0 * (ω ^ (ω + 1 : O)) ≤ t)
    (hhi : t < eps0 * (ω ^ (ω + 1 : O)) + D) : ¬ Guard t t := by
  rintro ⟨V, tV, hV, gd⟩
  obtain ⟨f, rf⟩ := reach_LOmSucc_add_D.respond V (fun z hz => (hV z hz).trans_lt hhi)
  exact ((gd f (posMap_of_response rf)).trans_lt (rf.bound t tV)).not_ge hlo

theorem not_wall_LOmSucc_lt_add_D {t : O} (hlo : eps0 * (ω ^ (ω + 1 : O)) ≤ t)
    (hhi : t < eps0 * (ω ^ (ω + 1 : O)) + D) : ¬ Wall t :=
  fun hW => not_guard_LOmSucc_lt_add_D hlo hhi hW.top

end LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega

#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.E_lower_roof
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.E_eq_at_TOm
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.reach_LOm_WOm
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.not_guard_TOm
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.not_wall_TOm
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.not_hardWallE_TOm
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.not_guard_LOm_le_TOm
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.E_pin_prefix_TOm_WOm
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.guard_six_points_WOm
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.wall_WOm
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.wall_DOm_mul_add_iff
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.LOmSucc_eq
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.closedUnderD_LOmSucc
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.reach_LOmSucc_add_D
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.not_guard_LOmSucc_lt_add_D
#print axioms LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega.not_wall_LOmSucc_lt_add_D
