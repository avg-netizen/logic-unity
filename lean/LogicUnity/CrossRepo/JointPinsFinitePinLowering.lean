import LogicUnity.CrossRepo.JointPinsCoreHardWalls
import LogicUnity.CrossRepo.JointPinsStageOne
import LogicUnity.CrossRepo.RnIndexCalibrationCore

/-!
# JOINTPINS: Unconditional Finite-Prefix Lowering and `< ω` Parameter Closure at Stage One (`S_E`)

Advances active `ROADMAP.md` target `JOINTPINS` Question (1) ("Does the closure stop at stage one?")
and resolves the `1 ≤ n < ω` parameter obstruction at `S_E := (iterCore ordinal_omegaRegular 1).1`
on `Ordinal.{0}`. All theorems are unconditional in ZFC (no normal measure or large-cardinal
hypothesis).

## Main results

1. **Finite-prefix lowering for `JointPins.E` (`E_lower_finite_prefix`)**:
   If `E n x y` holds on `Ordinal.{0}`, `r ≤ n`, `x` and `y` agree on `< r`, and `q` is strictly
   increasing on `< r` with `q i < ω` and `q i ≤ x i` for all `i < r`, then replacing the first
   `r` coordinates of both `x` and `y` by `q` preserves `E n`.
2. **Unconditional `< ω` parameter closure at stage 1 (`leastTopParam_lt_stageOne_of_lt_omega`,
   `stepCore_eq_stageOne_of_le_omega`, `stepCore_omega_eq_stageOne`)**:
   Every realizable finite positive `E`-demand with parameters strictly below `ω` has its least
   top strictly below `S_E`. Consequently `(stepCore ordinal_omegaRegular a _).1 = S_E` for every
   `a ≤ ω`, in particular at `a = ω`.
3. **Full `< ω` pin invariance for `S_E` (`stageOne_Er_of_lt_omega`, `stageOne_E1_of_lt_omega`,
   `stageOne_E1_coreLimit_of_lt_omega`)**:
   For every strictly increasing finite tuple `q_0 < ... < q_{r-1} < ω` and every `b ≥ S_E`,
   `E r (q_0, ..., q_{r-1}, S_E) (q_0, ..., q_{r-1}, b)` holds. In particular, for every `p < ω`,
   `E 1 (cons p (fun _ => S_E)) (cons p (fun _ => C_E))`.
4. **Stage-1 stopping reduction to `ω ≤ p < S_E` (`stageOne_eq_coreLimit_iff_forall_E1`,
   `stageOne_lt_coreLimit_exists_omega_le_param`)**:
   `S_E = C_E` iff `∀ p < S_E, E 1 (cons p (fun _ => S_E)) (cons p (fun _ => C_E))`. Hence if
   `S_E < C_E`, any witnessing parameter satisfies `ω ≤ p < S_E`.
5. **Sharpness at `ω` & `R1Calculator` checks (`r1Calculator_finite_pin_checks`)**:
   `ω` is the exact least ordinal moved by `E` (`lh_E n = n` for all `n : ℕ`, `lh_E ω = ω + 1`),
   corroborated below `ε₀` via `R1Calculator.endpoint` and `R1Calculator.intervalCheck` (`by decide`).
-/

namespace LogicUnity.CrossRepo.JointPinsFinitePinLowering

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open Ordinal
open scoped Ordinal

abbrev O := Ordinal.{0}

/-- Stage 1 of the ZFC parameterized least-top hierarchy on `Ordinal.{0}` (`S_E`). -/
noncomputable abbrev stageOneO : O := (iterCore ordinal_omegaRegular 1).1

/-- Least core point of `JointPins.E` on `Ordinal.{0}` (`C_E`). -/
noncomputable abbrev coreLimitO : O := coreLimit ordinal_omegaRegular

/-! ### 1. Strict monotonicity on initial finite segments -/

/-- A function strictly increasing on `{0, ..., k}` in `Ordinal.{0}` satisfies `m ≤ f m` for all
`m ≤ k`. -/
theorem nat_le_of_strictMono_le {f : O → O} {k : ℕ}
    (hmono : ∀ a b : ℕ, a < b → b ≤ k → f (a : O) < f (b : O)) :
    ∀ m ≤ k, (m : O) ≤ f (m : O) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact zero_le
  | succ m ih =>
    intro hm
    have hprev : (m : O) ≤ f (m : O) := ih (Nat.le_of_succ_le hm)
    have hlt : (m : O) < f ((m + 1 : ℕ) : O) :=
      hprev.trans_lt (hmono m (m + 1) (Nat.lt_succ_self m) hm)
    have hsucc : Order.succ (m : O) ≤ f ((m + 1 : ℕ) : O) := Order.succ_le_of_lt hlt
    simpa [Order.succ_eq_add_one] using hsucc

/-- If `f` is strictly increasing on `{0, ..., k}` and `f k = k`, then `f m = m` for all
`m ≤ k`. -/
theorem nat_eq_of_strictMono_top {f : O → O} {k : ℕ}
    (hmono : ∀ a b : ℕ, a < b → b ≤ k → f (a : O) < f (b : O))
    (htop : f (k : O) = (k : O)) :
    ∀ m ≤ k, f (m : O) = (m : O) := by
  intro m hm
  have hge : (m : O) ≤ f (m : O) := nat_le_of_strictMono_le hmono m hm
  have hle : ∀ d, m + d ≤ k → f ((k - d : ℕ) : O) ≤ ((k - d : ℕ) : O) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using htop.le
    | succ d ih =>
      intro hd
      have hkd : k - (d + 1) < k - d := by omega
      have hkd_le : k - d ≤ k := Nat.sub_le k d
      have h1 : f ((k - (d + 1) : ℕ) : O) < ((k - d : ℕ) : O) :=
        (hmono _ _ hkd hkd_le).trans_le (ih (by omega))
      have hsucc : ((k - d : ℕ) : O) = Order.succ ((k - (d + 1) : ℕ) : O) := by
        rw [Order.succ_eq_add_one]
        have : k - d = (k - (d + 1)) + 1 := by omega
        rw [this]
        push_cast
        rfl
      rw [hsucc] at h1
      exact Order.le_of_lt_succ h1
  have hle_m : f (m : O) ≤ (m : O) := by
    have := hle (k - m) (by omega)
    have hkm : k - (k - m) = m := by omega
    rwa [hkm] at this
  exact le_antisymm hle_m hge

/-- Every strictly increasing `u : Fin n → Ordinal.{0}` satisfies `(j.1 : O) ≤ u j`. -/
theorem nat_le_of_strictMono_fin {n : ℕ} {u : Fin n → O} (hu : StrictMono u) (j : Fin n) :
    (j.1 : O) ≤ u j := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero => exact zero_le
  | succ m ih =>
    have hlt : (m : O) < u ⟨m + 1, hm⟩ :=
      (ih (Nat.lt_of_succ_lt hm)).trans_lt (hu (by exact Nat.lt_succ_self m))
    have hsucc : Order.succ (m : O) ≤ u ⟨m + 1, hm⟩ := Order.succ_le_of_lt hlt
    simpa [Order.succ_eq_add_one] using hsucc

/-- Any finite set of ordinals `< ω` is strictly bounded by some natural number `M`. -/
theorem exists_nat_gt_finset_lt_omega (F : Finset O) :
    ∃ M : ℕ, ∀ p ∈ F, p < ω → p < (M : O) := by
  classical
  let Flt := F.filter (· < ω)
  rcases Flt.eq_empty_or_nonempty with hE | hNE
  · refine ⟨0, fun p hp hpω => ?_⟩
    have hmem : p ∈ Flt := Finset.mem_filter.mpr ⟨hp, hpω⟩
    rw [hE] at hmem
    exact False.elim (Finset.notMem_empty _ hmem)
  · have hmax : Flt.max' hNE < ω := (Finset.mem_filter.mp (Finset.max'_mem Flt hNE)).2
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hmax
    refine ⟨k + 1, fun p hp hpω => ?_⟩
    have hle : p ≤ (k : O) := hk ▸ Finset.le_max' Flt p (Finset.mem_filter.mpr ⟨hp, hpω⟩)
    exact hle.trans_lt (by exact_mod_cast Nat.lt_succ_self k)

/-! ### 2. Finite-prefix lowering for `JointPins.E` -/

private theorem E_lower_finite_prefix_aux (top : O) :
    ∀ {n : ℕ} {x y q : ℕ → O}, y n = top → E n x y →
      ∀ {r : ℕ}, r ≤ n →
        (∀ i < r, x i = y i) →
        (∀ i j, i < j → j < r → q i < q j) →
        (∀ i < r, q i < ω) →
        (∀ i < r, q i ≤ x i) →
        E n (fun i => if i < r then q i else x i) (fun i => if i < r then q i else y i) := by
  refine WellFounded.induction wellFounded_lt (C := fun top : O =>
    ∀ {n : ℕ} {x y q : ℕ → O}, y n = top → E n x y →
      ∀ {r : ℕ}, r ≤ n →
        (∀ i < r, x i = y i) →
        (∀ i j, i < j → j < r → q i < q j) →
        (∀ i < r, q i < ω) →
        (∀ i < r, q i ≤ x i) →
        E n (fun i => if i < r then q i else x i) (fun i => if i < r then q i else y i)) top ?_
  intro top ih n x y q htop h r hr hfix hq_mono hq_lt hq_le
  classical
  rcases r with _ | r'
  · exact h.congr (fun i _ => by simp) (fun i _ => by simp)
  · set r := r' + 1
    set x' : ℕ → O := fun i => if i < r then q i else x i
    set y' : ℕ → O := fun i => if i < r then q i else y i
    have hr'_lt : r' < n := by omega
    have hshape : Shape n x' y' := by
      refine ⟨?_, ?_, ?_⟩
      · intro i j ij jn
        dsimp only [x']
        by_cases hj : j < r
        · have hi : i < r := ij.trans hj
          rw [if_pos hi, if_pos hj]
          exact hq_mono i j ij hj
        · rw [if_neg hj]
          by_cases hi : i < r
          · rw [if_pos hi]
            exact (hq_le i hi).trans_lt (h.shape.left i j ij jn)
          · rw [if_neg hi]
            exact h.shape.left i j ij jn
      · intro i j ij jn
        dsimp only [y']
        by_cases hj : j < r
        · have hi : i < r := ij.trans hj
          rw [if_pos hi, if_pos hj]
          exact hq_mono i j ij hj
        · rw [if_neg hj]
          by_cases hi : i < r
          · rw [if_pos hi]
            exact ((hq_le i hi).trans_eq (hfix i hi)).trans_lt (h.shape.right i j ij jn)
          · rw [if_neg hi]
            exact h.shape.right i j ij jn
      · intro i hi
        dsimp only [x', y']
        by_cases hir : i < r
        · rw [if_pos hir, if_pos hir]
        · rw [if_neg hir, if_neg hir]
          exact h.shape.le i hi
    refine unfold_E.mpr ⟨hshape, fun F low => ?_⟩
    have hy'n : y' n = y n := by
      dsimp only [y']; rw [if_neg (by omega)]
    have hx'n : x' n = x n := by
      dsimp only [x']; rw [if_neg (by omega)]
    have low_y : ∀ p ∈ F, p < y n := fun p hp => hy'n ▸ low p hp
    by_cases hxr' : x r' < ω
    · -- Subcase 1: `x r' < ω`. Adjoining `{0, ..., k}` forces `f` to be the identity on `≤ k`.
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hxr'
      let initFin : Finset O := (Finset.range (k + 1)).image (fun m : ℕ => (m : O))
      let F₁ : Finset O := F ∪ initFin
      have hsubF : ∀ p ∈ F, p ∈ F₁ := fun p hp => Finset.mem_union_left _ hp
      have hmem_nat : ∀ m ≤ k, (m : O) ∈ F₁ := fun m hm =>
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), rfl⟩)
      have low₁ : ∀ p ∈ F₁, p < y n := by
        intro p hp
        rcases Finset.mem_union.mp hp with hpF | hpI
        · exact low_y p hpF
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hpI
          have hmk : (m : O) ≤ (k : O) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hyr' : y r' = (k : O) := (hfix r' (Nat.lt_succ_self r')).symm.trans hk
          exact (hmk.trans_eq hyr'.symm).trans_lt (h.shape.right r' n hr'_lt le_rfl)
      obtain ⟨f, rf⟩ := h.respond F₁ low₁
      have hf_mono_nat : ∀ a b : ℕ, a < b → b ≤ k → f (a : O) < f (b : O) := fun a b ab bk =>
        rf.mono (a : O) (hmem_nat a (ab.le.trans bk)) (b : O) (hmem_nat b bk) (by exact_mod_cast ab)
      have hfk : f (k : O) = (k : O) := by
        have hyr' : y r' = (k : O) := (hfix r' (Nat.lt_succ_self r')).symm.trans hk
        have hpin := rf.pin r' hr'_lt.le (hyr'.symm ▸ hmem_nat k le_rfl)
        rwa [hyr', hk] at hpin
      have hf_id : ∀ m ≤ k, f (m : O) = (m : O) := nat_eq_of_strictMono_top hf_mono_nat hfk
      have hf_id_le : ∀ p, p ≤ (k : O) → f p = p := by
        intro p hp
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp (hp.trans_lt (Ordinal.natCast_lt_omega0 k))
        exact hf_id m (by exact_mod_cast hp)
      have hq_le_k : ∀ i < r, q i ≤ (k : O) := by
        intro i hi
        have hxi : x i ≤ x r' := by
          rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
          · exact le_rfl
          · exact (h.shape.left i r' hlt hr'_lt.le).le
        exact (hq_le i hi).trans (hxi.trans_eq hk)
      refine ⟨f, fun p hp q' hq' pq => rf.mono p (hsubF p hp) q' (hsubF q' hq') pq, ?_, ?_, ?_, ?_⟩
      · intro p hp hpx0
        have hpx0' : p < q 0 := by simpa [x', r] using hpx0
        exact hf_id_le p (hpx0'.le.trans (hq_le_k 0 (Nat.succ_pos r')))
      · intro i hi hyF
        dsimp only [x', y'] at hyF ⊢
        by_cases hir : i < r
        · simp only [if_pos hir] at hyF ⊢
          exact hf_id_le (q i) (hq_le_k i hir)
        · simp only [if_neg hir] at hyF ⊢
          exact rf.pin i hi (hsubF _ hyF)
      · intro p hp
        rw [hx'n]
        exact rf.bound p (hsubF p hp)
      · intro m u v huv inF
        exact rf.keep m u v huv (fun i hi => ⟨hsubF _ (inF i hi).1, hsubF _ (inF i hi).2⟩)
    · -- Subcase 2: `ω ≤ x r'`. Adjoin `{0, ..., M}` above `q r'` and all finite points of `F`,
      -- keep `f` on `≥ ω` and set `f' = id` on `< ω`, using `ih` on `keep`.
      have hω_le_xr' : ω ≤ x r' := not_lt.mp hxr'
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt_finset_lt_omega F
      obtain ⟨k_q, hk_q⟩ := Ordinal.lt_omega0.mp (hq_lt r' (Nat.lt_succ_self r'))
      let M : ℕ := max M₀ (k_q + 1)
      have hF_lt_M : ∀ p ∈ F, p < ω → p < (M : O) := fun p hp hpω =>
        (hM₀ p hp hpω).trans_le (by exact_mod_cast le_max_left M₀ (k_q + 1))
      have hqr'_lt_M : q r' < (M : O) := by
        rw [hk_q]
        have : k_q < M := (Nat.lt_succ_self k_q).trans_le (le_max_right M₀ (k_q + 1))
        exact_mod_cast this
      let initFin : Finset O := (Finset.range (M + 1)).image (fun m : ℕ => (m : O))
      let F₁ : Finset O := F ∪ initFin
      have hsubF : ∀ p ∈ F, p ∈ F₁ := fun p hp => Finset.mem_union_left _ hp
      have hmem_nat : ∀ m ≤ M, (m : O) ∈ F₁ := fun m hm =>
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), rfl⟩)
      have low₁ : ∀ p ∈ F₁, p < y n := by
        intro p hp
        rcases Finset.mem_union.mp hp with hpF | hpI
        · exact low_y p hpF
        · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hpI
          have h1 : (m : O) < ω := Ordinal.natCast_lt_omega0 m
          have h2 : ω ≤ y r' := hfix r' (Nat.lt_succ_self r') ▸ hω_le_xr'
          exact (h1.trans_le h2).trans (h.shape.right r' n hr'_lt le_rfl)
      obtain ⟨f, rf⟩ := h.respond F₁ low₁
      have hf_mono_nat : ∀ a b : ℕ, a < b → b ≤ M → f (a : O) < f (b : O) := fun a b ab bM =>
        rf.mono (a : O) (hmem_nat a (ab.le.trans bM)) (b : O) (hmem_nat b bM) (by exact_mod_cast ab)
      have hf_ge_nat : ∀ m ≤ M, (m : O) ≤ f (m : O) := nat_le_of_strictMono_le hf_mono_nat
      have hf_ge_fin : ∀ p ∈ F, p < ω → p ≤ f p := by
        intro p hp hpω
        have hpM : p < (M : O) := hF_lt_M p hp hpω
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hpω
        exact hf_ge_nat m (by exact_mod_cast hpM.le)
      let f' : O → O := fun p => if p < ω then p else f p
      refine ⟨f', ?_, ?_, ?_, ?_, ?_⟩
      · -- mono
        intro p hp p' hp' pp'
        dsimp only [f']
        by_cases hpω : p < ω
        · rw [if_pos hpω]
          by_cases hp'ω : p' < ω
          · rw [if_pos hp'ω]; exact pp'
          · rw [if_neg hp'ω]
            exact (hf_ge_fin p hp hpω).trans_lt (rf.mono p (hsubF p hp) p' (hsubF p' hp') pp')
        · have hp'ω : ¬ p' < ω := fun hlt => hpω (pp'.trans hlt)
          rw [if_neg hpω, if_neg hp'ω]
          exact rf.mono p (hsubF p hp) p' (hsubF p' hp') pp'
      · -- fix
        intro p _ hpx0
        have hpx0' : p < q 0 := by simpa [x', r] using hpx0
        have hpω : p < ω := hpx0'.trans (hq_lt 0 (Nat.succ_pos r'))
        simp [f', hpω]
      · -- pin
        intro i hi hyF
        dsimp only [x', y', f'] at hyF ⊢
        by_cases hir : i < r
        · simp only [if_pos hir] at hyF ⊢
          rw [if_pos (hq_lt i hir)]
        · simp only [if_neg hir] at hyF ⊢
          have hyω : ¬ y i < ω := by
            have hyr' : ω ≤ y r' := hfix r' (Nat.lt_succ_self r') ▸ hω_le_xr'
            have hr'i : r' < i := by omega
            exact not_lt.mpr (hyr'.trans (h.shape.right r' i hr'i hi).le)
          rw [if_neg hyω]
          exact rf.pin i hi (hsubF _ hyF)
      · -- bound
        intro p hp
        rw [hx'n]
        dsimp only [f']
        by_cases hpω : p < ω
        · rw [if_pos hpω]
          exact (hpω.trans_le hω_le_xr').trans (h.shape.left r' n hr'_lt le_rfl)
        · rw [if_neg hpω]
          exact rf.bound p (hsubF p hp)
      · -- keep
        intro m u v huv inF
        by_cases hall : ∀ i ≤ m, u i < ω
        · -- Every coordinate is `< ω`, so `u = v` on `≤ m` and `f'` is the identity there.
          have huv_eq : ∀ i ≤ m, u i = v i := fun i hi => JointPinsCoreHardWalls.fin_no_move huv hi (hall i hi)
          refine huv.congr (fun i hi => ?_) (fun i hi => ?_)
          · simp [f', hall i hi]
          · simp [f', huv_eq i hi ▸ hall i hi]
        · -- There is a least `s ≤ m` with `ω ≤ u s`. Apply `ih` to `rf.keep` with prefix `s`.
          push Not at hall
          have hex : ∃ i, i ≤ m ∧ ω ≤ u i := hall
          let s := Nat.find hex
          have hs_spec : s ≤ m ∧ ω ≤ u s := Nat.find_spec hex
          have hs_le : s ≤ m := hs_spec.1
          have hus_ge : ω ≤ u s := hs_spec.2
          have hlt_s : ∀ i < s, u i < ω := by
            intro i hi
            by_contra hge
            rw [not_lt] at hge
            exact Nat.find_min hex hi ⟨hi.le.trans hs_le, hge⟩
          have hkeep : E m (f ∘ u) (f ∘ v) :=
            rf.keep m u v huv (fun i hi => ⟨hsubF _ (inF i hi).1, hsubF _ (inF i hi).2⟩)
          have htop_lt : (f ∘ v) m < top := by
            rw [← htop]
            exact (rf.bound (v m) (hsubF _ (inF m le_rfl).2)).trans_le (h.shape.le n le_rfl)
          have hlower := ih ((f ∘ v) m) htop_lt rfl hkeep hs_le
            (fun i hi => by
              have heq : u i = v i := JointPinsCoreHardWalls.fin_no_move huv (hi.le.trans hs_le) (hlt_s i hi)
              simp [heq])
            (fun i j ij js => huv.shape.left i j ij (js.le.trans hs_le))
            hlt_s
            (fun i hi => hf_ge_fin (u i) (inF i (hi.le.trans hs_le)).1 (hlt_s i hi))
          refine hlower.congr (fun i hi => ?_) (fun i hi => ?_)
          · by_cases his : i < s
            · simp [f', his, hlt_s i his]
            · have hui_ge : ω ≤ u i := by
                rcases (not_lt.mp his).eq_or_lt with rfl | hsi
                · exact hus_ge
                · exact hus_ge.trans (huv.shape.left s i hsi hi).le
              simp [f', his, not_lt.mpr hui_ge]
          · by_cases his : i < s
            · have heq : u i = v i := JointPinsCoreHardWalls.fin_no_move huv hi (hlt_s i his)
              simp [f', his, ← heq, hlt_s i his]
            · have hui_ge : ω ≤ u i := by
                rcases (not_lt.mp his).eq_or_lt with rfl | hsi
                · exact hus_ge
                · exact hus_ge.trans (huv.shape.left s i hsi hi).le
              have hvi_ge : ω ≤ v i := hui_ge.trans (huv.shape.le i hi)
              simp [f', his, not_lt.mpr hvi_ge]

/-- **Finite-prefix lowering for `JointPins.E` on `Ordinal.{0}`:**
Any fixed prefix `x i = y i` (`i < r ≤ n`) of an `E`-row can be replaced simultaneously on both
sides by any strictly increasing sequence `q_0 < ... < q_{r-1} < ω` satisfying `q i ≤ x i`. -/
theorem E_lower_finite_prefix {n : ℕ} {x y q : ℕ → O} (h : E n x y)
    {r : ℕ} (hr : r ≤ n)
    (hfix : ∀ i < r, x i = y i)
    (hq_mono : ∀ i j, i < j → j < r → q i < q j)
    (hq_lt : ∀ i < r, q i < ω)
    (hq_le : ∀ i < r, q i ≤ x i) :
    E n (fun i => if i < r then q i else x i) (fun i => if i < r then q i else y i) :=
  E_lower_finite_prefix_aux (y n) rfl h hr hfix hq_mono hq_lt hq_le

/-! ### 3. Unconditional `< ω` parameter closure at stage 1 (`S_E`) -/

/-- Every unparameterized `LeastTop` on `Ordinal.{0}` lies strictly below `stageOneO` (`S_E`). -/
theorem leastTop_lt_stageOne {k : ℕ} {D : PosDemand (k + 1)} {t : O} (ht : LeastTop D t) :
    t < stageOneO := by
  let q₀ : ParamDemand (iterCore ordinal_omegaRegular 0).1 (k + 1) := (fun _ => none, D)
  have hreal : ∀ v, RealizesParam q₀ v ↔ Realizes D v := fun v => by
    constructor
    · exact fun hv => hv.1
    · exact fun hv => ⟨hv, fun _ _ hp => by cases hp⟩
  have ht₀ : LeastTopParam q₀ t :=
    ⟨let ⟨v, hv, hvt⟩ := ht.1; ⟨v, (hreal v).mpr hv, hvt⟩,
     fun v hv => ht.2 v ((hreal v).mp hv)⟩
  exact leastStrictBound_gt ordinal_omegaRegular
    (stepCoreSet_countable (iterCore ordinal_omegaRegular 0).2) t
    (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, q₀⟩, t, ht₀, le_rfl⟩))

/-- `ω + 1 < stageOneO`, hence `ω < stageOneO` and `0 < stageOneO`. -/
theorem omega_add_one_lt_stageOne : (ω : O) + 1 < stageOneO := by
  let D : PosDemand 2 := {⟨0, fun _ => (0 : Fin 2), fun _ => (1 : Fin 2)⟩}
  have hreal : Realizes D (![ω, ω + 1] : Fin 2 → O) := by
    refine ⟨?_, fun r hr => ?_⟩
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i; fin_cases i; exact lt_add_one ω
    · rw [Finset.mem_singleton] at hr; subst hr
      exact JointPinsCoreHardWalls.reach_omega_succ.congr
        (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx])
        (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx])
  have hlt : LeastTop (Ω := O) D (ω + 1) := by
    refine ⟨⟨![ω, ω + 1], hreal, rfl⟩, fun v hv => ?_⟩
    have hreach : Reach (v 0) (v 1) := by
      have h0 := hv.2 ⟨0, fun _ => 0, fun _ => 1⟩ (Finset.mem_singleton_self _)
      exact h0.congr
        (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx])
        (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [padIdx])
    have h01 : v 0 < v 1 := hv.1 (by decide : (0 : Fin 2) < 1)
    have hω_le : (ω : O) ≤ v 0 := by
      by_contra hlt0
      rw [not_le] at hlt0
      exact h01.ne (JointPinsCoreHardWalls.fin_no_move hreach le_rfl hlt0)
    have hsucc : Order.succ (ω : O) ≤ v 1 := Order.succ_le_of_lt (hω_le.trans_lt h01)
    simpa [Order.succ_eq_add_one] using hsucc
  exact leastTop_lt_stageOne hlt

theorem omega_lt_stageOne : (ω : O) < stageOneO :=
  (lt_add_one ω).trans omega_add_one_lt_stageOne

theorem zero_lt_stageOne : (0 : O) < stageOneO :=
  (Ordinal.natCast_lt_omega0 0).trans omega_lt_stageOne

theorem stageOne_le_coreLimit : stageOneO ≤ coreLimitO :=
  iterCore_le_core ordinal_omegaRegular (coreLimit_isCore ordinal_omegaRegular) 1

/-- **Main finite-parameter closure theorem at stage 1:**
Every realizable finite positive `E`-demand on `Ordinal.{0}` with fixed parameters strictly
below `ω` has its least top strictly below `stageOneO` (`S_E`). -/
theorem leastTopParam_lt_stageOne_of_lt_omega {k : ℕ} {q : ParamDemand (ω : O) (k + 1)} {t : O}
    (ht : LeastTopParam q t) : t < stageOneO := by
  classical
  obtain ⟨v, hv, hvt⟩ := ht.1
  let F : Finset O := Finset.univ.image v
  obtain ⟨M, hM⟩ := exists_nat_gt_finset_lt_omega F
  let initM : Finset O := (Finset.range M).image (fun a : ℕ => (a : O))
  let G : Finset O := F ∪ initM
  have hG_ne : G.Nonempty := ⟨v 0, Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ 0))⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hG_ne).ne'
  let e : Fin (m + 1) ≃o G := G.orderIsoOfFin hm
  let g : Fin (m + 1) → O := fun j => (e j).1
  have hg_mono : StrictMono g := fun i j ij => e.strictMono ij
  have hmem_initM : ∀ a < M, (a : O) ∈ G := fun a ha =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩)
  have hM_le : M ≤ m + 1 := by
    have hcard_init : initM.card = M := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hsub : initM ⊆ G := Finset.subset_union_right
    have hle := Finset.card_le_card hsub
    omega
  have hg_lt_M_iff : ∀ x ∈ G, x < ω → x < (M : O) := by
    intro x hx hxω
    rcases Finset.mem_union.mp hx with hxF | hxI
    · exact hM x hxF hxω
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxI
      exact_mod_cast Finset.mem_range.mp ha
  have hg_init : ∀ a (ha : a < M), g ⟨a, lt_of_lt_of_le ha hM_le⟩ = (a : O) := by
    intro a
    induction a with
    | zero =>
      intro ha
      have h0G : (0 : O) ∈ G := hmem_initM 0 ha
      have hle : g ⟨0, lt_of_lt_of_le ha hM_le⟩ ≤ (0 : O) := by
        let j₀ := e.symm ⟨0, h0G⟩
        have h0le : (⟨0, lt_of_lt_of_le ha hM_le⟩ : Fin (m + 1)) ≤ j₀ := Fin.zero_le j₀
        have := hg_mono.monotone h0le
        simpa [g, j₀] using this
      exact le_antisymm hle zero_le
    | succ a ih =>
      intro ha
      have ha' : a < M := Nat.lt_of_succ_lt ha
      have hprev : g ⟨a, lt_of_lt_of_le ha' hM_le⟩ = (a : O) := ih ha'
      have hgt : (a : O) < g ⟨a + 1, lt_of_lt_of_le ha hM_le⟩ := by
        rw [← hprev]
        exact hg_mono (by exact Nat.lt_succ_self a)
      have hge : ((a + 1 : ℕ) : O) ≤ g ⟨a + 1, lt_of_lt_of_le ha hM_le⟩ := by
        have hsucc : Order.succ (a : O) ≤ g ⟨a + 1, lt_of_lt_of_le ha hM_le⟩ := Order.succ_le_of_lt hgt
        simpa [Order.succ_eq_add_one] using hsucc
      have ha1G : ((a + 1 : ℕ) : O) ∈ G := hmem_initM (a + 1) ha
      let j₁ := e.symm ⟨((a + 1 : ℕ) : O), ha1G⟩
      have hj₁_eq : g j₁ = ((a + 1 : ℕ) : O) := by simp [g, j₁]
      have hj₁_gt : a < j₁.1 := by
        by_contra hle
        rw [not_lt] at hle
        have hgj : g j₁ ≤ g ⟨a, lt_of_lt_of_le ha' hM_le⟩ := hg_mono.monotone hle
        rw [hj₁_eq, hprev] at hgj
        exact (by exact_mod_cast Nat.lt_succ_self a : (a : O) < ((a + 1 : ℕ) : O)).not_ge hgj
      have hle : g ⟨a + 1, lt_of_lt_of_le ha hM_le⟩ ≤ ((a + 1 : ℕ) : O) := by
        rw [← hj₁_eq]
        exact hg_mono.monotone (by exact Nat.succ_le_of_lt hj₁_gt)
      exact le_antisymm hle hge
  have hg_lt_omega_iff : ∀ j : Fin (m + 1), g j < ω ↔ j.1 < M := by
    intro j
    constructor
    · intro hjω
      have hjM : g j < (M : O) := hg_lt_M_iff (g j) (e j).2 hjω
      obtain ⟨a, ha_eq⟩ := Ordinal.lt_omega0.mp hjω
      have haM : a < M := by
        rw [ha_eq] at hjM
        exact_mod_cast hjM
      have hga : g ⟨a, lt_of_lt_of_le haM hM_le⟩ = g j := (hg_init a haM).trans ha_eq.symm
      have hj_eq : j = ⟨a, lt_of_lt_of_le haM hM_le⟩ := hg_mono.injective hga.symm
      simpa [hj_eq] using haM
    · intro hjM
      have heq : g j = (j.1 : O) := hg_init j.1 hjM
      rw [heq]
      exact Ordinal.natCast_lt_omega0 j.1
  -- Inclusion `ι : Fin (k + 1) → Fin (m + 1)` with `g ∘ ι = v`.
  let ι : Fin (k + 1) → Fin (m + 1) :=
    fun i => e.symm ⟨v i, Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩
  have hgι : ∀ i : Fin (k + 1), g (ι i) = v i := fun i => by simp [g, ι]
  have hι_mono : StrictMono ι := by
    intro i j ij
    have hlt : g (ι i) < g (ι j) := by rw [hgι, hgι]; exact hv.1.1 ij
    exact hg_mono.lt_iff_lt.mp hlt
  have hkm : k + 1 ≤ m + 1 := by
    have := Fintype.card_le_of_injective ι hι_mono.injective
    simpa using this
  -- Lift `q.2` along `ι` to an unparameterized demand `D_G` on `m + 1` points.
  let liftRow : RowReq (k + 1) → RowReq (m + 1) :=
    fun r => ⟨⟨r.1.1, lt_of_lt_of_le r.1.isLt hkm⟩, ι ∘ r.2.1, ι ∘ r.2.2⟩
  let D_G : PosDemand (m + 1) := q.2.image liftRow
  have hg_real : Realizes D_G g := by
    refine ⟨hg_mono, fun r hr => ?_⟩
    obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hr
    have hE := hv.1.2 r₀ hr₀
    refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
    · have hi' : i < r₀.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [liftRow, padIdx, dif_pos hi', Function.comp_apply, hgι]
    · have hi' : i < r₀.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [liftRow, padIdx, dif_pos hi', Function.comp_apply, hgι]
  obtain ⟨t_G, ht_G⟩ := exists_leastTop ⟨g, hg_real⟩
  have htG_lt : t_G < stageOneO := leastTop_lt_stageOne ht_G
  obtain ⟨u, hu_real, hu_top⟩ := ht_G.1
  -- Lower the first `M` coordinates of `u` back to `0, 1, ..., M - 1`.
  let u' : Fin (m + 1) → O := fun j => if j.1 < M then (j.1 : O) else u j
  have hu'_le : ∀ j : Fin (m + 1), u' j ≤ u j := by
    intro j
    dsimp only [u']
    split_ifs
    · exact nat_le_of_strictMono_fin hu_real.1 j
    · exact le_rfl
  have hu'_mono : StrictMono u' := by
    intro i j ij
    dsimp only [u']
    by_cases hj : j.1 < M
    · have hi : i.1 < M := (Fin.lt_def.mp ij).trans hj
      rw [if_pos hi, if_pos hj]
      exact_mod_cast ij
    · rw [if_neg hj]
      by_cases hi : i.1 < M
      · rw [if_pos hi]
        exact (nat_le_of_strictMono_fin hu_real.1 i).trans_lt (hu_real.1 ij)
      · rw [if_neg hi]
        exact hu_real.1 ij
  have hu'_real : Realizes D_G u' := by
    refine ⟨hu'_mono, fun r hr => ?_⟩
    have hu_r := hu_real.2 r hr
    have hg_r := hg_real.2 r hr
    set d_u := u ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩
    set d_g := g ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩
    set d_u' := u' ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩
    set φ := r.2.1
    set ψ := r.2.2
    -- For every index `a ≤ r.1.1`, `(φ a).1 < M` forces `φ a = ψ a`.
    have hphi_eq_psi : ∀ a (ha : a < r.1.1 + 1), (φ ⟨a, ha⟩).1 < M → φ ⟨a, ha⟩ = ψ ⟨a, ha⟩ := by
      intro a ha hltM
      have hg_fin : padIdx g d_g φ a < ω := by
        simp only [padIdx, dif_pos ha]
        exact (hg_lt_omega_iff (φ ⟨a, ha⟩)).mpr hltM
      have hge := JointPinsCoreHardWalls.fin_no_move hg_r (Nat.lt_succ_iff.mp ha) hg_fin
      simp only [padIdx, dif_pos ha] at hge
      exact hg_mono.injective hge
    have hpsi_ltM_imp : ∀ a (ha : a < r.1.1 + 1), (ψ ⟨a, ha⟩).1 < M → (φ ⟨a, ha⟩).1 < M := by
      intro a ha hltM
      have hle : padIdx g d_g φ a ≤ padIdx g d_g ψ a := hg_r.shape.le a (Nat.lt_succ_iff.mp ha)
      simp only [padIdx, dif_pos ha] at hle
      exact (hg_lt_omega_iff (φ ⟨a, ha⟩)).mp (hle.trans_lt ((hg_lt_omega_iff (ψ ⟨a, ha⟩)).mpr hltM))
    by_cases hall : ∀ a (ha : a < r.1.1 + 1), (φ ⟨a, ha⟩).1 < M
    · -- All coordinates in this row have index `< M`, so `φ = ψ` and `E.refl` applies.
      have hshape_left : ∀ i j, i < j → j ≤ r.1.1 →
          padIdx u' d_u' φ i < padIdx u' d_u' φ j := by
        intro i j ij jr
        have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le (ij.le.trans jr)
        have hj' : j < r.1.1 + 1 := Nat.lt_succ_of_le jr
        simp only [padIdx, dif_pos hi', dif_pos hj']
        have hlt_g : g (φ ⟨i, hi'⟩) < g (φ ⟨j, hj'⟩) := by
          have := hg_r.shape.left i j ij jr
          simp only [padIdx, dif_pos hi', dif_pos hj'] at this
          exact this
        exact hu'_mono (hg_mono.lt_iff_lt.mp hlt_g)
      refine (E.refl hshape_left).congr (fun _ _ => rfl) (fun i hi => ?_)
      have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
      simp only [padIdx, dif_pos hi', hphi_eq_psi i hi' (hall i hi')]
    · -- Let `s ≤ r.1.1` be the least index with `M ≤ (φ s).1`. Apply `E_lower_finite_prefix`.
      have hex : ∃ a, ∃ ha : a < r.1.1 + 1, M ≤ (φ ⟨a, ha⟩).1 := by
        push Not at hall
        exact hall
      let s := Nat.find hex
      obtain ⟨hs_lt_raw, hs_ge⟩ := Nat.find_spec hex
      have hs_lt : s < r.1.1 + 1 := hs_lt_raw
      have hs_le : s ≤ r.1.1 := Nat.lt_succ_iff.mp hs_lt
      have hlt_s : ∀ a < s, ∀ ha : a < r.1.1 + 1, (φ ⟨a, ha⟩).1 < M := by
        intro a has ha
        by_contra hge
        rw [not_lt] at hge
        exact Nat.find_min hex has ⟨ha, hge⟩
      let q_row : ℕ → O := fun a =>
        if ha : a < r.1.1 + 1 then ((φ ⟨a, ha⟩).1 : O) else 0
      have hlower := E_lower_finite_prefix (q := q_row) hu_r hs_le
        (fun a has => by
          have ha : a < r.1.1 + 1 := Nat.lt_succ_of_le (has.le.trans hs_le)
          simp only [padIdx, dif_pos ha, hphi_eq_psi a ha (hlt_s a has ha)])
        (fun a b ab bs => by
          have ha : a < r.1.1 + 1 := Nat.lt_succ_of_le ((ab.le.trans bs.le).trans hs_le)
          have hb : b < r.1.1 + 1 := Nat.lt_succ_of_le (bs.le.trans hs_le)
          simp only [q_row, dif_pos ha, dif_pos hb]
          have hlt_g : g (φ ⟨a, ha⟩) < g (φ ⟨b, hb⟩) := by
            have := hg_r.shape.left a b ab (bs.le.trans hs_le)
            simp only [padIdx, dif_pos ha, dif_pos hb] at this
            exact this
          exact_mod_cast hg_mono.lt_iff_lt.mp hlt_g)
        (fun a has => by
          have ha : a < r.1.1 + 1 := Nat.lt_succ_of_le (has.le.trans hs_le)
          simp only [q_row, dif_pos ha]
          exact Ordinal.natCast_lt_omega0 _)
        (fun a has => by
          have ha : a < r.1.1 + 1 := Nat.lt_succ_of_le (has.le.trans hs_le)
          simp only [q_row, padIdx, dif_pos ha]
          exact nat_le_of_strictMono_fin hu_real.1 (φ ⟨a, ha⟩))
      refine hlower.congr (fun a ha => ?_) (fun a ha => ?_)
      · have ha' : a < r.1.1 + 1 := Nat.lt_succ_of_le ha
        by_cases has : a < s
        · simp only [if_pos has, q_row, padIdx, dif_pos ha', u', if_pos (hlt_s a has ha')]
        · have hphi_ge : M ≤ (φ ⟨a, ha'⟩).1 := by
            rcases (not_lt.mp has).eq_or_lt with rfl | hsa
            · exact hs_ge
            · have hlt_g : g (φ ⟨s, hs_lt⟩) < g (φ ⟨a, ha'⟩) := by
                have := hg_r.shape.left s a hsa ha
                simp only [padIdx, dif_pos hs_lt, dif_pos ha'] at this
                exact this
              exact hs_ge.trans (hg_mono.lt_iff_lt.mp hlt_g).le
          simp only [if_neg has, padIdx, dif_pos ha', u', if_neg (not_lt.mpr hphi_ge)]
      · have ha' : a < r.1.1 + 1 := Nat.lt_succ_of_le ha
        by_cases has : a < s
        · have heq := hphi_eq_psi a ha' (hlt_s a has ha')
          simp only [if_pos has, q_row, padIdx, dif_pos ha', ← heq, u', if_pos (hlt_s a has ha')]
        · have hphi_ge : M ≤ (φ ⟨a, ha'⟩).1 := by
            rcases (not_lt.mp has).eq_or_lt with rfl | hsa
            · exact hs_ge
            · have hlt_g : g (φ ⟨s, hs_lt⟩) < g (φ ⟨a, ha'⟩) := by
                have := hg_r.shape.left s a hsa ha
                simp only [padIdx, dif_pos hs_lt, dif_pos ha'] at this
                exact this
              exact hs_ge.trans (hg_mono.lt_iff_lt.mp hlt_g).le
          have hpsi_ge : M ≤ (ψ ⟨a, ha'⟩).1 := by
            by_contra hltM
            rw [not_le] at hltM
            exact (not_lt.mpr hphi_ge) (hpsi_ltM_imp a ha' hltM)
          simp only [if_neg has, padIdx, dif_pos ha', u', if_neg (not_lt.mpr hpsi_ge)]
  -- Restrict `u'` along `ι` to realize `q` with top `≤ t_G < stageOneO`.
  let w : Fin (k + 1) → O := u' ∘ ι
  have hw_real : RealizesParam q w := by
    refine ⟨⟨hu'_mono.comp hι_mono, fun r₀ hr₀ => ?_⟩, ?_⟩
    · have hrG : liftRow r₀ ∈ D_G := Finset.mem_image_of_mem liftRow hr₀
      have hE := hu'_real.2 (liftRow r₀) hrG
      refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
      · have hi' : i < r₀.1.1 + 1 := Nat.lt_succ_of_le hi
        simp only [liftRow, padIdx, dif_pos hi', w, Function.comp_apply]
      · have hi' : i < r₀.1.1 + 1 := Nat.lt_succ_of_le hi
        simp only [liftRow, padIdx, dif_pos hi', w, Function.comp_apply]
    · intro i p hqp
      have hvi : v i = p.1 := hv.2 i p hqp
      have hgiω : g (ι i) < ω := by rw [hgι, hvi]; exact p.2
      have hιM : (ι i).1 < M := (hg_lt_omega_iff (ι i)).mp hgiω
      have hgi_eq : g (ι i) = ((ι i).1 : O) := hg_init (ι i).1 hιM
      calc w i = u' (ι i) := rfl
        _ = ((ι i).1 : O) := by simp [u', hιM]
        _ = g (ι i) := hgi_eq.symm
        _ = v i := hgι i
        _ = p.1 := hvi
  have ht_le : t ≤ w (Fin.last k) := ht.2 w hw_real
  have hw_le : w (Fin.last k) ≤ u (Fin.last m) :=
    (hu'_le (ι (Fin.last k))).trans (hu_real.1.monotone (Fin.le_last _))
  exact (ht_le.trans hw_le).trans_lt (hu_top.symm ▸ htG_lt)

/-- For every `a ≤ ω`, one step of `stepCore` from `a` produces exactly `stageOneO` (`S_E`). -/
theorem stepCore_eq_stageOne_of_le_omega {a : O} (ha : (Set.Iio a).Countable) (haω : a ≤ ω) :
    (stepCore ordinal_omegaRegular a ha).1 = stageOneO := by
  haveI : Uncountable O := ordinal_omegaRegular.uncountable
  apply le_antisymm
  · refine leastStrictBound_le ordinal_omegaRegular (stepCoreSet_countable ha) fun x hx => ?_
    rcases hx with hxa | hxD
    · exact (hxa.trans_le haω).trans omega_lt_stageOne
    · obtain ⟨_, ⟨⟨k, q⟩, rfl⟩, t, ht, xt⟩ := hxD
      let qω : ParamDemand (ω : O) (k + 1) :=
        (fun i => (q.1 i).map (fun p => ⟨p.1, p.2.trans_le haω⟩), q.2)
      have hreal : ∀ v, RealizesParam q v ↔ RealizesParam qω v := by
        intro v
        constructor
        · rintro ⟨hv, hp⟩
          refine ⟨hv, fun i p' hp' => ?_⟩
          simp only [qω, Option.map_eq_some_iff] at hp'
          obtain ⟨p, hqp, rfl⟩ := hp'
          exact hp i p hqp
        · rintro ⟨hv, hp⟩
          refine ⟨hv, fun i p hqp => ?_⟩
          exact hp i ⟨p.1, p.2.trans_le haω⟩ (by simp [qω, hqp])
      have htω : LeastTopParam qω t :=
        ⟨let ⟨v, hv, hvt⟩ := ht.1; ⟨v, (hreal v).mp hv, hvt⟩,
         fun v hv => ht.2 v ((hreal v).mpr hv)⟩
      exact xt.trans_lt (leastTopParam_lt_stageOne_of_lt_omega htω)
  · -- `stageOneO = (stepCore 0).1 ≤ (stepCore a).1` by monotonicity of `stepCore`.
    refine leastStrictBound_le ordinal_omegaRegular
      (stepCoreSet_countable (iterCore ordinal_omegaRegular 0).2) fun x hx => ?_
    have hbot0 : (iterCore ordinal_omegaRegular 0).1 = 0 :=
      le_antisymm (botElem_le ordinal_omegaRegular 0) zero_le
    rcases hx with hx0 | hxD
    · rw [hbot0] at hx0
      exact False.elim (zero_le.not_gt (Set.mem_Iio.mp hx0))
    · obtain ⟨_, ⟨⟨k, q⟩, rfl⟩, t, ht, xt⟩ := hxD
      let qa : ParamDemand a (k + 1) :=
        (fun i => (q.1 i).map (fun p => ⟨p.1, p.2.trans_le (botElem_le ordinal_omegaRegular a)⟩), q.2)
      have hreal : ∀ v, RealizesParam q v ↔ RealizesParam qa v := by
        intro v
        constructor
        · rintro ⟨hv, hp⟩
          refine ⟨hv, fun i p' hp' => ?_⟩
          simp only [qa, Option.map_eq_some_iff] at hp'
          obtain ⟨p, hqp, rfl⟩ := hp'
          exact hp i p hqp
        · rintro ⟨hv, hp⟩
          refine ⟨hv, fun i p hqp => ?_⟩
          exact hp i ⟨p.1, p.2.trans_le (botElem_le ordinal_omegaRegular a)⟩ (by simp [qa, hqp])
      have hta : LeastTopParam qa t :=
        ⟨let ⟨v, hv, hvt⟩ := ht.1; ⟨v, (hreal v).mp hv, hvt⟩,
         fun v hv => ht.2 v ((hreal v).mpr hv)⟩
      have hmem : x ∈ stepCoreSet a :=
        Or.inr (Set.mem_iUnion.mpr ⟨⟨k, qa⟩, t, hta, xt⟩)
      exact leastStrictBound_gt ordinal_omegaRegular (stepCoreSet_countable ha) x hmem

theorem Iio_omega0_countable : (Set.Iio (ω : O)).Countable := by
  have hsub : Set.Iio (ω : O) ⊆ Set.range (fun n : ℕ => (n : O)) := by
    intro x hx
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hx
    exact ⟨n, rfl⟩
  exact (Set.countable_range _).mono hsub

/-- At `a = ω`, one step of `stepCore` equals `stageOneO` (`S_E`). -/
theorem stepCore_omega_eq_stageOne :
    (stepCore ordinal_omegaRegular (ω : O) Iio_omega0_countable).1 = stageOneO :=
  stepCore_eq_stageOne_of_le_omega Iio_omega0_countable le_rfl

/-! ### 4. Full `< ω` pin invariance for `S_E` and stage-1 stopping reduction -/

/-- For any strictly increasing finite sequence `q_0 < ... < q_{r-1} < ω` (`r ≥ 1`) and any
`b ≥ S_E`, the `E r` row `(q_0, ..., q_{r-1}, S_E) ≤_E (q_0, ..., q_{r-1}, b)` holds
unconditionally on `Ordinal.{0}`. -/
theorem stageOne_Er_of_lt_omega {r : ℕ} (hr : 0 < r) {q : ℕ → O}
    (hq_mono : ∀ i j, i < j → j < r → q i < q j)
    (hq_lt : ∀ i < r, q i < ω)
    {b : O} (hb : stageOneO ≤ b) :
    E r (fun i => if i < r then q i else stageOneO) (fun i => if i < r then q i else b) := by
  classical
  set x : ℕ → O := fun i => if i < r then q i else stageOneO
  set y : ℕ → O := fun i => if i < r then q i else b
  have hshape : Shape r x y := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j ij jr
      dsimp only [x]
      rcases jr.eq_or_lt with hjr | hj
      · subst hjr
        rw [if_pos ij, if_neg (lt_irrefl j)]
        exact (hq_lt i ij).trans omega_lt_stageOne
      · rw [if_pos (ij.trans hj), if_pos hj]
        exact hq_mono i j ij hj
    · intro i j ij jr
      dsimp only [y]
      rcases jr.eq_or_lt with hjr | hj
      · subst hjr
        rw [if_pos ij, if_neg (lt_irrefl j)]
        exact ((hq_lt i ij).trans omega_lt_stageOne).trans_le hb
      · rw [if_pos (ij.trans hj), if_pos hj]
        exact hq_mono i j ij hj
    · intro i hi
      dsimp only [x, y]
      by_cases hir : i < r
      · rw [if_pos hir, if_pos hir]
      · rw [if_neg hir, if_neg hir]
        exact hb
  refine unfold_E.mpr ⟨hshape, fun F low => ?_⟩
  have hqr_lt : q (r - 1) < ω := hq_lt (r - 1) (by omega)
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hqr_lt
  let initK : Finset O := (Finset.range (k + 1)).image (fun a : ℕ => (a : O))
  let G : Finset O := F ∪ initK
  have hG_ne : G.Nonempty :=
    ⟨(0 : O), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩)⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hG_ne).ne'
  let e : Fin (n + 1) ≃o G := G.orderIsoOfFin hn
  let v : Fin (n + 1) → O := fun j => (e j).1
  have hv_mono : StrictMono v := fun i j ij => e.strictMono ij
  have hmemF : ∀ p ∈ F, p ∈ G := fun p hp => Finset.mem_union_left _ hp
  have hmem_le_k : ∀ p, p ≤ (k : O) → p ∈ G := by
    intro p hp
    obtain ⟨a, rfl⟩ := Ordinal.lt_omega0.mp (hp.trans_lt (Ordinal.natCast_lt_omega0 k))
    have hak : a < k + 1 := Nat.lt_succ_of_le (by exact_mod_cast hp)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr hak, rfl⟩)
  -- Build the `ParamDemand ω (n + 1)` pinning all `v j ≤ k` and keeping all `E`-rows on `v`.
  let params : Fin (n + 1) → Option (Set.Iio (ω : O)) :=
    fun j => if hjk : v j ≤ (k : O) then some ⟨v j, hjk.trans_lt (Ordinal.natCast_lt_omega0 k)⟩ else none
  let D : PosDemand (n + 1) :=
    Finset.univ.filter fun req : RowReq (n + 1) =>
      E req.1.1 (padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) req.1.isLt⟩) req.2.1)
        (padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) req.1.isLt⟩) req.2.2)
  let qP : ParamDemand (ω : O) (n + 1) := (params, D)
  have hv_real : RealizesParam qP v := by
    refine ⟨⟨hv_mono, fun req hreq => (Finset.mem_filter.mp hreq).2⟩, ?_⟩
    intro j p hjp
    dsimp only [qP, params] at hjp
    split_ifs at hjp with hjk
    · have := Option.some.inj hjp
      exact congrArg Subtype.val this
  obtain ⟨t, ht⟩ := exists_leastTopParam ⟨v, hv_real⟩
  have ht_lt : t < stageOneO := leastTopParam_lt_stageOne_of_lt_omega ht
  obtain ⟨w, hw_real, hw_top⟩ := ht.1
  let h : O → O := fun p => if hp : p ∈ G then w (e.symm ⟨p, hp⟩) else 0
  have hh_v : ∀ j : Fin (n + 1), h (v j) = w j := fun j => by
    have hmem : v j ∈ G := (e j).2
    simp only [h, dif_pos hmem]
    have : e.symm ⟨v j, hmem⟩ = j := by simp [v]
    rw [this]
  have hh_id_le_k : ∀ p, p ≤ (k : O) → h p = p := by
    intro p hp
    let j := e.symm ⟨p, hmem_le_k p hp⟩
    have hvj : v j = p := by simp [v, j]
    have hjk : v j ≤ (k : O) := hvj.symm ▸ hp
    have hparam : qP.1 j = some ⟨v j, hjk.trans_lt (Ordinal.natCast_lt_omega0 k)⟩ := by
      simp [qP, params, hjk]
    have hwj : w j = v j := hw_real.2 j _ hparam
    rw [← hvj, hh_v j, hwj]
  have hq_le_k : ∀ i < r, q i ≤ (k : O) := by
    intro i hi
    rcases (Nat.le_sub_one_of_lt hi).eq_or_lt with rfl | hlt
    · exact hk.le
    · exact (hq_mono i (r - 1) hlt (by omega)).le.trans hk.le
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · -- mono
    intro p hp p' hp' pp'
    let i := e.symm ⟨p, hmemF p hp⟩
    let j := e.symm ⟨p', hmemF p' hp'⟩
    have hvi : v i = p := by simp [v, i]
    have hvj : v j = p' := by simp [v, j]
    rw [← hvi, ← hvj, hh_v i, hh_v j]
    exact hw_real.1.1 (hv_mono.lt_iff_lt.mp (by rwa [hvi, hvj]))
  · -- fix
    intro p _ hpx0
    have hpx0' : p < q 0 := by simpa [x, hr] using hpx0
    exact hh_id_le_k p (hpx0'.le.trans (hq_le_k 0 hr))
  · -- pin
    intro i hi hyF
    dsimp only [x, y] at hyF ⊢
    by_cases hir : i < r
    · simp only [if_pos hir] at hyF ⊢
      exact hh_id_le_k (q i) (hq_le_k i hir)
    · have hir_eq : i = r := by omega
      subst hir_eq
      rw [if_neg (lt_irrefl i)] at hyF
      have hy_lt : y i < y i := by
        simpa [y, lt_irrefl i] using low b hyF
      exact False.elim (lt_irrefl _ hy_lt)
  · -- bound
    intro p hp
    have hx_r : x r = stageOneO := by simp [x]
    rw [hx_r]
    let j := e.symm ⟨p, hmemF p hp⟩
    have hvj : v j = p := by simp [v, j]
    rw [← hvj, hh_v j]
    exact (hw_real.1.1.monotone (Fin.le_last j)).trans_lt (hw_top.symm ▸ ht_lt)
  · -- keep
    intro m a c hac inF
    -- Since `a 0 < ... < a m` all lie in `G` (`|G| = n + 1`), we have `m < n + 1`.
    let φ : Fin (m + 1) → Fin (n + 1) :=
      fun i => e.symm ⟨a i.1, hmemF _ (inF i.1 (Nat.lt_succ_iff.mp i.2)).1⟩
    let ψ : Fin (m + 1) → Fin (n + 1) :=
      fun i => e.symm ⟨c i.1, hmemF _ (inF i.1 (Nat.lt_succ_iff.mp i.2)).2⟩
    have hvφ : ∀ i : Fin (m + 1), v (φ i) = a i.1 := fun i => by simp [v, φ]
    have hvψ : ∀ i : Fin (m + 1), v (ψ i) = c i.1 := fun i => by simp [v, ψ]
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      have hEq : a i.1 = a j.1 := by rw [← hvφ i, ← hvφ j, hij]
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact False.elim ((hac.shape.left i.1 j.1 hlt (Nat.lt_succ_iff.mp j.2)).ne hEq)
      · exact Fin.ext heq
      · exact False.elim ((hac.shape.left j.1 i.1 hgt (Nat.lt_succ_iff.mp i.2)).ne hEq.symm)
    have hm_lt : m < n + 1 := by
      have hcard := Fintype.card_le_of_injective φ hφ_inj
      simp only [Fintype.card_fin] at hcard
      omega
    let req : RowReq (n + 1) := ⟨⟨m, hm_lt⟩, φ, ψ⟩
    have hreq_mem : req ∈ D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ req, ?_⟩
      refine hac.congr (fun i hi => ?_) (fun i hi => ?_)
      · have hi' : i < m + 1 := Nat.lt_succ_of_le hi
        simp only [req, padIdx, dif_pos hi', hvφ ⟨i, hi'⟩]
      · have hi' : i < m + 1 := Nat.lt_succ_of_le hi
        simp only [req, padIdx, dif_pos hi', hvψ ⟨i, hi'⟩]
    have hEw := hw_real.1.2 req hreq_mem
    refine hEw.congr (fun i hi => ?_) (fun i hi => ?_)
    · have hi' : i < m + 1 := Nat.lt_succ_of_le hi
      simp only [req, padIdx, dif_pos hi', Function.comp_apply, ← hvφ ⟨i, hi'⟩, hh_v]
    · have hi' : i < m + 1 := Nat.lt_succ_of_le hi
      simp only [req, padIdx, dif_pos hi', Function.comp_apply, ← hvψ ⟨i, hi'⟩, hh_v]

/-- For every finite ordinal `p < ω` and every `b ≥ S_E`, `E 1 (p, S_E) (p, b)` holds. -/
theorem stageOne_E1_of_lt_omega {p : O} (hp : p < ω) {b : O} (hb : stageOneO ≤ b) :
    E 1 (cons p (fun _ => stageOneO)) (cons p (fun _ => b)) := by
  have h := stageOne_Er_of_lt_omega (r := 1) Nat.one_pos (q := fun _ => p)
    (fun _ _ ij j1 => by omega) (fun _ _ => hp) hb
  refine h.congr (fun i hi => ?_) (fun i hi => ?_)
  · rcases i with _ | _ <;> simp [cons]
  · rcases i with _ | _ <;> simp [cons]

/-- In particular, for every finite ordinal `p < ω`, `E 1 (p, S_E) (p, C_E)` holds. -/
theorem stageOne_E1_coreLimit_of_lt_omega {p : O} (hp : p < ω) :
    E 1 (cons p (fun _ => stageOneO)) (cons p (fun _ => coreLimitO)) :=
  stageOne_E1_of_lt_omega hp stageOne_le_coreLimit

/-- **Exact `E 1`-parameter characterization of stage-1 stopping (`S_E = C_E`):**
`S_E = C_E` iff `E 1 (p, S_E) (p, C_E)` holds for every parameter `p < S_E`. -/
theorem stageOne_eq_coreLimit_iff_forall_E1 :
    stageOneO = coreLimitO ↔
      ∀ p < stageOneO, E 1 (cons p (fun _ => stageOneO)) (cons p (fun _ => coreLimitO)) := by
  constructor
  · intro heq p hp
    rw [← heq]
    refine E.refl (fun i j ij j1 => ?_)
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi; subst hj
    simpa [cons] using hp
  · intro hall
    -- Prove `Reach stageOneO coreLimitO` using `hall` on the max element of `F ∩ Iio stageOneO`.
    have hreach : Reach stageOneO coreLimitO := by
      classical
      refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => stageOne_le_coreLimit⟩, fun F low => ?_⟩
      let Flt := F.filter (· < stageOneO)
      have hex_p : ∃ p < stageOneO, ∀ z ∈ F, z < stageOneO → z ≤ p := by
        rcases Flt.eq_empty_or_nonempty with hE | hNE
        · refine ⟨0, zero_lt_stageOne, fun z hz hzS => ?_⟩
          have hmem : z ∈ Flt := Finset.mem_filter.mpr ⟨hz, hzS⟩
          rw [hE] at hmem
          exact False.elim (Finset.notMem_empty _ hmem)
        · exact ⟨Flt.max' hNE, (Finset.mem_filter.mp (Finset.max'_mem Flt hNE)).2,
            fun z hz hzS => Finset.le_max' Flt z (Finset.mem_filter.mpr ⟨hz, hzS⟩)⟩
      obtain ⟨p, hpS, hp_ge⟩ := hex_p
      let F₁ := insert p F
      have low₁ : ∀ z ∈ F₁, z < cons p (fun _ => coreLimitO) 1 := by
        intro z hz
        simp only [cons]
        rcases Finset.mem_insert.mp hz with rfl | hzF
        · exact hpS.trans_le stageOne_le_coreLimit
        · exact low z hzF
      obtain ⟨f, rf⟩ := (hall p hpS).respond F₁ low₁
      have hsub : ∀ z ∈ F, z ∈ F₁ := fun z hz => Finset.mem_insert_of_mem hz
      refine ⟨f, fun a ha b hb ab => rf.mono a (hsub a ha) b (hsub b hb) ab, ?_, ?_, ?_, ?_⟩
      · intro z hz hzS
        have hzp : z ≤ p := hp_ge z hz hzS
        rcases hzp.eq_or_lt with hzp_eq | hlt
        · subst hzp_eq
          exact rf.pin 0 (Nat.zero_le 1) (Finset.mem_insert_self z F)
        · exact rf.fix z (hsub z hz) hlt
      · intro i hi hy
        obtain rfl : i = 0 := by omega
        exact absurd (low _ hy) (lt_irrefl _)
      · intro z hz
        simpa [cons] using rf.bound z (hsub z hz)
      · intro m u v huv inF
        exact rf.keep m u v huv (fun i hi => ⟨hsub _ (inF i hi).1, hsub _ (inF i hi).2⟩)
    have hcore : Core stageOneO :=
      JointPinsCoreHardWalls.core_of_reach_core hreach (coreLimit_isCore ordinal_omegaRegular)
    exact (iterCore_eq_coreLimit_iff_core ordinal_omegaRegular 1).mpr hcore

/-- **Any obstruction to `S_E = C_E` lies at an infinite parameter `ω ≤ p < S_E`:**
if `S_E < C_E`, there exists `p` with `ω ≤ p < S_E` and `¬ E 1 (p, S_E) (p, C_E)`. -/
theorem stageOne_lt_coreLimit_exists_omega_le_param (hlt : stageOneO < coreLimitO) :
    ∃ p : O, ω ≤ p ∧ p < stageOneO ∧
      ¬ E 1 (cons p (fun _ => stageOneO)) (cons p (fun _ => coreLimitO)) := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ p < stageOneO,
      E 1 (cons p (fun _ => stageOneO)) (cons p (fun _ => coreLimitO)) := by
    intro p hp
    by_cases hpω : p < ω
    · exact stageOne_E1_coreLimit_of_lt_omega hpω
    · exact hnone p (not_lt.mp hpω) hp
  exact hlt.ne (stageOne_eq_coreLimit_iff_forall_E1.mpr hall)

/-! ### 5. Exact sharpness boundary at `ω` and `R1Calculator` checks below `ε₀` -/

/-- `ω` is the exact least ordinal moved by `JointPins.E` on `Ordinal.{0}`:
no `a < ω` has a proper `Reach`-extension, while `Reach ω (ω + 1)` holds. -/
theorem omega_is_least_moved_by_E :
    (∀ a < (ω : O), ¬ ∃ b, a < b ∧ Reach a b) ∧ ∃ b, (ω : O) < b ∧ Reach (ω : O) b := by
  refine ⟨?_, ω + 1, lt_add_one ω, JointPinsCoreHardWalls.reach_omega_succ⟩
  rintro a ha ⟨b, hab, hreach⟩
  obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp ha
  exact JointPinsCoreHardWalls.not_reach_fin_of_lt hab hreach

section R1Checks

open R1Calculator

private def oZero : ONote := .zero
private def oOne : ONote := .oadd .zero 1 .zero
private def oTwo : ONote := .oadd .zero 2 .zero
private def oThree : ONote := .oadd .zero 3 .zero
private def oOmega : ONote := .oadd oOne 1 .zero

/-- `R1Calculator` checks below `ε₀` corroborating the exact sharpness boundary at `ω`:
- `lh(0) = 0`, `lh(1) = 1`, `lh(2) = 2`, `lh(3) = 3` (no finite ordinal moves under `≤₁`);
- `lh(ω) = ω + 1` (`ω ≤₁ ω + 1`, `¬ (ω ≤₁ ω + 2)`). -/
theorem r1Calculator_finite_pin_checks :
    endpoint oZero = oZero ∧
    endpoint oOne = oOne ∧
    endpoint oTwo = oTwo ∧
    endpoint oThree = oThree ∧
    intervalCheck ⟨oZero, by decide⟩ ⟨oOne, by decide⟩ = false ∧
    intervalCheck ⟨oOne, by decide⟩ ⟨oTwo, by decide⟩ = false ∧
    intervalCheck ⟨oTwo, by decide⟩ ⟨oThree, by decide⟩ = false ∧
    endpoint oOmega = .oadd oOne 1 oOne ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oTwo, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsFinitePinLowering

#print axioms LogicUnity.CrossRepo.JointPinsFinitePinLowering.E_lower_finite_prefix
#print axioms LogicUnity.CrossRepo.JointPinsFinitePinLowering.leastTopParam_lt_stageOne_of_lt_omega
#print axioms LogicUnity.CrossRepo.JointPinsFinitePinLowering.stepCore_eq_stageOne_of_le_omega
#print axioms LogicUnity.CrossRepo.JointPinsFinitePinLowering.stepCore_omega_eq_stageOne
#print axioms LogicUnity.CrossRepo.JointPinsFinitePinLowering.stageOne_Er_of_lt_omega
#print axioms LogicUnity.CrossRepo.JointPinsFinitePinLowering.stageOne_E1_of_lt_omega
#print axioms LogicUnity.CrossRepo.JointPinsFinitePinLowering.stageOne_E1_coreLimit_of_lt_omega
#print axioms LogicUnity.CrossRepo.JointPinsFinitePinLowering.stageOne_eq_coreLimit_iff_forall_E1
#print axioms LogicUnity.CrossRepo.JointPinsFinitePinLowering.stageOne_lt_coreLimit_exists_omega_le_param
#print axioms LogicUnity.CrossRepo.JointPinsFinitePinLowering.omega_is_least_moved_by_E
#print axioms LogicUnity.CrossRepo.JointPinsFinitePinLowering.r1Calculator_finite_pin_checks
