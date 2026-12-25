import LogicUnity.CrossRepo.RoadClosureEWalls
import LogicUnity.CrossRepo.JointPinsEps0ShiftPinning
import LogicUnity.CrossRepo.JointPinsLowerCutAlgebra

/-!
# CLOSURE on E: Resolution of the First Limit of Walls `l = (ε₀ · ω + 3) · ω` (Row 26)

Resolves Row 26 of `BLOCKED-OPUS56.md` (part of Row 5 / CLOSURE on E):
for `D := ε₀ · ω + 3` and `l := D · ω = (ε₀ · ω + 3) · ω = ε₀ · ω²`,
the first limit of walls not passed by `RoadClosureEWalls`:

1. **Is `l` guarded?** **No** (`not_guard_l`, `not_hardWallE_l`, `not_wall_l`).
   More generally, for every positive limit `l` of walls, every row with roof `l` is reflexive
   (`row_eq_at_limit_of_walls`), no `c < l` reaches `l` (`not_reach_lt_of_cofinal_walls`), and
   `Reach l (l + 1)` holds (`reach_succ_of_limit_of_walls`).
2. **Which is the next guarded point?** **`l + D = (ε₀ · ω + 3) · (ω + 1)`**
   (`next_guarded_eq_l_add_D`).
   - Exact transfer `E_l_iff_eps0` between `[l, l + ε₀ · ω + 2]` and `[ε₀, ε₀ · ω + 2]` gives
     `Reach l (l + D)` (`reach_l_add_D`) and `shiftRow_l`.
   - Every `t ∈ [l, l + D)` is unguarded (`not_guard_between`, `not_hardWallE_between`,
     `not_wall_between`).
   - `l + D` is guarded by the 5-point set `{l, l + ε₀ · ω, l + ε₀ · ω + 1, l + ε₀ · ω + 2, l + D}`
     (`guard_l_add_D`), which also guards `l` (`guard_l_add_D_l`).
3. **Does a row with roof `> l + D` move an entry in `[l, l + D)`?** **No**
   (`no_moved_between_l_and_l_add_D`).
   In fact, **`Wall (l + D)`** holds unconditionally in ZFC (`wall_l_add_D`), giving
   `HardWallE (l + D)`, `lh_E(l) = l + D` (`lh_l`), `next_wall_eq_l_add_D`, and
   `Wall (l + D + 1 + q) ↔ Wall q` (`wall_l_add_D_add`).
-/

namespace LogicUnity.CrossRepo.GeminiClosureEFirstLimit

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCoreHardWalls
  (HardWallE reach_refl reach_trans reach_le)
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration (eps0 omegaTower omegaTower_lt_eps0
  omegaTower_strictMono omega_opow_eps0)
open LogicUnity.CrossRepo.JointPinsEps0StageOneClosure
  (pinnedDownIn_eps0 exists_isominimal_below E_of_reach_between)
open LogicUnity.CrossRepo.JointPinsEps0MulOmega
  (eps0_pos eps0_ne_zero lt_eps0_mul_omega_iff eps0_mul_add_lt_iff eps0_mul_add_le_iff
   eps0_mul_nat_lt_eps0_mul_omega eps0_mul_nat_add_lt_eps0_mul_omega
   ReachSpec reachSpec_iff reach_lt_eps0_mul_omega_iff reach_eps0_mul_of_le
   E_succ_lt_eps0_mul_omega_iff reach_eps0_mul_omega reach_eps0_to_eps0_mul_omega
   E_eq_below_top_of_le_eps0_mul_omega reach_eps0_mul_omega_iff E_succ_eps0_mul_omega_iff)
open LogicUnity.CrossRepo.JointPinsEps0ShiftPinning
  (shiftRow_eps0_mul_omega shiftDemand_pointwiseLeast
   reach_eps0_mul_omega_add_two reach_eps0_to_eps0_mul_omega_add_two
   E_eq_of_y_le_eps0_mul_omega eps0_mul_omega_lt_y_of_proper_move)
open LogicUnity.CrossRepo.JointPinsOpusMovingRow (shiftRow shiftDemand row_of_realizes_shift)
open LogicUnity.CrossRepo.JointPinsLowerCutAlgebra
  (E_raise_prefix_eq_of_lowerCut lowerCut_eps0_mul_omega_add_two_succ)
open LogicUnity.CrossRepo.RoadELeast
open LogicUnity.CrossRepo.RoadClosureETwoPins
open LogicUnity.CrossRepo.RoadClosureEWalls
open scoped Ordinal

set_option linter.unusedSectionVars false

abbrev O := Ordinal.{0}

/-! ### Section 0: Notation and Ordinal Arithmetic for `D = ε₀ · ω + 3` and `l = D · ω` -/

noncomputable def D : O := eps0 * ω + 3
noncomputable def l : O := D * ω

lemma add_two_eq (a : O) : a + 2 = (a + 1) + 1 := by rw [add_assoc]; norm_num
lemma add_three_eq (a : O) : a + 3 = (a + 2) + 1 := by rw [add_assoc]; norm_num

lemma ord_sub_pos {a b : O} (h : a < b) : 0 < b - a := by
  rw [← add_lt_add_iff_left a, add_zero, Ordinal.add_sub_cancel_of_le h.le]
  exact h

lemma D_eq : D = eps0 * ω + 2 + 1 := by simp only [D, add_three_eq]

lemma D_pos : (0 : O) < D := by
  rw [D_eq]; exact Order.lt_add_one_iff.mpr zero_le

lemma D_ne_zero : D ≠ 0 := D_pos.ne'

lemma eps0_mul_omega_pos : (0 : O) < eps0 * ω :=
  mul_pos eps0_pos Ordinal.omega0_pos

lemma eps0_add_eps0_mul_omega : eps0 + eps0 * ω = eps0 * ω := by
  calc eps0 + eps0 * ω = eps0 * 1 + eps0 * ω := by rw [mul_one]
    _ = eps0 * (1 + ω) := (mul_add eps0 1 ω).symm
    _ = eps0 * ω := by rw [Ordinal.one_add_omega0]

lemma eps0_add_le_eps0_mul_omega_add_two {r : O} (hr : r ≤ eps0 * ω + 2) :
    eps0 + r ≤ eps0 * ω + 2 := by
  calc eps0 + r ≤ eps0 + (eps0 * ω + 2) := add_le_add_right hr eps0
    _ = (eps0 + eps0 * ω) + 2 := (add_assoc _ _ _).symm
    _ = eps0 * ω + 2 := by rw [eps0_add_eps0_mul_omega]

lemma eps0_add_lt_D {r : O} (hr : r ≤ eps0 * ω + 2) : eps0 + r < D := by
  rw [D_eq]
  exact Order.lt_add_one_iff.mpr (eps0_add_le_eps0_mul_omega_add_two hr)

lemma D_mul_nat_lt_l (n : ℕ) : D * (n : O) < l :=
  (Ordinal.isNormal_mul_right D_pos).strictMono (Ordinal.natCast_lt_omega0 n)

lemma D_mul_succ (n : ℕ) : D * ((n + 1 : ℕ) : O) = D * (n : O) + D := by
  push_cast; rw [mul_add, mul_one]

lemma wall_D_mul_add (n : ℕ) : Wall (D * (n : O) + (eps0 * ω + 2)) := by
  rw [D_eq]; exact wall_mul n

lemma wall_D_mul_add_lt_l (n : ℕ) : D * (n : O) + (eps0 * ω + 2) < l := by
  have h1 : D * (n : O) + (eps0 * ω + 2) < D * (n : O) + D := by
    rw [D_eq]; exact add_lt_add_right (lt_add_one _) _
  rw [← D_mul_succ] at h1
  exact h1.trans (D_mul_nat_lt_l (n + 1))

lemma lt_l_iff {α : O} : α < l ↔ ∃ n : ℕ, α < D * (n : O) := by
  constructor
  · intro h
    have hdiv : α / D < ω := (Ordinal.lt_mul_iff_div_lt D_ne_zero).mp h
    obtain ⟨q, hq⟩ := Ordinal.lt_omega0.mp hdiv
    refine ⟨q + 1, ?_⟩
    rw [← Ordinal.div_add_mod α D, hq, D_mul_succ]
    exact add_lt_add_right (Ordinal.mod_lt α D_ne_zero) _
  · rintro ⟨n, hn⟩
    exact hn.trans (D_mul_nat_lt_l n)

lemma walls_cofinal_l : ∀ e < l, ∃ w, e ≤ w ∧ w < l ∧ Wall w := by
  intro e he
  obtain ⟨n, hn⟩ := lt_l_iff.mp he
  refine ⟨D * (n : O) + (eps0 * ω + 2), hn.le.trans le_self_add,
    wall_D_mul_add_lt_l n, wall_D_mul_add n⟩

lemma l_pos : (0 : O) < l := mul_pos D_pos Ordinal.omega0_pos

lemma finset_lt_l_bound (F : Finset O) (hF : ∀ z ∈ F, z < l) :
    ∃ N : ℕ, ∀ z ∈ F, z < D * (N : O) := by
  classical
  induction F using Finset.induction with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    obtain ⟨N₁, hN₁⟩ := ih fun z hz => hF z (Finset.mem_insert_of_mem hz)
    obtain ⟨N₂, hN₂⟩ := lt_l_iff.mp (hF a (Finset.mem_insert_self a s))
    refine ⟨max N₁ N₂, fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hN₂.trans_le (mul_le_mul_right (Nat.cast_le.mpr (le_max_right N₁ N₂)) D)
    · exact (hN₁ z hz).trans_le (mul_le_mul_right (Nat.cast_le.mpr (le_max_left N₁ N₂)) D)

/-- Exact arithmetic identity: `(ε₀ · ω + 3) · ω = ε₀ · ω²`. -/
theorem l_eq_eps0_mul_omega_sq : l = eps0 * (ω ^ (2 : O)) := by
  have h1 : eps0 * ω ≤ D := le_self_add
  have h2 : D ≤ eps0 * ω * 2 := by
    rw [D_eq]
    have h3 : (3 : O) < eps0 * ω :=
      (Ordinal.natCast_lt_omega0 3).trans_le
        (by simpa using mul_le_mul_left (Order.one_le_iff_pos.mpr eps0_pos) ω)
    calc eps0 * ω + 2 + 1 = eps0 * ω + 3 := by rw [add_assoc]; norm_num
      _ ≤ eps0 * ω + eps0 * ω := add_le_add_right h3.le _
      _ = eps0 * ω * 2 := by rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
  have hle1 : eps0 * (ω ^ (2 : O)) ≤ l := by
    have : eps0 * (ω ^ (2 : O)) = (eps0 * ω) * ω := by
      rw [mul_assoc, show (ω : O) ^ (2 : O) = ω * ω by
        rw [show (2 : O) = (2 : ℕ) by norm_num, Ordinal.opow_natCast, sq]]
    rw [this, l]
    exact mul_le_mul_left h1 ω
  have hle2 : l ≤ eps0 * (ω ^ (2 : O)) := by
    rw [l]
    calc D * ω ≤ (eps0 * ω * 2) * ω := mul_le_mul_left h2 ω
      _ = eps0 * ω * (2 * ω) := by rw [mul_assoc]
      _ = eps0 * ω * ω := by
        rw [show (2 : O) = (2 : ℕ) by norm_num, Ordinal.natCast_mul_omega0 (by norm_num)]
      _ = eps0 * (ω ^ (2 : O)) := by
        rw [mul_assoc, show (ω : O) ^ (2 : O) = ω * ω by
          rw [show (2 : O) = (2 : ℕ) by norm_num, Ordinal.opow_natCast, sq]]
  exact le_antisymm hle2 hle1

/-! ### Section 1: General Theorem on Any Limit of Walls -/

section LimitOfWalls

/-- At any limit `c` of walls, every `E`-row with roof `c` is reflexive (`u i = v i` for all `i`). -/
theorem row_eq_at_limit_of_walls {c : O} (cof : ∀ e < c, ∃ w, e ≤ w ∧ w < c ∧ Wall w)
    {k : ℕ} {u v : ℕ → O} (r : E k u v) (hvk : v k = c) :
    ∀ i ≤ k, u i = v i := by
  intro i hik
  rcases hik.eq_or_lt with h | hilt
  · subst h
    refine le_antisymm (r.shape.le i le_rfl) ?_
    by_contra! hlt
    rw [hvk] at hlt
    obtain ⟨w, uw, wc, W⟩ := cof (u i) hlt
    exact (W.split r (hvk ▸ wc)).1.not_ge uw
  · have hvi : v i < c := hvk ▸ r.shape.right i k hilt le_rfl
    obtain ⟨w, vw, wc, W⟩ := cof (v i) hvi
    exact W.still k u v r (hvk ▸ wc) i hilt vw

/-- At any limit `c` of walls, no `a < c` reaches `c`. -/
theorem not_reach_lt_of_cofinal_walls {c : O} (cof : ∀ e < c, ∃ w, e ≤ w ∧ w < c ∧ Wall w)
    {a : O} (ha : a < c) : ¬ Reach a c := by
  intro hR
  obtain ⟨w, aw, wc, W⟩ := cof a ha
  exact hardWall_of_wall W a aw c wc hR

/-- At any positive limit `c` of walls, `Reach c (c + 1)` holds unconditionally. -/
theorem reach_succ_of_limit_of_walls {c : O} (hc : 0 < c)
    (hlim : ∀ e < c, e + 1 < c)
    (cof : ∀ e < c, ∃ w, e ≤ w ∧ w < c ∧ Wall w) :
    Reach c (c + 1) := by
  classical
  refine unfold_E.mpr ⟨⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega,
    fun _ _ => le_self_add⟩, fun F low => ?_⟩
  let Flow := F.filter (· < c)
  have hbound : ∃ b < c, ∀ z ∈ Flow, z < b := by
    by_cases hne : Flow.Nonempty
    · set m := Flow.max' hne
      have hm : m < c := (Finset.mem_filter.mp (Flow.max'_mem hne)).2
      exact ⟨m + 1, hlim m hm, fun z hz => (Flow.le_max' z hz).trans_lt (lt_add_one m)⟩
    · exact ⟨0, hc, fun z hz => absurd ⟨z, hz⟩ hne⟩
  obtain ⟨b, hbc, hb⟩ := hbound
  let f : O → O := fun z => if z < c then z else b
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw hzw
    have hzle : z ≤ c := Order.le_of_lt_add_one (low z hz)
    have hwle : w ≤ c := Order.le_of_lt_add_one (low w hw)
    rcases hwle.lt_or_eq with hwlt | hweq
    · have hzlt : z < c := hzw.trans hwlt
      simp only [f, if_pos hzlt, if_pos hwlt]; exact hzw
    · subst hweq
      simp only [f, if_pos hzw, if_neg (lt_irrefl w)]
      exact hb z (Finset.mem_filter.mpr ⟨hz, hzw⟩)
  · intro z _ hzc
    simp only [f, if_pos hzc]
  · intro i hi hmem
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    exact absurd (low _ hmem) (lt_irrefl _)
  · intro z _
    dsimp only [f]
    split_ifs with hzc
    · exact hzc
    · exact hbc
  · intro k u v r inF
    have hvk_le : v k ≤ c := Order.le_of_lt_add_one (low _ (inF k le_rfl).2)
    rcases hvk_le.lt_or_eq with hvk_lt | hvk_eq
    · have hlt_all : ∀ i ≤ k, u i < c ∧ v i < c := fun i hik => by
        have hvi : v i < c := by
          rcases hik.eq_or_lt with rfl | hilt
          · exact hvk_lt
          · exact (r.shape.right i k hilt le_rfl).trans hvk_lt
        exact ⟨(r.shape.le i hik).trans_lt hvi, hvi⟩
      exact r.congr (fun i hi => (if_pos (hlt_all i hi).1).symm)
        (fun i hi => (if_pos (hlt_all i hi).2).symm)
    · have heq := row_eq_at_limit_of_walls cof r hvk_eq
      have hsh : Shape k (f ∘ u) (f ∘ v) := shape_map (fun z hz w hw hzw => by
        have hzle : z ≤ c := Order.le_of_lt_add_one (low z hz)
        have hwle : w ≤ c := Order.le_of_lt_add_one (low w hw)
        rcases hwle.lt_or_eq with hwlt | hweq
        · simp only [f, if_pos (hzw.trans hwlt), if_pos hwlt]; exact hzw
        · subst hweq
          simp only [f, if_pos hzw, if_neg (lt_irrefl w)]
          exact hb z (Finset.mem_filter.mpr ⟨hz, hzw⟩)) r.shape inF
      have hsh' : Shape k (f ∘ v) (f ∘ v) := ⟨hsh.right, hsh.right, fun _ _ => le_rfl⟩
      exact (refl_row hsh').congr (fun i hi => congrArg f (heq i hi).symm) (fun _ _ => rfl)

lemma l_isLimit : ∀ e < l, e + 1 < l := by
  intro e he
  obtain ⟨n, hn⟩ := lt_l_iff.mp he
  have h1 : e + 1 ≤ D * (n : O) := Order.add_one_le_of_lt hn
  exact h1.trans_lt (D_mul_nat_lt_l n)

/-- **Question 1 (positive reach):** `Reach l (l + 1)` holds unconditionally. -/
theorem reach_l_succ : Reach l (l + 1) :=
  reach_succ_of_limit_of_walls l_pos l_isLimit walls_cofinal_l

/-- **Question 1:** `l = (ε₀ · ω + 3) · ω` is NOT guarded. -/
theorem not_guard_l : ¬ Guard l l := by
  rintro ⟨V, lV, hle, hgd⟩
  have hlow : ∀ z ∈ V, z < l + 1 := fun z hz => Order.lt_add_one_iff.mpr (hle z hz)
  obtain ⟨f, rf⟩ := reach_l_succ.respond V hlow
  exact (rf.bound l lV).not_ge (hgd f ⟨rf.mono, rf.keep⟩)

/-- **Question 1:** `l` is NOT a hard wall for `Reach`. -/
theorem not_hardWallE_l : ¬ HardWallE l :=
  fun h => h l le_rfl (l + 1) (lt_add_one l) reach_l_succ

/-- **Question 1:** `l` is NOT a `Wall`. -/
theorem not_wall_l : ¬ Wall l :=
  fun W => not_guard_l W.top

end LimitOfWalls

/-! ### Section 2: Exact Transfer Between `[l, l + ε₀ · ω + 2]` and `[ε₀, ε₀ · ω + 2]` -/

section TransferAtL

lemma reach_eps0_mul_omega_add_one : Reach (eps0 * ω) (eps0 * ω + 1) :=
  Reach.lower reach_eps0_mul_omega_add_two le_self_add (by rw [add_two_eq]; exact le_self_add)

/-- Prepend fixed parameters below `u j` to a tail row. -/
lemma E_params_prefix : ∀ (j n : ℕ) (u v : ℕ → O),
    Shape n u v → j ≤ n → (∀ i < j, u i = v i) →
    E (n - j) (fun s => u (j + s)) (fun s => v (j + s)) → E n u v := by
  intro j
  induction j with
  | zero =>
    intro n u v _ _ _ h
    simpa using h
  | succ j ih =>
    intro n u v hsh hjn hfix htail
    have h1 : 1 ≤ n := by omega
    have hsh1 : Shape (n - 1) (fun s => u (1 + s)) (fun s => v (1 + s)) :=
      ⟨fun a b hab hb => hsh.left (1 + a) (1 + b) (by omega) (by omega),
       fun a b hab hb => hsh.right (1 + a) (1 + b) (by omega) (by omega),
       fun a ha => hsh.le (1 + a) (by omega)⟩
    have htail1 : E (n - 1) (fun s => u (1 + s)) (fun s => v (1 + s)) :=
      ih (n - 1) (fun s => u (1 + s)) (fun s => v (1 + s)) hsh1 (by omega)
        (fun i hi => hfix (1 + i) (by omega))
        (by
          have hsub : n - 1 - j = n - (j + 1) := by omega
          rw [hsub]
          exact htail.congr (fun s _ => by congr 1; omega) (fun s _ => by congr 1; omega))
    have hparam := htail1.param (p := u 0) (hsh.left 0 1 (by omega) (by omega))
    have hne : n - 1 + 1 = n := by omega
    rw [hne] at hparam
    refine hparam.congr (fun i _ => ?_) (fun i _ => ?_)
    · cases i with
      | zero => rfl
      | succ i => simp [cons, Nat.add_comm]
    · cases i with
      | zero => exact hfix 0 (Nat.zero_lt_succ j)
      | succ i => simp [cons, Nat.add_comm]

/-- For any `E`-row with roof `≤ ε₀ · ω + 2`, if `ε₀ < q k` then `ε₀ ≤ p k`. -/
lemma eps0_le_top_of_eps0_lt {k : ℕ} {p q : ℕ → O} (hE : E k p q)
    (hq_gt : eps0 < q k) (hq_le : q k ≤ eps0 * ω + 2) : eps0 ≤ p k := by
  by_contra! hlt
  have hbelow : ∀ i < k, q i < eps0 := fun i hi => by
    have hpi : p i < eps0 := (hE.shape.left i k hi le_rfl).trans hlt
    have hq_le_om : q i ≤ eps0 * ω := by
      have h1 : q i < eps0 * ω + 2 := (hE.shape.right i k hi le_rfl).trans_le hq_le
      have h2 : q i ≤ eps0 * ω + 1 := Order.le_of_lt_add_one (add_two_eq _ ▸ h1)
      rcases h2.lt_or_eq with hlt1 | heq1
      · exact Order.le_of_lt_add_one hlt1
      · exfalso
        have hp_lt_om : p i < eps0 * ω := hpi.trans (by simpa using eps0_mul_nat_lt_eps0_mul_omega 1)
        rcases k with _ | k'
        · omega
        · have hik' : i = k' := by
            by_contra hne
            have hlt' : i < k' := by omega
            have hqk' : eps0 * ω + 1 < q k' := heq1 ▸ hE.shape.right i k' hlt' (Nat.le_succ k')
            have hqk'_lt : q k' < eps0 * ω + 2 :=
              (hE.shape.right k' (k' + 1) (Nat.lt_succ_self k') le_rfl).trans_le hq_le
            exact (Order.add_one_le_of_lt hqk').not_gt (add_two_eq _ ▸ hqk'_lt)
          subst i
          have hqk_eq : q (k' + 1) = eps0 * ω + 2 :=
            le_antisymm hq_le (add_two_eq _ ▸ Order.add_one_le_of_lt
              (heq1 ▸ hE.shape.right k' (k' + 1) (Nat.lt_succ_self k') le_rfl))
          exact JointPinsLowerCutAlgebra.not_E_moving_below_eps0_mul_omega hE heq1 hqk_eq hp_lt_om
    rw [← E_eq_of_y_le_eps0_mul_omega hE hi hq_le_om]
    exact hpi
  have hw := hE.weaken (e := p k) (c := eps0) le_rfl hlt.le hq_gt.le hbelow (Or.inr rfl)
  have heps0_lt : eps0 < eps0 * ω := by simpa using eps0_mul_nat_lt_eps0_mul_omega 1
  have hno_reach : ∀ r < eps0, ¬ Reach r eps0 := fun r hr hR => by
    have hsp : ReachSpec (eps0 * (0 : ℕ) + r) (eps0 * (1 : ℕ) + 0) := by
      simpa using (reach_lt_eps0_mul_omega_iff heps0_lt).mp hR
    rw [reachSpec_iff hr eps0_pos] at hsp
    rcases hsp with ⟨_, h0, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _, _⟩ <;> omega
  cases k with
  | zero =>
    exact hno_reach (p 0) hlt (hw.congr (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp)
      (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp))
  | succ k' =>
    have hq_upd : Function.update q (k' + 1) eps0 (k' + 1) < eps0 * ω := by
      simp [heps0_lt]
    obtain ⟨_, _, htop | ⟨r, _, hrp, hRr⟩⟩ := (E_succ_lt_eps0_mul_omega_iff hq_upd).mp hw
    · simp only [Function.update_self] at htop
      exact hlt.ne htop
    · simp only [Function.update_self] at hrp hRr
      exact hno_reach r (hrp.trans_lt hlt) hRr

/-- Drop any `< ε₀` prefix from an `E`-row with `j' < k`, `ε₀ ≤ p j'`, and `q k ≤ ε₀ · ω + 2`. -/
lemma E_drop_prefix_lt_eps0 {k j' : ℕ} {p q : ℕ → O} (hE : E k p q)
    (hj' : j' < k) (_hge : eps0 ≤ p j') (hqk_le : q k ≤ eps0 * ω + 2) :
    E (k - j') (fun s => p (j' + s)) (fun s => q (j' + s)) := by
  set m := k - j' - 1 with hm_def
  have hkj : k - j' = m + 1 := by omega
  have hkm : j' + m = k - 1 := by omega
  have hkm1 : j' + (m + 1) = k := by omega
  have hk_pos : 0 < k := by omega
  have hsh_tail : Shape (k - j') (fun s => p (j' + s)) (fun s => q (j' + s)) :=
    ⟨fun a b hab hb => hE.shape.left (j' + a) (j' + b) (by omega) (by omega),
     fun a b hab hb => hE.shape.right (j' + a) (j' + b) (by omega) (by omega),
     fun a ha => hE.shape.le (j' + a) (by omega)⟩
  -- Every `i < k - 1` has `q i ≤ ε₀ · ω`, hence `p i = q i`.
  have heq_lt_km1 : ∀ i < k - 1, p i = q i := fun i hi => by
    have h1 : q i < q (k - 1) := hE.shape.right i (k - 1) hi (by omega)
    have h2 : q (k - 1) < q k := hE.shape.right (k - 1) k (by omega) le_rfl
    have h3 : q (k - 1) ≤ eps0 * ω + 1 := Order.le_of_lt_add_one (add_two_eq _ ▸ h2.trans_le hqk_le)
    exact E_eq_of_y_le_eps0_mul_omega hE (by omega) (Order.le_of_lt_add_one (h1.trans_le h3))
  by_cases hmove_km1 : p (k - 1) < q (k - 1)
  · -- Only possible when `q (k - 1) = ε₀ · ω + 1` and `q k = ε₀ · ω + 2`.
    have hprop := eps0_mul_omega_lt_y_of_proper_move hE (by omega : k - 1 < k) hmove_km1
    have hqk_eq : q k = eps0 * ω + 2 := le_antisymm hqk_le hprop.2
    have hqkm1_eq : q (k - 1) = eps0 * ω + 1 :=
      le_antisymm (Order.le_of_lt_add_one (add_two_eq _ ▸
        (hqk_eq ▸ hE.shape.right (k - 1) k (by omega) le_rfl)))
        (Order.add_one_le_of_lt hprop.1)
    have hpkm1_ge : eps0 * ω ≤ p (k - 1) := by
      by_contra! hlt
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact JointPinsLowerCutAlgebra.not_E_moving_below_eps0_mul_omega hE hqkm1_eq hqk_eq hlt
    have hpkm1_eq : p (k - 1) = eps0 * ω :=
      le_antisymm (Order.le_of_lt_add_one (hqkm1_eq ▸ hmove_km1)) hpkm1_ge
    have hpk_ge : eps0 * ω + 1 ≤ p k :=
      Order.add_one_le_of_lt (hpkm1_eq ▸ hE.shape.left (k - 1) k (by omega) le_rfl)
    have hshift : E 1 (fun s => p (k - 1 + s)) (fun s => q (k - 1 + s)) := by
      have hbase := shiftRow_eps0_mul_omega.weaken (e := p k) (c := eps0 * ω + 2)
        (by simpa using hpk_ge) (by simpa [hqk_eq] using hE.shape.le k le_rfl) le_rfl
        (fun i hi => by
          obtain rfl : i = 0 := by omega
          simp [add_two_eq]) (Or.inl (by omega))
      refine hbase.congr (fun s hs => ?_) (fun s hs => ?_)
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
        · simp [Function.update, hpkm1_eq]
        · simp [Function.update, show k - 1 + 1 = k by omega]
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
        · simp [Function.update, hqkm1_eq]
        · simp [Function.update, show k - 1 + 1 = k by omega, hqk_eq]
    refine E_params_prefix m (k - j') (fun s => p (j' + s)) (fun s => q (j' + s))
      hsh_tail (by omega) (fun s hs => heq_lt_km1 (j' + s) (by omega)) ?_
    rw [show k - j' - m = 1 by omega]
    exact hshift.congr (fun s _ => by congr 1; omega) (fun s _ => by congr 1; omega)
  · -- Every `i < k` has `p i = q i`.
    have heq_lt_k : ∀ i < k, p i = q i := fun i hi => by
      rcases (Nat.le_sub_one_of_lt hi).eq_or_lt with rfl | hlt
      · exact le_antisymm (hE.shape.le _ hi.le) (not_lt.mp hmove_km1)
      · exact heq_lt_km1 i hlt
    rcases (hE.shape.le k le_rfl).eq_or_lt with htop_eq | htop_lt
    · have hall : ∀ s ≤ k - j', p (j' + s) = q (j' + s) := fun s hs => by
        rcases hs.eq_or_lt with rfl | hlt
        · rw [show j' + (k - j') = k by omega]; exact htop_eq
        · exact heq_lt_k (j' + s) (by omega)
      exact (E.refl hsh_tail.left).congr (fun _ _ => rfl) hall
    · -- `p k < q k ≤ ε₀ · ω + 2`: find `r` with `q (k - 1) < r ≤ p k` and `Reach r (q k)`.
      have hbetween : ∃ r, q (k - 1) < r ∧ r ≤ p k ∧ Reach r (q k) := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        change ∃ r, q k' < r ∧ r ≤ p (k' + 1) ∧ Reach r (q (k' + 1))
        rcases lt_or_ge (q (k' + 1)) (eps0 * ω) with hlt_om | hge_om
        · obtain ⟨_, _, htop | hR⟩ := (E_succ_lt_eps0_mul_omega_iff hlt_om).mp hE
          · exact absurd htop htop_lt.ne
          · exact hR
        · rcases hge_om.eq_or_lt with hq_om | hq_gt_om
          · obtain ⟨_, _, htop | ⟨q₀, hq0, h1, h2⟩⟩ :=
              (E_succ_eps0_mul_omega_iff hq_om.symm).mp hE
            · exact absurd (hq_om.symm ▸ htop) htop_lt.ne
            · exact ⟨eps0 * (q₀ : O), h1, h2, hq_om ▸ reach_eps0_mul_omega hq0⟩
          · -- `q (k' + 1) ∈ {ε₀ · ω + 1, ε₀ · ω + 2}`
            have hq1_le : eps0 * ω + 1 ≤ q (k' + 1) := Order.add_one_le_of_lt hq_gt_om
            by_cases hpk_lt : p (k' + 1) < eps0 * ω
            · have hbelow_om : ∀ i < k' + 1, q i < eps0 * ω := fun i hi => by
                rw [← heq_lt_k i hi]
                exact (hE.shape.left i (k' + 1) hi le_rfl).trans hpk_lt
              have hlow := hE.weaken (e := p (k' + 1)) (c := eps0 * ω) le_rfl hpk_lt.le
                hq_gt_om.le hbelow_om (Or.inr rfl)
              obtain ⟨_, _, htop | ⟨q₀, hq0, h1, h2⟩⟩ :=
                (E_succ_eps0_mul_omega_iff (Function.update_self (k' + 1) (eps0 * ω) q)).mp hlow
              · simp only [Function.update_self] at htop
                exact absurd htop hpk_lt.ne
              · simp only [Function.update_self] at h2
                have h1' : q k' < eps0 * (q₀ : O) := by
                  rwa [Function.update_of_ne (show k' ≠ k' + 1 by omega)] at h1
                refine ⟨eps0 * (q₀ : O), h1', h2, ?_⟩
                exact reach_trans (reach_eps0_mul_omega hq0)
                  (Reach.lower reach_eps0_mul_omega_add_two hq_gt_om.le hqk_le)
            · have hpk_ge : eps0 * ω ≤ p (k' + 1) := not_lt.mp hpk_lt
              rcases lt_or_ge (q k') (eps0 * ω) with hqk'_lt | hqk'_ge
              · exact ⟨eps0 * ω, hqk'_lt, hpk_ge,
                  Reach.lower reach_eps0_mul_omega_add_two hq_gt_om.le hqk_le⟩
              · exfalso
                -- `ε₀ · ω ≤ q k' = p k' < p (k' + 1) < q (k' + 1) ≤ ε₀ · ω + 2`,
                -- so `q k' = ε₀ · ω`, `p (k' + 1) = ε₀ · ω + 1`, `q (k' + 1) = ε₀ · ω + 2`.
                have hpk'_lt : p k' < p (k' + 1) := hE.shape.left k' (k' + 1) (Nat.lt_succ_self k') le_rfl
                have hqk'_lt_pk : q k' < p (k' + 1) := heq_lt_k k' (Nat.lt_succ_self k') ▸ hpk'_lt
                have h1 : eps0 * ω + 1 ≤ p (k' + 1) := Order.add_one_le_of_lt (hqk'_ge.trans_lt hqk'_lt_pk)
                have h2 : eps0 * ω + 2 ≤ q (k' + 1) :=
                  add_two_eq _ ▸ Order.add_one_le_of_lt (h1.trans_lt htop_lt)
                have hqk_eq : q (k' + 1) = eps0 * ω + 2 := le_antisymm hqk_le h2
                have hpk_eq : p (k' + 1) = eps0 * ω + 1 :=
                  le_antisymm (Order.le_of_lt_add_one (add_two_eq _ ▸ (hqk_eq ▸ htop_lt))) h1
                have hqk'_eq : q k' = eps0 * ω :=
                  le_antisymm (Order.le_of_lt_add_one (hpk_eq ▸ hqk'_lt_pk)) hqk'_ge
                let F : Finset O := {eps0 * ω, eps0 * ω + 1}
                have hlowF : ∀ z ∈ F, z < q (k' + 1) := fun z hz => by
                  rw [hqk_eq]
                  rcases Finset.mem_insert.mp hz with rfl | hz
                  · exact (lt_add_one _).trans (add_two_eq _ ▸ lt_add_one _)
                  · obtain rfl := Finset.mem_singleton.mp hz
                    exact add_two_eq _ ▸ lt_add_one _
                obtain ⟨f, rf⟩ := hE.respond F hlowF
                have h0F : eps0 * ω ∈ F := Finset.mem_insert_self _ _
                have h1F : eps0 * ω + 1 ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                have hf0 : f (eps0 * ω) = eps0 * ω := by
                  have hpin := rf.pin k' (Nat.le_succ k') (hqk'_eq.symm ▸ h0F)
                  rwa [hqk'_eq, heq_lt_k k' (Nat.lt_succ_self k'), hqk'_eq] at hpin
                have hf1_gt : eps0 * ω < f (eps0 * ω + 1) :=
                  hf0.ge.trans_lt (rf.mono _ h0F _ h1F (lt_add_one _))
                have hf1_lt : f (eps0 * ω + 1) < eps0 * ω + 1 := (rf.bound _ h1F).trans_eq hpk_eq
                exact (Order.add_one_le_of_lt hf1_gt).not_gt hf1_lt
      obtain ⟨r, hqr, hrp, hRr⟩ := hbetween
      rw [hkj]
      exact E_of_reach_between (hkj ▸ hsh_tail)
        (fun s hs => heq_lt_k (j' + s) (by omega))
        (by rw [hkm]; exact hqr) (by rw [hkm1]; exact hrp) (by rw [hkm1]; exact hRr)

/-- Helper: from `E 1 [x0, x1] [x0, y1]` with `y1 ≤ ε₀ · ω + 1`, we can lower `x0` to any `x0' ≤ x0`. -/
lemma E_one_lower_pin_le_eps0_mul_omega_add_one {x0 x0' x1 y1 : O}
    (hE : E 1 (fun i => if i = 0 then x0 else x1) (fun i => if i = 0 then x0 else y1))
    (hx0' : x0' ≤ x0) (hy1 : y1 ≤ eps0 * ω + 1) :
    E 1 (fun i => if i = 0 then x0' else x1) (fun i => if i = 0 then x0' else y1) := by
  have hx01 : x0 < x1 := by simpa using hE.shape.left 0 1 (by omega) le_rfl
  have hx1y1 : x1 ≤ y1 := by simpa using hE.shape.le 1 le_rfl
  have hsh : Shape 1 (fun i => if i = 0 then x0' else x1) (fun i => if i = 0 then x0' else y1) :=
    ⟨fun i j hij hj => by
       obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
       simpa using hx0'.trans_lt hx01,
     fun i j hij hj => by
       obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
       simpa using (hx0'.trans_lt hx01).trans_le hx1y1,
     fun i hi => by
       rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
       · simp
       · simpa using hx1y1⟩
  rcases hx1y1.eq_or_lt with rfl | hlt
  · exact E.refl hsh.left
  · have hbetween : ∃ r, x0 < r ∧ r ≤ x1 ∧ Reach r y1 := by
      rcases lt_or_ge y1 (eps0 * ω) with hlt_om | hge_om
      · obtain ⟨_, _, htop | hR⟩ := (E_succ_lt_eps0_mul_omega_iff (by simpa using hlt_om)).mp hE
        · simp at htop; exact absurd htop hlt.ne
        · simpa using hR
      · rcases hge_om.eq_or_lt with hy_om | hy_gt_om
        · obtain ⟨_, _, htop | ⟨q₀, hq0, h1, h2⟩⟩ :=
            (E_succ_eps0_mul_omega_iff (by simpa using hy_om.symm)).mp hE
          · simp at htop; exact absurd (hy_om.symm ▸ htop) hlt.ne
          · exact ⟨eps0 * (q₀ : O), by simpa using h1, by simpa using h2,
              hy_om ▸ reach_eps0_mul_omega hq0⟩
        · have hy_eq : y1 = eps0 * ω + 1 := le_antisymm hy1 (Order.add_one_le_of_lt hy_gt_om)
          by_cases hx1_lt : x1 < eps0 * ω
          · have hbelow : ∀ i < 1, (if i = 0 then x0 else y1) < eps0 * ω := fun i hi => by
              obtain rfl : i = 0 := by omega
              simpa using hx01.trans hx1_lt
            have hlow := hE.weaken (e := x1) (c := eps0 * ω) (by simp) hx1_lt.le
              (by simp [hy_eq, (lt_add_one (eps0 * ω)).le]) hbelow (Or.inl (by omega))
            obtain ⟨_, _, htop | ⟨q₀, hq0, h1, h2⟩⟩ :=
              (E_succ_eps0_mul_omega_iff (by simp : Function.update (fun i => if i = 0 then x0 else y1) 1 (eps0 * ω) (0 + 1) = eps0 * ω)).mp hlow
            · simp only [Function.update_self] at htop
              exact absurd htop hx1_lt.ne
            · simp only [Function.update_self] at h2
              exact ⟨eps0 * (q₀ : O), by simpa [Function.update] using h1, h2,
                hy_eq ▸ reach_trans (reach_eps0_mul_omega hq0) reach_eps0_mul_omega_add_one⟩
          · have hx1_eq : x1 = eps0 * ω :=
              le_antisymm (Order.le_of_lt_add_one (hy_eq ▸ hlt)) (not_lt.mp hx1_lt)
            exact ⟨eps0 * ω, hx1_eq ▸ hx01, hx1_eq.ge, hy_eq ▸ reach_eps0_mul_omega_add_one⟩
    obtain ⟨r, hr0, hr1, hRr⟩ := hbetween
    exact E_of_reach_between hsh (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl)
      (by simpa using hx0'.trans_lt hr0) (by simpa using hr1) (by simpa using hRr)

/-- Shared `keep` step translating a response `f` above `l` back to `h` above `ε₀`. -/
lemma keep_l_to_eps0 {c : O} (hc_le : c ≤ eps0 * ω + 2)
    (ihA : ∀ d < c, 0 < d → ∀ m a b, Shape m a b → b m = d →
      (E m (fun s => l + a s) (fun s => l + b s) ↔
       E m (fun s => eps0 + a s) (fun s => eps0 + b s)))
    {F F_lift : Finset O} (hlow : ∀ z ∈ F, z < eps0 + c)
    (hl_mem : l ∈ F_lift)
    (h_sub : ∀ z ∈ F, eps0 < z → l + (z - eps0) ∈ F_lift)
    {f : O → O} (hfl : l ≤ f l)
    (hf_mono : ∀ z ∈ F_lift, ∀ w ∈ F_lift, z < w → f z < f w)
    (hf_bound : ∀ z ∈ F_lift, f z < l + c)
    (hf_keep : ∀ k u v, E k u v → (∀ i ≤ k, u i ∈ F_lift ∧ v i ∈ F_lift) → E k (f ∘ u) (f ∘ v)) :
    let h : O → O := fun z => if z ≤ eps0 then z else eps0 + (f (l + (z - eps0)) - l)
    ∀ k p q, E k p q → (∀ i ≤ k, p i ∈ F ∧ q i ∈ F) → E k (h ∘ p) (h ∘ q) := by
  intro h k p q hE inF
  have hh_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → h z < h w := by
    intro z hz w hw hzw
    dsimp only [h]
    by_cases hze : z ≤ eps0
    · rw [if_pos hze]
      by_cases hwe : w ≤ eps0
      · rw [if_pos hwe]; exact hzw
      · rw [if_neg hwe]
        have hw_gt : eps0 < w := not_le.mp hwe
        have hpos : 0 < w - eps0 := ord_sub_pos hw_gt
        have hflt : l < f (l + (w - eps0)) :=
          hfl.trans_lt (hf_mono l hl_mem _ (h_sub w hw hw_gt) (by simpa using add_lt_add_right hpos l))
        have hsub_pos : 0 < f (l + (w - eps0)) - l := ord_sub_pos hflt
        exact hze.trans_lt (by simpa using add_lt_add_right hsub_pos eps0)
    · have hz_gt : eps0 < z := not_le.mp hze
      have hw_gt : eps0 < w := hz_gt.trans hzw
      rw [if_neg hze, if_neg (not_le_of_gt hw_gt)]
      have hsub_lt : z - eps0 < w - eps0 := by
        rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hz_gt.le,
          Ordinal.add_sub_cancel_of_le hw_gt.le]
        exact hzw
      have hflt : f (l + (z - eps0)) < f (l + (w - eps0)) :=
        hf_mono _ (h_sub z hz hz_gt) _ (h_sub w hw hw_gt) (add_lt_add_right hsub_lt l)
      have hge_z : l ≤ f (l + (z - eps0)) :=
        hfl.trans (hf_mono l hl_mem _ (h_sub z hz hz_gt)
          (by simpa using add_lt_add_right (ord_sub_pos hz_gt) l)).le
      have hge_w : l ≤ f (l + (w - eps0)) := hge_z.trans hflt.le
      have hsub2 : f (l + (z - eps0)) - l < f (l + (w - eps0)) - l := by
        rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hge_z,
          Ordinal.add_sub_cancel_of_le hge_w]
        exact hflt
      exact add_lt_add_right hsub2 eps0
  have hsh_h : Shape k (h ∘ p) (h ∘ q) := shape_map hh_mono hE.shape inF
  by_cases hqk_le_eps0 : q k ≤ eps0
  · have h_id : ∀ i ≤ k, p i ≤ eps0 ∧ q i ≤ eps0 := fun i hi => by
      have hqi : q i ≤ eps0 := by
        rcases hi.eq_or_lt with rfl | hlt
        · exact hqk_le_eps0
        · exact (hE.shape.right i k hlt le_rfl).le.trans hqk_le_eps0
      exact ⟨(hE.shape.le i hi).trans hqi, hqi⟩
    exact hE.congr (fun i hi => (if_pos (h_id i hi).1).symm) (fun i hi => (if_pos (h_id i hi).2).symm)
  · have hqk_gt : eps0 < q k := not_le.mp hqk_le_eps0
    have hqk_lt_c : q k < eps0 + c := hlow (q k) (inF k le_rfl).2
    have hqk_le_om1 : q k ≤ eps0 * ω + 1 :=
      Order.le_of_lt_add_one (add_two_eq _ ▸ hqk_lt_c.trans_le (eps0_add_le_eps0_mul_omega_add_two hc_le))
    have hqk_le_om2 : q k ≤ eps0 * ω + 2 := hqk_le_om1.trans (by rw [add_two_eq]; exact le_self_add)
    have hpk_ge : eps0 ≤ p k := eps0_le_top_of_eps0_lt hE hqk_gt hqk_le_om2
    have heq_lt_k : ∀ i < k, p i = q i := fun i hi =>
      E_eq_of_y_le_eps0_mul_omega hE hi
        (Order.le_of_lt_add_one ((hE.shape.right i k hi le_rfl).trans_le hqk_le_om1))
    have hhqk_lt_c : h (q k) < eps0 + c := by
      dsimp only [h]; rw [if_neg (not_le_of_gt hqk_gt)]
      have hfb := hf_bound _ (h_sub (q k) (inF k le_rfl).2 hqk_gt)
      have hge_q : l ≤ f (l + (q k - eps0)) :=
        hfl.trans (hf_mono l hl_mem _ (h_sub (q k) (inF k le_rfl).2 hqk_gt)
          (by simpa using add_lt_add_right (ord_sub_pos hqk_gt) l)).le
      have hsub_lt : f (l + (q k - eps0)) - l < c := by
        rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hge_q]
        exact hfb
      exact add_lt_add_right hsub_lt eps0
    have hhqk_le_om1 : h (q k) ≤ eps0 * ω + 1 :=
      Order.le_of_lt_add_one (add_two_eq _ ▸ hhqk_lt_c.trans_le (eps0_add_le_eps0_mul_omega_add_two hc_le))
    have hhqk_le_om2 : h (q k) ≤ eps0 * ω + 2 := hhqk_le_om1.trans (by rw [add_two_eq]; exact le_self_add)
    have hreach_hqk : Reach eps0 (h (q k)) := by
      have hhqk_ge : eps0 ≤ h (q k) := by
        dsimp only [h]; rw [if_neg (not_le_of_gt hqk_gt)]; exact le_self_add
      exact Reach.lower reach_eps0_to_eps0_mul_omega_add_two hhqk_ge hhqk_le_om2
    rcases hpk_ge.eq_or_lt with hpk_eq | hpk_gt
    · -- `p k = ε₀`
      cases k with
      | zero =>
        refine hreach_hqk.congr (fun i hi => ?_) (fun i hi => ?_)
        · obtain rfl := Nat.le_zero.mp hi
          simp [Function.comp, h, ← hpk_eq]
        · obtain rfl := Nat.le_zero.mp hi; rfl
      | succ k' =>
        have hqk'_lt : q k' < eps0 := by
          rw [← heq_lt_k k' (Nat.lt_succ_self k'), hpk_eq]
          exact hE.shape.left k' (k' + 1) (Nat.lt_succ_self k') le_rfl
        exact E_of_reach_between hsh_h
          (fun i hi => by simp [Function.comp, heq_lt_k i (Nat.lt_succ_of_le hi)])
          (by simp [Function.comp, h, hqk'_lt.le, hqk'_lt])
          (by simp [Function.comp, h, ← hpk_eq]) hreach_hqk
    · -- `ε₀ < p k`: find least `j' ≤ k` with `ε₀ < p j'`.
      classical
      have hex : ∃ j', j' ≤ k ∧ eps0 < p j' := ⟨k, le_rfl, hpk_gt⟩
      set j' := Nat.find hex
      have hj'_spec : j' ≤ k ∧ eps0 < p j' := Nat.find_spec hex
      have hj'_min : ∀ i < j', p i ≤ eps0 := fun i hi => by
        by_contra! hgt
        exact Nat.find_min hex hi ⟨hi.le.trans hj'_spec.1, hgt⟩
      rcases hj'_spec.1.eq_or_lt with hj'_eq | hj'_lt
      · -- `j' = k`
        cases k with
        | zero =>
          let a' : ℕ → O := fun _ => p 0 - eps0
          let b' : ℕ → O := fun _ => q 0 - eps0
          have hsh' : Shape 0 a' b' := ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega,
            fun i hi => by
              obtain rfl := Nat.le_zero.mp hi
              rw [← add_le_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hpk_gt.le,
                Ordinal.add_sub_cancel_of_le hqk_gt.le]
              exact hE.shape.le 0 le_rfl⟩
          have hb0_pos : 0 < b' 0 := ord_sub_pos hqk_gt
          have hb0_lt : b' 0 < c := by
            rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hqk_gt.le]
            exact hqk_lt_c
          have hE_eps : E 0 (fun s => eps0 + a' s) (fun s => eps0 + b' s) :=
            hE.congr (fun i hi => by obtain rfl := Nat.le_zero.mp hi; exact (Ordinal.add_sub_cancel_of_le hpk_gt.le).symm)
              (fun i hi => by obtain rfl := Nat.le_zero.mp hi; exact (Ordinal.add_sub_cancel_of_le hqk_gt.le).symm)
          have hE_l := (ihA (b' 0) hb0_lt hb0_pos 0 a' b' hsh' rfl).mpr hE_eps
          have hE_fl := hf_keep 0 (fun s => l + a' s) (fun s => l + b' s) hE_l (fun i hi => by
            obtain rfl := Nat.le_zero.mp hi
            exact ⟨h_sub (p 0) (inF 0 le_rfl).1 hpk_gt, h_sub (q 0) (inF 0 le_rfl).2 hqk_gt⟩)
          have hfp_gt : l < f (l + a' 0) :=
            hfl.trans_lt (hf_mono l hl_mem _ (h_sub (p 0) (inF 0 le_rfl).1 hpk_gt)
              (by simpa using add_lt_add_right (ord_sub_pos hpk_gt) l))
          have hfq_gt : l < f (l + b' 0) := hfp_gt.trans_le (hE_fl.shape.le 0 le_rfl)
          let a'' : ℕ → O := fun _ => f (l + a' 0) - l
          let b'' : ℕ → O := fun _ => f (l + b' 0) - l
          have hsh'' : Shape 0 a'' b'' := ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega,
            fun i hi => by
              obtain rfl := Nat.le_zero.mp hi
              rw [← add_le_add_iff_left l, Ordinal.add_sub_cancel_of_le hfp_gt.le,
                Ordinal.add_sub_cancel_of_le hfq_gt.le]
              exact hE_fl.shape.le 0 le_rfl⟩
          have hb''_pos : 0 < b'' 0 := ord_sub_pos hfq_gt
          have hb''_lt : b'' 0 < c := by
            rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hfq_gt.le]
            exact hf_bound _ (h_sub (q 0) (inF 0 le_rfl).2 hqk_gt)
          have hE_l2 : E 0 (fun s => l + a'' s) (fun s => l + b'' s) :=
            hE_fl.congr (fun i hi => by obtain rfl := Nat.le_zero.mp hi; exact (Ordinal.add_sub_cancel_of_le hfp_gt.le).symm)
              (fun i hi => by obtain rfl := Nat.le_zero.mp hi; exact (Ordinal.add_sub_cancel_of_le hfq_gt.le).symm)
          have hE_eps2 := (ihA (b'' 0) hb''_lt hb''_pos 0 a'' b'' hsh'' rfl).mp hE_l2
          exact hE_eps2.congr
            (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [Function.comp, h, not_le_of_gt hpk_gt, a'', a'])
            (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [Function.comp, h, not_le_of_gt hqk_gt, b'', b'])
        | succ k' =>
          have hpk'_le : p k' ≤ eps0 := hj'_min k' (by omega)
          have hqk'_le : q k' ≤ eps0 := heq_lt_k k' (Nat.lt_succ_self k') ▸ hpk'_le
          rcases hqk'_le.lt_or_eq with hqk'_lt | hqk'_eq
          · exact E_of_reach_between hsh_h
              (fun i hi => by simp [Function.comp, heq_lt_k i (Nat.lt_succ_of_le hi)])
              (by simp [Function.comp, h, hqk'_le, hqk'_lt])
              (by
                dsimp only [Function.comp, h]; rw [if_neg (not_le_of_gt hpk_gt)]; exact le_self_add)
              hreach_hqk
          · -- `q k' = p k' = ε₀`, `ε₀ < p (k' + 1) ≤ q (k' + 1)`.
            have hpk'_eq : p k' = eps0 := (heq_lt_k k' (Nat.lt_succ_self k')).trans hqk'_eq
            have htail := E_drop_prefix_lt_eps0 hE (Nat.lt_succ_self k') hpk'_eq.ge hqk_le_om2
            rw [Nat.add_sub_cancel_left] at htail
            let a' : ℕ → O := fun s => p (k' + s) - eps0
            let b' : ℕ → O := fun s => q (k' + s) - eps0
            have ha'0 : a' 0 = 0 := by simp [a', hpk'_eq]
            have hb'0 : b' 0 = 0 := by simp [b', hqk'_eq]
            have hsh' : Shape 1 a' b' :=
              ⟨fun s t hst ht => by
                 obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := by omega
                 rw [ha'0]; exact ord_sub_pos hpk_gt,
               fun s t hst ht => by
                 obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := by omega
                 rw [hb'0]; exact ord_sub_pos hqk_gt,
               fun s hs => by
                 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                 · rw [ha'0, hb'0]
                 · rw [← add_le_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hpk_gt.le,
                     Ordinal.add_sub_cancel_of_le hqk_gt.le]
                   exact hE.shape.le (k' + 1) le_rfl⟩
            have hb1_pos : 0 < b' 1 := ord_sub_pos hqk_gt
            have hb1_lt : b' 1 < c := by
              rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hqk_gt.le]
              exact hqk_lt_c
            have hE_eps : E 1 (fun s => eps0 + a' s) (fun s => eps0 + b' s) :=
              htail.congr (fun s hs => by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                · simp [a', hpk'_eq]
                · exact (Ordinal.add_sub_cancel_of_le hpk_gt.le).symm)
                (fun s hs => by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                · simp [b', hqk'_eq]
                · exact (Ordinal.add_sub_cancel_of_le hqk_gt.le).symm)
            have hE_l := (ihA (b' 1) hb1_lt hb1_pos 1 a' b' hsh' rfl).mpr hE_eps
            have hE_fl := hf_keep 1 (fun s => l + a' s) (fun s => l + b' s) hE_l (fun s hs => by
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
              · simp [ha'0, hb'0, hl_mem]
              · exact ⟨h_sub (p (k' + 1)) (inF (k' + 1) le_rfl).1 hpk_gt,
                  h_sub (q (k' + 1)) (inF (k' + 1) le_rfl).2 hqk_gt⟩)
            have hfp_gt : l < f (l + a' 1) :=
              hfl.trans_lt (hf_mono l hl_mem _ (h_sub (p (k' + 1)) (inF (k' + 1) le_rfl).1 hpk_gt)
                (by simpa using add_lt_add_right (ord_sub_pos hpk_gt) l))
            have hfq_gt : l < f (l + b' 1) := hfp_gt.trans_le (hE_fl.shape.le 1 le_rfl)
            let a'' : ℕ → O := fun s => f (l + a' s) - l
            let b'' : ℕ → O := fun s => f (l + b' s) - l
            have hsh'' : Shape 1 a'' b'' :=
              ⟨fun s t hst ht => by
                 obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := by omega
                 rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le (by simpa [ha'0] using hfl),
                   Ordinal.add_sub_cancel_of_le hfp_gt.le]
                 exact hE_fl.shape.left 0 1 (by omega) le_rfl,
               fun s t hst ht => by
                 obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := by omega
                 rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le (by simpa [hb'0] using hfl),
                   Ordinal.add_sub_cancel_of_le hfq_gt.le]
                 exact hE_fl.shape.right 0 1 (by omega) le_rfl,
               fun s hs => by
                 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                 · simp [a'', b'', ha'0, hb'0]
                 · rw [← add_le_add_iff_left l, Ordinal.add_sub_cancel_of_le hfp_gt.le,
                     Ordinal.add_sub_cancel_of_le hfq_gt.le]
                   exact hE_fl.shape.le 1 le_rfl⟩
            have hb''_pos : 0 < b'' 1 := ord_sub_pos hfq_gt
            have hb''_lt : b'' 1 < c := by
              rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hfq_gt.le]
              exact hf_bound _ (h_sub (q (k' + 1)) (inF (k' + 1) le_rfl).2 hqk_gt)
            have hE_l2 : E 1 (fun s => l + a'' s) (fun s => l + b'' s) :=
              hE_fl.congr (fun s hs => by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                · exact (Ordinal.add_sub_cancel_of_le (by simpa [ha'0] using hfl)).symm
                · exact (Ordinal.add_sub_cancel_of_le hfp_gt.le).symm)
                (fun s hs => by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                · exact (Ordinal.add_sub_cancel_of_le (by simpa [hb'0] using hfl)).symm
                · exact (Ordinal.add_sub_cancel_of_le hfq_gt.le).symm)
            have hE_eps2 := (ihA (b'' 1) hb''_lt hb''_pos 1 a'' b'' hsh'' rfl).mp hE_l2
            have hE_one : E 1 (fun s => if s = 0 then eps0 + (f l - l) else h (p (k' + 1)))
                (fun s => if s = 0 then eps0 + (f l - l) else h (q (k' + 1))) :=
              hE_eps2.congr (fun s hs => by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                · simp [a'', ha'0]
                · simp [a'', a', h, not_le_of_gt hpk_gt])
                (fun s hs => by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
                · simp [b'', hb'0]
                · simp [b'', b', h, not_le_of_gt hqk_gt])
            have hE_low := E_one_lower_pin_le_eps0_mul_omega_add_one hE_one le_self_add hhqk_le_om1
            refine E_params_prefix k' (k' + 1) (h ∘ p) (h ∘ q) hsh_h (Nat.le_succ k')
              (fun i hi => by simp [Function.comp, heq_lt_k i (Nat.lt_succ_of_lt hi)]) ?_
            rw [Nat.add_sub_cancel_left]
            exact hE_low.congr (fun s hs => by
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
              · simp [Function.comp, h, hpk'_eq]
              · simp [Function.comp])
              (fun s hs => by
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
              · simp [Function.comp, h, hqk'_eq]
              · simp [Function.comp])
      · -- `j' < k`: every `s ≤ k - j'` has `ε₀ < p (j' + s) ≤ q (j' + s)`.
        have htail := E_drop_prefix_lt_eps0 hE hj'_lt hj'_spec.2.le hqk_le_om2
        have hgt_all : ∀ s ≤ k - j', eps0 < p (j' + s) ∧ eps0 < q (j' + s) := fun s hs => by
          have hp_gt : eps0 < p (j' + s) := by
            rcases (Nat.zero_le s).eq_or_lt with h0 | hpos
            · simpa [← h0] using hj'_spec.2
            · exact hj'_spec.2.trans (hE.shape.left j' (j' + s) (by omega) (by omega))
          exact ⟨hp_gt, hp_gt.trans_le (hE.shape.le (j' + s) (by omega))⟩
        let a' : ℕ → O := fun s => p (j' + s) - eps0
        let b' : ℕ → O := fun s => q (j' + s) - eps0
        have hsh' : Shape (k - j') a' b' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left eps0,
               Ordinal.add_sub_cancel_of_le (hgt_all s (hst.le.trans ht)).1.le,
               Ordinal.add_sub_cancel_of_le (hgt_all t ht).1.le]
             exact hE.shape.left (j' + s) (j' + t) (by omega) (by omega),
           fun s t hst ht => by
             rw [← add_lt_add_iff_left eps0,
               Ordinal.add_sub_cancel_of_le (hgt_all s (hst.le.trans ht)).2.le,
               Ordinal.add_sub_cancel_of_le (hgt_all t ht).2.le]
             exact hE.shape.right (j' + s) (j' + t) (by omega) (by omega),
           fun s hs => by
             rw [← add_le_add_iff_left eps0,
               Ordinal.add_sub_cancel_of_le (hgt_all s hs).1.le,
               Ordinal.add_sub_cancel_of_le (hgt_all s hs).2.le]
             exact hE.shape.le (j' + s) (by omega)⟩
        have hbtop_pos : 0 < b' (k - j') := by
          dsimp only [b']; rw [show j' + (k - j') = k by omega]; exact ord_sub_pos hqk_gt
        have hbtop_lt : b' (k - j') < c := by
          dsimp only [b']; rw [show j' + (k - j') = k by omega, ← add_lt_add_iff_left eps0,
            Ordinal.add_sub_cancel_of_le hqk_gt.le]
          exact hqk_lt_c
        have hE_eps : E (k - j') (fun s => eps0 + a' s) (fun s => eps0 + b' s) :=
          htail.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hgt_all s hs).1.le).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hgt_all s hs).2.le).symm)
        have hE_l := (ihA (b' (k - j')) hbtop_lt hbtop_pos (k - j') a' b' hsh' rfl).mpr hE_eps
        have hE_fl := hf_keep (k - j') (fun s => l + a' s) (fun s => l + b' s) hE_l (fun s hs =>
          ⟨h_sub (p (j' + s)) (inF (j' + s) (by omega)).1 (hgt_all s hs).1,
           h_sub (q (j' + s)) (inF (j' + s) (by omega)).2 (hgt_all s hs).2⟩)
        have hf_gt : ∀ s ≤ k - j', l < f (l + a' s) ∧ l < f (l + b' s) := fun s hs => by
          have ha_gt : l < f (l + a' s) :=
            hfl.trans_lt (hf_mono l hl_mem _ (h_sub (p (j' + s)) (inF (j' + s) (by omega)).1 (hgt_all s hs).1)
              (by simpa using add_lt_add_right (ord_sub_pos (hgt_all s hs).1) l))
          exact ⟨ha_gt, ha_gt.trans_le (hE_fl.shape.le s hs)⟩
        let a'' : ℕ → O := fun s => f (l + a' s) - l
        let b'' : ℕ → O := fun s => f (l + b' s) - l
        have hsh'' : Shape (k - j') a'' b'' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left l,
               Ordinal.add_sub_cancel_of_le (hf_gt s (hst.le.trans ht)).1.le,
               Ordinal.add_sub_cancel_of_le (hf_gt t ht).1.le]
             exact hE_fl.shape.left s t hst ht,
           fun s t hst ht => by
             rw [← add_lt_add_iff_left l,
               Ordinal.add_sub_cancel_of_le (hf_gt s (hst.le.trans ht)).2.le,
               Ordinal.add_sub_cancel_of_le (hf_gt t ht).2.le]
             exact hE_fl.shape.right s t hst ht,
           fun s hs => by
             rw [← add_le_add_iff_left l,
               Ordinal.add_sub_cancel_of_le (hf_gt s hs).1.le,
               Ordinal.add_sub_cancel_of_le (hf_gt s hs).2.le]
             exact hE_fl.shape.le s hs⟩
        have hb''_pos : 0 < b'' (k - j') := ord_sub_pos (hf_gt (k - j') le_rfl).2
        have hb''_lt : b'' (k - j') < c := by
          rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le (hf_gt (k - j') le_rfl).2.le]
          exact hf_bound _ (h_sub (q (j' + (k - j'))) (inF (j' + (k - j')) (by omega)).2 (hgt_all (k - j') le_rfl).2)
        have hE_l2 : E (k - j') (fun s => l + a'' s) (fun s => l + b'' s) :=
          hE_fl.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hf_gt s hs).1.le).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hf_gt s hs).2.le).symm)
        have hE_eps2 := (ihA (b'' (k - j')) hb''_lt hb''_pos (k - j') a'' b'' hsh'' rfl).mp hE_l2
        refine E_params_prefix j' k (h ∘ p) (h ∘ q) hsh_h hj'_lt.le
          (fun i hi => by simp [Function.comp, heq_lt_k i (hi.trans hj'_lt)]) ?_
        exact hE_eps2.congr
          (fun s hs => by simp [Function.comp, h, not_le_of_gt (hgt_all s hs).1, a'', a'])
          (fun s hs => by simp [Function.comp, h, not_le_of_gt (hgt_all s hs).2, b'', b'])

/-- Joint well-founded induction establishing:
(A) Exact equivalence between `E` on `[l, l + c]` and `E` on `[ε₀, ε₀ + c]` for `0 < c ≤ ε₀ · ω + 2`;
(B) Pin-dropping for rows with roof `l + c` and pins `< l` (`0 < j < n`). -/
theorem E_l_iff_eps0_joint : ∀ (c : O), c ≤ eps0 * ω + 2 → 0 < c →
    (∀ (m : ℕ) (a b : ℕ → O), Shape m a b → b m = c →
      (E m (fun s => l + a s) (fun s => l + b s) ↔
       E m (fun s => eps0 + a s) (fun s => eps0 + b s))) ∧
    (∀ (n j : ℕ) (u v : ℕ → O), Shape n u v → 0 < j → j < n →
      (∀ i < j, u i = v i ∧ v i < l) → l ≤ u j → v n = l + c →
      E n u v →
      E (n - j) (fun s => eps0 + (u (j + s) - l)) (fun s => eps0 + (v (j + s) - l))) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro hc_le hc_pos
    have ihA : ∀ d < c, 0 < d → ∀ m a b, Shape m a b → b m = d →
        (E m (fun s => l + a s) (fun s => l + b s) ↔
         E m (fun s => eps0 + a s) (fun s => eps0 + b s)) :=
      fun d hd hd_pos => (ih d hd (hd.le.trans hc_le) hd_pos).1
    have ihB : ∀ d < c, 0 < d → ∀ n j u v, Shape n u v → 0 < j → j < n →
        (∀ i < j, u i = v i ∧ v i < l) → l ≤ u j → v n = l + d →
        E n u v →
        E (n - j) (fun s => eps0 + (u (j + s) - l)) (fun s => eps0 + (v (j + s) - l)) :=
      fun d hd hd_pos => (ih d hd (hd.le.trans hc_le) hd_pos).2
    -- Helper: `Reach l (l + d)` for all `0 < d < c` (from `ihA`).
    have hreach_l_lt : ∀ d < c, 0 < d → Reach l (l + d) := fun d hd hd_pos => by
      have hsh0 : Shape 0 (fun _ => (0 : O)) (fun _ => d) :=
        ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => zero_le⟩
      have hR_eps : E 0 (fun _ => eps0 + (0 : O)) (fun _ => eps0 + d) := by
        have hR := Reach.lower reach_eps0_to_eps0_mul_omega_add_two le_self_add
          (eps0_add_le_eps0_mul_omega_add_two (hd.le.trans hc_le))
        exact hR.congr (fun _ _ => by simp) (fun _ _ => rfl)
      have hE_l := (ihA d hd hd_pos 0 (fun _ => 0) (fun _ => d) hsh0 rfl).mpr hR_eps
      exact hE_l.congr (fun _ _ => by simp) (fun _ _ => rfl)
    -- Helper: `Shape` transfer for `l + _` and `eps0 + _`.
    have hsh_add : ∀ {base : O} {m : ℕ} {a b : ℕ → O}, Shape m a b →
        Shape m (fun s => base + a s) (fun s => base + b s) := fun hsh =>
      ⟨fun i j hij hj => add_lt_add_right (hsh.left i j hij hj) _,
       fun i j hij hj => add_lt_add_right (hsh.right i j hij hj) _,
       fun i hi => add_le_add_right (hsh.le i hi) _⟩
    -- Helper: `l ≤ p k` and `∀ i < k, q i < l → p i = q i` for any `E k p q` with `l < q k`.
    have hbelow_l : ∀ {k : ℕ} {p q : ℕ → O}, E k p q → l < q k →
        l ≤ p k ∧ ∀ i < k, q i < l → p i = q i := fun {k p q} hE hqk => by
      refine ⟨?_, fun i hi hqi => ?_⟩
      · by_contra! hlt
        obtain ⟨w, pw, wl, W⟩ := walls_cofinal_l (p k) hlt
        exact (W.split hE (wl.trans hqk)).1.not_ge pw
      · obtain ⟨w, qw, wl, W⟩ := walls_cofinal_l (q i) hqi
        exact W.still _ _ _ hE (wl.trans hqk) i hi qw
    constructor
    · -- PART A: Unpinned equivalence at `c`.
      intro m a b hsh hbm
      constructor
      · -- Part A Forward: `E m (l + a) (l + b) → E m (eps0 + a) (eps0 + b)`.
        intro hE
        by_cases h0 : m = 0 ∧ a 0 = 0
        · obtain ⟨rfl, ha0⟩ := h0
          have hR := Reach.lower reach_eps0_to_eps0_mul_omega_add_two le_self_add
            (eps0_add_le_eps0_mul_omega_add_two hc_le)
          exact hR.congr
            (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [ha0])
            (fun i hi => by obtain rfl := Nat.le_zero.mp hi; simp [hbm])
        · by_cases hbad : 0 < m ∧ a 0 = 0 ∧ 0 < b 0
          · exfalso
            obtain ⟨hm_pos, ha0, hb0_pos⟩ := hbad
            have hb0_lt : b 0 < c := hbm ▸ hsh.right 0 m hm_pos le_rfl
            have hR_l : Reach l (l + b 0) := hreach_l_lt (b 0) hb0_lt hb0_pos
            let F : Finset O := {l, l + b 0}
            have hlowF : ∀ z ∈ F, z < l + b m := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz
              · simpa using add_lt_add_right (hbm ▸ hc_pos) l
              · obtain rfl := Finset.mem_singleton.mp hz
                exact add_lt_add_right (hbm ▸ hb0_lt) l
            obtain ⟨f, rf⟩ := hE.respond F hlowF
            have hlF : l ∈ F := Finset.mem_insert_self _ _
            have hlbF : l + b 0 ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hf_lb : f (l + b 0) = l := by
              have hpin := rf.pin 0 (Nat.zero_le m) hlbF
              simpa [ha0] using hpin
            have hfl_lt : f l < l :=
              (rf.mono l hlF (l + b 0) hlbF (by simpa using add_lt_add_right hb0_pos l)).trans_eq hf_lb
            have hR_f : Reach (f l) l := by
              have hkeep := rf.keep 0 (fun _ => l) (fun _ => l + b 0) hR_l (fun _ _ => ⟨hlF, hlbF⟩)
              exact hkeep.congr (fun _ _ => rfl) (fun _ _ => hf_lb)
            exact not_reach_lt_of_cofinal_walls walls_cofinal_l hfl_lt hR_f
          · -- `0 < a 0 ∨ (0 < m ∧ a 0 = 0 ∧ b 0 = 0)`
            have hcase : 0 < a 0 ∨ (0 < m ∧ a 0 = 0 ∧ b 0 = 0) := by
              rcases (zero_le : (0 : O) ≤ a 0).eq_or_lt with ha0 | ha0_pos
              · right
                have hm_pos : 0 < m := by
                  by_contra h
                  exact h0 ⟨by omega, ha0.symm⟩
                have hb0_eq : b 0 = 0 := by
                  by_contra hne
                  exact hbad ⟨hm_pos, ha0.symm, (zero_le : (0 : O) ≤ b 0).lt_of_ne' hne⟩
                exact ⟨hm_pos, ha0.symm, hb0_eq⟩
              · exact Or.inl ha0_pos
            refine unfold_E.mpr ⟨hsh_add hsh, fun F hlow => ?_⟩
            classical
            let F_lift : Finset O :=
              insert l ((F.filter (eps0 < ·)).image (fun z => l + (z - eps0)))
            have hl_mem : l ∈ F_lift := Finset.mem_insert_self _ _
            have h_sub : ∀ z ∈ F, eps0 < z → l + (z - eps0) ∈ F_lift := fun z hz hze =>
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hze⟩, rfl⟩)
            have hlow_lift : ∀ z ∈ F_lift, z < l + b m := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz
              · simpa using add_lt_add_right (hbm ▸ hc_pos) l
              · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
                obtain ⟨hwF, hwe⟩ := Finset.mem_filter.mp hw
                have hlt : w - eps0 < b m := by
                  rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hwe.le]
                  exact hlow w hwF
                exact add_lt_add_right hlt l
            obtain ⟨f, rf⟩ := hE.respond F_lift hlow_lift
            have hfl : f l = l := by
              rcases hcase with ha0_pos | ⟨_, ha0, hb0⟩
              · exact rf.fix l hl_mem (by simpa using add_lt_add_right ha0_pos l)
              · have hpin := rf.pin 0 (Nat.zero_le m) (by simpa [hb0] using hl_mem)
                simpa [ha0, hb0] using hpin
            let h : O → O := fun z => if z ≤ eps0 then z else eps0 + (f (l + (z - eps0)) - l)
            have hf_bound_c : ∀ z ∈ F_lift, f z < l + c := fun z hz =>
              (rf.bound z hz).trans_le (add_le_add_right (hbm ▸ hsh.le m le_rfl) l)
            have hh_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → h z < h w := fun z hz w hw hzw => by
              dsimp only [h]
              by_cases hze : z ≤ eps0
              · rw [if_pos hze]
                by_cases hwe : w ≤ eps0
                · rw [if_pos hwe]; exact hzw
                · rw [if_neg hwe]
                  have hw_gt := not_le.mp hwe
                  have hflt : l < f (l + (w - eps0)) :=
                    hfl.ge.trans_lt (rf.mono l hl_mem _ (h_sub w hw hw_gt)
                      (by simpa using add_lt_add_right (ord_sub_pos hw_gt) l))
                  exact hze.trans_lt (by simpa using add_lt_add_right (ord_sub_pos hflt) eps0)
              · have hz_gt := not_le.mp hze
                have hw_gt := hz_gt.trans hzw
                rw [if_neg hze, if_neg (not_le_of_gt hw_gt)]
                have hsub_lt : z - eps0 < w - eps0 := by
                  rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hz_gt.le,
                    Ordinal.add_sub_cancel_of_le hw_gt.le]; exact hzw
                have hflt := rf.mono _ (h_sub z hz hz_gt) _ (h_sub w hw hw_gt) (add_lt_add_right hsub_lt l)
                have hge_z : l ≤ f (l + (z - eps0)) :=
                  hfl.ge.trans (rf.mono l hl_mem _ (h_sub z hz hz_gt)
                    (by simpa using add_lt_add_right (ord_sub_pos hz_gt) l)).le
                have hsub2 : f (l + (z - eps0)) - l < f (l + (w - eps0)) - l := by
                  rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hge_z,
                    Ordinal.add_sub_cancel_of_le (hge_z.trans hflt.le)]; exact hflt
                exact add_lt_add_right hsub2 eps0
            refine ⟨h, hh_mono, ?_, ?_, ?_,
              keep_l_to_eps0 hc_le ihA (hbm ▸ hlow) hl_mem h_sub hfl.ge rf.mono hf_bound_c rf.keep⟩
            · -- `h.fix`
              intro z hz hzlt
              dsimp only [h]
              split_ifs with hze
              · rfl
              · have hz_gt := not_le.mp hze
                have hsub_lt : z - eps0 < a 0 := by
                  rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hz_gt.le]; exact hzlt
                have hfix := rf.fix _ (h_sub z hz hz_gt) (add_lt_add_right hsub_lt l)
                rw [hfix, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel_of_le hz_gt.le]
            · -- `h.pin`
              intro s hs hmem
              dsimp only [h]
              rcases (zero_le : (0 : O) ≤ b s).eq_or_lt with hbs | hbs_pos
              · have has : a s = 0 := le_antisymm ((hsh.le s hs).trans hbs.symm.le) zero_le
                simp [← hbs, has]
              · have hgt : eps0 < eps0 + b s := by simpa using add_lt_add_right hbs_pos eps0
                rw [if_neg (not_le_of_gt hgt), Ordinal.add_sub_cancel]
                have hpin := rf.pin s hs (by simpa [Ordinal.add_sub_cancel] using h_sub _ hmem hgt)
                rw [hpin, Ordinal.add_sub_cancel]
            · -- `h.bound`
              intro z hz
              dsimp only [h]
              split_ifs with hze
              · have ham_pos : 0 < a m := by
                  rcases hcase with ha0_pos | ⟨hm_pos, _, _⟩
                  · rcases (Nat.zero_le m).eq_or_lt with h0' | hm_pos
                    · exact h0' ▸ ha0_pos
                    · exact ha0_pos.trans (hsh.left 0 m hm_pos le_rfl)
                  · exact (zero_le : (0 : O) ≤ a 0).trans_lt (hsh.left 0 m hm_pos le_rfl)
                exact hze.trans_lt (by simpa using add_lt_add_right ham_pos eps0)
              · have hz_gt := not_le.mp hze
                have hfb := rf.bound _ (h_sub z hz hz_gt)
                have hge : l ≤ f (l + (z - eps0)) :=
                  hfl.ge.trans (rf.mono l hl_mem _ (h_sub z hz hz_gt)
                    (by simpa using add_lt_add_right (ord_sub_pos hz_gt) l)).le
                have hsub_lt : f (l + (z - eps0)) - l < a m := by
                  rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hge]; exact hfb
                exact add_lt_add_right hsub_lt eps0
      · -- Part A Reverse: `E m (eps0 + a) (eps0 + b) → E m (l + a) (l + b)`.
        intro hE
        by_cases h0 : m = 0 ∧ a 0 = 0
        · -- Proving `Reach l (l + c)` via `f_N`!
          obtain ⟨rfl, ha0⟩ := h0
          refine unfold_E.mpr ⟨hsh_add hsh, fun F hlow => ?_⟩
          classical
          obtain ⟨N, hN⟩ := finset_lt_l_bound (F.filter (· < l))
            (fun z hz => (Finset.mem_filter.mp hz).2)
          let WN : O := D * (N : O) + (eps0 * ω + 2)
          have hWN : Wall WN := wall_D_mul_add N
          let base : O := WN + 1
          have hshWN := wall_shift hWN
          have hbase_eq : base = D * ((N + 1 : ℕ) : O) := by
            rw [D_mul_succ]; simp only [base, WN, D_eq, add_assoc]
          have hDN_lt_base : D * (N : O) < base := by
            rw [hbase_eq]; exact (Ordinal.isNormal_mul_right D_pos).strictMono (by exact_mod_cast Nat.lt_succ_self N)
          let f : O → O := fun z => if z < l then z else base + (eps0 + (z - l))
          have hf_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → f z < f w := fun z hz w hw hzw => by
            dsimp only [f]
            by_cases hzl : z < l
            · rw [if_pos hzl]
              by_cases hwl : w < l
              · rw [if_pos hwl]; exact hzw
              · rw [if_neg hwl]
                exact (hN z (Finset.mem_filter.mpr ⟨hz, hzl⟩)).trans (hDN_lt_base.trans_le le_self_add)
            · have hge_z := not_lt.mp hzl
              have hge_w := hge_z.trans hzw.le
              rw [if_neg hzl, if_neg (not_lt_of_ge hge_w)]
              have hsub_lt : z - l < w - l := by
                rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hge_z,
                  Ordinal.add_sub_cancel_of_le hge_w]; exact hzw
              exact add_lt_add_right (add_lt_add_right hsub_lt eps0) base
          refine ⟨f, hf_mono, ?_, ?_, ?_, ?_⟩
          · intro z _ hzl
            simp only [f, ha0, add_zero] at hzl ⊢
            exact if_pos hzl
          · intro i hi hmem
            obtain rfl := Nat.le_zero.mp hi
            exact absurd (hlow _ hmem) (lt_irrefl _)
          · intro z hz
            dsimp only [f]
            rw [ha0, add_zero]
            split_ifs with hzl
            · exact hzl
            · have hge := not_lt.mp hzl
              have hsub_lt : z - l < c := by
                rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hge]
                exact hbm ▸ hlow z hz
              have hlt_D : eps0 + (z - l) < D := eps0_add_lt_D (hsub_lt.le.trans hc_le)
              calc base + (eps0 + (z - l)) < base + D := add_lt_add_right hlt_D base
                _ = D * ((N + 2 : ℕ) : O) := by rw [hbase_eq, ← D_mul_succ]
                _ < l := D_mul_nat_lt_l (N + 2)
          · -- `f.keep`
            intro k p q hEpq inF
            have hsh_f : Shape k (f ∘ p) (f ∘ q) := shape_map hf_mono hEpq.shape inF
            rcases lt_trichotomy (q k) l with hqk_lt | hqk_eq | hqk_gt
            · have hlt_all : ∀ i ≤ k, p i < l ∧ q i < l := fun i hi => by
                have hqi : q i < l := by
                  rcases hi.eq_or_lt with rfl | hlt
                  · exact hqk_lt
                  · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
                exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
              exact hEpq.congr (fun i hi => (if_pos (hlt_all i hi).1).symm)
                (fun i hi => (if_pos (hlt_all i hi).2).symm)
            · have heq := row_eq_at_limit_of_walls walls_cofinal_l hEpq hqk_eq
              exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => congrArg f (heq i hi))
            · have ⟨hpk_ge, hfix_lt⟩ := hbelow_l hEpq hqk_gt
              have hqk_sub_pos : 0 < q k - l := ord_sub_pos hqk_gt
              have hqk_sub_lt : q k - l < c := by
                rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hqk_gt.le]
                exact hbm ▸ hlow (q k) (inF k le_rfl).2
              have hex : ∃ j', j' ≤ k ∧ l ≤ p j' := ⟨k, le_rfl, hpk_ge⟩
              set j' := Nat.find hex
              have hj'_spec : j' ≤ k ∧ l ≤ p j' := Nat.find_spec hex
              have hj'_min : ∀ i < j', p i = q i ∧ q i < l := fun i hi => by
                have hpi_lt : p i < l := by
                  by_contra! hge
                  exact Nat.find_min hex hi ⟨hi.le.trans hj'_spec.1, hge⟩
                have hqi_lt : q i < l := by
                  by_contra! hge
                  obtain ⟨w, pw, wl, W⟩ := walls_cofinal_l (p i) hpi_lt
                  exact (hpi_lt.trans_le hge).ne ((W.split hEpq (wl.trans hqk_gt)).2 i (hi.le.trans hj'_spec.1) pw)
                exact ⟨hfix_lt i (hi.trans_le hj'_spec.1) hqi_lt, hqi_lt⟩
              rcases (Nat.zero_le j').eq_or_lt with hj'0 | hj'_pos
              · -- `j' = 0`: `l ≤ p 0`
                have hp0_ge : l ≤ p 0 := hj'0 ▸ hj'_spec.2
                have hge_all : ∀ s ≤ k, l ≤ p s ∧ l ≤ q s := fun s hs => by
                  have hps : l ≤ p s := by
                    rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
                    · exact h0' ▸ hp0_ge
                    · exact hp0_ge.trans (hEpq.shape.left 0 s hpos hs).le
                  exact ⟨hps, hps.trans (hEpq.shape.le s hs)⟩
                let a' : ℕ → O := fun s => p s - l
                let b' : ℕ → O := fun s => q s - l
                have hsh' : Shape k a' b' :=
                  ⟨fun s t hst ht => by
                     rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).1,
                       Ordinal.add_sub_cancel_of_le (hge_all t ht).1]; exact hEpq.shape.left s t hst ht,
                   fun s t hst ht => by
                     rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).2,
                       Ordinal.add_sub_cancel_of_le (hge_all t ht).2]; exact hEpq.shape.right s t hst ht,
                   fun s hs => by
                     rw [← add_le_add_iff_left l, Ordinal.add_sub_cancel_of_le (hge_all s hs).1,
                       Ordinal.add_sub_cancel_of_le (hge_all s hs).2]; exact hEpq.shape.le s hs⟩
                have hE_l : E k (fun s => l + a' s) (fun s => l + b' s) :=
                  hEpq.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).1).symm)
                    (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).2).symm)
                have hE_eps := (ihA (q k - l) hqk_sub_lt hqk_sub_pos k a' b' hsh' rfl).mp hE_l
                have hE_sh := (hshWN k (fun s => eps0 + a' s) (fun s => eps0 + b' s)).mpr hE_eps
                exact hE_sh.congr
                  (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_all s hs).1, a'])
                  (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_all s hs).2, b'])
              · rcases hj'_spec.1.eq_or_lt with hj'_eq | hj'_lt
                · -- `0 < j' = k`: `q (k - 1) < l ≤ p k`.
                  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
                  have hR_base : Reach (base + eps0) (base + (eps0 + (q (k' + 1) - l))) := by
                    have hR := Reach.lower reach_eps0_to_eps0_mul_omega_add_two le_self_add
                      (eps0_add_le_eps0_mul_omega_add_two (hqk_sub_lt.le.trans hc_le))
                    exact (hshWN 0 (fun _ => eps0) (fun _ => eps0 + (q (k' + 1) - l))).mpr hR
                  have hqk'_lt_l : q k' < l := (hj'_min k' (by omega)).2
                  have hfqk' : (f ∘ q) k' = q k' := by simp [Function.comp, f, hqk'_lt_l]
                  have hfp_top : (f ∘ p) (k' + 1) = base + (eps0 + (p (k' + 1) - l)) := by
                    simp [Function.comp, f, not_lt_of_ge hpk_ge]
                  have hfq_top : (f ∘ q) (k' + 1) = base + (eps0 + (q (k' + 1) - l)) := by
                    simp [Function.comp, f, not_lt_of_ge hqk_gt.le]
                  exact E_of_reach_between hsh_f
                    (fun i hi => by simp [Function.comp, (hj'_min i (by omega)).1])
                    (by
                      rw [hfqk']
                      exact (hN (q k') (Finset.mem_filter.mpr ⟨(inF k' (Nat.le_succ k')).2, hqk'_lt_l⟩)).trans
                        (hDN_lt_base.trans_le le_self_add))
                    (by rw [hfp_top]; exact add_le_add_right le_self_add base)
                    (hfq_top ▸ hR_base)
                · -- `0 < j' < k`: use `ihB`!
                  have hE_eps := ihB (q k - l) hqk_sub_lt hqk_sub_pos k j' p q hEpq.shape
                    hj'_pos hj'_lt hj'_min hj'_spec.2 (Ordinal.add_sub_cancel_of_le hqk_gt.le).symm hEpq
                  have hE_sh := (hshWN (k - j')
                    (fun s => eps0 + (p (j' + s) - l))
                    (fun s => eps0 + (q (j' + s) - l))).mpr hE_eps
                  refine E_params_prefix j' k (f ∘ p) (f ∘ q) hsh_f hj'_lt.le
                    (fun i hi => by simp [Function.comp, (hj'_min i hi).1]) ?_
                  have hge_tail : ∀ s ≤ k - j', l ≤ p (j' + s) ∧ l ≤ q (j' + s) := fun s hs => by
                    have hps : l ≤ p (j' + s) := by
                      rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
                      · simpa [← h0'] using hj'_spec.2
                      · exact hj'_spec.2.trans (hEpq.shape.left j' (j' + s) (by omega) (by omega)).le
                    exact ⟨hps, hps.trans (hEpq.shape.le (j' + s) (by omega))⟩
                  exact hE_sh.congr
                    (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_tail s hs).1])
                    (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_tail s hs).2])
        · -- `0 < a 0 ∨ (0 < m ∧ a 0 = 0 ∧ b 0 = 0)`
          have hcase : 0 < a 0 ∨ (0 < m ∧ a 0 = 0 ∧ b 0 = 0) := by
            rcases (zero_le : (0 : O) ≤ a 0).eq_or_lt with ha0 | ha0_pos
            · right
              have hm_pos : 0 < m := by
                by_contra h
                exact h0 ⟨by omega, ha0.symm⟩
              have hb0_eq : b 0 = 0 := by
                by_contra hne
                have hb0_pos : 0 < b 0 := (zero_le : (0 : O) ≤ b 0).lt_of_ne' hne
                have hmove : eps0 + a 0 < eps0 + b 0 := by
                  rw [← ha0, add_zero]; simpa using add_lt_add_right hb0_pos eps0
                have hprop := eps0_mul_omega_lt_y_of_proper_move hE hm_pos hmove
                have hbm_le : eps0 + b m ≤ eps0 * ω + 2 := eps0_add_le_eps0_mul_omega_add_two (hbm ▸ hc_le)
                have hbm_eq : eps0 + b m = eps0 * ω + 2 := le_antisymm hbm_le hprop.2
                have hb0_le1 : eps0 + b 0 ≤ eps0 * ω + 1 :=
                  Order.le_of_lt_add_one (add_two_eq _ ▸ (hbm_eq ▸ hE.shape.right 0 m hm_pos le_rfl))
                have hb0_eq1 : eps0 + b 0 = eps0 * ω + 1 :=
                  le_antisymm hb0_le1 (Order.add_one_le_of_lt hprop.1)
                have hm1 : m = 1 := by
                  by_contra hne1
                  have h1m : 1 < m := by omega
                  have h1_gt : eps0 * ω + 1 < eps0 + b 1 := hb0_eq1 ▸ hE.shape.right 0 1 (by omega) h1m.le
                  have h1_lt : eps0 + b 1 < eps0 * ω + 2 := hbm_eq ▸ hE.shape.right 1 m h1m le_rfl
                  exact (Order.add_one_le_of_lt h1_gt).not_gt (add_two_eq _ ▸ h1_lt)
                subst hm1
                have ha0_lt_om : eps0 + a 0 < eps0 * ω := by
                  rw [← ha0, add_zero]; simpa using eps0_mul_nat_lt_eps0_mul_omega 1
                exact JointPinsLowerCutAlgebra.not_E_moving_below_eps0_mul_omega hE hb0_eq1 hbm_eq ha0_lt_om
              exact ⟨hm_pos, ha0.symm, hb0_eq⟩
            · exact Or.inl ha0_pos
          refine unfold_E.mpr ⟨hsh_add hsh, fun F hlow => ?_⟩
          classical
          let F_dn : Finset O :=
            insert eps0 ((F.filter (l < ·)).image (fun z => eps0 + (z - l)))
          have heps0_mem : eps0 ∈ F_dn := Finset.mem_insert_self _ _
          have h_sub : ∀ z ∈ F, l < z → eps0 + (z - l) ∈ F_dn := fun z hz hzl =>
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzl⟩, rfl⟩)
          have hlow_dn : ∀ z ∈ F_dn, z < eps0 + b m := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz
            · simpa using add_lt_add_right (hbm ▸ hc_pos) eps0
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
              obtain ⟨hwF, hwl⟩ := Finset.mem_filter.mp hw
              have hlt : w - l < b m := by
                rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hwl.le]; exact hlow w hwF
              exact add_lt_add_right hlt eps0
          obtain ⟨h, rh⟩ := hE.respond F_dn hlow_dn
          have hheps0 : h eps0 = eps0 := by
            rcases hcase with ha0_pos | ⟨_, ha0, hb0⟩
            · exact rh.fix eps0 heps0_mem (by simpa using add_lt_add_right ha0_pos eps0)
            · have hpin := rh.pin 0 (Nat.zero_le m) (by simpa [hb0] using heps0_mem)
              simpa [ha0, hb0] using hpin
          let f : O → O := fun z => if z < l then z else l + (h (eps0 + (z - l)) - eps0)
          have hf_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → f z < f w := fun z hz w hw hzw => by
            dsimp only [f]
            by_cases hzl : z < l
            · rw [if_pos hzl]
              by_cases hwl : w < l
              · rw [if_pos hwl]; exact hzw
              · rw [if_neg hwl]; exact hzl.trans_le le_self_add
            · have hge_z := not_lt.mp hzl
              have hge_w := hge_z.trans hzw.le
              rw [if_neg hzl, if_neg (not_lt_of_ge hge_w)]
              have hsub_lt : z - l < w - l := by
                rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hge_z,
                  Ordinal.add_sub_cancel_of_le hge_w]; exact hzw
              have hz_mem : eps0 + (z - l) ∈ F_dn := by
                rcases hge_z.eq_or_lt with rfl | hgt
                · simpa using heps0_mem
                · exact h_sub z hz hgt
              have hw_mem : eps0 + (w - l) ∈ F_dn :=
                h_sub w hw (hge_z.trans_lt hzw)
              have hhlt := rh.mono _ hz_mem _ hw_mem (add_lt_add_right hsub_lt eps0)
              have hge_hz : eps0 ≤ h (eps0 + (z - l)) := by
                rcases hge_z.eq_or_lt with rfl | hgt
                · simp [hheps0]
                · exact (hheps0 ▸ rh.mono eps0 heps0_mem _ hz_mem
                    (by simpa using add_lt_add_right (ord_sub_pos hgt) eps0)).le
              have hsub2 : h (eps0 + (z - l)) - eps0 < h (eps0 + (w - l)) - eps0 := by
                rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hge_hz,
                  Ordinal.add_sub_cancel_of_le (hge_hz.trans hhlt.le)]; exact hhlt
              exact add_lt_add_right hsub2 l
          refine ⟨f, hf_mono, ?_, ?_, ?_, ?_⟩
          · -- `f.fix`
            intro z hz hzlt
            dsimp only [f]
            split_ifs with hzl
            · rfl
            · have hge := not_lt.mp hzl
              have hsub_lt : z - l < a 0 := by
                rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hge]; exact hzlt
              have hz_mem : eps0 + (z - l) ∈ F_dn := by
                rcases hge.eq_or_lt with rfl | hgt
                · simpa using heps0_mem
                · exact h_sub z hz hgt
              have hfix := rh.fix _ hz_mem (add_lt_add_right hsub_lt eps0)
              rw [hfix, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel_of_le hge]
          · -- `f.pin`
            intro s hs hmem
            dsimp only [f]
            have hge : l ≤ l + b s := le_self_add
            rw [if_neg (not_lt_of_ge hge), Ordinal.add_sub_cancel]
            have hm_dn : eps0 + b s ∈ F_dn := by
              rcases (zero_le : (0 : O) ≤ b s).eq_or_lt with hbs | hbs_pos
              · simpa [← hbs] using heps0_mem
              · simpa [Ordinal.add_sub_cancel] using
                  h_sub _ hmem (by simpa using add_lt_add_right hbs_pos l)
            rw [rh.pin s hs hm_dn, Ordinal.add_sub_cancel]
          · -- `f.bound`
            intro z hz
            dsimp only [f]
            split_ifs with hzl
            · exact hzl.trans_le le_self_add
            · have hge := not_lt.mp hzl
              have hz_mem : eps0 + (z - l) ∈ F_dn := by
                rcases hge.eq_or_lt with rfl | hgt
                · simpa using heps0_mem
                · exact h_sub z hz hgt
              have hhb := rh.bound _ hz_mem
              have hge_hz : eps0 ≤ h (eps0 + (z - l)) := by
                rcases hge.eq_or_lt with rfl | hgt
                · simp [hheps0]
                · exact (hheps0 ▸ rh.mono eps0 heps0_mem _ hz_mem
                    (by simpa using add_lt_add_right (ord_sub_pos hgt) eps0)).le
              have hsub_lt : h (eps0 + (z - l)) - eps0 < a m := by
                rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hge_hz]; exact hhb
              exact add_lt_add_right hsub_lt l
          · -- `f.keep`
            intro k p q hEpq inF
            have hsh_f : Shape k (f ∘ p) (f ∘ q) := shape_map hf_mono hEpq.shape inF
            rcases lt_trichotomy (q k) l with hqk_lt | hqk_eq | hqk_gt
            · have hlt_all : ∀ i ≤ k, p i < l ∧ q i < l := fun i hi => by
                have hqi : q i < l := by
                  rcases hi.eq_or_lt with rfl | hlt
                  · exact hqk_lt
                  · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
                exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
              exact hEpq.congr (fun i hi => (if_pos (hlt_all i hi).1).symm)
                (fun i hi => (if_pos (hlt_all i hi).2).symm)
            · have heq := row_eq_at_limit_of_walls walls_cofinal_l hEpq hqk_eq
              exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => congrArg f (heq i hi))
            · have ⟨hpk_ge, hfix_lt⟩ := hbelow_l hEpq hqk_gt
              have hqk_sub_pos : 0 < q k - l := ord_sub_pos hqk_gt
              have hqk_sub_lt : q k - l < c := by
                rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hqk_gt.le]
                exact hbm ▸ hlow (q k) (inF k le_rfl).2
              have hfqk_gt : l < f (q k) := by
                dsimp only [f]; rw [if_neg (not_lt_of_ge hqk_gt.le)]
                have hhgt : eps0 < h (eps0 + (q k - l)) :=
                  hheps0.ge.trans_lt (rh.mono eps0 heps0_mem _ (h_sub (q k) (inF k le_rfl).2 hqk_gt)
                    (by simpa using add_lt_add_right hqk_sub_pos eps0))
                simpa using add_lt_add_right (ord_sub_pos hhgt) l
              have hfqk_lt_c : f (q k) - l < c := by
                dsimp only [f]; rw [if_neg (not_lt_of_ge hqk_gt.le), Ordinal.add_sub_cancel]
                have hhb := rh.bound _ (h_sub (q k) (inF k le_rfl).2 hqk_gt)
                have hge_hq : eps0 ≤ h (eps0 + (q k - l)) :=
                  hheps0.ge.trans (rh.mono eps0 heps0_mem _ (h_sub (q k) (inF k le_rfl).2 hqk_gt)
                    (by simpa using add_lt_add_right hqk_sub_pos eps0)).le
                rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hge_hq]
                exact hhb.trans_le (add_le_add_right (hbm ▸ hsh.le m le_rfl) eps0)
              have hex : ∃ j', j' ≤ k ∧ l ≤ p j' := ⟨k, le_rfl, hpk_ge⟩
              set j' := Nat.find hex
              have hj'_spec : j' ≤ k ∧ l ≤ p j' := Nat.find_spec hex
              have hj'_min : ∀ i < j', p i = q i ∧ q i < l := fun i hi => by
                have hpi_lt : p i < l := by
                  by_contra! hge
                  exact Nat.find_min hex hi ⟨hi.le.trans hj'_spec.1, hge⟩
                have hqi_lt : q i < l := by
                  by_contra! hge
                  obtain ⟨w, pw, wl, W⟩ := walls_cofinal_l (p i) hpi_lt
                  exact (hpi_lt.trans_le hge).ne ((W.split hEpq (wl.trans hqk_gt)).2 i (hi.le.trans hj'_spec.1) pw)
                exact ⟨hfix_lt i (hi.trans_le hj'_spec.1) hqi_lt, hqi_lt⟩
              rcases (Nat.zero_le j').eq_or_lt with hj'0 | hj'_pos
              · -- `j' = 0`: `l ≤ p 0`
                have hp0_ge : l ≤ p 0 := hj'0 ▸ hj'_spec.2
                have hge_all : ∀ s ≤ k, l ≤ p s ∧ l ≤ q s := fun s hs => by
                  have hps : l ≤ p s := by
                    rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
                    · exact h0' ▸ hp0_ge
                    · exact hp0_ge.trans (hEpq.shape.left 0 s hpos hs).le
                  exact ⟨hps, hps.trans (hEpq.shape.le s hs)⟩
                let a' : ℕ → O := fun s => p s - l
                let b' : ℕ → O := fun s => q s - l
                have hsh' : Shape k a' b' :=
                  ⟨fun s t hst ht => by
                     rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).1,
                       Ordinal.add_sub_cancel_of_le (hge_all t ht).1]; exact hEpq.shape.left s t hst ht,
                   fun s t hst ht => by
                     rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).2,
                       Ordinal.add_sub_cancel_of_le (hge_all t ht).2]; exact hEpq.shape.right s t hst ht,
                   fun s hs => by
                     rw [← add_le_add_iff_left l, Ordinal.add_sub_cancel_of_le (hge_all s hs).1,
                       Ordinal.add_sub_cancel_of_le (hge_all s hs).2]; exact hEpq.shape.le s hs⟩
                have hE_l : E k (fun s => l + a' s) (fun s => l + b' s) :=
                  hEpq.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).1).symm)
                    (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).2).symm)
                have hE_eps := (ihA (q k - l) hqk_sub_lt hqk_sub_pos k a' b' hsh' rfl).mp hE_l
                have hE_h := rh.keep k (fun s => eps0 + a' s) (fun s => eps0 + b' s) hE_eps (fun s hs => by
                  refine ⟨?_, ?_⟩
                  · rcases (hge_all s hs).1.eq_or_lt with heq | hgt
                    · simpa [a', ← heq] using heps0_mem
                    · exact h_sub (p s) (inF s hs).1 hgt
                  · rcases (hge_all s hs).2.eq_or_lt with heq | hgt
                    · simpa [b', ← heq] using heps0_mem
                    · exact h_sub (q s) (inF s hs).2 hgt)
                have hh_ge : ∀ s ≤ k, eps0 ≤ h (eps0 + a' s) ∧ eps0 ≤ h (eps0 + b' s) := fun s hs => by
                  have h1 : eps0 ≤ h (eps0 + a' s) := by
                    rcases (hge_all s hs).1.eq_or_lt with heq | hgt
                    · simp [a', ← heq, hheps0]
                    · exact (hheps0 ▸ rh.mono eps0 heps0_mem _ (h_sub (p s) (inF s hs).1 hgt)
                        (by simpa using add_lt_add_right (ord_sub_pos hgt) eps0)).le
                  exact ⟨h1, h1.trans (hE_h.shape.le s hs)⟩
                let a'' : ℕ → O := fun s => h (eps0 + a' s) - eps0
                let b'' : ℕ → O := fun s => h (eps0 + b' s) - eps0
                have hsh'' : Shape k a'' b'' :=
                  ⟨fun s t hst ht => by
                     rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le (hh_ge s (hst.le.trans ht)).1,
                       Ordinal.add_sub_cancel_of_le (hh_ge t ht).1]; exact hE_h.shape.left s t hst ht,
                   fun s t hst ht => by
                     rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le (hh_ge s (hst.le.trans ht)).2,
                       Ordinal.add_sub_cancel_of_le (hh_ge t ht).2]; exact hE_h.shape.right s t hst ht,
                   fun s hs => by
                     rw [← add_le_add_iff_left eps0, Ordinal.add_sub_cancel_of_le (hh_ge s hs).1,
                       Ordinal.add_sub_cancel_of_le (hh_ge s hs).2]; exact hE_h.shape.le s hs⟩
                have hb''_eq : b'' k = f (q k) - l := by
                  simp [b'', b', f, not_lt_of_ge hqk_gt.le]
                have hE_eps2 : E k (fun s => eps0 + a'' s) (fun s => eps0 + b'' s) :=
                  hE_h.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hh_ge s hs).1).symm)
                    (fun s hs => (Ordinal.add_sub_cancel_of_le (hh_ge s hs).2).symm)
                have hE_l2 := (ihA (f (q k) - l) hfqk_lt_c (ord_sub_pos hfqk_gt) k a'' b'' hsh'' hb''_eq).mpr hE_eps2
                exact hE_l2.congr
                  (fun s hs => by simp [Function.comp, f, not_lt_of_ge (hge_all s hs).1, a'', a'])
                  (fun s hs => by simp [Function.comp, f, not_lt_of_ge (hge_all s hs).2, b'', b'])
              · rcases hj'_spec.1.eq_or_lt with hj'_eq | hj'_lt
                · -- `0 < j' = k`: `q (k - 1) < l ≤ p k`.
                  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
                  have hR_l : Reach l (f (q (k' + 1))) := by
                    have hR := hreach_l_lt (f (q (k' + 1)) - l) hfqk_lt_c (ord_sub_pos hfqk_gt)
                    rwa [Ordinal.add_sub_cancel_of_le hfqk_gt.le] at hR
                  have hqk'_lt_l : q k' < l := (hj'_min k' (by omega)).2
                  exact E_of_reach_between hsh_f
                    (fun i hi => by simp [Function.comp, (hj'_min i (by omega)).1])
                    (by simp [Function.comp, f, hqk'_lt_l])
                    (by simp [Function.comp, f, not_lt_of_ge hpk_ge])
                    hR_l
                · -- `0 < j' < k`: use `ihB`!
                  have hE_eps := ihB (q k - l) hqk_sub_lt hqk_sub_pos k j' p q hEpq.shape
                    hj'_pos hj'_lt hj'_min hj'_spec.2 (Ordinal.add_sub_cancel_of_le hqk_gt.le).symm hEpq
                  have hge_tail : ∀ s ≤ k - j', l ≤ p (j' + s) ∧ l ≤ q (j' + s) := fun s hs => by
                    have hps : l ≤ p (j' + s) := by
                      rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
                      · simpa [← h0'] using hj'_spec.2
                      · exact hj'_spec.2.trans (hEpq.shape.left j' (j' + s) (by omega) (by omega)).le
                    exact ⟨hps, hps.trans (hEpq.shape.le (j' + s) (by omega))⟩
                  have hE_h := rh.keep (k - j')
                    (fun s => eps0 + (p (j' + s) - l))
                    (fun s => eps0 + (q (j' + s) - l)) hE_eps (fun s hs => by
                      refine ⟨?_, ?_⟩
                      · rcases (hge_tail s hs).1.eq_or_lt with heq | hgt
                        · simpa [← heq] using heps0_mem
                        · exact h_sub (p (j' + s)) (inF (j' + s) (by omega)).1 hgt
                      · rcases (hge_tail s hs).2.eq_or_lt with heq | hgt
                        · simpa [← heq] using heps0_mem
                        · exact h_sub (q (j' + s)) (inF (j' + s) (by omega)).2 hgt)
                  have hh_ge : ∀ s ≤ k - j',
                      eps0 ≤ h (eps0 + (p (j' + s) - l)) ∧ eps0 ≤ h (eps0 + (q (j' + s) - l)) := fun s hs => by
                    have h1 : eps0 ≤ h (eps0 + (p (j' + s) - l)) := by
                      rcases (hge_tail s hs).1.eq_or_lt with heq | hgt
                      · simp [← heq, hheps0]
                      · exact (hheps0 ▸ rh.mono eps0 heps0_mem _ (h_sub (p (j' + s)) (inF (j' + s) (by omega)).1 hgt)
                          (by simpa using add_lt_add_right (ord_sub_pos hgt) eps0)).le
                    exact ⟨h1, h1.trans (hE_h.shape.le s hs)⟩
                  let a'' : ℕ → O := fun s => h (eps0 + (p (j' + s) - l)) - eps0
                  let b'' : ℕ → O := fun s => h (eps0 + (q (j' + s) - l)) - eps0
                  have hsh'' : Shape (k - j') a'' b'' :=
                    ⟨fun s t hst ht => by
                       rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le (hh_ge s (hst.le.trans ht)).1,
                         Ordinal.add_sub_cancel_of_le (hh_ge t ht).1]; exact hE_h.shape.left s t hst ht,
                     fun s t hst ht => by
                       rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le (hh_ge s (hst.le.trans ht)).2,
                         Ordinal.add_sub_cancel_of_le (hh_ge t ht).2]; exact hE_h.shape.right s t hst ht,
                     fun s hs => by
                       rw [← add_le_add_iff_left eps0, Ordinal.add_sub_cancel_of_le (hh_ge s hs).1,
                         Ordinal.add_sub_cancel_of_le (hh_ge s hs).2]; exact hE_h.shape.le s hs⟩
                  have hb''_eq : b'' (k - j') = f (q k) - l := by
                    dsimp only [b'']; rw [show j' + (k - j') = k by omega]
                    simp [f, not_lt_of_ge hqk_gt.le]
                  have hE_eps2 : E (k - j') (fun s => eps0 + a'' s) (fun s => eps0 + b'' s) :=
                    hE_h.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hh_ge s hs).1).symm)
                      (fun s hs => (Ordinal.add_sub_cancel_of_le (hh_ge s hs).2).symm)
                  have hE_l2 := (ihA (f (q k) - l) hfqk_lt_c (ord_sub_pos hfqk_gt) (k - j') a'' b'' hsh'' hb''_eq).mpr hE_eps2
                  refine E_params_prefix j' k (f ∘ p) (f ∘ q) hsh_f hj'_lt.le
                    (fun i hi => by simp [Function.comp, (hj'_min i hi).1]) ?_
                  exact hE_l2.congr
                    (fun s hs => by simp [Function.comp, f, not_lt_of_ge (hge_tail s hs).1, a''])
                    (fun s hs => by simp [Function.comp, f, not_lt_of_ge (hge_tail s hs).2, b''])
    · -- PART B: Pin-dropping at `c` (`0 < j < n`).
      intro n j u v hsh hj_pos hj_lt hfix huj hvn hE
      set m := n - j with hm_def
      have hm_pos : 0 < m := by omega
      have hge_tail : ∀ s ≤ m, l ≤ u (j + s) ∧ l ≤ v (j + s) := fun s hs => by
        have hus : l ≤ u (j + s) := by
          rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
          · simpa [← h0'] using huj
          · exact huj.trans (hsh.left j (j + s) (by omega) (by omega)).le
        exact ⟨hus, hus.trans (hsh.le (j + s) (by omega))⟩
      let a : ℕ → O := fun s => u (j + s) - l
      let b : ℕ → O := fun s => v (j + s) - l
      have hbm : b m = c := by
        dsimp only [b]; rw [show j + m = n by omega, hvn, Ordinal.add_sub_cancel]
      have hsh_ab : Shape m a b :=
        ⟨fun s t hst ht => by
           rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).1,
             Ordinal.add_sub_cancel_of_le (hge_tail t ht).1]; exact hsh.left (j + s) (j + t) (by omega) (by omega),
         fun s t hst ht => by
           rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le (hge_tail s (hst.le.trans ht)).2,
             Ordinal.add_sub_cancel_of_le (hge_tail t ht).2]; exact hsh.right (j + s) (j + t) (by omega) (by omega),
         fun s hs => by
           rw [← add_le_add_iff_left l, Ordinal.add_sub_cancel_of_le (hge_tail s hs).1,
             Ordinal.add_sub_cancel_of_le (hge_tail s hs).2]; exact hsh.le (j + s) (by omega)⟩
      -- First prove `E (m + 1) (cons 0 (eps0 + a)) (cons 0 (eps0 + b))`.
      have hsh_cons : Shape (m + 1) (cons 0 (fun s => eps0 + a s)) (cons 0 (fun s => eps0 + b s)) :=
        ⟨fun s t hst ht => by
           cases s with
           | zero =>
             cases t with
             | zero => omega
             | succ t' => simpa [cons] using eps0_pos.trans_le le_self_add
           | succ s' =>
             cases t with
             | zero => omega
             | succ t' => simpa [cons] using add_lt_add_right (hsh_ab.left s' t' (by omega) (by omega)) eps0,
         fun s t hst ht => by
           cases s with
           | zero =>
             cases t with
             | zero => omega
             | succ t' => simpa [cons] using eps0_pos.trans_le le_self_add
           | succ s' =>
             cases t with
             | zero => omega
             | succ t' => simpa [cons] using add_lt_add_right (hsh_ab.right s' t' (by omega) (by omega)) eps0,
         fun s hs => by
           cases s with
           | zero => simp [cons]
           | succ s' => simpa [cons] using add_le_add_right (hsh_ab.le s' (by omega)) eps0⟩
      have hE_cons : E (m + 1) (cons 0 (fun s => eps0 + a s)) (cons 0 (fun s => eps0 + b s)) := by
        refine unfold_E.mpr ⟨hsh_cons, fun F hlow => ?_⟩
        classical
        let F_lift : Finset O :=
          insert l (insert (v j) ((F.filter (eps0 < ·)).image (fun z => l + (z - eps0))))
        have hl_mem : l ∈ F_lift := Finset.mem_insert_self _ _
        have hvj_mem : v j ∈ F_lift := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have h_sub : ∀ z ∈ F, eps0 < z → l + (z - eps0) ∈ F_lift := fun z hz hze =>
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hze⟩, rfl⟩))
        have hlow_lift : ∀ z ∈ F_lift, z < v n := fun z hz => by
          rw [hvn]
          rcases Finset.mem_insert.mp hz with rfl | hz
          · simpa using add_lt_add_right hc_pos l
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hvn ▸ hsh.right j n hj_lt le_rfl
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
              obtain ⟨hwF, hwe⟩ := Finset.mem_filter.mp hw
              have hlt : w - eps0 < c := by
                rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hwe.le]
                simpa [cons, hbm] using hlow w hwF
              exact add_lt_add_right hlt l
        obtain ⟨f, rf⟩ := hE.respond F_lift hlow_lift
        have hfvj : f (v j) = u j := rf.pin j hj_lt.le hvj_mem
        have hfl_ge : l ≤ f l := by
          rcases (hge_tail 0 (Nat.zero_le m)).2.eq_or_lt with hlvj | hlvj_lt
          · have hlvj' : l = v j := by simpa using hlvj
            have hfl_eq : f l = u j := by rw [hlvj', hfvj]
            rw [hfl_eq]; exact huj
          · have hlvj' : l < v j := by simpa using hlvj_lt
            have hsub_pos : 0 < v j - l := ord_sub_pos hlvj'
            have hsub_lt : v j - l < c := by
              rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hlvj'.le, ← hvn]
              exact hsh.right j n hj_lt le_rfl
            have hR_lvj : Reach l (v j) := by
              have hR := hreach_l_lt (v j - l) hsub_lt hsub_pos
              rwa [Ordinal.add_sub_cancel_of_le hlvj'.le] at hR
            have hR_f : Reach (f l) (u j) :=
              (rf.keep 0 (fun _ => l) (fun _ => v j) hR_lvj (fun _ _ => ⟨hl_mem, hvj_mem⟩)).congr
                (fun _ _ => rfl) (fun _ _ => hfvj)
            by_contra! hlt
            obtain ⟨w, flw, wl, W⟩ := walls_cofinal_l (f l) hlt
            exact hardWall_of_wall W (f l) flw (u j) (wl.trans_le huj) hR_f
        let h : O → O := fun z => if z ≤ eps0 then z else eps0 + (f (l + (z - eps0)) - l)
        have hf_bound_c : ∀ z ∈ F_lift, f z < l + c := fun z hz =>
          (rf.bound z hz).trans_le (hvn ▸ hsh.le n le_rfl)
        have hh_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → h z < h w := fun z hz w hw hzw => by
          dsimp only [h]
          by_cases hze : z ≤ eps0
          · rw [if_pos hze]
            by_cases hwe : w ≤ eps0
            · rw [if_pos hwe]; exact hzw
            · rw [if_neg hwe]
              have hw_gt := not_le.mp hwe
              have hflt : l < f (l + (w - eps0)) :=
                hfl_ge.trans_lt (rf.mono l hl_mem _ (h_sub w hw hw_gt)
                  (by simpa using add_lt_add_right (ord_sub_pos hw_gt) l))
              exact hze.trans_lt (by simpa using add_lt_add_right (ord_sub_pos hflt) eps0)
          · have hz_gt := not_le.mp hze
            have hw_gt := hz_gt.trans hzw
            rw [if_neg hze, if_neg (not_le_of_gt hw_gt)]
            have hsub_lt : z - eps0 < w - eps0 := by
              rw [← add_lt_add_iff_left eps0, Ordinal.add_sub_cancel_of_le hz_gt.le,
                Ordinal.add_sub_cancel_of_le hw_gt.le]; exact hzw
            have hflt := rf.mono _ (h_sub z hz hz_gt) _ (h_sub w hw hw_gt) (add_lt_add_right hsub_lt l)
            have hge_z : l ≤ f (l + (z - eps0)) :=
              hfl_ge.trans (rf.mono l hl_mem _ (h_sub z hz hz_gt)
                (by simpa using add_lt_add_right (ord_sub_pos hz_gt) l)).le
            have hsub2 : f (l + (z - eps0)) - l < f (l + (w - eps0)) - l := by
              rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hge_z,
                Ordinal.add_sub_cancel_of_le (hge_z.trans hflt.le)]; exact hflt
            exact add_lt_add_right hsub2 eps0
        refine ⟨h, hh_mono, ?_, ?_, ?_,
          keep_l_to_eps0 hc_le ihA (fun z hz => by simpa [cons, hbm] using hlow z hz)
            hl_mem h_sub hfl_ge rf.mono hf_bound_c rf.keep⟩
        · -- `h.fix`: vacuous since `cons 0 _ 0 = 0`!
          intro z _ hzlt
          exact absurd hzlt (not_lt_of_ge zero_le)
        · -- `h.pin`
          intro i hi hmem
          cases i with
          | zero => simp [cons, h, eps0_pos.le]
          | succ s =>
            have hsm : s ≤ m := by omega
            dsimp only [cons, h] at hmem ⊢
            rcases (zero_le : (0 : O) ≤ b s).eq_or_lt with hbs | hbs_pos
            · have has : a s = 0 := le_antisymm ((hsh_ab.le s hsm).trans hbs.symm.le) zero_le
              simp [← hbs, has]
            · have hgt : eps0 < eps0 + b s := by simpa using add_lt_add_right hbs_pos eps0
              rw [if_neg (not_le_of_gt hgt), Ordinal.add_sub_cancel]
              have hv_eq : l + b s = v (j + s) := Ordinal.add_sub_cancel_of_le (hge_tail s hsm).2
              have hu_eq : l + a s = u (j + s) := Ordinal.add_sub_cancel_of_le (hge_tail s hsm).1
              have hmem_lift : v (j + s) ∈ F_lift := by
                rw [← hv_eq]
                simpa [Ordinal.add_sub_cancel] using h_sub _ hmem hgt
              have hpin := rf.pin (j + s) (by omega) hmem_lift
              rw [hv_eq, hpin, ← hu_eq, Ordinal.add_sub_cancel]
        · -- `h.bound`
          intro z hz
          dsimp only [cons, h]
          split_ifs with hze
          · have ham_pos : 0 < a m := (zero_le : (0 : O) ≤ a 0).trans_lt (hsh_ab.left 0 m hm_pos le_rfl)
            exact hze.trans_lt (by simpa using add_lt_add_right ham_pos eps0)
          · have hz_gt := not_le.mp hze
            have hfb := rf.bound _ (h_sub z hz hz_gt)
            have hge : l ≤ f (l + (z - eps0)) :=
              hfl_ge.trans (rf.mono l hl_mem _ (h_sub z hz hz_gt)
                (by simpa using add_lt_add_right (ord_sub_pos hz_gt) l)).le
            have hun_eq : l + a m = u n := by
              dsimp only [a]; rw [show j + m = n by omega]
              exact Ordinal.add_sub_cancel_of_le (by simpa [show j + m = n by omega] using (hge_tail m le_rfl).1)
            have hsub_lt : f (l + (z - eps0)) - l < a m := by
              rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hge, hun_eq]; exact hfb
            exact add_lt_add_right hsub_lt eps0
      -- Now drop the leading `0` using `E_drop_prefix_lt_eps0`!
      have hdrop := E_drop_prefix_lt_eps0 hE_cons (by omega : 1 < m + 1)
        (by simp [cons]) (by simpa [cons, hbm] using eps0_add_le_eps0_mul_omega_add_two hc_le)
      rw [Nat.add_sub_cancel] at hdrop
      exact hdrop.congr (fun s _ => by simp [cons, Nat.add_comm, a]) (fun s _ => by simp [cons, Nat.add_comm, b])

/-- Exact equivalence between `E` on `[l, l + ε₀ · ω + 2]` and `E` on `[ε₀, ε₀ · ω + 2]`. -/
theorem E_l_iff_eps0 {m : ℕ} {a b : ℕ → O} (hsh : Shape m a b)
    (hb_pos : 0 < b m) (hb_le : b m ≤ eps0 * ω + 2) :
    E m (fun s => l + a s) (fun s => l + b s) ↔
    E m (fun s => eps0 + a s) (fun s => eps0 + b s) :=
  (E_l_iff_eps0_joint (b m) hb_le hb_pos).1 m a b hsh rfl

/-- Pin-dropping for `E`-rows with roof in `(l, l + ε₀ · ω + 2]` and pins `< l`. -/
theorem E_l_drop_pin {n j : ℕ} {u v : ℕ → O} (hsh : Shape n u v) (hj_pos : 0 < j) (hj_lt : j < n)
    (hfix : ∀ i < j, u i = v i ∧ v i < l) (huj : l ≤ u j)
    (hvn_gt : l < v n) (hvn_le : v n ≤ l + (eps0 * ω + 2)) (hE : E n u v) :
    E (n - j) (fun s => eps0 + (u (j + s) - l)) (fun s => eps0 + (v (j + s) - l)) := by
  have hsub_pos : 0 < v n - l := ord_sub_pos hvn_gt
  have hsub_le : v n - l ≤ eps0 * ω + 2 := by
    rw [← add_le_add_iff_left l, Ordinal.add_sub_cancel_of_le hvn_gt.le]; exact hvn_le
  exact (E_l_iff_eps0_joint (v n - l) hsub_le hsub_pos).2 n j u v hsh hj_pos hj_lt hfix huj
    (Ordinal.add_sub_cancel_of_le hvn_gt.le).symm hE

end TransferAtL

/-! ### Section 3: `Reach l (l + D)`, `shiftRow_l`, and Next Guarded Point = `l + D` -/

section NextGuarded

/-- `l` reaches `l + D` (using `E_l_iff_eps0` and `E_l_drop_pin` on all rows with roof `< l + D`). -/
theorem reach_l_add_D : Reach l (l + D) := by
  classical
  have hsh : Shape 0 (fun _ => l) (fun _ => l + D) :=
    ⟨fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega, fun _ _ => le_self_add⟩
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  obtain ⟨N, hN⟩ := finset_lt_l_bound (F.filter (fun z => z < l))
    (fun z hz => (Finset.mem_filter.mp hz).2)
  set WN : O := D * (N : O) + (eps0 * ω + 2)
  have hW_WN : Wall WN := by simpa [WN, D_eq] using wall_mul N
  have hshWN : JointPinsCutClosureAlgebra.ShiftIsoE (WN + 1) := wall_shift hW_WN
  set base : O := WN + 1
  have hbase_eq : base = D * ((N + 1 : ℕ) : O) := by
    dsimp only [base, WN]; rw [D_mul_succ, add_assoc, D_eq]
  have hDN_lt_base : D * (N : O) < base := by
    rw [hbase_eq]; exact (Ordinal.isNormal_mul_right D_pos).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self N))
  let f : O → O := fun z => if z < l then z else base + (eps0 + (z - l))
  have hf_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → f z < f w := by
    intro z hz w hw hzw
    dsimp only [f]
    split_ifs with hzl hwl hwl
    · exact hzw
    · have h1 : z < D * (N : O) := hN z (Finset.mem_filter.mpr ⟨hz, hzl⟩)
      exact h1.trans (hDN_lt_base.trans_le le_self_add)
    · exact absurd (hzw.trans hwl) hzl
    · have hz_ge := not_lt.mp hzl
      have hw_ge := not_lt.mp hwl
      have hsub : z - l < w - l := by
        rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hz_ge,
          Ordinal.add_sub_cancel_of_le hw_ge]; exact hzw
      exact add_lt_add_right (add_lt_add_right hsub eps0) base
  have hbelow_l : ∀ {k : ℕ} {p q : ℕ → O}, E k p q → l < q k →
      l ≤ p k ∧ ∀ i ≤ k, p i < l → p i = q i := by
    intro k p q hEpq hqk_gt
    refine ⟨?_, fun i hi hpi => ?_⟩
    · by_contra! hlt
      obtain ⟨w, pw, wl, W⟩ := walls_cofinal_l (p k) hlt
      exact (W.split hEpq (wl.trans hqk_gt)).1.not_ge pw
    · obtain ⟨w, pw, wl, W⟩ := walls_cofinal_l (p i) hpi
      exact (W.split hEpq (wl.trans hqk_gt)).2 i hi pw
  refine ⟨f, hf_mono, ?_, ?_, ?_, ?_⟩
  · intro z _ hzlt; exact if_pos hzlt
  · intro i hi hmem
    obtain rfl := Nat.le_zero.mp hi
    exact absurd (hlow _ hmem) (lt_irrefl _)
  · intro z hz
    dsimp only [f]
    split_ifs with hzl
    · exact hzl
    · have hge := not_lt.mp hzl
      have hle_top : z - l ≤ eps0 * ω + 2 := by
        have hlt : z - l < D := by
          rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hge]; exact hlow z hz
        rw [D_eq] at hlt; exact Order.le_of_lt_add_one hlt
      have hlt_D : eps0 + (z - l) < D := eps0_add_lt_D hle_top
      calc base + (eps0 + (z - l)) < base + D := add_lt_add_right hlt_D base
        _ = D * ((N + 2 : ℕ) : O) := by rw [hbase_eq, ← D_mul_succ]
        _ < l := D_mul_nat_lt_l (N + 2)
  · intro k p q hEpq inF
    have hsh_f : Shape k (f ∘ p) (f ∘ q) := shape_map hf_mono hEpq.shape inF
    rcases lt_trichotomy (q k) l with hqk_lt | hqk_eq | hqk_gt
    · have hlt_all : ∀ i ≤ k, p i < l ∧ q i < l := fun i hi => by
        have hqi : q i < l := by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hqk_lt
          · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
        exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
      exact hEpq.congr (fun i hi => (if_pos (hlt_all i hi).1).symm)
        (fun i hi => (if_pos (hlt_all i hi).2).symm)
    · have heq := row_eq_at_limit_of_walls walls_cofinal_l hEpq hqk_eq
      exact (E.refl hsh_f.left).congr (fun _ _ => rfl) (fun i hi => congrArg f (heq i hi))
    · have ⟨hpk_ge, _⟩ := hbelow_l hEpq hqk_gt
      have hqk_sub_pos : 0 < q k - l := ord_sub_pos hqk_gt
      have hqk_le_top : q k ≤ l + (eps0 * ω + 2) := by
        have hlt : q k < l + (eps0 * ω + 2) + 1 := by
          rw [add_assoc, ← D_eq]; exact hlow (q k) (inF k le_rfl).2
        exact Order.le_of_lt_add_one hlt
      have hqk_sub_le : q k - l ≤ eps0 * ω + 2 := by
        rw [← add_le_add_iff_left l, Ordinal.add_sub_cancel_of_le hqk_gt.le]; exact hqk_le_top
      have hex : ∃ j', j' ≤ k ∧ l ≤ p j' := ⟨k, le_rfl, hpk_ge⟩
      set j' := Nat.find hex
      have hj'_spec : j' ≤ k ∧ l ≤ p j' := Nat.find_spec hex
      have hj'_min : ∀ i < j', p i = q i ∧ q i < l := fun i hi => by
        have hpi_lt : p i < l := by
          by_contra! hge
          exact Nat.find_min hex hi ⟨hi.le.trans hj'_spec.1, hge⟩
        have hqi_lt : q i < l := by
          by_contra! hge
          obtain ⟨w, pw, wl, W⟩ := walls_cofinal_l (p i) hpi_lt
          exact (hpi_lt.trans_le hge).ne ((W.split hEpq (wl.trans hqk_gt)).2 i (hi.le.trans hj'_spec.1) pw)
        obtain ⟨w, pw, wl, W⟩ := walls_cofinal_l (p i) hpi_lt
        exact ⟨(W.split hEpq (wl.trans hqk_gt)).2 i (hi.le.trans hj'_spec.1) pw, hqi_lt⟩
      rcases Nat.eq_zero_or_pos j' with hj'0 | hj'_pos
      · have hp0_ge : l ≤ p 0 := hj'0 ▸ hj'_spec.2
        have hge_all : ∀ s ≤ k, l ≤ p s ∧ l ≤ q s := fun s hs => by
          have hps : l ≤ p s := by
            rcases Nat.eq_zero_or_pos s with rfl | hpos
            · exact hp0_ge
            · exact hp0_ge.trans (hEpq.shape.left 0 s hpos hs).le
          exact ⟨hps, hps.trans (hEpq.shape.le s hs)⟩
        let a' : ℕ → O := fun s => p s - l
        let b' : ℕ → O := fun s => q s - l
        have hsh' : Shape k a' b' :=
          ⟨fun s t hst ht => by
             rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).1,
               Ordinal.add_sub_cancel_of_le (hge_all t ht).1]; exact hEpq.shape.left s t hst ht,
           fun s t hst ht => by
             rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le (hge_all s (hst.le.trans ht)).2,
               Ordinal.add_sub_cancel_of_le (hge_all t ht).2]; exact hEpq.shape.right s t hst ht,
           fun s hs => by
             rw [← add_le_add_iff_left l, Ordinal.add_sub_cancel_of_le (hge_all s hs).1,
               Ordinal.add_sub_cancel_of_le (hge_all s hs).2]; exact hEpq.shape.le s hs⟩
        have hE_l : E k (fun s => l + a' s) (fun s => l + b' s) :=
          hEpq.congr (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).1).symm)
            (fun s hs => (Ordinal.add_sub_cancel_of_le (hge_all s hs).2).symm)
        have hE_eps := (E_l_iff_eps0 hsh' hqk_sub_pos hqk_sub_le).mp hE_l
        have hE_sh := (hshWN k (fun s => eps0 + a' s) (fun s => eps0 + b' s)).mpr hE_eps
        exact hE_sh.congr
          (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_all s hs).1, a'])
          (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_all s hs).2, b'])
      · rcases hj'_spec.1.eq_or_lt with hj'_eq | hj'_lt
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have hR_base : Reach (base + eps0) (base + (eps0 + (q (k' + 1) - l))) := by
            have hR := Reach.lower reach_eps0_to_eps0_mul_omega_add_two le_self_add
              (eps0_add_le_eps0_mul_omega_add_two hqk_sub_le)
            exact (hshWN 0 (fun _ => eps0) (fun _ => eps0 + (q (k' + 1) - l))).mpr hR
          have hqk'_lt_l : q k' < l := (hj'_min k' (by omega)).2
          have hfqk' : (f ∘ q) k' = q k' := by simp [Function.comp, f, hqk'_lt_l]
          have hfp_top : (f ∘ p) (k' + 1) = base + (eps0 + (p (k' + 1) - l)) := by
            simp [Function.comp, f, not_lt_of_ge hpk_ge]
          have hfq_top : (f ∘ q) (k' + 1) = base + (eps0 + (q (k' + 1) - l)) := by
            simp [Function.comp, f, not_lt_of_ge hqk_gt.le]
          exact E_of_reach_between hsh_f
            (fun i hi => by simp [Function.comp, (hj'_min i (by omega)).1])
            (by
              rw [hfqk']
              exact (hN (q k') (Finset.mem_filter.mpr ⟨(inF k' (Nat.le_succ k')).2, hqk'_lt_l⟩)).trans
                (hDN_lt_base.trans_le le_self_add))
            (by rw [hfp_top]; exact add_le_add_right le_self_add base)
            (hfq_top ▸ hR_base)
        · have hE_eps := E_l_drop_pin hEpq.shape hj'_pos hj'_lt hj'_min hj'_spec.2
            hqk_gt hqk_le_top hEpq
          have hE_sh := (hshWN (k - j')
            (fun s => eps0 + (p (j' + s) - l))
            (fun s => eps0 + (q (j' + s) - l))).mpr hE_eps
          refine E_params_prefix j' k (f ∘ p) (f ∘ q) hsh_f hj'_lt.le
            (fun i hi => by simp [Function.comp, (hj'_min i hi).1]) ?_
          have hge_tail : ∀ s ≤ k - j', l ≤ p (j' + s) ∧ l ≤ q (j' + s) := fun s hs => by
            have hps : l ≤ p (j' + s) := by
              rcases (Nat.zero_le s).eq_or_lt with h0' | hpos
              · simpa [← h0'] using hj'_spec.2
              · exact hj'_spec.2.trans (hEpq.shape.left j' (j' + s) (by omega) (by omega)).le
            exact ⟨hps, hps.trans (hEpq.shape.le (j' + s) (by omega))⟩
          exact hE_sh.congr
            (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_tail s hs).1])
            (fun s hs => by simp [Function.comp, f, base, not_lt_of_ge (hge_tail s hs).2])

/-- The shifted shift-row `E 1 (l + ε₀ · ω, l + ε₀ · ω + 1) (l + ε₀ · ω + 1, l + ε₀ · ω + 2)`. -/
theorem shiftRow_l :
    E 1 (fun i => if i = 0 then l + eps0 * ω else l + (eps0 * ω + 1))
        (fun i => if i = 0 then l + (eps0 * ω + 1) else l + (eps0 * ω + 2)) := by
  let a : ℕ → O := fun i => if i = 0 then eps0 * ω else eps0 * ω + 1
  let b : ℕ → O := fun i => if i = 0 then eps0 * ω + 1 else eps0 * ω + 2
  have hsh : Shape 1 a b := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      simp [a]
    · intro i j hij hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      simp only [b, ↓reduceIte, one_ne_zero]; rw [add_two_eq]; exact lt_add_one _
    · intro i hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [a, b, (lt_add_one _).le]
      · simp only [a, b, one_ne_zero, ↓reduceIte]; rw [add_two_eq]; exact (lt_add_one _).le
  have hbm_pos : 0 < b 1 := by
    simp only [b, one_ne_zero, ↓reduceIte]
    exact eps0_mul_omega_pos.trans (by rw [add_two_eq]; exact (lt_add_one _).trans (lt_add_one _))
  have hE_eps : E 1 (fun s => eps0 + a s) (fun s => eps0 + b s) :=
    shiftRow_eps0_mul_omega.congr
      (fun i hi => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · simp [a, eps0_add_eps0_mul_omega]
        · simp [a, ← add_assoc, eps0_add_eps0_mul_omega])
      (fun i hi => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · simp [b, ← add_assoc, eps0_add_eps0_mul_omega]
        · simp [b, ← add_assoc, eps0_add_eps0_mul_omega])
  have hE_l := (E_l_iff_eps0 hsh hbm_pos (by simp [b])).mpr hE_eps
  exact hE_l.congr
    (fun i hi => by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [a])
    (fun i hi => by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [b])

/-- No point strictly between `l` and `l + D` (including `l`) is guarded. -/
theorem not_guard_between {t : O} (hl : l ≤ t) (ht : t < l + D) : ¬ Guard t t := by
  rintro ⟨V, tV, hV, gd⟩
  obtain ⟨f, rf⟩ := reach_l_add_D.respond V (fun z hz => (hV z hz).trans_lt ht)
  exact ((gd f (posMap_of_response rf)).trans_lt (rf.bound t tV)).not_ge hl

theorem not_hardWallE_between {t : O} (hl : l ≤ t) (ht : t < l + D) : ¬ HardWallE t :=
  fun hW => hW l hl (l + D) ht reach_l_add_D

theorem not_wall_between {t : O} (hl : l ≤ t) (ht : t < l + D) : ¬ Wall t :=
  fun hW => not_guard_between hl ht hW.top

/-- The 5-point set `{l, l + ε₀ · ω, l + ε₀ · ω + 1, l + ε₀ · ω + 2, l + D}` guards BOTH
`l + D` and `l`. -/
theorem guard_l_add_D_both :
    ∃ V : Finset O, l ∈ V ∧ l + D ∈ V ∧ (∀ z ∈ V, z ≤ l + D) ∧
      ∀ g, PosMap V g → l + D ≤ g (l + D) ∧ l ≤ g l := by
  classical
  let p0 : O := l
  let p1 : O := l + eps0 * ω
  let p2 : O := l + (eps0 * ω + 1)
  let p3 : O := l + (eps0 * ω + 2)
  let p4 : O := l + D
  let V : Finset O := {p0, p1, p2, p3, p4}
  have hp0 : p0 ∈ V := by simp [V]
  have hp1 : p1 ∈ V := by simp [V]
  have hp2 : p2 ∈ V := by simp [V]
  have hp3 : p3 ∈ V := by simp [V]
  have hp4 : p4 ∈ V := by simp [V]
  have h01 : p0 < p1 := by simpa [p0, p1] using add_lt_add_right eps0_mul_omega_pos l
  have h12 : p1 < p2 := add_lt_add_right (lt_add_one _) l
  have h23 : p2 < p3 := add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) l
  have h34 : p3 < p4 := add_lt_add_right (by rw [D_eq]; exact lt_add_one _) l
  have hV_le : ∀ z ∈ V, z ≤ l + D := by
    intro z hz
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact (h01.trans (h12.trans (h23.trans h34))).le
    · exact (h12.trans (h23.trans h34)).le
    · exact (h23.trans h34).le
    · exact h34.le
    · exact le_rfl
  refine ⟨V, hp0, hp4, hV_le, fun g hg => ?_⟩
  have hR : Reach (g p0) (g p4) :=
    hg.keep 0 (fun _ => p0) (fun _ => p4) reach_l_add_D (fun _ _ => ⟨hp0, hp4⟩)
  have hS : E 1 (fun i => if i = 0 then g p1 else g p2)
      (fun i => if i = 0 then g p2 else g p3) := by
    have h1 := hg.keep 1 (fun i => if i = 0 then p1 else p2) (fun i => if i = 0 then p2 else p3)
      shiftRow_l (fun i hi => by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact ⟨hp1, hp2⟩
        · exact ⟨hp2, hp3⟩)
    exact h1.congr
      (fun i hi => by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp)
      (fun i hi => by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp)
  have hg01 : g p0 < g p1 := hg.mono _ hp0 _ hp1 h01
  have hg12 : g p1 < g p2 := hg.mono _ hp1 _ hp2 h12
  have hg23 : g p2 < g p3 := hg.mono _ hp2 _ hp3 h23
  have hg34 : g p3 < g p4 := hg.mono _ hp3 _ hp4 h34
  have htop : l + D ≤ g p4 := by
    by_contra! hlt_top
    have hgp4_le : g p4 ≤ l + (eps0 * ω + 2) := by
      have : g p4 < l + (eps0 * ω + 2) + 1 := by rwa [add_assoc, ← D_eq]
      exact Order.le_of_lt_add_one this
    have hgp3_le : g p3 ≤ l + (eps0 * ω + 1) := by
      have : g p3 < l + (eps0 * ω + 1) + 1 := by
        rw [add_assoc, ← add_two_eq]; exact hg34.trans_le hgp4_le
      exact Order.le_of_lt_add_one this
    rcases lt_or_ge (g p3) l with hgp3_lt | hgp3_ge
    · -- `g p3 < l`: locate `g p3` in some block `[D · k, D · (k + 1))` and pin it to a wall `W_k`!
      have hex : ∃ k : ℕ, g p3 < D * ((k + 1 : ℕ) : O) := by
        obtain ⟨n, hn⟩ := lt_l_iff.mp hgp3_lt
        exact ⟨n, hn.trans ((Ordinal.isNormal_mul_right D_pos).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self n)))⟩
      set k := Nat.find hex
      have hk_lt : g p3 < D * ((k + 1 : ℕ) : O) := Nat.find_spec hex
      have hW_gp3 : Wall (g p3) := by
        cases hk : k with
        | zero =>
          have hgp3_le2 : g p3 ≤ eps0 * ω + 2 := by
            have : g p3 < (eps0 * ω + 2) + 1 := by simpa [hk, D_eq] using hk_lt
            exact Order.le_of_lt_add_one this
          have hgp3_ge2 : eps0 * ω + 2 ≤ g p3 :=
            (eps0_mul_omega_lt_y_of_proper_move hS (by omega : 0 < 1) (by simpa using hg12)).2
          have heq : g p3 = eps0 * ω + 2 := le_antisymm hgp3_le2 hgp3_ge2
          exact heq ▸ wall_eps0_mul_omega_add_two
        | succ k' =>
          have hgp3_ge_block : D * ((k' + 1 : ℕ) : O) ≤ g p3 :=
            not_lt.mp (Nat.find_min hex (show k' < Nat.find hex by omega))
          set Wk' : O := D * (k' : O) + (eps0 * ω + 2)
          have hWk' : Wall Wk' := by simpa [Wk', D_eq] using wall_mul k'
          have hbase_eq : Wk' + 1 = D * ((k' + 1 : ℕ) : O) := by
            dsimp only [Wk']; rw [D_mul_succ, add_assoc, D_eq]
          have hWk'_lt_gp3 : Wk' < g p3 := (lt_add_one Wk').trans_le (hbase_eq.symm ▸ hgp3_ge_block)
          have hWk'_lt_gp1 : Wk' < g p1 := by
            by_contra! hle
            have heq := (hWk'.split hS hWk'_lt_gp3).2 0 (Nat.zero_le 1) (by simpa using hle)
            simp only [↓reduceIte] at heq
            exact hg12.ne heq
          have hbase_le_gp1 : Wk' + 1 ≤ g p1 := Order.add_one_le_of_lt hWk'_lt_gp1
          have hbase_le_gp2 : Wk' + 1 ≤ g p2 := hbase_le_gp1.trans hg12.le
          have hbase_le_gp3 : Wk' + 1 ≤ g p3 := hbase_le_gp2.trans hg23.le
          have hshWk' := wall_shift hWk'
          have hS_dn : E 1 (fun i => if i = 0 then g p1 - (Wk' + 1) else g p2 - (Wk' + 1))
              (fun i => if i = 0 then g p2 - (Wk' + 1) else g p3 - (Wk' + 1)) := by
            refine (hshWk' 1 _ _).mp (hS.congr ?_ ?_)
            · intro i hi
              obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
              · simp [Ordinal.add_sub_cancel_of_le hbase_le_gp1]
              · simp [Ordinal.add_sub_cancel_of_le hbase_le_gp2]
            · intro i hi
              obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
              · simp [Ordinal.add_sub_cancel_of_le hbase_le_gp2]
              · simp [Ordinal.add_sub_cancel_of_le hbase_le_gp3]
          have hsub12 : g p1 - (Wk' + 1) < g p2 - (Wk' + 1) := by
            rw [← add_lt_add_iff_left (Wk' + 1), Ordinal.add_sub_cancel_of_le hbase_le_gp1,
              Ordinal.add_sub_cancel_of_le hbase_le_gp2]; exact hg12
          have hge2 : eps0 * ω + 2 ≤ g p3 - (Wk' + 1) :=
            (eps0_mul_omega_lt_y_of_proper_move hS_dn (by omega : 0 < 1) (by simpa using hsub12)).2
          have hgp3_ge_W : D * ((k' + 1 : ℕ) : O) + (eps0 * ω + 2) ≤ g p3 := by
            rw [← hbase_eq]
            calc Wk' + 1 + (eps0 * ω + 2) ≤ Wk' + 1 + (g p3 - (Wk' + 1)) := add_le_add_right hge2 _
              _ = g p3 := Ordinal.add_sub_cancel_of_le hbase_le_gp3
          have hgp3_le_W : g p3 ≤ D * ((k' + 1 : ℕ) : O) + (eps0 * ω + 2) := by
            have : g p3 < D * ((k' + 1 : ℕ) : O) + (eps0 * ω + 2) + 1 := by
              rw [add_assoc, ← D_eq, ← D_mul_succ]; exact hk ▸ hk_lt
            exact Order.le_of_lt_add_one this
          have heq : g p3 = D * ((k' + 1 : ℕ) : O) + (eps0 * ω + 2) :=
            le_antisymm hgp3_le_W hgp3_ge_W
          exact heq ▸ by simpa [D_eq] using wall_mul (k' + 1)
      exact hardWall_of_wall hW_gp3 (g p0) (hg01.trans (hg12.trans hg23)).le (g p4) hg34 hR
    · -- `l ≤ g p3 ≤ l + (ε₀ · ω + 1)`: transfer `hS` to `[ε₀, ε₀ · ω + 2]` via `E_l_iff_eps0`!
      have hgp1_ge : l ≤ g p1 := by
        by_contra! hlt
        obtain ⟨w, hw1, hwl, W⟩ := walls_cofinal_l (g p1) hlt
        have heq := (W.split hS (hwl.trans_le hgp3_ge)).2 0 (Nat.zero_le 1) (by simpa using hw1)
        simp only [↓reduceIte] at heq
        exact hg12.ne heq
      have hgp2_ge : l ≤ g p2 := hgp1_ge.trans hg12.le
      let a' : ℕ → O := fun i => if i = 0 then g p1 - l else g p2 - l
      let b' : ℕ → O := fun i => if i = 0 then g p2 - l else g p3 - l
      have hsub12 : g p1 - l < g p2 - l := by
        rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hgp1_ge,
          Ordinal.add_sub_cancel_of_le hgp2_ge]; exact hg12
      have hsub23 : g p2 - l < g p3 - l := by
        rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hgp2_ge,
          Ordinal.add_sub_cancel_of_le hgp3_ge]; exact hg23
      have hsh' : Shape 1 a' b' := by
        refine ⟨?_, ?_, ?_⟩
        · intro i j hij hj
          obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
          simpa [a'] using hsub12
        · intro i j hij hj
          obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
          simpa [b'] using hsub23
        · intro i hi
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · simpa [a', b'] using hsub12.le
          · simpa [a', b'] using hsub23.le
      have hb1_pos : 0 < b' 1 := by
        simp only [b', one_ne_zero, ↓reduceIte]
        exact (zero_le : (0 : O) ≤ g p1 - l).trans_lt (hsub12.trans hsub23)
      have hb1_le1 : b' 1 ≤ eps0 * ω + 1 := by
        simp only [b', one_ne_zero, ↓reduceIte]
        rw [← add_le_add_iff_left l, Ordinal.add_sub_cancel_of_le hgp3_ge]; exact hgp3_le
      have hb1_le2 : b' 1 ≤ eps0 * ω + 2 := hb1_le1.trans (by rw [add_two_eq]; exact (lt_add_one _).le)
      have hS_l : E 1 (fun s => l + a' s) (fun s => l + b' s) :=
        hS.congr
          (fun i hi => by
            obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
            · simp [a', Ordinal.add_sub_cancel_of_le hgp1_ge]
            · simp [a', Ordinal.add_sub_cancel_of_le hgp2_ge])
          (fun i hi => by
            obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
            · simp [b', Ordinal.add_sub_cancel_of_le hgp2_ge]
            · simp [b', Ordinal.add_sub_cancel_of_le hgp3_ge])
      have hS_eps := (E_l_iff_eps0 hsh' hb1_pos hb1_le2).mp hS_l
      have hmove : eps0 + a' 0 < eps0 + b' 0 := add_lt_add_right (by simpa [a', b'] using hsub12) eps0
      have hge2 : eps0 * ω + 2 ≤ eps0 + b' 1 :=
        (eps0_mul_omega_lt_y_of_proper_move hS_eps (by omega : 0 < 1) hmove).2
      have hle1 : eps0 + b' 1 ≤ eps0 * ω + 1 := by
        calc eps0 + b' 1 ≤ eps0 + (eps0 * ω + 1) := add_le_add_right hb1_le1 eps0
          _ = eps0 * ω + 1 := by rw [← add_assoc, eps0_add_eps0_mul_omega]
      exact (hge2.trans hle1).not_gt (by rw [add_two_eq]; exact lt_add_one _)
  refine ⟨htop, ?_⟩
  by_contra! hlt_l
  obtain ⟨w, hwl0, hwl, W⟩ := walls_cofinal_l (g p0) hlt_l
  exact hardWall_of_wall W (g p0) hwl0 (g p4)
    (hwl.trans ((lt_add_of_pos_right l D_pos).trans_le htop)) hR

/-- `l + D` is guarded. -/
theorem guard_l_add_D : Guard (l + D) (l + D) := by
  obtain ⟨V, _, hp4, hV_le, hgd⟩ := guard_l_add_D_both
  exact ⟨V, hp4, hV_le, fun g hg => (hgd g hg).1⟩

/-- `l` is guarded below `l + D` (by the same 5-point set). -/
theorem guard_l_add_D_l : Guard (l + D) l := by
  obtain ⟨V, hp0, _, hV_le, hgd⟩ := guard_l_add_D_both
  exact ⟨V, hp0, hV_le, fun g hg => (hgd g hg).2⟩

/-- **Answer to Question 2 of Row 26:** the next guarded point `t ≥ l` is `l + D = (ε₀ · ω + 3) · (ω + 1)`. -/
theorem next_guarded_eq_l_add_D : IsLeast {t : O | l ≤ t ∧ Guard t t} (l + D) :=
  ⟨⟨le_self_add, guard_l_add_D⟩, fun _ ⟨hlt, hgt⟩ =>
    not_lt.mp (fun hlt' => not_guard_between hlt hlt' hgt)⟩

end NextGuarded

/-! ### Section 4: `Wall (l + D)`, No-Move Theorem, and Structural Corollaries -/

section WallAtNextGuarded

private lemma pureR1_zero_right_eq {v : O} (h : R1Calculator.PureR1.R1 0 v) : v = 0 := by
  have h1 := (R1Calculator.PureR1.endpoint_semantic ⟨0, ONote.NF.zero⟩ v).mp
    (by simpa [NONote.repr] using h)
  have hep0 : (R1Calculator.endpointNF ⟨0, ONote.NF.zero⟩).repr = 0 := by
    simp [R1Calculator.endpointNF, R1Calculator.endpoint, NONote.repr]
  rw [hep0] at h1
  exact le_antisymm h1.2 zero_le

private noncomputable def mulL (j : ℕ) : O := l + (eps0 * (j : O) - eps0)

private lemma eps0_le_eps0_mul_nat {j : ℕ} (hj : 1 ≤ j) : eps0 ≤ eps0 * (j : O) := by
  simpa using mul_le_mul_right (Nat.cast_le.mpr hj) eps0

private lemma eps0_add_mulL_sub {j : ℕ} (hj : 1 ≤ j) : eps0 + (eps0 * (j : O) - eps0) = eps0 * (j : O) :=
  Ordinal.add_sub_cancel_of_le (eps0_le_eps0_mul_nat hj)

private lemma mulL_one : mulL 1 = l := by
  simp [mulL]

private lemma mulL_ge_l (j : ℕ) : l ≤ mulL j := le_self_add

private lemma mulL_add_eps0 {j : ℕ} (hj : 1 ≤ j) : mulL j + eps0 = mulL (j + 1) := by
  dsimp only [mulL]
  rw [add_assoc]
  congr 1
  apply (add_right_inj eps0).mp
  rw [← add_assoc, eps0_add_mulL_sub hj, eps0_add_mulL_sub (by omega : 1 ≤ j + 1)]
  push_cast; rw [mul_add, mul_one]

private lemma mulL_strictMono {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) : mulL j < mulL k := by
  dsimp only [mulL]
  apply add_lt_add_right
  rw [← add_lt_add_iff_left eps0, eps0_add_mulL_sub hj, eps0_add_mulL_sub (by omega : 1 ≤ k)]
  exact (Ordinal.isNormal_mul_right eps0_pos).strictMono (Nat.cast_lt.mpr hjk)

private lemma mulL_le_mulL {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : mulL j ≤ mulL k := by
  rcases hjk.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (mulL_strictMono hj hlt).le

private lemma mulL_add_lt_l_add_eps0_mul_omega {j : ℕ} (hj : 1 ≤ j) {r : O} (hr : r < eps0) :
    mulL j + r < l + eps0 * ω := by
  dsimp only [mulL]
  rw [add_assoc]
  apply add_lt_add_right
  rw [← add_lt_add_iff_left eps0, ← add_assoc, eps0_add_mulL_sub hj, eps0_add_eps0_mul_omega]
  exact eps0_mul_nat_add_lt_eps0_mul_omega j hr

private lemma eps0_add_sub_l_mulL_add {j : ℕ} (hj : 1 ≤ j) (r : O) :
    eps0 + (mulL j + r - l) = eps0 * (j : O) + r := by
  dsimp only [mulL]
  rw [add_assoc, Ordinal.add_sub_cancel, ← add_assoc, eps0_add_mulL_sub hj]

private lemma lt_l_add_eps0_mul_omega_decomp {z : O} (hl : l ≤ z) (hz : z < l + eps0 * ω) :
    ∃ q : ℕ, ∃ r : O, 1 ≤ q ∧ r < eps0 ∧ z = mulL q + r := by
  have hsub_lt : z - l < eps0 * ω := by
    rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hl]; exact hz
  have heps_lt : eps0 + (z - l) < eps0 * ω := by
    calc eps0 + (z - l) < eps0 + eps0 * ω := add_lt_add_right hsub_lt eps0
      _ = eps0 * ω := eps0_add_eps0_mul_omega
  obtain ⟨q, r, hr, heq⟩ := lt_eps0_mul_omega_iff.mp heps_lt
  have hq1 : 1 ≤ q := by
    by_contra! hq0
    have hqz : q = 0 := by omega
    rw [hqz] at heq
    simp only [Nat.cast_zero, mul_zero, zero_add] at heq
    exact (le_self_add.trans_eq heq).not_gt hr
  refine ⟨q, r, hq1, hr, ?_⟩
  have hsub_eq : z - l = (eps0 * (q : O) - eps0) + r := by
    apply (add_right_inj eps0).mp
    rw [heq, ← add_assoc, eps0_add_mulL_sub hq1]
  rw [← Ordinal.add_sub_cancel_of_le hl, hsub_eq, ← add_assoc]
  rfl

private lemma reach_mulL {j : ℕ} (hj : 1 ≤ j) {v : O} (hv_ge : mulL j ≤ v)
    (hv_le : v ≤ l + eps0 * ω) : Reach (mulL j) v := by
  rcases hv_ge.eq_or_lt with rfl | hlt
  · exact reach_refl _
  · have hv_gt_l : l < v := (mulL_ge_l j).trans_lt hlt
    have hv_sub_pos : 0 < v - l := ord_sub_pos hv_gt_l
    have hv_sub_le : v - l ≤ eps0 * ω := by
      rw [← add_le_add_iff_left l, Ordinal.add_sub_cancel_of_le hv_gt_l.le]; exact hv_le
    have hsh : Shape 0 (fun _ => eps0 * (j : O) - eps0) (fun _ => v - l) :=
      ⟨fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega, fun _ _ => by
        rw [← add_le_add_iff_left l, Ordinal.add_sub_cancel_of_le hv_gt_l.le]; exact hv_ge⟩
    have hE_eps : Reach (eps0 * (j : O)) (eps0 + (v - l)) := by
      rcases hv_le.eq_or_lt with rfl | hv_lt
      · rw [Ordinal.add_sub_cancel, eps0_add_eps0_mul_omega]
        exact reach_eps0_mul_omega hj
      · obtain ⟨qv, rv, hqv1, hrv, hv_eq⟩ := lt_l_add_eps0_mul_omega_decomp hv_gt_l.le hv_lt
        rw [hv_eq, eps0_add_sub_l_mulL_add hqv1]
        have hj_le_qv : j ≤ qv := by
          by_contra! hlt_qv
          have h1 : mulL qv + rv < mulL (qv + 1) := by
            rw [← mulL_add_eps0 hqv1]; exact add_lt_add_right hrv _
          have h2 : mulL (qv + 1) ≤ mulL j := mulL_le_mulL (by omega) hlt_qv
          exact (h1.trans_le h2).not_gt (hv_eq ▸ hlt)
        exact reach_eps0_mul_of_le hj hj_le_qv hrv
    have hE_l := (E_l_iff_eps0 hsh hv_sub_pos
      (hv_sub_le.trans (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le))).mpr
      (hE_eps.congr (fun _ _ => (eps0_add_mulL_sub hj).symm) (fun _ _ => rfl))
    exact hE_l.congr (fun _ _ => rfl) (fun _ _ => Ordinal.add_sub_cancel_of_le hv_gt_l.le)

private lemma push_multiples_at_l {F : Finset O} {f : O → O}
    (hf_mono : ∀ z ∈ F, ∀ w ∈ F, z < w → f z < f w)
    (hf_keep : ∀ a ∈ F, ∀ b ∈ F, Reach a b → Reach (f a) (f b))
    {q₁ : ℕ} (_hq1 : 1 ≤ q₁) {u_target v_target : O}
    (hv_mem : v_target ∈ F) (hv_le : v_target ≤ l + eps0 * ω)
    (huv : u_target < v_target) (hu_ge : mulL q₁ ≤ u_target)
    (hfu : f v_target = u_target) (hfl : l ≤ f l)
    (hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL j ∈ F) :
    ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL j ≤ f (mulL j) := by
  have hu_lt : u_target < l + eps0 * ω := huv.trans_le hv_le
  have hu_ge_l : l ≤ u_target := (mulL_ge_l q₁).trans hu_ge
  obtain ⟨qu, ru, hqu1, hru, hu_eq⟩ := lt_l_add_eps0_mul_omega_decomp hu_ge_l hu_lt
  have hq1_le_qu : q₁ ≤ qu := by
    by_contra! hlt_qu
    have h1 : mulL qu + ru < mulL (qu + 1) := by
      rw [← mulL_add_eps0 hqu1]; exact add_lt_add_right hru _
    have h2 : mulL (qu + 1) ≤ mulL q₁ := mulL_le_mulL (by omega) hlt_qu
    exact (h1.trans_le h2).not_ge (hu_eq ▸ hu_ge)
  intro j hj1 hjq
  induction j with
  | zero => omega
  | succ j ihj =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa [mulL_one] using hfl
    · have hprev : mulL j ≤ f (mulL j) := ihj hjpos (by omega)
      have hlt_step : f (mulL j) < f (mulL (j + 1)) :=
        hf_mono _ (hF_mul j hjpos (by omega)) _ (hF_mul (j + 1) (by omega) hjq)
          (mulL_strictMono hjpos (Nat.lt_succ_self j))
      by_contra! hlt_next
      have hge_j : mulL j < f (mulL (j + 1)) := hprev.trans_lt hlt_step
      set s : O := f (mulL (j + 1)) - mulL j
      have hs_eq : f (mulL (j + 1)) = mulL j + s := (Ordinal.add_sub_cancel_of_le hge_j.le).symm
      have hs_pos : 0 < s := ord_sub_pos hge_j
      have hs_lt : s < eps0 := by
        rw [← add_lt_add_iff_left (mulL j), ← hs_eq, mulL_add_eps0 hjpos]; exact hlt_next
      have hR_mv : Reach (mulL (j + 1)) v_target :=
        reach_mulL (by omega) ((mulL_le_mulL (by omega) hjq).trans (hu_ge.trans huv.le)) hv_le
      have hRf : Reach (mulL j + s) (mulL qu + ru) := by
        rw [← hs_eq, ← hu_eq, ← hfu]
        exact hf_keep _ (hF_mul (j + 1) (by omega) hjq) _ hv_mem hR_mv
      have hsh : Shape 0 (fun _ => (eps0 * (j : O) - eps0) + s) (fun _ => (eps0 * (qu : O) - eps0) + ru) :=
        ⟨fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega, fun _ _ => by
          rw [← add_le_add_iff_left l, ← add_assoc, ← add_assoc]
          exact reach_le hRf⟩
      have hru_top_pos : 0 < (eps0 * (qu : O) - eps0) + ru := by
        have h1 : mulL j + s < mulL qu + ru := by
          have hj_lt_qu : j < qu := by omega
          exact (add_lt_add_right hs_lt (mulL j)).trans_le
            ((mulL_add_eps0 hjpos).symm ▸ (mulL_le_mulL (by omega) hj_lt_qu).trans le_self_add)
        have h2 : l < mulL qu + ru := (mulL_ge_l j).trans_lt (hge_j.trans (hs_eq ▸ h1))
        rw [← add_lt_add_iff_left l, add_zero, ← add_assoc]; exact h2
      have hru_top_le : (eps0 * (qu : O) - eps0) + ru ≤ eps0 * ω + 2 := by
        have h1 : mulL qu + ru < l + eps0 * ω := mulL_add_lt_l_add_eps0_mul_omega hqu1 hru
        rw [mulL, add_assoc] at h1
        have h2 : (eps0 * (qu : O) - eps0) + ru < eps0 * ω := (add_lt_add_iff_left l).mp h1
        exact h2.le.trans (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le)
      have hRf_l : E 0 (fun _ => l + ((eps0 * (j : O) - eps0) + s))
          (fun _ => l + ((eps0 * (qu : O) - eps0) + ru)) :=
        hRf.congr (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
          (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
      have hRf_eps : Reach (eps0 * (j : O) + s) (eps0 * (qu : O) + ru) :=
        ((E_l_iff_eps0 hsh hru_top_pos hru_top_le).mp hRf_l).congr
          (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hjpos])
          (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hqu1])
      have hspec := (reach_lt_eps0_mul_omega_iff (eps0_mul_nat_add_lt_eps0_mul_omega qu hru)).mp hRf_eps
      rcases (reachSpec_iff hs_lt hru).mp hspec with ⟨hj0, _, _⟩ | ⟨_, hjeq, _⟩ | ⟨_, _, hs0⟩
      · omega
      · omega
      · exact hs_pos.ne' hs0

/-- Helper: obtain a response `f` to `hE` on `F` with `l ≤ f l`, assuming `l < u 0 ∨ l + D < v m`. -/
private lemma respond_ge_l {m : ℕ} {u v : ℕ → O} (hE : E m u v)
    (hguard : l < u 0 ∨ l + D < v m)
    {F : Finset O} (hlow : ∀ z ∈ F, z < v m) (hlF : l ∈ F) :
    ∃ f : O → O, Response m u v E E F f ∧ l ≤ f l := by
  classical
  rcases hguard with hlu0 | htop
  · obtain ⟨f, rf⟩ := hE.respond F hlow
    exact ⟨f, rf, (rf.fix l hlF hlu0).ge⟩
  · obtain ⟨V, hlV, _, hV_le, hgd⟩ := guard_l_add_D_both
    have hlow' : ∀ z ∈ F ∪ V, z < v m := fun z hz => by
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hlow z hz
      · exact (hV_le z hz).trans_lt htop
    obtain ⟨f, rf⟩ := hE.respond (F ∪ V) hlow'
    have hfl : l ≤ f l := (hgd f ((posMap_of_response rf).sub Finset.subset_union_right)).2
    have rf_sub : Response m u v E E F f :=
      ⟨fun z hz w hw hzw => rf.mono z (Finset.mem_union_left _ hz) w (Finset.mem_union_left _ hw) hzw,
       fun z hz hlt => rf.fix z (Finset.mem_union_left _ hz) hlt,
       fun i hi hmem => rf.pin i hi (Finset.mem_union_left _ hmem),
       fun z hz => rf.bound z (Finset.mem_union_left _ hz),
       fun k p q hEpq inF => rf.keep k p q hEpq (fun i hi =>
         ⟨Finset.mem_union_left _ (inF i hi).1, Finset.mem_union_left _ (inF i hi).2⟩)⟩
    exact ⟨f, rf_sub, hfl⟩

/-- **Interior no-move on `(l, l + ε₀ · ω]`:**
for any row `E m u v` with `l < u 0 ∨ l + D < v m` and any interior index `i < m`
with `l < v i ≤ l + ε₀ · ω`, we have `u i = v i`. -/
theorem E_eq_of_l_lt_y_le_l_add_eps0_mul_omega {m : ℕ} {u v : ℕ → O} (hE : E m u v)
    {i : ℕ} (hi : i < m) (hvi_gt : l < v i) (hvi_le : v i ≤ l + eps0 * ω)
    (hguard : l < u 0 ∨ l + D < v m) : u i = v i := by
  classical
  by_contra hne
  have hlt_uv : u i < v i := (hE.shape.le i hi.le).lt_of_ne hne
  have hu_ge_l : l ≤ u i := by
    by_contra! hlt
    obtain ⟨w, hwu, hwl, W⟩ := walls_cofinal_l (u i) hlt
    exact hne ((W.split hE (hwl.trans (hvi_gt.trans (hE.shape.right i m hi le_rfl)))).2 i hi.le hwu)
  obtain ⟨q₁, r₁, hq1, hr₁, hu_eq⟩ := lt_l_add_eps0_mul_omega_decomp hu_ge_l (hlt_uv.trans_le hvi_le)
  have hsplit : (∀ x < eps0, mulL q₁ + x < v i) ∨
      ∃ r₂, r₁ < r₂ ∧ r₂ < eps0 ∧ v i = mulL q₁ + r₂ := by
    rcases hvi_le.eq_or_lt with hvi_eq | hvi_lt
    · left; intro x hx; rw [hvi_eq]; exact mulL_add_lt_l_add_eps0_mul_omega hq1 hx
    · obtain ⟨q₂, r₂, hq2, hr₂, hv_eq⟩ := lt_l_add_eps0_mul_omega_decomp hvi_gt.le hvi_lt
      have hlt' : eps0 * (q₁ : O) + r₁ < eps0 * (q₂ : O) + r₂ := by
        rw [← eps0_add_sub_l_mulL_add hq1, ← eps0_add_sub_l_mulL_add hq2]
        apply add_lt_add_right
        rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le (hu_eq ▸ hu_ge_l),
          Ordinal.add_sub_cancel_of_le (hv_eq ▸ hvi_gt.le)]
        rwa [← hu_eq, ← hv_eq]
      rcases (eps0_mul_add_lt_iff hr₁ hr₂).mp hlt' with hq_lt | ⟨rfl, hr_lt⟩
      · left; intro x hx; rw [hv_eq]
        have hlt2 : eps0 * (q₁ : O) + x < eps0 * (q₂ : O) + r₂ :=
          (eps0_mul_add_lt_iff hx hr₂).mpr (Or.inl hq_lt)
        rw [← eps0_add_sub_l_mulL_add hq1, ← eps0_add_sub_l_mulL_add hq2] at hlt2
        have hsub := (add_lt_add_iff_left eps0).mp hlt2
        rw [← add_lt_add_iff_left l,
          Ordinal.add_sub_cancel_of_le ((mulL_ge_l q₁).trans le_self_add),
          Ordinal.add_sub_cancel_of_le ((mulL_ge_l q₂).trans le_self_add)] at hsub
        exact hsub
      · exact Or.inr ⟨r₂, hr_lt, hr₂, hv_eq⟩
  -- Shared helper to transport `PureR1.R1` on `< ε₀` through `mulL q₁ + ·` and `E_l_iff_eps0`.
  have hR1_to_E : ∀ {x y : O}, 0 < x → x < eps0 → y < eps0 →
      R1Calculator.PureR1.R1 x y → Reach (mulL q₁ + x) (mulL q₁ + y) := by
    intro x y hxpos hx hy hRxy
    have hRxy_E : Reach (eps0 * (q₁ : O) + x) (eps0 * (q₁ : O) + y) := by
      rw [reach_lt_eps0_mul_omega_iff (eps0_mul_nat_add_lt_eps0_mul_omega q₁ hy),
        reachSpec_iff hx hy]
      exact Or.inr (Or.inl ⟨hq1, rfl, Or.inr hRxy⟩)
    have hsh : Shape 0 (fun _ => (eps0 * (q₁ : O) - eps0) + x) (fun _ => (eps0 * (q₁ : O) - eps0) + y) :=
      ⟨fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega, fun _ _ =>
        add_le_add_right (R1Calculator.PureR1.R1_le hRxy) _⟩
    have hy_pos : 0 < (eps0 * (q₁ : O) - eps0) + y := by
      have hy0 : 0 < y := hxpos.trans_le (R1Calculator.PureR1.R1_le hRxy)
      exact (zero_le : (0 : O) ≤ eps0 * (q₁ : O) - eps0).trans_lt
        (by simpa using add_lt_add_right hy0 (eps0 * (q₁ : O) - eps0))
    have hy_le : (eps0 * (q₁ : O) - eps0) + y ≤ eps0 * ω + 2 := by
      have h1 : mulL q₁ + y < l + eps0 * ω := mulL_add_lt_l_add_eps0_mul_omega hq1 hy
      rw [mulL, add_assoc] at h1
      exact ((add_lt_add_iff_left l).mp h1).le.trans
        (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le)
    have hE_l := (E_l_iff_eps0 hsh hy_pos hy_le).mpr
      (hRxy_E.congr (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hq1])
        (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hq1]))
    exact hE_l.congr (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
      (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
  have hE_to_R1 : ∀ {gx gy : O}, 0 < gx → gx < eps0 → gy < eps0 →
      Reach (mulL q₁ + gx) (mulL q₁ + gy) → R1Calculator.PureR1.R1 gx gy := by
    intro gx gy hgx_pos hgx hgy hRf
    have hsh : Shape 0 (fun _ => (eps0 * (q₁ : O) - eps0) + gx) (fun _ => (eps0 * (q₁ : O) - eps0) + gy) :=
      ⟨fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega, fun _ _ => by
        rw [← add_le_add_iff_left l, ← add_assoc, ← add_assoc]; exact reach_le hRf⟩
    have hgy_pos : 0 < (eps0 * (q₁ : O) - eps0) + gy := by
      have h1 : l < mulL q₁ + gx := (mulL_ge_l q₁).trans_lt (by simpa using add_lt_add_right hgx_pos (mulL q₁))
      have h2 : l < mulL q₁ + gy := h1.trans_le (reach_le hRf)
      rw [mulL, add_assoc] at h2
      exact (add_lt_add_iff_left l).mp (by simpa using h2)
    have hgy_le : (eps0 * (q₁ : O) - eps0) + gy ≤ eps0 * ω + 2 := by
      have h1 : mulL q₁ + gy < l + eps0 * ω := mulL_add_lt_l_add_eps0_mul_omega hq1 hgy
      rw [mulL, add_assoc] at h1
      exact ((add_lt_add_iff_left l).mp h1).le.trans
        (by rw [add_two_eq]; exact (lt_add_one _).le.trans (lt_add_one _).le)
    have hRf_l : E 0 (fun _ => l + ((eps0 * (q₁ : O) - eps0) + gx))
        (fun _ => l + ((eps0 * (q₁ : O) - eps0) + gy)) :=
      hRf.congr (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
        (fun _ _ => by dsimp only [mulL]; rw [add_assoc])
    have hRf_eps : Reach (eps0 * (q₁ : O) + gx) (eps0 * (q₁ : O) + gy) :=
      ((E_l_iff_eps0 hsh hgy_pos hgy_le).mp hRf_l).congr
        (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hq1])
        (fun _ _ => by rw [← add_assoc, eps0_add_mulL_sub hq1])
    have hspec := (reach_lt_eps0_mul_omega_iff (eps0_mul_nat_add_lt_eps0_mul_omega q₁ hgy)).mp hRf_eps
    rcases (reachSpec_iff hgx hgy).mp hspec with ⟨hq0, _, _⟩ | ⟨_, _, hgx0 | hR⟩ | ⟨_, hlt, _⟩
    · omega
    · exact absurd hgx0 hgx_pos.ne'
    · exact hR
    · omega
  rcases hsplit with hall_lt | ⟨r₂, hr_lt, hr₂, hv_eq⟩
  · -- Case 1: every `mulL q₁ + x` (`x < ε₀`) lies strictly below `v i`.
    have hr1s_lt : r₁ + 1 < eps0 := by
      rw [← omega_opow_eps0]
      exact Ordinal.isPrincipal_add_omega0_opow eps0
        (by simpa [omega_opow_eps0] using hr₁)
        (by
          have h1 : (1 : O) < omegaTower 1 := by simp [omegaTower]
          simpa [omega_opow_eps0] using h1.trans (omegaTower_lt_eps0 1))
    obtain ⟨n, hn⟩ : ∃ n : ℕ, r₁ + 1 < omegaTower n := by
      by_contra! hall
      exact not_le_of_gt hr1s_lt (Ordinal.iSup_le hall)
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
    let Mset : Finset O := (Finset.Icc 1 q₁).image mulL
    let F : Finset O := insert (v i) (Mset ∪ U.image (fun x => mulL q₁ + x))
    have hlowF : ∀ p ∈ F, p < v m := by
      intro p hp
      have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hvi_lt
      · rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
          have hle : mulL j ≤ u i :=
            (mulL_le_mulL (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).trans (hu_eq ▸ le_self_add)
          exact (hle.trans_lt hlt_uv).trans hvi_lt
        · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
          exact (hall_lt x ((hUc x hx).trans hc_lt)).trans hvi_lt
    have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL j ∈ F := fun j hj1 hjq =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩))
    have hlF : l ∈ F := mulL_one ▸ hF_mul 1 le_rfl hq1
    obtain ⟨f, rf, hfl⟩ := respond_ge_l hE hguard hlowF hlF
    have hviF : v i ∈ F := Finset.mem_insert_self _ _
    have hF_U : ∀ x ∈ U, mulL q₁ + x ∈ F := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
    have hf_q1 : mulL q₁ ≤ f (mulL q₁) :=
      push_multiples_at_l rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1 hviF hvi_le hlt_uv (hu_eq ▸ le_self_add) hf_vi hfl hF_mul q₁ hq1 le_rfl
    have hf_U_range : ∀ x ∈ U, mulL q₁ ≤ f (mulL q₁ + x) ∧ f (mulL q₁ + x) < mulL q₁ + r₁ := by
      intro x hx
      have hge : mulL q₁ ≤ f (mulL q₁ + x) := by
        rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
        · simpa [← h0] using hf_q1
        · exact hf_q1.trans (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_U x hx)
            (by simpa using add_lt_add_right hpos (mulL q₁))).le
      have hlt : f (mulL q₁ + x) < mulL q₁ + r₁ := by
        rw [← hu_eq, ← hf_vi]
        exact rf.mono _ (hF_U x hx) _ hviF (hall_lt x ((hUc x hx).trans hc_lt))
      exact ⟨hge, hlt⟩
    let g : O → O := fun x => f (mulL q₁ + x) - mulL q₁
    have hg_add : ∀ x ∈ U, mulL q₁ + g x = f (mulL q₁ + x) := fun x hx =>
      Ordinal.add_sub_cancel_of_le (hf_U_range x hx).1
    have hg_lt_r1 : ∀ x ∈ U, g x < r₁ := fun x hx => by
      have h := (hf_U_range x hx).2; rw [← hg_add x hx] at h; exact (add_lt_add_iff_left _).mp h
    have hg_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → g x < g y := fun x hx y hy hxy => by
      rw [← add_lt_add_iff_left (mulL q₁), hg_add x hx, hg_add y hy]
      exact rf.mono _ (hF_U x hx) _ (hF_U y hy) (add_lt_add_right hxy _)
    have hg_keep : ∀ x ∈ U, ∀ y ∈ U,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
      intro x hx y hy hRxy
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
      · have hy0 : y = 0 := pureR1_zero_right_eq (hx0 ▸ hRxy)
        rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
      · have hRf : Reach (mulL q₁ + g x) (mulL q₁ + g y) := by
          rw [hg_add x hx, hg_add y hy]
          exact rf.keep 0 (fun _ => mulL q₁ + x) (fun _ => mulL q₁ + y)
            (hR1_to_E hxpos ((hUc x hx).trans hc_lt) ((hUc y hy).trans hc_lt) hRxy)
            (fun _ _ => ⟨hF_U x hx, hF_U y hy⟩)
        have hgx_pos : 0 < g x := by
          have h1 : mulL q₁ < mulL q₁ + g x := by
            rw [hg_add x hx]
            exact hf_q1.trans_lt (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_U x hx)
              (by simpa using add_lt_add_right hxpos (mulL q₁)))
          exact (add_lt_add_iff_left (mulL q₁)).mp (by simpa using h1)
        exact hE_to_R1 hgx_pos ((hg_lt_r1 x hx).trans hr₁) ((hg_lt_r1 y hy).trans hr₁) hRf
    exact not_lt_of_ge (hU g hg_mono hg_keep) ((hg_lt_r1 (r₁ + 1) hr1sU).trans (lt_add_one r₁))
  · -- Case 2: `v i = mulL q₁ + r₂` with `r₁ < r₂ < ε₀`.
    obtain ⟨G, hGle, hr2G, hG⟩ := JointPinsEps0StageOneClosure.not_eq_of_R1_preserving hr_lt hr₂
    let Mset : Finset O := (Finset.Icc 1 q₁).image mulL
    let F : Finset O := Mset ∪ G.image (fun x => mulL q₁ + x)
    have hlowF : ∀ p ∈ F, p < v m := by
      intro p hp
      have hvi_lt : v i < v m := hE.shape.right i m hi le_rfl
      rcases Finset.mem_union.mp hp with hp | hp
      · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
        have hle : mulL j ≤ v i :=
          (mulL_le_mulL (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).trans (hv_eq ▸ le_self_add)
        exact hle.trans_lt hvi_lt
      · rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        exact (hv_eq ▸ add_le_add_right (hGle x hx) (mulL q₁)).trans_lt hvi_lt
    have hF_mul : ∀ j : ℕ, 1 ≤ j → j ≤ q₁ → mulL j ∈ F := fun j hj1 hjq =>
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjq⟩, rfl⟩)
    have hlF : l ∈ F := mulL_one ▸ hF_mul 1 le_rfl hq1
    obtain ⟨f, rf, hfl⟩ := respond_ge_l hE hguard hlowF hlF
    have hF_G : ∀ x ∈ G, mulL q₁ + x ∈ F := fun x hx =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hviF : v i ∈ F := hv_eq ▸ hF_G r₂ hr2G
    have hf_vi : f (v i) = u i := rf.pin i hi.le hviF
    have hf_q1 : mulL q₁ ≤ f (mulL q₁) :=
      push_multiples_at_l rf.mono
        (fun a ha b hb hR => rf.keep 0 (fun _ => a) (fun _ => b) hR (fun _ _ => ⟨ha, hb⟩))
        hq1 hviF hvi_le hlt_uv (hu_eq ▸ le_self_add) hf_vi hfl hF_mul q₁ hq1 le_rfl
    have hf_G_range : ∀ x ∈ G, mulL q₁ ≤ f (mulL q₁ + x) ∧ f (mulL q₁ + x) ≤ mulL q₁ + r₁ := by
      intro x hx
      have hge : mulL q₁ ≤ f (mulL q₁ + x) := by
        rcases (zero_le : (0 : O) ≤ x).eq_or_lt with h0 | hpos
        · simpa [← h0] using hf_q1
        · exact hf_q1.trans (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_G x hx)
            (by simpa using add_lt_add_right hpos (mulL q₁))).le
      have hle : f (mulL q₁ + x) ≤ mulL q₁ + r₁ := by
        rw [← hu_eq, ← hf_vi]
        rcases (hGle x hx).eq_or_lt with rfl | hlt
        · rw [hv_eq]
        · exact (rf.mono _ (hF_G x hx) _ hviF (hv_eq ▸ add_lt_add_right hlt (mulL q₁))).le
      exact ⟨hge, hle⟩
    let g : O → O := fun x => f (mulL q₁ + x) - mulL q₁
    have hg_add : ∀ x ∈ G, mulL q₁ + g x = f (mulL q₁ + x) := fun x hx =>
      Ordinal.add_sub_cancel_of_le (hf_G_range x hx).1
    have hg_le_r1 : ∀ x ∈ G, g x ≤ r₁ := fun x hx => by
      have h := (hf_G_range x hx).2; rw [← hg_add x hx] at h; exact (add_le_add_iff_left _).mp h
    have hg_mono : ∀ x ∈ G, ∀ y ∈ G, x < y → g x < g y := fun x hx y hy hxy => by
      rw [← add_lt_add_iff_left (mulL q₁), hg_add x hx, hg_add y hy]
      exact rf.mono _ (hF_G x hx) _ (hF_G y hy) (add_lt_add_right hxy _)
    have hg_keep : ∀ x ∈ G, ∀ y ∈ G,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (g x) (g y) := by
      intro x hx y hy hRxy
      rcases (zero_le : (0 : O) ≤ x).eq_or_lt with hx0 | hxpos
      · have hy0 : y = 0 := pureR1_zero_right_eq (hx0 ▸ hRxy)
        rw [← hx0, hy0]; exact R1Calculator.PureR1.R1_refl _
      · have hRf : Reach (mulL q₁ + g x) (mulL q₁ + g y) := by
          rw [hg_add x hx, hg_add y hy]
          exact rf.keep 0 (fun _ => mulL q₁ + x) (fun _ => mulL q₁ + y)
            (hR1_to_E hxpos ((hGle x hx).trans_lt hr₂) ((hGle y hy).trans_lt hr₂) hRxy)
            (fun _ _ => ⟨hF_G x hx, hF_G y hy⟩)
        have hgx_pos : 0 < g x := by
          have h1 : mulL q₁ < mulL q₁ + g x := by
            rw [hg_add x hx]
            exact hf_q1.trans_lt (rf.mono _ (hF_mul q₁ hq1 le_rfl) _ (hF_G x hx)
              (by simpa using add_lt_add_right hxpos (mulL q₁)))
          exact (add_lt_add_iff_left (mulL q₁)).mp (by simpa using h1)
        exact hE_to_R1 hgx_pos ((hg_le_r1 x hx).trans_lt hr₁) ((hg_le_r1 y hy).trans_lt hr₁) hRf
    have hgr2 : g r₂ = r₁ := by
      apply (add_right_inj (mulL q₁)).mp
      rw [hg_add r₂ hr2G, ← hv_eq, hf_vi, hu_eq]
    exact hG g hg_mono hg_keep hgr2

/-- **`l + D` is a `Wall` unconditionally in ZFC!** -/
theorem wall_l_add_D : Wall (l + D) where
  top := guard_l_add_D
  still := by
    classical
    intro n x y hE htop i hi hyi
    rcases lt_trichotomy (y i) l with hlt_l | heq_l | hgt_l
    · obtain ⟨w, hwy, hwl, W⟩ := walls_cofinal_l (y i) hlt_l
      exact W.still n x y hE (hwl.trans ((lt_add_of_pos_right l D_pos).trans htop)) i hi hwy
    · by_contra hne
      have hxi_lt : x i < l := heq_l ▸ (hE.shape.le i hi.le).lt_of_ne hne
      obtain ⟨w, hwx, hwl, W⟩ := walls_cofinal_l (x i) hxi_lt
      exact hne ((W.split hE (hwl.trans ((lt_add_of_pos_right l D_pos).trans htop))).2 i hi.le hwx)
    · rcases le_or_gt (y i) (l + eps0 * ω) with hle_om | hgt_om
      · exact E_eq_of_l_lt_y_le_l_add_eps0_mul_omega hE hi hgt_l hle_om (Or.inr htop)
      · -- `y i ∈ {l + (ε₀ · ω + 1), l + (ε₀ · ω + 2), l + D}`
        let p0 : O := l
        let p1 : O := l + eps0 * ω
        let p2 : O := l + (eps0 * ω + 1)
        let p3 : O := l + (eps0 * ω + 2)
        let p4 : O := l + D
        have h01 : p0 < p1 := by simpa [p0, p1] using add_lt_add_right eps0_mul_omega_pos l
        have h12 : p1 < p2 := add_lt_add_right (lt_add_one _) l
        have h23 : p2 < p3 := add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) l
        have h34 : p3 < p4 := add_lt_add_right (by rw [D_eq]; exact lt_add_one _) l
        have hp2_le : p2 ≤ y i := by
          have : p1 + 1 ≤ y i := Order.add_one_le_of_lt hgt_om
          simpa [p1, p2, add_assoc] using this
        rcases hp2_le.eq_or_lt with hp2_eq | hp2_lt
        · -- `y i = l + (ε₀ · ω + 1)`
          by_contra hne
          have hxi_le : x i ≤ p1 := by
            have : x i < p1 + 1 := by
              have hlt := (hE.shape.le i hi.le).lt_of_ne hne
              rwa [← hp2_eq, show p2 = p1 + 1 by simp [p1, p2, add_assoc]] at hlt
            exact Order.le_of_lt_add_one this
          let F : Finset O := {p0, p1, p2, p3}
          have hlowF : ∀ z ∈ F, z < y n := by
            intro z hz
            simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact (h01.trans (h12.trans (h23.trans h34))).trans htop
            · exact (h12.trans (h23.trans h34)).trans htop
            · exact (h23.trans h34).trans htop
            · exact h34.trans htop
          obtain ⟨f, rf, hfl⟩ := respond_ge_l hE (Or.inr htop) hlowF (by simp [F, p0])
          have hp0F : p0 ∈ F := by simp [F]
          have hp1F : p1 ∈ F := by simp [F]
          have hp2F : p2 ∈ F := by simp [F]
          have hp3F : p3 ∈ F := by simp [F]
          have hf_p2 : f p2 = x i := by
            rw [hp2_eq]; exact rf.pin i hi.le (hp2_eq ▸ hp2F)
          have hS_f : E 1 (fun s => if s = 0 then f p1 else f p2)
              (fun s => if s = 0 then f p2 else f p3) :=
            (rf.keep 1 (fun s => if s = 0 then p1 else p2) (fun s => if s = 0 then p2 else p3)
              shiftRow_l (fun s hs => by
                rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
                · exact ⟨hp1F, hp2F⟩
                · exact ⟨hp2F, hp3F⟩)).congr
              (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
              (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
          have hl_lt_fp1 : l < f p1 := hfl.trans_lt (rf.mono _ hp0F _ hp1F h01)
          have hl_lt_fp2 : l < f p2 := hl_lt_fp1.trans (rf.mono _ hp1F _ hp2F h12)
          have heq_f := E_eq_of_l_lt_y_le_l_add_eps0_mul_omega hS_f (by omega : 0 < 1)
            (by simpa using hl_lt_fp2) (by simpa [hf_p2] using hxi_le)
            (Or.inl (by simpa using hl_lt_fp1))
          simp only [↓reduceIte] at heq_f
          exact (rf.mono _ hp1F _ hp2F h12).ne heq_f
        · have hp3_le : p3 ≤ y i := by
            have : p2 + 1 ≤ y i := Order.add_one_le_of_lt hp2_lt
            simpa [p2, p3, add_assoc, add_two_eq] using this
          rcases hp3_le.eq_or_lt with hp3_eq | hp3_lt
          · -- `y i = l + (ε₀ · ω + 2)`
            by_contra hne
            have hxi_le : x i ≤ p2 := by
              have : x i < p2 + 1 := by
                have hlt := (hE.shape.le i hi.le).lt_of_ne hne
                rwa [← hp3_eq, show p3 = p2 + 1 by simp [p2, p3, add_assoc, add_two_eq]] at hlt
              exact Order.le_of_lt_add_one this
            let F : Finset O := {p0, p1, p2, p3}
            have hlowF : ∀ z ∈ F, z < y n := by
              intro z hz
              simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact (h01.trans (h12.trans (h23.trans h34))).trans htop
              · exact (h12.trans (h23.trans h34)).trans htop
              · exact (h23.trans h34).trans htop
              · exact h34.trans htop
            obtain ⟨f, rf, hfl⟩ := respond_ge_l hE (Or.inr htop) hlowF (by simp [F, p0])
            have hp0F : p0 ∈ F := by simp [F]
            have hp1F : p1 ∈ F := by simp [F]
            have hp2F : p2 ∈ F := by simp [F]
            have hp3F : p3 ∈ F := by simp [F]
            have hf_p3 : f p3 = x i := by
              rw [hp3_eq]; exact rf.pin i hi.le (hp3_eq ▸ hp3F)
            have hfp1_ge : l ≤ f p1 := hfl.trans (rf.mono _ hp0F _ hp1F h01).le
            have hfp2_ge : l ≤ f p2 := hfp1_ge.trans (rf.mono _ hp1F _ hp2F h12).le
            have hfp3_ge : l ≤ f p3 := hfp2_ge.trans (rf.mono _ hp2F _ hp3F h23).le
            have hS_f : E 1 (fun s => if s = 0 then f p1 else f p2)
                (fun s => if s = 0 then f p2 else f p3) :=
              (rf.keep 1 (fun s => if s = 0 then p1 else p2) (fun s => if s = 0 then p2 else p3)
                shiftRow_l (fun s hs => by
                  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
                  · exact ⟨hp1F, hp2F⟩
                  · exact ⟨hp2F, hp3F⟩)).congr
                (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
                (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp)
            let a' : ℕ → O := fun s => if s = 0 then f p1 - l else f p2 - l
            let b' : ℕ → O := fun s => if s = 0 then f p2 - l else f p3 - l
            have hsub12 : f p1 - l < f p2 - l := by
              rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hfp1_ge,
                Ordinal.add_sub_cancel_of_le hfp2_ge]; exact rf.mono _ hp1F _ hp2F h12
            have hsub23 : f p2 - l < f p3 - l := by
              rw [← add_lt_add_iff_left l, Ordinal.add_sub_cancel_of_le hfp2_ge,
                Ordinal.add_sub_cancel_of_le hfp3_ge]; exact rf.mono _ hp2F _ hp3F h23
            have hsh' : Shape 1 a' b' := by
              refine ⟨?_, ?_, ?_⟩
              · intro s t hst ht
                obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := by omega
                simpa [a'] using hsub12
              · intro s t hst ht
                obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := by omega
                simpa [b'] using hsub23
              · intro s hs
                rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
                · simpa [a', b'] using hsub12.le
                · simpa [a', b'] using hsub23.le
            have hb1_pos : 0 < b' 1 := by
              simp only [b', one_ne_zero, ↓reduceIte]
              exact (zero_le : (0 : O) ≤ f p1 - l).trans_lt (hsub12.trans hsub23)
            have hb1_le1 : b' 1 ≤ eps0 * ω + 1 := by
              simp only [b', one_ne_zero, ↓reduceIte]
              rw [← add_le_add_iff_left l, Ordinal.add_sub_cancel_of_le hfp3_ge, hf_p3]; exact hxi_le
            have hb1_le2 : b' 1 ≤ eps0 * ω + 2 :=
              hb1_le1.trans (by rw [add_two_eq]; exact (lt_add_one _).le)
            have hS_l : E 1 (fun s => l + a' s) (fun s => l + b' s) :=
              hS_f.congr
                (fun s hs => by
                  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
                  · simp [a', Ordinal.add_sub_cancel_of_le hfp1_ge]
                  · simp [a', Ordinal.add_sub_cancel_of_le hfp2_ge])
                (fun s hs => by
                  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
                  · simp [b', Ordinal.add_sub_cancel_of_le hfp2_ge]
                  · simp [b', Ordinal.add_sub_cancel_of_le hfp3_ge])
            have hS_eps := (E_l_iff_eps0 hsh' hb1_pos hb1_le2).mp hS_l
            have hmove : eps0 + a' 0 < eps0 + b' 0 :=
              add_lt_add_right (by simpa [a', b'] using hsub12) eps0
            have hge2 : eps0 * ω + 2 ≤ eps0 + b' 1 :=
              (eps0_mul_omega_lt_y_of_proper_move hS_eps (by omega : 0 < 1) hmove).2
            have hle1 : eps0 + b' 1 ≤ eps0 * ω + 1 := by
              calc eps0 + b' 1 ≤ eps0 + (eps0 * ω + 1) := add_le_add_right hb1_le1 eps0
                _ = eps0 * ω + 1 := by rw [← add_assoc, eps0_add_eps0_mul_omega]
            exact (hge2.trans hle1).not_gt (by rw [add_two_eq]; exact lt_add_one _)
          · -- `y i = l + D`
            have hyi_eq : y i = l + D := by
              have hge : l + D ≤ y i := by
                have : p3 + 1 ≤ y i := Order.add_one_le_of_lt hp3_lt
                rwa [show p3 + 1 = l + D by simp [p3, D_eq, add_assoc]] at this
              exact le_antisymm hyi hge
            by_contra hne
            have hlt : x i < l + D := hyi_eq ▸ (hE.shape.le i hi.le).lt_of_ne hne
            obtain ⟨V, hp4V, hV_le, hgd⟩ := guard_l_add_D
            obtain ⟨f, rf⟩ := hE.respond V (fun z hz => (hV_le z hz).trans_lt htop)
            have hup : l + D ≤ f (l + D) := hgd f (posMap_of_response rf)
            have hpin : f (l + D) = x i := by
              rw [← hyi_eq]; exact rf.pin i hi.le (hyi_eq.symm ▸ hp4V)
            exact hlt.not_ge (hpin ▸ hup)

/-- **Answer to Question 3 of Row 26:** no row with roof `> l + D` moves any entry `≤ l + D`
(in particular, none in `[l, l + D)`). -/
theorem no_moved_between_l_and_l_add_D {n : ℕ} {x y : ℕ → O} (hE : E n x y)
    (htop : l + D < y n) {i : ℕ} (hi : i < n) (hyi : y i ≤ l + D) : x i = y i :=
  wall_l_add_D.still n x y hE htop i hi hyi

/-- `l + D` is a `HardWallE`. -/
theorem hardWallE_l_add_D : HardWallE (l + D) :=
  hardWall_of_wall wall_l_add_D

/-- Exact `lh_E(l) = l + D = (ε₀ · ω + 3) · (ω + 1)`. -/
theorem lh_l : IsGreatest {z : O | Reach l z} (l + D) :=
  ⟨reach_l_add_D, fun _ hR =>
    not_lt.mp (fun hlt => hardWallE_l_add_D l le_self_add _ hlt hR)⟩

/-- The next wall `t ≥ l` is `l + D`. -/
theorem next_wall_eq_l_add_D : IsLeast {t : O | l ≤ t ∧ Wall t} (l + D) :=
  ⟨⟨le_self_add, wall_l_add_D⟩, fun _ ⟨hlt, hW⟩ =>
    not_lt.mp (fun hlt' => not_wall_between hlt hlt' hW)⟩

/-- The wall pattern restarts after `l + D`: `Wall (l + D + 1 + q) ↔ Wall q`. -/
theorem wall_l_add_D_add (q : O) : Wall (l + D + 1 + q) ↔ Wall q :=
  wall_add wall_l_add_D

end WallAtNextGuarded

/-! ### Axiom Verification -/

#print axioms not_guard_l
#print axioms not_wall_l
#print axioms reach_l_add_D
#print axioms next_guarded_eq_l_add_D
#print axioms wall_l_add_D
#print axioms no_moved_between_l_and_l_add_D
#print axioms lh_l
#print axioms next_wall_eq_l_add_D
#print axioms wall_l_add_D_add

end LogicUnity.CrossRepo.GeminiClosureEFirstLimit
