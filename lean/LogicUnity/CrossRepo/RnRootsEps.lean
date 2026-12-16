import LogicUnity.CrossRepo.RnRootsEpsBlocks
import LogicUnity.CrossRepo.RnUpperWitness

/-!
# `Roots rows ε₁` up to one row-two atom family; the pair `ε₁·ω <₂ ε₁·(ω+1)`

Lane: Claude, `Roots rows ε₁`.  Draft: `notes/drafts/I1-RN-ROOTS-EPS-draft.md`.
Setting: `presents (· ≤ 2) false rows` alone.

General laws:

* **`rows1_of_copies`**: `X ≤₁ X + c` as soon as above every `γ < X` there is a copy `Z`
  with `Z + c ≤ X`, `[Z, Z + c) ≅ [X, X + c)`, and every `u ≤ γ` seeing `Z + a` and `X + a`
  alike (`a < c`).  This generalizes `rows1_of_limit_walls` (where `Z = H + δ` and all such
  atoms are false) to sources that are not open walls.
* **`not_rows2_of_reach_param`**: a point `s` that reaches every point of `[s, y)` and has
  no `≤₁`-predecessor in `(p, s)` is no row-two source of `y > s + 1` (a `Σ₂` sentence with
  the parameter `p`).

Facts about `E = ε₁`:

* `inside_block`: `ε₁·j + b ≰₁ ε₁·(j+1)` for `0 < b < ε₁` (translation law down to `j = 1`,
  then the open wall `ε₁` or the interior of `[ε₁, ε₁+P]`).
* `reacher_eq`: below `ε₁·ω`, the only points reaching past a block end are block roots `ε₁·j`.
* `rootSource`: no block root `ε₁·j` (`j ≥ 1` finite) is a row-two source of a point up to
  which it reaches.
* **`eps_one_top`**: `ε₁·ω ≤₁ ε₁·ω + c` for all `c < ε₁`, **under hypothesis `LimitAtoms`**:
  for every limit `λ` with `0 < λ < ε₁` and `ε₁·ω ≤₁ ε₁·ω + λ`, `¬ ε₁·ω <₂ ε₁·ω + λ`.
  Copies `Z = ε₁·K` (the block roots) are used in `rows1_of_copies`.
* **`roots_eps_one_of`**, **`pair_eps_one_of`**: `Roots rows ε₁` and
  `ε₁·ω <₂ ε₁·ω + ε₁` under `LimitAtoms`.

`LimitAtoms` is the exact remaining hypothesis: the only atoms of the top block that the
reflection cannot reduce to lower blocks are the row-two atoms `(ε₁·ω, ε₁·ω + λ)` at limit
offsets `λ` whose successor `λ + 1` is the reflection target (successor offsets are settled by
`RnAnFamily.not_rows2_succ_target`, the others by the level bound of A-R1082).
-/

namespace LogicUnity.CrossRepo.RnRootsEps

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnSharedExact
open LogicUnity.CrossRepo.RnFirstPairWitness (push sigma_two)
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

/-! ### 1. Reflection through cofinal copies -/

theorem sameType_copy (hR : presents (· ≤ 2) false rows) {X Z γ c : Ord} (hγZ : γ < Z)
    (hI : IsoBelow rows Z X c)
    (hat : ∀ u ≤ γ, ∀ a < c, ∀ k, (k = 1 ∨ k = 2) → (rows k u (Z + a) ↔ rows k u (X + a)))
    {N : ℕ} {u : ℕ → Ord}
    (hu : ∀ i < N, (u i < X ∧ u i ≤ γ) ∨ (X ≤ u i ∧ u i < X + c)) :
    SameType rows N u (fun i => if u i < X then u i else Z + (u i - X)) := by
  apply sameType_of_rows
  intro i hi j hj
  rcases hu i hi with ⟨hiX, hiγ⟩ | ⟨hXi, hic⟩ <;> rcases hu j hj with ⟨hjX, hjγ⟩ | ⟨hXj, hjc⟩
  · simp [hiX, hjX]
  · simp only [if_pos hiX, if_neg (not_lt.2 hXj)]
    have ej : X + (u j - X) = u j := Ordinal.add_sub_cancel_of_le hXj
    have bj : u j - X < c := sub_lt_of_lt_add' hXj hjc
    refine ⟨iff_of_true (hiX.le.trans hXj) ((hiγ.trans hγZ.le).trans le_self_add),
      fun k hk => ?_⟩
    rw [hat _ hiγ _ bj k hk, ej]
  · simp only [if_neg (not_lt.2 hXi), if_pos hjX]
    have hlt : u j < u i := hjX.trans_le hXi
    have hlt' : u j < Z + (u i - X) := (hjγ.trans_lt hγZ).trans_le le_self_add
    refine ⟨iff_of_false (not_le.2 hlt) (not_le.2 hlt'), fun k hk => ?_⟩
    exact iff_of_false (fun h => not_le.2 hlt (rows_le hR (by omega) h))
      (fun h => not_le.2 hlt' (rows_le hR (by omega) h))
  · simp only [if_neg (not_lt.2 hXi), if_neg (not_lt.2 hXj)]
    have ei : X + (u i - X) = u i := Ordinal.add_sub_cancel_of_le hXi
    have ej : X + (u j - X) = u j := Ordinal.add_sub_cancel_of_le hXj
    have bj : u j - X < c := sub_lt_of_lt_add' hXj hjc
    have hle_iff : u i ≤ u j ↔ Z + (u i - X) ≤ Z + (u j - X) := by
      rw [add_le_add_iff_left Z]
      conv_lhs => rw [← ei, ← ej]
      exact add_le_add_iff_left X
    refine ⟨hle_iff, fun k hk => ?_⟩
    by_cases hle : u i - X ≤ u j - X
    · rw [hI.row hk hle bj, ei, ej]
    · have hle' : ¬ u i ≤ u j := fun h => hle (by
        rw [← add_le_add_iff_left X, ei, ej]; exact h)
      exact iff_of_false (fun h => hle' (rows_le hR (by omega) h))
        (fun h => hle' (hle_iff.2 (rows_le hR (by omega) h)))

/-- **Reach through cofinal copies.** -/
theorem rows1_of_copies (hR : presents (· ≤ 2) false rows) {X c : Ord} (hX0 : 0 < X)
    (hcop : ∀ γ < X, ∃ Z, γ < Z ∧ Z + c ≤ X ∧ IsoBelow rows Z X c ∧
      ∀ u ≤ γ, ∀ a < c, ∀ k, (k = 1 ∨ k = 2) → (rows k u (Z + a) ↔ rows k u (X + a))) :
    rows 1 X (X + c) := by
  rw [hR.2 1 one_pos (show (1 : ℕ) ≤ 2 by decide)]
  refine ⟨le_self_add, ?_⟩
  intro blocks hlen n p hs v hv
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [m], _ =>
    constructor
    · rintro ⟨a, ha, hn⟩
      exact ⟨a, fun t => (ha t).trans_le le_self_add, hn⟩
    · rintro ⟨a, ha, hn⟩
      let S : Finset Ord := (Finset.univ.image a).filter (· < X) ∪ (Finset.range n).image v
      have hS : ∀ z ∈ S, z < X := by
        intro z hz
        rcases Finset.mem_union.1 hz with hz | hz
        · exact (Finset.mem_filter.1 hz).2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
          exact hv i (Finset.mem_range.1 hi)
      have hγ : S.sup id < X := (Finset.sup_lt_iff hX0).2 fun z hz => hS z hz
      obtain ⟨Z, hγZ, hroom, hI, hat⟩ := hcop _ hγ
      have hlow : ∀ z ∈ S, z ≤ S.sup id := fun z hz => Finset.le_sup (f := id) hz
      let Ψ : Ord → Ord := fun z => if z < X then z else Z + (z - X)
      refine ⟨fun t => Ψ (a t), fun t => ?_, ?_⟩
      · by_cases h : a t < X
        · simp only [Ψ, if_pos h]
          exact h
        · simp only [Ψ, if_neg h]
          exact ((add_lt_add_iff_left _).2 (sub_lt_of_lt_add' (not_lt.1 h) (ha t))).trans_le
            hroom
      · intro hp
        apply hn
        let u : ℕ → Ord := fun i => if h : i < m then a ⟨i, h⟩ else v (i - m)
        have hu : ∀ i < m + n, (u i < X ∧ u i ≤ S.sup id) ∨ (X ≤ u i ∧ u i < X + c) := by
          intro i hi
          by_cases him : i < m
          · simp only [u, dif_pos him]
            by_cases hlt : a ⟨i, him⟩ < X
            · exact Or.inl ⟨hlt, hlow _ (Finset.mem_union_left _ (Finset.mem_filter.2
                ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hlt⟩))⟩
            · exact Or.inr ⟨not_lt.1 hlt, ha _⟩
          · simp only [u, dif_neg him]
            exact Or.inl ⟨hv _ (by omega), hlow _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))⟩
        have hT := sameType_copy hR hγZ hI hat hu
        have hs' : p.inScope (m + n) := by simpa using hs
        refine (eval_congr hR p _ _ _ hs' hT).2 ?_
        refine (eval_congr_eq hR p hs' fun i hi => ?_).1 hp
        by_cases him : i < m
        · simp only [u, dif_pos him]
          rfl
        · simp only [u, dif_neg him]
          have : v (i - m) < X := hv _ (by omega)
          simp only [if_pos this]
  | _ :: _ :: _, hl => exact absurd hl (by simp)

/-! ### 2. No row-two edge from a root without nearby predecessors -/

/-- `∃ x w ∀ z, p < x < w ∧ (x ≤ z → x ≤₁ z)` with the parameter `p` in slot `3`. -/
def reachAllP : Mx :=
  .conj (.conj (.neg (.le 2 1)) (.neg (.le 1 3))) (.neg (.conj (.le 1 0) (.neg (.row 1 1 0))))

theorem sigma_reachAllP (bound : Ord) (v : ℕ → Ord) :
    sigma rows (· ≤ 2) false bound reachAllP [2, 1] v ↔
      ∃ x w, x < bound ∧ w < bound ∧ x < w ∧ v 0 < x ∧
        ∀ z < bound, x ≤ z → rows 1 x z := by
  rw [sigma_two]
  constructor
  · rintro ⟨x, hx, h⟩
    have h0 := h ![x 0] (fun t => by fin_cases t; simpa using hx 0)
    simp [reachAllP, OriginalProblems.Patterns.Matrix.eval, push] at h0
    refine ⟨x 0, x 1, hx 0, hx 1, h0.1.1, h0.1.2, fun z hz hxz => ?_⟩
    have := h ![z] (fun t => by fin_cases t; simpa using hz)
    simp [reachAllP, OriginalProblems.Patterns.Matrix.eval, push] at this
    exact this.2 hxz
  · rintro ⟨x, w, hx, hw, hxw, hvx, h⟩
    refine ⟨![x, w], fun t => by fin_cases t <;> simpa, fun y hy => ?_⟩
    simp [reachAllP, OriginalProblems.Patterns.Matrix.eval, push]
    exact ⟨⟨hxw, hvx⟩, fun hxy => h _ (hy 0) hxy⟩

theorem reachAllP_inScope : reachAllP.inScope ([2, 1].sum + 1) := by
  simp [reachAllP, OriginalProblems.Patterns.Matrix.inScope]

/-- **No row-two edge from a root without predecessors in `(p, s)`.** -/
theorem not_rows2_of_reach_param (hR : presents (· ≤ 2) false rows) {s y p : Ord}
    (hps : p < s) (hsy : s + 1 < y) (hreach : ∀ z, s ≤ z → z < y → rows 1 s z)
    (hno : ∀ x, p < x → x < s → ¬ rows 1 x s) : ¬ rows 2 s y := by
  intro h
  have key := ((hR.2 2 two_pos le_rfl s y).1 h).2 [2, 1] (by simp) 1 reachAllP
    reachAllP_inScope (fun _ => p) (fun i hi => by
      have : i = 0 := by omega
      subst this; exact hps)
  have hy : sigma rows (· ≤ 2) false y reachAllP [2, 1] (fun _ => p) :=
    (sigma_reachAllP y _).2 ⟨s, s + 1, (lt_add_one s).trans hsy, hsy, lt_add_one s, hps,
      fun z hz hxz => hreach z hxz hz⟩
  obtain ⟨x, w, hx, hw, hxw, hpx, hall⟩ := (sigma_reachAllP s _).1 (key.2 hy)
  have hss1 : rows 1 s (s + 1) := hreach _ le_self_add hsy
  have hlim : ∀ q < s, ∃ d < s, q < d := by
    intro q hq
    refine ⟨q + 1, ?_, lt_add_one q⟩
    rcases (Order.add_one_le_of_lt hq).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      rw [← h1] at hss1
      exact not_rows1_succ hR (by rw [h1]; exact lt_add_one s) hss1
  have hxs := Proofs.N61.rowOne_right_at_limit hR (show (1 : ℕ) ≤ 2 by decide) hx hlim
    (fun d hxd hd => hall d hd hxd)
  exact hno x hpx hx hxs

/-! ### 3. The block roots of `ε₁` -/

theorem step_full (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 1 ≤ k) :
    rows 1 (ε_ 1 * (k : Ord)) (ε_ 1 * ((k + 1 : ℕ) : Ord)) := by
  rw [eps_mul_succ']
  exact RnUpperWitness.reach_closed_block hR eps_one_lim (epsilon_pos 1)
    (eps_one_blocks hR k hk).2

theorem chain (hR : presents (· ≤ 2) false rows) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    rows 1 (ε_ 1 * (j : Ord)) (ε_ 1 * (k : Ord)) := by
  induction k, hjk using Nat.le_induction with
  | base => exact rows_refl hR one_pos (by decide) _
  | succ k hjk ih => exact RnUpperWitness.rows1_trans' hR ih (step_full hR (hj.trans hjk))

theorem exists_block_above {α : Ord} (hα : α < ε_ 1 * ω) :
    ∃ k : ℕ, α < ε_ 1 * ((k + 1 : ℕ) : Ord) := by
  have hE0 : ε_ 1 ≠ 0 := (epsilon_pos 1).ne'
  obtain ⟨k, hk⟩ := lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt hE0).1 hα)
  refine ⟨k, ?_⟩
  have := Ordinal.lt_mul_succ_div α hE0
  rwa [hk, Order.succ_eq_add_one, ← Nat.cast_succ] at this

theorem mul_nat_lt_omega (k : ℕ) : ε_ 1 * (k : Ord) < ε_ 1 * ω :=
  (mul_lt_mul_iff_right₀ (epsilon_pos 1)).2 (natCast_lt_omega0 _)

theorem chain_omega (hR : presents (· ≤ 2) false rows) {j : ℕ} (hj : 1 ≤ j) :
    rows 1 (ε_ 1 * (j : Ord)) (ε_ 1 * ω) := by
  refine RnKappaIndex.rows1_closed hR (mul_nat_lt_omega j).le fun α hα => ?_
  obtain ⟨k, hk⟩ := exists_block_above hα
  refine ⟨ε_ 1 * ((k + 1 + j : ℕ) : Ord), hk.trans_le ?_, mul_nat_lt_omega _,
    chain hR hj (by omega)⟩
  exact mul_le_mul_right (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + j)) _

theorem mul_nat_strictMono {j k : ℕ} (h : j < k) : ε_ 1 * (j : Ord) < ε_ 1 * (k : Ord) :=
  (mul_lt_mul_iff_right₀ (epsilon_pos 1)).2 (by exact_mod_cast h)

theorem nat_lt_of_mul_lt {j k : ℕ} (h : ε_ 1 * (j : Ord) < ε_ 1 * (k : Ord)) : j < k := by
  by_contra hjk
  exact (not_lt.2 (mul_le_mul_right (by exact_mod_cast not_lt.1 hjk) _)) h

/-- Inside a block, no point reaches the block end. -/
theorem inside_block (hR : presents (· ≤ 2) false rows) :
    ∀ j : ℕ, 1 ≤ j → ∀ b : Ord, 0 < b → b < ε_ 1 →
      ¬ rows 1 (ε_ 1 * (j : Ord) + b) (ε_ 1 * ((j + 1 : ℕ) : Ord)) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro b hb0 hbE h
    simp only [Nat.cast_one, mul_one] at h
    rw [eps_mul_succ, Nat.cast_one, mul_one] at h
    by_cases hb : P + 1 ≤ b
    · have key := translate hR (eps_one_openWall hR) eps_one_principal one_lt_eps_one
        P_lt_eps_one hb hbE.le (fun z hz hz' => by
          have hd := offset_eq hz
          rw [← hd] at hz' ⊢
          exact eps_one_reach hR ((add_lt_add_iff_left _).1 hz')) (Or.inl rfl)
      exact eps_one_openWall hR b hbE (ε_ 1) le_rfl (key.1 h)
    · have hbP : b ≤ wT + eT := by
        have := Order.lt_add_one_iff.1 (not_le.1 hb)
        rwa [P_eq'] at this
      have hint := RnAnFamily.interior_of_iso hR (eps_one_openWall hR) (eps_one_isoE hR) hb0 hbP
      apply hint
      refine RnUpperWitness.rows1_between' hR ?_ ?_ h
      · calc ε_ 1 + b ≤ ε_ 1 + (wT + eT) := (add_le_add_iff_left _).2 hbP
          _ = ε_ 1 + wT + eT := (add_assoc _ _ _).symm
          _ ≤ ε_ 1 + wT + eT + 1 := le_self_add
      · calc ε_ 1 + wT + eT + 1 = ε_ 1 + (P + 1) := by
              rw [P_eq', add_assoc (ε_ 1) wT eT, add_assoc (ε_ 1) (wT + eT) 1]
          _ ≤ ε_ 1 + ε_ 1 := (add_le_add_iff_left _).2 (Order.add_one_le_of_lt P_lt_eps_one)
  | succ j hj ih =>
    intro b hb0 hbE h
    have hx : P + 1 ≤ ε_ 1 * (j : Ord) + b :=
      ((Order.add_one_le_of_lt P_lt_eps_one).trans (le_eps_mul hj)).trans le_self_add
    have hxx' : ε_ 1 * (j : Ord) + b ≤ ε_ 1 * ((j + 1 : ℕ) : Ord) := by
      rw [eps_mul_succ']; exact (add_le_add_iff_left _).2 hbE.le
    have hreach : ∀ z, ε_ 1 ≤ z → z < ε_ 1 + ε_ 1 * ((j + 1 : ℕ) : Ord) → rows 1 (ε_ 1) z := by
      intro z hz hz'
      rw [← eps_mul_succ] at hz'
      have := chain hR (le_refl 1) (show 1 ≤ j + 1 + 1 by omega)
      simp only [Nat.cast_one, mul_one] at this
      exact RnUpperWitness.rows1_between' hR hz hz'.le this
    have key := translate hR (eps_one_openWall hR) eps_one_principal one_lt_eps_one
      P_lt_eps_one hx hxx' hreach (Or.inl rfl)
    have e1 : ε_ 1 * ((j + 1 : ℕ) : Ord) + b = ε_ 1 + (ε_ 1 * (j : Ord) + b) := by
      rw [eps_mul_succ, add_assoc]
    have e2 : ε_ 1 * ((j + 1 + 1 : ℕ) : Ord) = ε_ 1 + ε_ 1 * ((j + 1 : ℕ) : Ord) :=
      eps_mul_succ _ (j + 1)
    rw [e1, e2] at h
    exact ih b hb0 hbE (key.1 h)

/-- **Reachers.**  Below `ε₁·ω`, a point that reaches past the end of its block is a block
root. -/
theorem reacher_eq (hR : presents (· ≤ 2) false rows) {u y Y : Ord} (_huY : u < Y) (hYy : Y ≤ y)
    (hYmul : ∀ j : ℕ, ε_ 1 * (j : Ord) ≤ u → ε_ 1 * ((j + 1 : ℕ) : Ord) ≤ Y)
    (hu : u < ε_ 1 * ω) (h : rows 1 u y) : ∃ j : ℕ, 1 ≤ j ∧ u = ε_ 1 * (j : Ord) := by
  have hE0 : ε_ 1 ≠ 0 := (epsilon_pos 1).ne'
  obtain ⟨n, hn⟩ := lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt hE0).1 hu)
  have hdm := Ordinal.div_add_mod u (ε_ 1)
  rw [hn] at hdm
  set b := u % ε_ 1 with hb
  have hbE : b < ε_ 1 := Ordinal.mod_lt u hE0
  have hnu : ε_ 1 * (n : Ord) ≤ u := by rw [← hdm]; exact le_self_add
  have hY := hYmul n hnu
  have huE : u < ε_ 1 * ((n + 1 : ℕ) : Ord) := by
    rw [← hdm, eps_mul_succ']; exact (add_lt_add_iff_left _).2 hbE
  have hreach : rows 1 u (ε_ 1 * ((n + 1 : ℕ) : Ord)) :=
    RnUpperWitness.rows1_between' hR huE.le (hY.trans hYy) h
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.cast_zero, mul_zero, zero_add] at hdm
    simp only [zero_add, Nat.cast_one, mul_one] at hreach
    exact absurd hreach (eps_one_openWall hR u (by rw [← hdm]; exact hbE) _ le_rfl)
  · rcases eq_zero_or_pos b with hb0 | hb0
    · exact ⟨n, hn0, by rw [← hdm, hb0, add_zero]⟩
    · rw [← hdm] at hreach
      exact absurd hreach (inside_block hR n hn0 b hb0 hbE)

theorem level_lt : ε_ 1 * (ω + 1) < ε_ (ω ^ ((1 : ℕ) : Ord)) := by
  have h := RnSigmaOmegaOmega.gap 0
  simpa using h

theorem lt_level_of {x : Ord} (hx : x < ε_ 1 * ω + ε_ 1) : x < ε_ (ω ^ ((1 : ℕ) : Ord)) :=
  (lt_of_lt_of_eq hx (mul_add_one _ _).symm).trans level_lt

theorem root_succ_lt_omega (j : ℕ) : ε_ 1 * (j : Ord) + 1 < ε_ 1 * ω :=
  (((add_lt_add_iff_left _).2 one_lt_eps_one).trans_eq (eps_mul_succ' _ j).symm).trans
    (mul_nat_lt_omega (j + 1))

theorem hYmul_nat {k : ℕ} : ∀ u < ε_ 1 * (k : Ord), ∀ j : ℕ, ε_ 1 * (j : Ord) ≤ u →
    ε_ 1 * ((j + 1 : ℕ) : Ord) ≤ ε_ 1 * (k : Ord) := by
  intro u hu j hj
  have : j < k := nat_lt_of_mul_lt (hj.trans_lt hu)
  exact mul_le_mul_right (by exact_mod_cast this) _

/-- **Block roots are no row-two sources** of points up to which they reach. -/
theorem rootSource (hR : presents (· ≤ 2) false rows) {j : ℕ} (hj : 1 ≤ j) {y : Ord}
    (hjy : ε_ 1 * (j : Ord) + 1 < y)
    (hreach : ∀ z, ε_ 1 * (j : Ord) ≤ z → z < y → rows 1 (ε_ 1 * (j : Ord)) z) :
    ¬ rows 2 (ε_ 1 * (j : Ord)) y := by
  refine not_rows2_of_reach_param hR (p := ε_ 1 * ((j - 1 : ℕ) : Ord))
    (mul_nat_strictMono (by omega)) hjy hreach fun x hpx hxs hxr => ?_
  obtain ⟨i, hi, rfl⟩ := reacher_eq hR hxs le_rfl (hYmul_nat x hxs)
    (hxs.trans (mul_nat_lt_omega j)) hxr
  have h1 := nat_lt_of_mul_lt hpx
  have h2 := nat_lt_of_mul_lt hxs
  omega

/-! ### 4. Constant atoms above block roots -/

/-- Points below a block root `Y` (`Y = ε₁·k` or `ε₁·ω`) see `[Y, Y + B)` uniformly. -/
theorem constAbove_root (hR : presents (· ≤ 2) false rows) {Y B : Ord}
    (hYω : Y ≤ ε_ 1 * ω)
    (hYmul : ∀ u < Y, ∀ j : ℕ, ε_ 1 * (j : Ord) ≤ u → ε_ 1 * ((j + 1 : ℕ) : Ord) ≤ Y)
    (hroot : ∀ j : ℕ, 1 ≤ j → ε_ 1 * (j : Ord) < Y → ∀ y, Y ≤ y → y < Y + B →
      rows 1 (ε_ 1 * (j : Ord)) y ∧ ¬ rows 2 (ε_ 1 * (j : Ord)) y) :
    ConstAbove rows Y B := by
  intro u hu y z hy hy' hz hz'
  by_cases hroot' : ∃ j : ℕ, 1 ≤ j ∧ u = ε_ 1 * (j : Ord)
  · obtain ⟨j, hj, rfl⟩ := hroot'
    obtain ⟨h1, h2⟩ := hroot j hj hu y hy hy'
    obtain ⟨h1', h2'⟩ := hroot j hj hu z hz hz'
    exact ⟨iff_of_true h1 h1', iff_of_false h2 h2'⟩
  · have hno : ∀ w, Y ≤ w → ¬ rows 1 u w := fun w hw hr =>
      hroot' (reacher_eq hR hu hw (hYmul u hu) (hu.trans_le hYω) hr)
    exact ⟨iff_of_false (hno y hy) (hno z hz),
      iff_of_false (fun h => hno y hy (rows2_rows1 hR h)) (fun h => hno z hz (rows2_rows1 hR h))⟩

theorem hYmul_omega : ∀ u < ε_ 1 * ω, ∀ j : ℕ, ε_ 1 * (j : Ord) ≤ u →
    ε_ 1 * ((j + 1 : ℕ) : Ord) ≤ ε_ 1 * ω := fun _ _ j _ => (mul_nat_lt_omega (j + 1)).le

/-- Block roots below `ε₁·k` reach `[ε₁·k, ε₁·k + ε₁)` and are no row-two sources there. -/
theorem hroot_nat (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 1 ≤ k) :
    ∀ j : ℕ, 1 ≤ j → ε_ 1 * (j : Ord) < ε_ 1 * (k : Ord) → ∀ y, ε_ 1 * (k : Ord) ≤ y →
      y < ε_ 1 * (k : Ord) + ε_ 1 →
      rows 1 (ε_ 1 * (j : Ord)) y ∧ ¬ rows 2 (ε_ 1 * (j : Ord)) y := by
  intro j hj hjk y hy hy'
  have hjk' : j ≤ k := (nat_lt_of_mul_lt hjk).le
  have hreach : ∀ z, ε_ 1 * (j : Ord) ≤ z → z < ε_ 1 * (k : Ord) + ε_ 1 →
      rows 1 (ε_ 1 * (j : Ord)) z := by
    intro z hz hz'
    rcases lt_or_ge z (ε_ 1 * (k : Ord)) with hzk | hzk
    · exact RnUpperWitness.rows1_between' hR hz hzk.le (chain hR hj hjk')
    · have hd := offset_eq hzk
      rw [← hd] at hz' ⊢
      exact RnUpperWitness.rows1_trans' hR (chain hR hj hjk')
        ((eps_one_blocks hR k hk).2 _ ((add_lt_add_iff_left _).1 hz'))
  refine ⟨hreach y (hjk.le.trans hy) hy', ?_⟩
  have hy1 : y + 1 < ε_ 1 * (k : Ord) + ε_ 1 := by
    have hd := offset_eq hy
    rw [← hd] at hy' ⊢
    rw [add_assoc]
    exact (add_lt_add_iff_left _).2 (eps_one_lim _ ((add_lt_add_iff_left _).1 hy'))
  refine RnUpperWitness.not_rows2_of_reach_m hR le_rfl ?_ (hjk.trans_le hy) ?_
  · exact lt_level_of (hjk.trans (mul_nat_lt_omega k) |>.trans_le le_self_add)
  · simpa using hreach (y + 1) ((hjk.le.trans hy).trans le_self_add) hy1

/-- Block roots below `ε₁·ω` reach `[ε₁·ω, ε₁·ω + B)` and are no row-two sources there, as
soon as `ε₁·ω` reaches every point of `[ε₁·ω, ε₁·ω + B)`. -/
theorem hroot_omega (hR : presents (· ≤ 2) false rows) {B : Ord}
    (htop : ∀ a < B, rows 1 (ε_ 1 * ω) (ε_ 1 * ω + a)) :
    ∀ j : ℕ, 1 ≤ j → ε_ 1 * (j : Ord) < ε_ 1 * ω → ∀ y, ε_ 1 * ω ≤ y → y < ε_ 1 * ω + B →
      rows 1 (ε_ 1 * (j : Ord)) y ∧ ¬ rows 2 (ε_ 1 * (j : Ord)) y := by
  intro j hj _ y hy hy'
  have hreach : ∀ z, ε_ 1 * (j : Ord) ≤ z → z < ε_ 1 * ω + B → rows 1 (ε_ 1 * (j : Ord)) z := by
    intro z hz hz'
    rcases lt_or_ge z (ε_ 1 * ω) with hzk | hzk
    · exact RnUpperWitness.rows1_between' hR hz hzk.le (chain_omega hR hj)
    · have hd := offset_eq hzk
      rw [← hd] at hz' ⊢
      exact RnUpperWitness.rows1_trans' hR (chain_omega hR hj)
        (htop _ ((add_lt_add_iff_left _).1 hz'))
  refine ⟨hreach y ((mul_nat_lt_omega j).le.trans hy) hy', ?_⟩
  have hjy : ε_ 1 * (j : Ord) + 1 < y := (root_succ_lt_omega j).trans_le hy
  exact rootSource hR hj hjy fun z hz hzy => hreach z hz (hzy.trans hy')

/-! ### 5. The top block -/

/-- **The remaining hypothesis.**  `ε₁·ω` is no row-two source of `ε₁·ω + λ` for limit
offsets `0 < λ < ε₁` up to which it reaches (Wilken: `Succ₂(ε₁·ω) = {ε₁·ω, ε₁·(ω+1)}`). -/
def LimitAtoms (rows : Rows) : Prop :=
  ∀ l : Ord, 0 < l → l < ε_ 1 → (∀ o < l, o + 1 < l) →
    rows 1 (ε_ 1 * ω) (ε_ 1 * ω + l) → ¬ rows 2 (ε_ 1 * ω) (ε_ 1 * ω + l)

theorem omega_principal : IsPrincipal (· + ·) (ε_ 1 * ω) := by
  have h := isPrincipal_add_omega0_opow (ε_ 1 + 1)
  rwa [opow_add, opow_one, omega0_opow_epsilon] at h

theorem one_lt_omega_mul : (1 : Ord) < ε_ 1 * ω :=
  one_lt_eps_one.trans_le (Ordinal.le_mul_left _ omega0_pos)

theorem omega_not_succ : ∀ z : Ord, z + 1 ≠ ε_ 1 * ω :=
  not_succ_of_principal omega_principal one_lt_omega_mul

/-- **`ε₁·ω ≤₁ ε₁·ω + c`** for every `c < ε₁`, under `LimitAtoms`. -/
theorem eps_one_top (hR : presents (· ≤ 2) false rows) (hT : LimitAtoms rows) :
    ∀ c < ε_ 1, rows 1 (ε_ 1 * ω) (ε_ 1 * ω + c) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
  intro hc
  have hX0 : 0 < ε_ 1 * ω := zero_lt_one.trans one_lt_omega_mul
  have hXlev : ε_ 1 * ω < ε_ (ω ^ ((1 : ℕ) : Ord)) := lt_level_of (lt_add_pos _ (epsilon_pos 1))
  -- the zero atoms of `ε₁·ω` below `c`
  have hzeroX : ∀ c', c' < c → 0 < c' → ¬ rows 2 (ε_ 1 * ω) (ε_ 1 * ω + c') := by
    intro c' hc' hc'0
    by_cases h1 : c' + 1 < c
    · refine RnUpperWitness.not_rows2_of_reach_m hR le_rfl hXlev (lt_add_pos _ hc'0) ?_
      rw [Nat.cast_one, add_assoc]
      exact ih (c' + 1) h1 (h1.trans hc)
    · by_cases hs : ∃ z, z + 1 = c'
      · obtain ⟨z, rfl⟩ := hs
        rw [← add_assoc]
        exact RnAnFamily.not_rows2_succ_target hR omega_not_succ
      · refine hT c' hc'0 (hc'.trans hc) (fun o ho => ?_) (ih c' hc' (hc'.trans hc))
        rcases (Order.add_one_le_of_lt ho).lt_or_eq with h2 | h2
        · exact h2
        · exact absurd ⟨o, h2⟩ hs
  refine rows1_of_copies hR hX0 fun γ hγ => ?_
  obtain ⟨K, hK⟩ := exists_block_above hγ
  have hk1 : 1 ≤ K + 1 := by omega
  set k := K + 1 with hk
  have hblkk := (eps_one_blocks hR k hk1).2
  have hkE : ∀ a < ε_ 1, ε_ 1 * (k : Ord) + a < ε_ 1 * ω := fun a ha =>
    (((add_lt_add_iff_left _).2 ha).trans_eq (eps_mul_succ' _ k).symm).trans
      (mul_nat_lt_omega _)
  refine ⟨ε_ 1 * (k : Ord), hK, (hkE c hc).le, ?_, ?_⟩
  · intro a d had hdc
    have hdE : d < ε_ 1 := hdc.trans hc
    have hiso : IsoBelow rows (ε_ 1 * (k : Ord)) (ε_ 1 * ω) (d + 1) := by
      refine iso_of_zeroC hR
        (constAbove_root hR (mul_nat_lt_omega k).le hYmul_nat
          (fun j hj hjk y hy hy' => hroot_nat hR hk1 j hj hjk y hy
            (hy'.trans ((add_lt_add_iff_left _).2 hdE))))
        (constAbove_root hR le_rfl hYmul_omega
          (hroot_omega hR fun a' ha' => ih a' (ha'.trans hdc) ((ha'.trans hdc).trans hc)))
        fun c' hc' _ => ?_
      have hc'c : c' < c := hc'.trans_lt hdc
      refine ⟨iff_of_true (hblkk c' (hc'c.trans hc)) (ih c' hc'c (hc'c.trans hc)), ?_⟩
      rcases eq_zero_or_pos c' with h0 | hc'0
      · rw [h0, add_zero, add_zero]
        exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
      · refine iff_of_false ?_ (hzeroX c' hc'c hc'0)
        refine RnUpperWitness.not_rows2_of_reach_m hR le_rfl
          (lt_level_of ((mul_nat_lt_omega k).trans (lt_add_pos _ (epsilon_pos 1))))
          (lt_add_pos _ hc'0) ?_
        rw [Nat.cast_one, add_assoc]
        exact hblkk (c' + 1) (eps_one_lim _ (hc'c.trans hc))
    exact hiso a d had (lt_add_one d)
  · intro u hu a ha k' hk'
    have huk : u < ε_ 1 * (k : Ord) := hu.trans_lt hK
    by_cases hr : ∃ j : ℕ, 1 ≤ j ∧ u = ε_ 1 * (j : Ord)
    · obtain ⟨j, hj, rfl⟩ := hr
      obtain ⟨h1, h2⟩ := hroot_nat hR hk1 j hj huk (ε_ 1 * (k : Ord) + a) le_self_add
        ((add_lt_add_iff_left _).2 (ha.trans hc))
      obtain ⟨h1', h2'⟩ := hroot_omega hR (B := c) (fun a' ha' => ih a' ha' (ha'.trans hc))
        j hj (mul_nat_lt_omega j) (ε_ 1 * ω + a) le_self_add ((add_lt_add_iff_left _).2 ha)
      rcases hk' with rfl | rfl
      · exact iff_of_true h1 h1'
      · exact iff_of_false h2 h2'
    · have hnoK : ¬ rows 1 u (ε_ 1 * (k : Ord) + a) := fun h =>
        hr (reacher_eq hR huk le_self_add (hYmul_nat u huk)
          (huk.trans (mul_nat_lt_omega k)) h)
      have hnoX : ¬ rows 1 u (ε_ 1 * ω + a) := fun h =>
        hr (reacher_eq hR (huk.trans (mul_nat_lt_omega k)) le_self_add
          (hYmul_omega u (huk.trans (mul_nat_lt_omega k))) (huk.trans (mul_nat_lt_omega k)) h)
      rcases hk' with rfl | rfl
      · exact iff_of_false hnoK hnoX
      · exact iff_of_false (fun h => hnoK (rows2_rows1 hR h)) (fun h => hnoX (rows2_rows1 hR h))

/-! ### 6. `Roots rows ε₁` and the pair -/

/-- **`Roots rows ε₁`** under `LimitAtoms`. -/
theorem roots_eps_one_of (hR : presents (· ≤ 2) false rows) (hT : LimitAtoms rows) :
    RnUpperWitness.Roots rows (ε_ 1) where
  pos := epsilon_pos 1
  lim := eps_one_lim
  blk := fun k hk c hc => (eps_one_blocks hR k hk).2 c hc
  top := fun c hc => eps_one_top hR hT c hc

/-- **The pair `ε₁·ω <₂ ε₁·ω + ε₁`** under `LimitAtoms`. -/
theorem pair_eps_one_of (hR : presents (· ≤ 2) false rows) (hT : LimitAtoms rows) :
    rows 2 (ε_ 1 * ω) (ε_ 1 * ω + ε_ 1) :=
  RnUpperWitness.pair_of_roots hR (roots_eps_one_of hR hT) (m := 1) le_rfl
    (lt_level_of (lt_add_pos _ (epsilon_pos 1)))

/-- `LimitAtoms` is exactly the top field: it is equivalent to `ε₁·ω ≤₁ ε₁·ω + c` for all
`c < ε₁` (converse by the level bound of A-R1082). -/
theorem limitAtoms_iff_top (hR : presents (· ≤ 2) false rows) :
    LimitAtoms rows ↔ ∀ c < ε_ 1, rows 1 (ε_ 1 * ω) (ε_ 1 * ω + c) := by
  refine ⟨eps_one_top hR, fun htop l hl0 hlE _ _ => ?_⟩
  refine RnUpperWitness.not_rows2_of_reach_m hR le_rfl
    (lt_level_of (lt_add_pos _ (epsilon_pos 1))) (lt_add_pos _ hl0) ?_
  rw [Nat.cast_one, add_assoc]
  exact htop (l + 1) (eps_one_lim l hlE)

/-- **`Roots rows ε₁ ↔ LimitAtoms rows`**: every other field is proved. -/
theorem roots_eps_one_iff (hR : presents (· ≤ 2) false rows) :
    RnUpperWitness.Roots rows (ε_ 1) ↔ LimitAtoms rows :=
  ⟨fun h => (limitAtoms_iff_top hR).2 h.top, roots_eps_one_of hR⟩

end LogicUnity.CrossRepo.RnRootsEps

#print axioms LogicUnity.CrossRepo.RnRootsEps.rows1_of_copies
#print axioms LogicUnity.CrossRepo.RnRootsEps.not_rows2_of_reach_param
#print axioms LogicUnity.CrossRepo.RnRootsEps.inside_block
#print axioms LogicUnity.CrossRepo.RnRootsEps.reacher_eq
#print axioms LogicUnity.CrossRepo.RnRootsEps.rootSource
#print axioms LogicUnity.CrossRepo.RnRootsEps.eps_one_top
#print axioms LogicUnity.CrossRepo.RnRootsEps.roots_eps_one_of
#print axioms LogicUnity.CrossRepo.RnRootsEps.pair_eps_one_of
#print axioms LogicUnity.CrossRepo.RnRootsEps.limitAtoms_iff_top
#print axioms LogicUnity.CrossRepo.RnRootsEps.roots_eps_one_iff
