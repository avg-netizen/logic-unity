import LogicUnity.CrossRepo.RnAnFamilyPlacement
import LogicUnity.CrossRepo.RnAncestorSupply

/-!
# General laws for calibrating rooted configurations (pure R₂)

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-SHARED-CALIBRATION-draft.md`.
Setting: `presents (· ≤ 2) false rows`.

* **`hardWall_of_isLeast`** (least-top law).  Let `Q` be any property of labellings of
  `0..t` that depends only on the atomic `{≤, rows 1, rows 2}`-type of the labelling and whose
  labellings have their greatest label at `t`.  Then the least top of `Q`, when it exists, is a
  hard wall.  This is `RnHardWall.hardWall_of_valueIs` without an original code: no
  `encodeMatrix` and no validity proof are needed to obtain a hard wall.
* **`step_law`** (containment law).  If every `Q'`-labelling restricts to a `Q`-labelling with
  the same root and strictly smaller top, and every `Q`-labelling has root `≥ ρ`, then every
  `Q'`-labelling has root `≥ ρ·ω` (block law at the least top of `Q`).
* `add_nat_lt_of_rows1`: a proper row-one source lies beyond every finite successor of every
  smaller point.
* `ge_mul_opow_of_limit`: if `ε₀·ω^β ≤ x` for all `β < γ`, `γ` a limit, then `ε₀·ω^γ ≤ x`.
-/

namespace LogicUnity.CrossRepo.RnSharedCalibration

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnAnFamily
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e

/-! ### 1. The least-top law -/

/-- **Least-top law.**  The least top of a type-invariant class of labellings is a hard wall. -/
theorem hardWall_of_isLeast (hR : presents (· ≤ 2) false rows) {t : ℕ}
    (Q : (ℕ → Ord) → Prop) (hinv : ∀ u w, SameType rows (t + 1) u w → (Q u ↔ Q w))
    (hle : ∀ g, Q g → ∀ i ≤ t, g i ≤ g t)
    {V : Ord} (hV : IsLeast {x | ∃ g, Q g ∧ g t = x} V) : HardWall rows V := by
  intro u hu y hy huy
  obtain ⟨μ, hμ, hμV⟩ := hV.1
  obtain ⟨χ, hχs, hχ⟩ := definable (rows := rows) (N := t + 1) (Nat.succ_pos t) Set.univ Q
    (fun u _ w _ h => hinv u w h)
  let v : ℕ → Ord := fun _ => 0
  have hs : χ.inScope ((t + 1) + 0) := by simpa using hχs
  have hreal : RnFiniteDiagramCap.RealizedBelow rows (· ≤ 2) false (t + 1) χ v y := by
    refine ⟨fun i => μ i, fun i => ?_, ?_⟩
    · exact (hle μ hμ i (Nat.lt_succ_iff.1 i.isLt)).trans_lt (hμV ▸ hy)
    · have hT : SameType rows (t + 1) μ (RnFiniteDiagramCap.assign (fun i : Fin (t + 1) => μ i) v) :=
        sameType_of_eq fun i hi => by simp [RnFiniteDiagramCap.assign, hi]
      exact (hχ _ (Set.mem_univ _)).2 ((hinv _ _ hT).1 hμ)
  obtain ⟨ν, hνu, hνχ⟩ := (RnFiniteDiagramCap.finite_diagram_iff hR one_pos
    (show (1 : ℕ) ≤ 2 by decide) huy (t + 1) 0 χ hs v
    (fun i hi => absurd hi (Nat.not_lt_zero _))).2 hreal
  have hQ := (hχ _ (Set.mem_univ _)).1 hνχ
  have h1 := hV.2 ⟨_, hQ, rfl⟩
  have h2 : RnFiniteDiagramCap.assign ν v t < u := by
    simp only [RnFiniteDiagramCap.assign, Nat.lt_succ_self, dite_true]
    exact hνu _
  exact (not_le.2 (h2.trans_le hu)) h1

/-- The least top exists as soon as one labelling exists. -/
theorem exists_isLeast {t : ℕ} (Q : (ℕ → Ord) → Prop) (hne : ∃ g, Q g) :
    ∃ V, IsLeast {x | ∃ g, Q g ∧ g t = x} V := by
  obtain ⟨g, hg⟩ := hne
  have hS : ({x | ∃ g, Q g ∧ g t = x} : Set Ord).Nonempty := ⟨g t, g, hg, rfl⟩
  exact ⟨sInf _, csInf_mem hS, fun x hx => csInf_le' hx⟩

/-! ### 2. The containment (step) law -/

/-- **Containment law.**  Suppose
* `Q'` is kept by translation down by hard walls, its root is its least label and reaches its
  top `t'` in row one;
* every `Q'`-labelling contains a `Q`-labelling with the same root and top strictly below the
  `Q'`-top;
* `Q` is type-invariant with top `t`, and every `Q`-labelling has root `≥ ρ`.

Then every `Q'`-labelling has root `≥ ρ·ω`. -/
theorem step_law (hR : presents (· ≤ 2) false rows) {t t' : ℕ}
    {Q Q' : (ℕ → Ord) → Prop} (hinv : ∀ u w, SameType rows (t + 1) u w → (Q u ↔ Q w))
    (hle : ∀ g, Q g → ∀ i ≤ t, g i ≤ g t)
    (hshift : ∀ K g, HardWall rows K → (∀ i ≤ t', K ≤ g i) → Q' g → Q' (fun i => g i - K))
    (hle' : ∀ g, Q' g → ∀ i ≤ t', g 0 ≤ g i) (hroot' : ∀ g, Q' g → rows 1 (g 0) (g t'))
    (hcont : ∀ g, Q' g → ∃ h, Q h ∧ h 0 = g 0 ∧ h t < g t')
    {ρ : Ord} (hρ : ∀ g, Q g → ρ ≤ g 0) :
    ∀ g, Q' g → ρ * ω ≤ g 0 := by
  intro g hg
  obtain ⟨h0, hQ0, -, -⟩ := hcont g hg
  obtain ⟨V, hV⟩ := exists_isLeast (t := t) Q ⟨h0, hQ0⟩
  have hwall := hardWall_of_isLeast hR Q hinv hle hV
  have hρV : ρ ≤ V := by
    obtain ⟨μ, hμ, rfl⟩ := hV.1
    exact (hρ μ hμ).trans (hle μ hμ 0 (Nat.zero_le _))
  refine (mul_le_mul' hρV le_rfl).trans ?_
  refine ge_mul_omega hR hwall (m := t') (Q := Q') hshift ?_ hg (hle' g hg) (hroot' g hg)
  intro g' hg' htop
  obtain ⟨h, hQ, -, hlt⟩ := hcont g' hg'
  exact (not_le.2 (hlt.trans_le htop)) (hV.2 ⟨h, hQ, rfl⟩)

/-! ### 3. Room below a proper row-one source -/

/-- A proper row-one source lies beyond every finite successor of every smaller point. -/
theorem add_nat_lt_of_rows1 (hR : presents (· ≤ 2) false rows) {x y a : Ord}
    (hxy : x < y) (h : rows 1 x y) (hax : a < x) : ∀ n : ℕ, a + n < x
  | 0 => by simpa using hax
  | n + 1 => by
    have ih := add_nat_lt_of_rows1 hR hxy h hax n
    rcases (Order.add_one_le_of_lt ih).lt_or_eq with hlt | heq
    · rwa [Nat.cast_succ, ← add_assoc]
    · exfalso
      rw [← heq] at hxy h
      exact not_rows1_succ hR hxy h

/-! ### 4. Ordinal bookkeeping -/

/-- If `ε₀·ω^β ≤ x` for every `β < γ` and `γ` is a limit, then `ε₀·ω^γ ≤ x`. -/
theorem ge_mul_opow_of_limit {γ x : Ord} (hγ : Order.IsSuccLimit γ)
    (h : ∀ β < γ, eT * ω ^ β ≤ x) : eT * ω ^ γ ≤ x := by
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hd, hxd⟩ := (lt_mul_iff_of_isSuccLimit (isSuccLimit_opow one_lt_omega0 hγ)).1 hlt
  obtain ⟨β, hβ, hdβ⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hγ).1 hd
  exact (not_le.2 (hxd.trans_le (mul_le_mul' le_rfl hdβ.le))) (h β hβ)

theorem isSuccLimit_omega_mul_succ (j : ℕ) :
    Order.IsSuccLimit (ω * ((j : Ord) + 1)) := by
  rw [mul_add_one]
  exact isSuccLimit_add _ isSuccLimit_omega0

/-- `ε₀·ω^(ω·(j+1)) ≤ x` as soon as `ε₀·ω^(ω·j+m) ≤ x` for every `m`. -/
theorem ge_succ_block {j : ℕ} {x : Ord} (h : ∀ m : ℕ, eT * ω ^ (ω * (j : Ord) + m) ≤ x) :
    eT * ω ^ (ω * ((j : Ord) + 1)) ≤ x := by
  refine ge_mul_opow_of_limit (isSuccLimit_omega_mul_succ j) fun β hβ => ?_
  rw [mul_add_one] at hβ
  rcases lt_or_ge β (ω * (j : Ord)) with h0 | h0
  · exact (mul_le_mul' le_rfl (opow_le_opow_right omega0_pos (h0.le.trans le_self_add))).trans
      (h 0)
  · obtain ⟨n, hn⟩ := lt_omega0.1 (sub_lt_of_lt_add' h0 hβ)
    have e : β = ω * (j : Ord) + n := by
      rw [← hn, Ordinal.add_sub_cancel_of_le h0]
    rw [e]
    exact h n

/-- `ε₀·ω^(ω²) ≤ x` as soon as `ε₀·ω^(ω·j) ≤ x` for every `j`. -/
theorem ge_omega_sq {x : Ord} (h : ∀ j : ℕ, eT * ω ^ (ω * (j : Ord)) ≤ x) :
    eT * ω ^ (ω ^ 2) ≤ x := by
  have hlim : Order.IsSuccLimit (ω ^ 2 : Ord) := by
    rw [pow_two]
    exact isSuccLimit_mul_left isSuccLimit_omega0 omega0_pos
  refine ge_mul_opow_of_limit hlim fun β hβ => ?_
  rw [pow_two] at hβ
  obtain ⟨d, hd, hβd⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hβ
  obtain ⟨n, rfl⟩ := lt_omega0.1 hd
  exact (mul_le_mul' le_rfl (opow_le_opow_right omega0_pos hβd.le)).trans (h n)

end LogicUnity.CrossRepo.RnSharedCalibration

#print axioms LogicUnity.CrossRepo.RnSharedCalibration.hardWall_of_isLeast
#print axioms LogicUnity.CrossRepo.RnSharedCalibration.step_law
