import LogicUnity.CrossRepo.RoadCrossRootMainOrdParMain
import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysDefin

/-! Scratch checks for `ordinal-systems` and `ordinal-parameters`: small systems, solved by hand and proved from the definitions. -/

namespace LogicUnity.CrossRepo.OrdPar
open Ordinal
open LogicUnity.CrossRepo.OrdSys

set_option autoImplicit false
universe u

/-- The values a, b, c at 0, 1, 2, else 0. -/
def v3 (a b c : Ordinal.{u}) (i : ℕ) : Ordinal.{u} := if i = 0 then a else if i = 1 then b else if i = 2 then c else 0

theorem v3_le {a b c : Ordinal.{u}} {x : ℕ → Ordinal.{u}} : (∀ i, v3 a b c i ≤ x i) ↔ a ≤ x 0 ∧ b ≤ x 1 ∧ c ≤ x 2 := by
  constructor
  · intro H; exact ⟨H 0, H 1, H 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    unfold v3; split_ifs with e0 e1 e2
    exacts [e0 ▸ h0, e1 ▸ h1, e2 ▸ h2, zero_le]

/-- The form of all checks: solutions v ∈ M, everything above one of them, pairwise not below each other. -/
theorem min_of {P : (ℕ → Ordinal.{u}) → Prop} {M : Set (ℕ → Ordinal.{u})} (h1 : ∀ m ∈ M, P m) (h2 : ∀ x, P x → ∃ m ∈ M, ∀ a, m a ≤ x a)
    (h3 : ∀ m ∈ M, ∀ m' ∈ M, (∀ a, m' a ≤ m a) → m' = m) (x : ℕ → Ordinal.{u}) : (P x ∧ ∀ y, P y → (∀ a, y a ≤ x a) → y = x) ↔ x ∈ M := by
  constructor
  · rintro ⟨hx, H⟩
    obtain ⟨m, hm, l⟩ := h2 x hx
    exact H m (h1 m hm) l ▸ hm
  · intro hx
    refine ⟨h1 x hx, fun y hy l => ?_⟩
    obtain ⟨m, hm, l'⟩ := h2 y hy
    have := h3 x hx m hm fun a => (l' a).trans (l a)
    subst this
    exact funext fun a => le_antisymm (l a) (l' a)

/-- "not x + y = z": the minimal solutions are (1,0,0), (0,1,0), (0,0,1). -/
theorem ex_add (x : ℕ → Ordinal.{u}) : MinSol [(.add 0 1 2, false)] x ↔ x ∈ ({v3 1 0 0, v3 0 1 0, v3 0 0 1} : Set (ℕ → Ordinal.{u})) := by
  have s (x : ℕ → Ordinal.{u}) : Sol [(.add 0 1 2, false)] x ↔ x 0 + x 1 ≠ x 2 := by simp [Sol, Atom.holds]
  refine min_of (P := Sol [(.add 0 1 2, false)]) ?_ ?_ ?_ x
  · rintro m (rfl | rfl | rfl) <;> rw [s] <;> simp [v3]
  · intro x hx
    rw [s] at hx
    by_cases a : x 0 = 0
    · by_cases b : x 1 = 0
      · refine ⟨_, .inr (.inr rfl), v3_le.mpr ⟨zero_le, zero_le, Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr fun c => hx ?_)⟩⟩
        rw [a, b, c, add_zero]
      · exact ⟨_, .inr (.inl rfl), v3_le.mpr ⟨zero_le, Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr b), zero_le⟩⟩
    · exact ⟨_, .inl rfl, v3_le.mpr ⟨Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr a), zero_le, zero_le⟩⟩
  · have n : ¬ (1 : Ordinal.{u}) ≤ 0 := not_le.mpr zero_lt_one
    rintro m (rfl | rfl | rfl) m' (rfl | rfl | rfl) H <;> first | rfl | exact absurd (H 0) (by simpa [v3] using n) | exact absurd (H 1) (by simpa [v3] using n) | exact absurd (H 2) (by simpa [v3] using n)

/-- "x ≠ 0 and x + y = y": the only minimal solution is (1, ω). So + alone forces ω. -/
theorem ex_abs (x : ℕ → Ordinal.{u}) : MinSol [(.add 0 0 0, false), (.add 0 1 1, true)] x ↔ x ∈ ({v3 1 ω 0} : Set (ℕ → Ordinal.{u})) := by
  have s (x : ℕ → Ordinal.{u}) : Sol [(.add 0 0 0, false), (.add 0 1 1, true)] x ↔ x 0 ≠ 0 ∧ x 0 + x 1 = x 1 := by
    have z : x 0 + x 0 = x 0 ↔ x 0 = 0 := by
      conv_lhs => rhs; rw [← add_zero (x 0)]
      exact add_right_inj _
    simp [Sol, Atom.holds, z]
  refine min_of (P := Sol [(.add 0 0 0, false), (.add 0 1 1, true)]) ?_ ?_ ?_ x
  · rintro m rfl; rw [s]; exact ⟨by simp [v3], by change 1 + ω = ω; exact one_add_of_omega0_le (le_refl ω)⟩
  · intro x hx
    obtain ⟨a, b⟩ := (s x).mp hx
    have a := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr a)
    refine ⟨_, rfl, v3_le.mpr ⟨a, not_lt.mp fun l => ?_, zero_le⟩⟩
    have : 1 + x 1 ≤ x 1 := (add_le_add_left a _).trans b.le
    obtain ⟨n, e⟩ := lt_omega0.mp l
    rw [e, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at this
    omega
  · rintro m rfl m' rfl _; rfl

/-! ### With a parameter -/

theorem good_om {α : Ordinal.{u}} (h : Good α) : 1 < α ∧ ω ≤ α := by
  obtain ⟨h1, h2⟩ := (good_iff α).mp h
  refine ⟨h1, ?_⟩
  have := h2 0 1 h1
  rw [pow_zero, opow_one, one_mul] at this; exact this.le

/-- "α < y" has over a good α the only minimal solution α + 1. -/
theorem ex_succ (α : Ordinal.{u}) (x : ℕ → Ordinal.{u}) : MinP 1 [(.lt 0 1, true)] (fun _ => α) x ↔ x ∈ ({v3 α (α + 1) 0} : Set (ℕ → Ordinal.{u})) := by
  have s (x : ℕ → Ordinal.{u}) : SolP 1 [(.lt 0 1, true)] (fun _ => α) x ↔ α < x 1 ∧ x 0 = α := by
    simp only [SolP, Sol, List.mem_singleton, forall_eq, Atom.holds, iff_true, Nat.lt_one_iff]
    exact ⟨fun h => ⟨h.2 ▸ h.1, h.2⟩, fun h => ⟨h.2.symm ▸ h.1, h.2⟩⟩
  refine min_of (P := SolP 1 [(.lt 0 1, true)] (fun _ => α)) ?_ ?_ ?_ x
  · rintro m rfl; rw [s]; exact ⟨Order.lt_add_one_iff.mpr le_rfl, rfl⟩
  · intro x hx
    obtain ⟨a, b⟩ := (s x).mp hx
    exact ⟨_, rfl, v3_le.mpr ⟨b.ge, Order.add_one_le_of_lt a, zero_le⟩⟩
  · rintro m rfl m' rfl _; rfl

/-- "y + z = α" has over a good α the minimal solutions (0, α) and (α, 0). -/
theorem ex_split {α : Ordinal.{u}} (h : Good α) (x : ℕ → Ordinal.{u}) :
    MinP 1 [(.add 1 2 0, true)] (fun _ => α) x ↔ x ∈ ({v3 α 0 α, v3 α α 0} : Set (ℕ → Ordinal.{u})) := by
  have p : 0 < α := zero_lt_one.trans (good_om h).1
  have s (x : ℕ → Ordinal.{u}) : SolP 1 [(.add 1 2 0, true)] (fun _ => α) x ↔ x 1 + x 2 = α ∧ x 0 = α := by
    simp only [SolP, Sol, List.mem_singleton, forall_eq, Atom.holds, iff_true, Nat.lt_one_iff]
    exact ⟨fun h => ⟨h.1.trans h.2, h.2⟩, fun h => ⟨h.1.trans h.2.symm, h.2⟩⟩
  refine min_of (P := SolP 1 [(.add 1 2 0, true)] (fun _ => α)) ?_ ?_ ?_ x
  · rintro m (rfl | rfl) <;> rw [s] <;> simp [v3]
  · intro x hx
    obtain ⟨a, b⟩ := (s x).mp hx
    by_cases l : α ≤ x 1
    · exact ⟨_, .inr rfl, v3_le.mpr ⟨b.ge, l, zero_le⟩⟩
    · refine ⟨_, .inl rfl, v3_le.mpr ⟨b.ge, zero_le, not_lt.mp fun l' => ?_⟩⟩
      obtain ⟨γ, -, e⟩ := h
      have := isPrincipal_add_omega0_opow (ω ^ (ω : Ordinal.{u}) * γ) (e ▸ not_le.mp l) (e ▸ l')
      rw [← e] at this
      exact absurd a this.ne
  · rintro m (rfl | rfl) m' (rfl | rfl) H
    · rfl
    · exact absurd (show α ≤ 0 from H 1) (not_le.mpr p)
    · exact absurd (show α ≤ 0 from H 2) (not_le.mpr p)
    · rfl

/-- "y·ω = α" has no solution over a good α, and one over ω^(ω^ω + 1), which is not good. -/
theorem ex_root : (∀ α : Ordinal.{u}, Good α → ¬ ∃ x, SolP 1 [(.mul 0 1 0, true)] (fun _ => α) x) ∧
    (∃ x, SolP 1 [(.mul 0 1 0, true)] (fun _ => (ω : Ordinal.{u}) ^ (ω ^ (ω : Ordinal.{u}) + 1)) x) ∧ ¬ Good ((ω : Ordinal.{u}) ^ (ω ^ (ω : Ordinal.{u}) + 1)) := by
  have A (α : Ordinal.{u}) (hα : Good α) : ¬ ∃ x, SolP 1 [(.mul 0 1 0, true)] (fun _ => α) x := by
    rintro ⟨x, h1, h2⟩
    have h1 : x 1 * ω ^ (ω ^ 0 : Ordinal.{u}) = x 0 := (h1 _ (List.mem_singleton.mpr rfl)).mpr rfl
    have e : x 0 = α := h2 0 Nat.one_pos
    rw [e] at h1
    have p : 0 < α := zero_lt_one.trans (good_om hα).1
    have l : x 1 < α := by
      rw [← h1, pow_zero, opow_one]
      have z : 0 < x 1 := pos_iff_ne_zero.mpr fun z => p.ne' (by rw [← h1, z, zero_mul])
      conv_lhs => rw [← mul_one (x 1)]
      exact mul_lt_mul_of_pos_left one_lt_omega0 z
    exact absurd h1 (((good_iff α).mp hα).2 0 _ l).ne
  have B : ∃ x, SolP 1 [(.mul 0 1 0, true)] (fun _ => (ω : Ordinal.{u}) ^ (ω ^ (ω : Ordinal.{u}) + 1)) x := by
    refine ⟨v3 (ω ^ (ω ^ (ω : Ordinal.{u}) + 1)) (ω ^ (ω ^ (ω : Ordinal.{u}))) 0, fun f hf => ?_, fun i hi => ?_⟩
    · rw [List.mem_singleton.mp hf]
      refine iff_of_true ?_ rfl
      change ω ^ (ω ^ (ω : Ordinal.{u})) * ω ^ (ω ^ 0 : Ordinal.{u}) = ω ^ (ω ^ (ω : Ordinal.{u}) + 1)
      rw [pow_zero, opow_add]
    · obtain rfl := Nat.lt_one_iff.mp hi; rfl
  exact ⟨A, B, fun h => A _ h B⟩

/-- Equal parameters are not covered by `Par`: the values must increase. -/
theorem par_ne {α : ℕ → Ordinal.{u}} (h : Par 2 α) : α 0 ≠ α 1 := (h.2 1 (by norm_num) 0 (by norm_num)).ne

#print axioms ex_add
#print axioms ex_abs
#print axioms ex_succ
#print axioms ex_split
#print axioms ex_root
#print axioms minSol_iff
#print axioms pull_down
#print axioms bound_sharp
#print axioms mul_def
#print axioms solv_primrec
#print axioms ord_onto
#print axioms ord_append
#print axioms ord_mul
#print axioms minP_iff
#print axioms solvP_same
#print axioms good_max
#print axioms club_form
#print axioms club_max
end LogicUnity.CrossRepo.OrdPar
