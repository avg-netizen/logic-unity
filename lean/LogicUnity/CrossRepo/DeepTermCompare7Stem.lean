import LogicUnity.CrossRepo.DeepTermCompare7Fix

/-! # The copy-chain stems in transfinite Veblen form

A copy chain over the empty body, with nodes of values `a₁, …, aₙ` under its heads (innermost
first), has the stem `lit γ`, `γ = ω^a₁ + ⋯ + ω^aₙ` (`DeepCalibration.deepStem_lit`). Over a
calibrated pair `(h, g)`:

* `lit_limit_val`: at a limit `γ`, `lit γ g s` is the least point of `FixAll γ h` above `s`
  (the next point of `φ(1@γ)`);
* `E_succ_val`, `E_zero_val`, **`lit_succ_val`**: `lit (q+1) g s` is the least value of
  `Sec q h (ω^ω^s)` above `s` — the transfinite form of `VeblenLink.B_next_Sec`;
* **`it_lit_limit`**: for `γ ≥ 1` and a limit `α`, `it (lit γ) α g` steps in the range of
  `Sec γ h α` (the stem iterated `α` times, as a marker body with count `v` iterates it
  `ω^v` times);
* `it_lit_lim_succ`: at a limit `γ`, the same for every `α ≠ 0` (successor iterations of the
  supremum stay in one block).

So the conjectured marker value of A-R1026 holds in this corrected form: the position is `γ`
for every `γ` (not `γ+1` at infinite successors), with coefficient `1` for limit `γ` and
count `0`, `ω^ω^s` at position `γ-1` for successor `γ` and count `0`, and `ω^v` for count
`v ≠ 0`. -/
namespace LogicUnity.CrossRepo.DeepTermCompare7

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA hiding O
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA5
open LogicUnity.Lanes.OpusA4 hiding Good
open LogicUnity.CrossRepo.DepthHierarchy (D E D_zero D_succ D_limit E_zero E_succ good_depth
  range_limit)
open LogicUnity.CrossRepo.DepthLimits (supE supE_least_common iter_supE supE_delta)
open LogicUnity.CrossRepo.DeepCalibration (lit lit_E lit_delta lit_raises iter_agree agree_goodIn
  goodIn_iter_good goodIn_iter_supE)
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSem (Sec Diag FixAll sec_zero_coef sec_normal
  sec_pos mem_range_sec sec_fix diag_normal diag_eq_self_iff)

variable {h g : O → O}

/-- **A limit literal depth reads the next point of `FixAll γ`.** -/
theorem lit_limit_val {γ : O} (lγ : IsSuccLimit γ) (c : Calibrates h g) (s : O) :
    IsLeast {z : O | s < z ∧ FixAll γ h z} (lit γ g s) := by
  rw [(lit_E γ c).2 lγ]
  have H := supE_least_common c lγ s
  have e : {z : O | s < z ∧ FixAll γ h z} = {z : O | s < z ∧ ∀ i < γ, D i h z = z} := by
    ext z; simp only [Set.mem_setOf_eq, depths_iff_fixAll c lγ z]
  rw [e]; exact H

/-- `E (δ+1) g s` is the least value of `Sec (1+δ) h (ω^ω^s)` above `s`. -/
theorem E_succ_val (δ : O) (c : Calibrates h g) (s : O) :
    IsLeast {z : O | s < z ∧ z ∈ Set.range (Sec (1+δ) h (ω^ω^s))} (E (δ+1) g s) := by
  rw [E_succ]
  have H := (calibrationG (good_depth δ) c (ω^ω^s)).2.1 (opow_limit s) s
  rw [Lv_D_eq_sec δ c (opow_limit s)] at H
  exact H

/-- `E 0 g s = B 1 g s` is the least value of `Sec 0 h (ω^ω^s)` above `s`. -/
theorem E_zero_val (c : Calibrates h g) (s : O) :
    IsLeast {z : O | s < z ∧ z ∈ Set.range (Sec 0 h (ω^ω^s))} (E 0 g s) := by
  rw [E_zero]
  have H := LogicUnity.CrossRepo.VeblenLink.B_next_Sec c s 0
  rw [TransfiniteVeblenCodeFinite.fin_sec_eq 0 c.normal c.positive, Nat.cast_zero] at H
  exact H

/-- **A successor literal depth.** `lit (q+1) g s` is the least value of `Sec q h (ω^ω^s)`
above `s`. -/
theorem lit_succ_val (q : O) (c : Calibrates h g) (s : O) :
    IsLeast {z : O | s < z ∧ z ∈ Set.range (Sec q h (ω^ω^s))} (lit (q+1) g s) := by
  rcases lt_or_ge q ω with fin | inf
  · obtain ⟨n, rfl⟩ := lt_omega0.1 fin
    have nl : ¬ IsSuccLimit (n : O) := fun hl =>
      (not_le.2 (natCast_lt_omega0 n)) (omega0_le_of_isSuccLimit hl)
    have e1 : (n : O) + 1 = 1 + n := by exact_mod_cast Nat.add_comm n 1
    rw [e1, (lit_E (n : O) c).1 nl]
    cases n with
    | zero => rw [Nat.cast_zero]; exact E_zero_val c s
    | succ m =>
      have H := E_succ_val (m : O) c s
      rwa [show (1 : O) + m = ((m+1 : ℕ) : O) by push_cast; exact_mod_cast Nat.add_comm 1 m,
        show ((m : O) + 1) = ((m+1 : ℕ) : O) by push_cast; rfl] at H
  · have nl : ¬ IsSuccLimit (q+1) := not_limit_succ q
    have e : 1 + (q+1) = q+1 := one_add_of_omega0_le (inf.trans le_self_add)
    have L := (lit_E (q+1) c).1 nl
    rw [e] at L
    rw [L]
    have H := E_succ_val q c s
    rwa [one_add_of_omega0_le inf] at H

/-- A non-limit `γ ≥ 1` is `1+β` for a non-limit `β`. -/
theorem nonlimit_one_add {γ : O} (hγ : 1 ≤ γ) (nl : ¬ IsSuccLimit γ) :
    ∃ β, ¬ IsSuccLimit β ∧ 1 + β = γ := by
  rcases lt_or_ge γ ω with fin | inf
  · obtain ⟨n, rfl⟩ := lt_omega0.1 fin
    cases n with
    | zero => exact absurd hγ (by simp)
    | succ m =>
      refine ⟨m, fun hl => (not_le.2 (natCast_lt_omega0 m)) (omega0_le_of_isSuccLimit hl), ?_⟩
      push_cast; exact_mod_cast Nat.add_comm 1 m
  · exact ⟨γ, nl, one_add_of_omega0_le inf⟩

/-- **The stem iterated a limit number of times.** For `γ ≥ 1` and a limit `α`,
`it (lit γ) α g` steps in the range of `Sec γ h α`. -/
theorem it_lit_limit {γ : O} (hγ : 1 ≤ γ) (c : Calibrates h g) {α : O} (hα : IsSuccLimit α) :
    NextRange (Sec γ h α) (it (lit γ) α g) := by
  by_cases lγ : IsSuccLimit γ
  · have g1 : (1 : O) ≤ γ := hγ
    have e1 : it (lit γ) α g = it (supE γ) α g :=
      iter_agree (fun h' gh => agree_goodIn (fun c' => (lit_E γ c').2 lγ) (lit_delta γ g1)
        (fun h'' hh => supE_delta hh) gh) (goodIn_iter_supE c lγ) α
    rw [e1, (iter_supE c lγ α).1 hα]
    have H := (calibrationG (good_depth γ) c α).2.1 hα
    rwa [Lv_D_limit c lγ α] at H
  · obtain ⟨β, nl, rfl⟩ := nonlimit_one_add hγ lγ
    have e1 : it (lit (1+β)) α g = it (E β) α g :=
      iter_agree (fun h' gh => agree_goodIn (fun c' => (lit_E β c').1 nl)
        (lit_delta (1+β) le_self_add) (fun h'' hh => (good_depth β).delta hh) gh)
        (goodIn_iter_good (good_depth β) c) α
    rw [e1]
    have H := (calibrationG (good_depth β) c α).2.1 hα
    rwa [Lv_D_eq_sec β c hα] at H

/-- At a limit `γ`, every positive number of iterations stays in one block: `it (lit γ) α g`
steps in the range of `Sec γ h α` for every `α ≠ 0`. -/
theorem it_lit_lim_all {γ : O} (lγ : IsSuccLimit γ) (c : Calibrates h g) {α : O} (hα : α ≠ 0) :
    NextRange (Sec γ h α) (it (lit γ) α g) := by
  have g1 : (1 : O) ≤ γ := (Ordinal.one_lt_of_isSuccLimit lγ).le
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨a, rfl⟩ | la
  · exact (hα rfl).elim
  · rw [Order.succ_eq_add_one]
    have e1 : it (lit γ) (a+1) g = it (supE γ) (a+1) g :=
      iter_agree (fun h' gh => agree_goodIn (fun c' => (lit_E γ c').2 lγ) (lit_delta γ g1)
        (fun h'' hh => supE_delta hh) gh) (goodIn_iter_supE c lγ) (a+1)
    rw [e1, (iter_supE c lγ a).2]
    have ca := (calibrationG (good_depth γ) c a).1
    rw [Lv_D_limit c lγ a] at ca
    intro s
    have H := supE_least_common ca lγ s
    have sn := sec_normal γ c.normal c.positive a
    have sp := sec_pos γ c.normal c.positive a
    have e : ∀ z, (∀ i < γ, D i (Sec γ h a) z = z) ↔ z ∈ Set.range (Sec γ h (a+1)) := by
      intro z
      rw [depths_iff_fixAll ca lγ, fixAll_iff_range sn sp, sec_succ_eq γ c.normal c.positive a]
    exact ⟨⟨H.1.1, (e _).1 H.1.2⟩, fun z hz => H.2 ⟨hz.1, (e z).2 hz.2⟩⟩
  · exact it_lit_limit g1 c la

end LogicUnity.CrossRepo.DeepTermCompare7

#print axioms LogicUnity.CrossRepo.DeepTermCompare7.lit_limit_val
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.lit_succ_val
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.it_lit_limit
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.it_lit_lim_all
