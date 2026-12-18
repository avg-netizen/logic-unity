import LogicUnity.CrossRepo.HeightCoreThetaDichotomy
import LogicUnity.CrossRepo.HeightStopsUniformLower
import LogicUnity.CrossRepo.HeightRichChainUpper
import LogicUnity.CrossRepo.DotWilkenHeightUniformChainIndex
import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import R1Calculator.Correctness

/-!
# HEIGHT (`Stops`): Hard-Wall Shift Algebra, `nextStops` Operator, `sSup` Closure, and Multiplicative `chainValue · ω` `Stops` Tower

Target: `ROADMAP.md` Queue Target 1 (`HEIGHT`, `C = W`, `Stops` priority).

Main results (all unconditional from `presents (· ≤ 2) false R`, zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Hard-Wall Shift Algebra for `Min1`, `OpenWall`, and `Stops`:**
   - `not_stops_succ`, `isSuccLimit_of_stops_pos`: no successor ordinal satisfies `Stops R`; every
     positive `Stops R` ordinal is a limit ordinal.
   - `openWall_add_iff_of_hardWall`, `stops_add_iff_of_hardWall`: for every `HardWall R H` and
     every `0 < x`, `OpenWall R (H + x) ↔ OpenWall R x` and `Stops R (H + x) ↔ Stops R x`.
   - `stops_add_lhVal_iff`: specialization to `H = lhVal α` for every `α < A`.
2. **Arbitrary Nonempty `sSup` Closure of `Stops` (`stops_sSup`, `stops_iSup`):**
   - For every nonempty `S : Set O` with `∀ x ∈ S, Stops R x`, `BddAbove S`, `sSup S ≤ coreBound`,
     and `Stops R (sSup S)`.
   - `stops_iff_eq_sSup_le`: `Stops R L ↔ L = sSup {S : O | S ≤ L ∧ Stops R S}`.
3. **Exact Least `Stops` Jump Operator `nextStops` Below `coreBound`:**
   - `nextStops hR hx := componentEnd hR hx + ω` for any `hx : x < coreBound`.
   - `isLeast_stops_gt`: `nextStops hR hx` is the exact least `Stops R` ordinal strictly above `x`,
     and satisfies `nextStops hR hx < coreBound`.
   - `componentEnd_eq_lhVal_of_mem_component`, `nextOpenWall_eq_lhVal_add_one`,
     `nextStops_eq_lhVal_add_omega`: for every `α < A` and `x ∈ [kappaVal R α, lhVal α]`,
     `nextOpenWall hR hx = lhVal α + 1 = kappaVal R (α + 1)` and
     `nextStops hR hx = lhVal α + ω = kappaVal R (α + ω)`.
4. **Multiplicative Shift Laws & `lhVal α * ω` `Stops` Tower:**
   - `lhVal_mul_nat`: for every `α < A` and `k : ℕ`, `lhVal (α * (k + 1)) = lhVal α * (k + 1)`.
   - `kappaVal_mul_nat`: for every `0 < α < A` and `k : ℕ`,
     `kappaVal R (α * (k + 1)) = lhVal α * k + kappaVal R α`.
   - `kappaVal_mul_omega` & `stops_lhVal_mul_omega`: for every `0 < α < A`,
     `kappaVal R (α * ω) = lhVal α * ω`, and `lhVal α * ω` is unconditionally `Stops`, `OpenWall`,
     `Min1`, and `< coreBound`.
5. **Full `nativeChainIndex` / `chainValue` Multiplicative Tower & Exact `α₁` Evaluations:**
   - `nativeChainIndex_mul_omega_stops`: for every `n : ℕ`, `Cₙ := chainValue (n + 2)` satisfies
     `nextOpenWall = Cₙ + 1`, `nextStops = Cₙ + ω`, `kappaVal R (αₙ * ω) = Cₙ * ω`,
     `Stops R (Cₙ * ω)`, and `Cₙ < Cₙ + ω < Cₙ * ω < kappaVal R (nativeChainIndex (n + 1)) < coreBound`.
   - `alpha1_shift_and_mul_omega_exact`: at `α₁ = nativeChainIndex 1` (`chainValue 3 = α₁⁺ · (ω + 1)`),
     `nextOpenWall = α₁⁺ · (ω + 1) + 1`, `nextStops = α₁⁺ · (ω + 1) + ω`,
     `kappaVal R (α₁ * ω) = α₁⁺ · ω²`, and `Stops R (α₁⁺ · ω²)` strictly between `chainValue 3`
     and `kappaVal R (nativeChainIndex 2)`.
6. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.HeightStopsShiftAlgebra

open Classical Ordinal OriginalProblems.Patterns
open Order (IsSuccLimit)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A)
open LogicUnity.CrossRepo.DotWilkenHeight (nativeChainIndex nativeChainIndex_lt_A
  terminal_data_for_native_chain)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh Wall canonical_hardWall root laws)
open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal kappaVal_spec kappaVal_strictMono
  kappaVal_lt_coreBound kappaVal_le_lhVal kappaVal_add kappaVal_succ kappaVal_limit
  kappaVal_omega lhVal lhVal_mem lhVal_add min1_add_iff_of_hardWall)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure (canonicalAnswer_two_mul_lt)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.RoadmapHeight (Stops stops_upper)
open LogicUnity.CrossRepo.HeightCoreThetaDichotomy (min1_iff_openWall min1_of_stops
  stops_iff_min1_of_isSuccLimit coreBound_isPrincipal)
open LogicUnity.CrossRepo.HeightStopsUniformLower (componentEnd componentEnd_spec
  componentEnd_hardWall le_componentEnd componentEnd_lt_coreBound nextOpenWall)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open LogicUnity.CrossRepo.NativeMuFirstLevel (kappa_nativeChainIndex_one_fixed chainValue_three
  nativeChainIndex_one_data)
open scoped Ordinal

/-! ### 1. Hard-Wall Shift Algebra for `Min1`, `OpenWall`, and `Stops` -/

section HardWallShiftAlgebra

variable {R : Rows}

/-- No successor ordinal satisfies `Stops R`. -/
theorem not_stops_succ (y : O) : ¬ Stops R (y + 1) := by
  intro hS
  obtain ⟨z, hyz, hzy, _⟩ := hS y (lt_add_one y)
  exact (Order.add_one_le_of_lt hyz).not_gt hzy

/-- Every positive `Stops R` ordinal is a limit ordinal. -/
theorem isSuccLimit_of_stops_pos {L : O} (hpos : 0 < L) (hS : Stops R L) : IsSuccLimit L := by
  refine Ordinal.isSuccLimit_iff.2 ⟨hpos.ne', ?_⟩
  intro y hy
  by_contra hnot
  have hL : y + 1 = L := le_antisymm (Order.add_one_le_of_lt hy.lt)
    (by
      by_contra hlt
      exact hnot (hy.2 (lt_add_one y) (lt_of_not_ge hlt)))
  exact not_stops_succ y (hL ▸ hS)

/-- `0` always satisfies `Stops R 0` vacuously. -/
theorem stops_zero : Stops R 0 := fun _ hx => (not_lt_zero hx).elim

private theorem one_lt_A (hR : presents (· ≤ 2) false R) : (1 : O) < A := by
  have ep : (ω : O) ^ nativeChainIndex 1 = nativeChainIndex 1 :=
    (terminal_data_for_native_chain hR 0).1
  exact (DotAnswerCoreWall.admissible_epsilon ep).1.trans (nativeChainIndex_lt_A 1)

private theorem omega_lt_A (hR : presents (· ≤ 2) false R) : (ω : O) < A := by
  have ep : (ω : O) ^ nativeChainIndex 1 = nativeChainIndex 1 :=
    (terminal_data_for_native_chain hR 0).1
  have h1 : (1 : O) < nativeChainIndex 1 := (DotAnswerCoreWall.admissible_epsilon ep).1
  have hω : (ω : O) < nativeChainIndex 1 := by
    have h := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h1
    rwa [Ordinal.opow_one, ep] at h
  exact hω.trans (nativeChainIndex_lt_A 1)

/-- `ω` unconditionally satisfies `Stops R ω` in pure `R₂`. -/
theorem stops_omega (hR : presents (· ≤ 2) false R) : Stops R ω := by
  have hωA : (ω : O) < A := omega_lt_A hR
  have hmin : Min1 (R 1) ω := by
    have h := (kappaVal_spec hR hωA).1
    rwa [kappaVal_omega hR] at h
  exact (stops_iff_min1_of_isSuccLimit hR Ordinal.isSuccLimit_omega0).2 hmin

/-- Helper: for any `H : O` and `0 < x`, `IsSuccLimit (H + x) ↔ IsSuccLimit x`. -/
private theorem isSuccLimit_add_iff_right (H : O) {x : O} (hx : 0 < x) :
    IsSuccLimit (H + x) ↔ IsSuccLimit x := by
  constructor
  · intro hlim
    refine Ordinal.isSuccLimit_iff.2 ⟨hx.ne', ?_⟩
    intro y hy
    have h1 : H + y < H + x := (add_lt_add_iff_left H).2 hy.lt
    have h2 : H + (y + 1) < H + x := by
      rw [← add_assoc]
      exact hlim.add_one_lt h1
    exact hy.2 (lt_add_one y) ((add_lt_add_iff_left H).1 h2)
  · intro hlim
    refine Ordinal.isSuccLimit_iff.2 ⟨(zero_le.trans_lt (lt_add_of_pos_right H hx)).ne', ?_⟩
    intro z hz
    have hlt : z < H + x := hz.lt
    have h1 : z + 1 < H + x := by
      by_cases hzH : z < H
      · exact (Order.add_one_le_of_lt hzH).trans_lt (lt_add_of_pos_right H hx)
      · have hHz : H ≤ z := le_of_not_gt hzH
        have hsub : z - H < x := (add_lt_add_iff_left H).1
          ((Ordinal.add_sub_cancel_of_le hHz).trans_lt hlt)
        have hsub1 : (z - H) + 1 < x := hlim.add_one_lt hsub
        calc z + 1 = H + (z - H) + 1 := by rw [Ordinal.add_sub_cancel_of_le hHz]
          _ = H + ((z - H) + 1) := by rw [add_assoc]
          _ < H + x := (add_lt_add_iff_left H).2 hsub1
    exact hz.2 (lt_add_one z) h1

/-- **Hard-wall shift invariance of `OpenWall`:** for any `HardWall R H` and `0 < x`,
`OpenWall R (H + x) ↔ OpenWall R x`. -/
theorem openWall_add_iff_of_hardWall (hR : presents (· ≤ 2) false R) {H x : O}
    (hH : HardWall R H) (hx : 0 < x) :
    OpenWall R (H + x) ↔ OpenWall R x := by
  rw [← min1_iff_openWall hR, ← min1_iff_openWall hR]
  exact min1_add_iff_of_hardWall hR hH hx

/-- **Hard-wall shift invariance of `Stops`:** for any `HardWall R H` and `0 < x`,
`Stops R (H + x) ↔ Stops R x`. -/
theorem stops_add_iff_of_hardWall (hR : presents (· ≤ 2) false R) {H x : O}
    (hH : HardWall R H) (hx : 0 < x) :
    Stops R (H + x) ↔ Stops R x := by
  by_cases hlim : IsSuccLimit x
  · have hlimH : IsSuccLimit (H + x) := (isSuccLimit_add_iff_right H hx).2 hlim
    rw [stops_iff_min1_of_isSuccLimit hR hlimH, stops_iff_min1_of_isSuccLimit hR hlim]
    exact min1_add_iff_of_hardWall hR hH hx
  · have hnotH : ¬ IsSuccLimit (H + x) := mt (isSuccLimit_add_iff_right H hx).1 hlim
    have hposH : 0 < H + x := zero_le.trans_lt (lt_add_of_pos_right H hx)
    exact ⟨fun hS => absurd (isSuccLimit_of_stops_pos hposH hS) hnotH,
      fun hS => absurd (isSuccLimit_of_stops_pos hx hS) hlim⟩

/-- Specialization of hard-wall shift invariance to every canonical hard wall `lhVal α` (`α < A`). -/
theorem stops_add_lhVal_iff (hR : presents (· ≤ 2) false R) {α x : O}
    (hα : α < A) (hx : 0 < x) :
    (Stops R (lhVal α + x) ↔ Stops R x) ∧
    (OpenWall R (lhVal α + x) ↔ OpenWall R x) ∧
    (Min1 (R 1) (lhVal α + x) ↔ Min1 (R 1) x) := by
  have hH : HardWall R (lhVal α) := canonical_hardWall hR ⟨lhVal α, lhVal_mem hα⟩
  exact ⟨stops_add_iff_of_hardWall hR hH hx, openWall_add_iff_of_hardWall hR hH hx,
    min1_add_iff_of_hardWall hR hH hx⟩

end HardWallShiftAlgebra

/-! ### 2. Arbitrary Nonempty `sSup` Closure of `Stops` -/

section StopsClosure

variable {R : Rows}

/-- **`Stops R` is closed under arbitrary nonempty suprema:**
every nonempty set `S` of `Stops R` ordinals is bounded above by `coreBound` and satisfies
`Stops R (sSup S)` and `sSup S ≤ coreBound`. -/
theorem stops_sSup (hR : presents (· ≤ 2) false R) {S : Set O}
    (hne : S.Nonempty) (hS : ∀ x ∈ S, Stops R x) :
    BddAbove S ∧ sSup S ≤ coreBound ∧ Stops R (sSup S) := by
  have hbdd : BddAbove S := ⟨coreBound, fun x hx => stops_upper hR x (hS x hx)⟩
  have hle : sSup S ≤ coreBound := csSup_le hne (fun x hx => stops_upper hR x (hS x hx))
  refine ⟨hbdd, hle, ?_⟩
  by_cases hmem : sSup S ∈ S
  · exact hS (sSup S) hmem
  · intro u hu
    obtain ⟨x, hxS, hux⟩ := (lt_csSup_iff hbdd hne).1 hu
    have hxlt : x < sSup S := (le_csSup hbdd hxS).lt_of_ne (fun h => hmem (h ▸ hxS))
    obtain ⟨y, huy, hyx, hnr⟩ := hS x hxS u hux
    exact ⟨y, huy, hyx.trans hxlt, hnr⟩

/-- Indexed supremum version of `stops_sSup` for any nonempty index type `ι`. -/
theorem stops_iSup (hR : presents (· ≤ 2) false R) {ι : Sort*} [Nonempty ι] {f : ι → O}
    (hf : ∀ i, Stops R (f i)) :
    (⨆ i, f i) ≤ coreBound ∧ Stops R (⨆ i, f i) := by
  have hne : (Set.range f).Nonempty := Set.range_nonempty f
  have hS : ∀ x ∈ Set.range f, Stops R x := by
    rintro _ ⟨i, rfl⟩
    exact hf i
  obtain ⟨_, hle, hst⟩ := stops_sSup hR hne hS
  exact ⟨hle, hst⟩

/-- Closed-set characterization: `Stops R L ↔ L = sSup {S : O | S ≤ L ∧ Stops R S}`. -/
theorem stops_iff_eq_sSup_le (hR : presents (· ≤ 2) false R) (L : O) :
    Stops R L ↔ L = sSup {S : O | S ≤ L ∧ Stops R S} := by
  let T : Set O := {S : O | S ≤ L ∧ Stops R S}
  have hne : T.Nonempty := ⟨0, zero_le, stops_zero⟩
  have hT : ∀ x ∈ T, Stops R x := fun _ hx => hx.2
  obtain ⟨hbdd, _, hst⟩ := stops_sSup hR hne hT
  constructor
  · intro hL
    exact le_antisymm (le_csSup hbdd ⟨le_rfl, hL⟩) (csSup_le hne fun _ hx => hx.1)
  · intro heq
    rw [heq]
    exact hst

end StopsClosure

/-! ### 3. Exact Least `Stops` Jump Operator `nextStops` Below `coreBound` -/

section NextStopsOperator

variable {R : Rows} (hR : presents (· ≤ 2) false R)

/-- The **exact least `Stops R` ordinal strictly above `x`** for any `x < coreBound`:
`nextStops hR hx := componentEnd hR hx + ω = lh(root(x)) + ω`. -/
noncomputable def nextStops {x : O} (hx : x < coreBound) : O :=
  componentEnd hR hx + ω

theorem lt_nextStops {x : O} (hx : x < coreBound) : x < nextStops hR hx :=
  (le_componentEnd hR hx).trans_lt (lt_add_of_pos_right _ Ordinal.omega0_pos)

theorem nextStops_lt_coreBound {x : O} (hx : x < coreBound) : nextStops hR hx < coreBound := by
  have hω : (ω : O) < coreBound :=
    (omega_lt_A hR).trans_le RnAnswerCoreReduction.answer_le_coreBound
  exact coreBound_isPrincipal (componentEnd_lt_coreBound hR hx) hω

theorem stops_nextStops {x : O} (hx : x < coreBound) : Stops R (nextStops hR hx) :=
  (stops_add_iff_of_hardWall hR (componentEnd_hardWall hR hx) Ordinal.omega0_pos).2
    (stops_omega hR)

theorem min1_nextStops {x : O} (hx : x < coreBound) : Min1 (R 1) (nextStops hR hx) :=
  min1_of_stops hR (stops_nextStops hR hx)

theorem openWall_nextStops {x : O} (hx : x < coreBound) : OpenWall R (nextStops hR hx) :=
  (min1_iff_openWall hR _).1 (min1_nextStops hR hx)

/-- No ordinal strictly between `x` and `nextStops hR hx` satisfies `Stops R`. -/
theorem no_stops_between_self_and_nextStops {x L : O} (hx : x < coreBound)
    (hxL : x < L) (hLn : L < nextStops hR hx) : ¬ Stops R L := by
  intro hS
  by_cases hLend : L ≤ componentEnd hR hx
  · have hmin : Min1 (R 1) L := min1_of_stops hR hS
    have hroot_le : root (R 1) x ≤ x := RnKappaIndex.root_le (laws hR) x
    have hreach : R 1 (root (R 1) x) L :=
      (laws hR).between (componentEnd_spec hR hx).1 (hroot_le.trans hxL.le) hLend
    exact hmin (root (R 1) x) (hroot_le.trans_lt hxL) hreach
  · have hendL : componentEnd hR hx < L := lt_of_not_ge hLend
    have hsub_pos : 0 < L - componentEnd hR hx :=
      (add_lt_add_iff_left (componentEnd hR hx)).1
        (by rw [add_zero, Ordinal.add_sub_cancel_of_le hendL.le]; exact hendL)
    have hsub_lt : L - componentEnd hR hx < ω :=
      (add_lt_add_iff_left (componentEnd hR hx)).1
        (by rw [Ordinal.add_sub_cancel_of_le hendL.le]; exact hLn)
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hsub_lt
    cases n with
    | zero =>
      rw [Nat.cast_zero] at hn
      exact hsub_pos.ne' hn
    | succ m =>
      have hLeq : L = (componentEnd hR hx + (m : O)) + 1 := by
        calc L = componentEnd hR hx + (L - componentEnd hR hx) :=
              (Ordinal.add_sub_cancel_of_le hendL.le).symm
          _ = componentEnd hR hx + ((m + 1 : ℕ) : O) := by rw [hn]
          _ = (componentEnd hR hx + (m : O)) + 1 := by rw [Nat.cast_succ, add_assoc]
      exact not_stops_succ (componentEnd hR hx + (m : O)) (hLeq ▸ hS)

/-- **`nextStops hR hx` is the exact least `Stops R` ordinal strictly above `x`.** -/
theorem isLeast_stops_gt {x : O} (hx : x < coreBound) :
    IsLeast {L : O | x < L ∧ Stops R L} (nextStops hR hx) := by
  refine ⟨⟨lt_nextStops hR hx, stops_nextStops hR hx⟩, ?_⟩
  rintro L ⟨hxL, hSL⟩
  by_contra hlt
  exact no_stops_between_self_and_nextStops hR hx hxL (lt_of_not_ge hlt) hSL

/-- For every `α < A` and every `x ∈ [kappaVal R α, lhVal α]`, `componentEnd hR hx = lhVal α`. -/
theorem componentEnd_eq_lhVal_of_mem_component {α x : O} (hα : α < A)
    (hlo : kappaVal R α ≤ x) (hhi : x ≤ lhVal α) (hx : x < coreBound) :
    componentEnd hR hx = lhVal α := by
  have hspec := kappaVal_spec hR hα
  have hreach : R 1 (kappaVal R α) x := (laws hR).between hspec.2.1.1 hlo hhi
  have hroot_eq : root (R 1) x = kappaVal R α := by
    refine le_antisymm (RnKappaIndex.root_le_of hreach) ?_
    by_contra hlt
    have hlt' : root (R 1) x < kappaVal R α := lt_of_not_ge hlt
    have hr := RnKappaIndex.root_mem (laws hR) x
    exact hspec.1 (root (R 1) x) hlt' ((laws hR).between hr hlt'.le hlo)
  have hLh1 : IsLh (R 1) (kappaVal R α) (componentEnd hR hx) := by
    rw [← hroot_eq]
    exact componentEnd_spec hR hx
  exact hLh1.unique hspec.2.1

/-- On every component `[kappaVal R α, lhVal α]`, `nextOpenWall = lhVal α + 1 = kappaVal R (α + 1)`. -/
theorem nextOpenWall_eq_lhVal_add_one {α x : O} (hα : α < A)
    (hlo : kappaVal R α ≤ x) (hhi : x ≤ lhVal α) (hx : x < coreBound) :
    nextOpenWall hR hx = lhVal α + 1 ∧ nextOpenWall hR hx = kappaVal R (α + 1) := by
  have hα1 : α + 1 < A :=
    DotAnswerCoreWall.answer_add_closed hα (one_lt_A hR)
  have hce := componentEnd_eq_lhVal_of_mem_component hR hα hlo hhi hx
  have h1 : nextOpenWall hR hx = lhVal α + 1 := by
    unfold nextOpenWall
    rw [hce]
  exact ⟨h1, h1.trans (kappaVal_succ hR hα1).symm⟩

/-- On every component `[kappaVal R α, lhVal α]`, `nextStops = lhVal α + ω = kappaVal R (α + ω)`. -/
theorem nextStops_eq_lhVal_add_omega {α x : O} (hα : α < A)
    (hlo : kappaVal R α ≤ x) (hhi : x ≤ lhVal α) (hx : x < coreBound) :
    nextStops hR hx = lhVal α + ω ∧ nextStops hR hx = kappaVal R (α + ω) := by
  have hωA : (ω : O) < A := omega_lt_A hR
  have hce := componentEnd_eq_lhVal_of_mem_component hR hα hlo hhi hx
  have h1 : nextStops hR hx = lhVal α + ω := by
    unfold nextStops
    rw [hce]
  have h2 : kappaVal R (α + ω) = lhVal α + ω := by
    rw [kappaVal_add hR hα hωA Ordinal.omega0_pos, kappaVal_omega hR]
  exact ⟨h1, h1.trans h2.symm⟩

end NextStopsOperator

/-! ### 4. Multiplicative Shift Laws & `lhVal α * ω` `Stops` Tower -/

section MultiplicativeShiftTower

variable {R : Rows}

/-- `α * (k + 1) < A` and `lhVal (α * (k + 1)) = lhVal α * (k + 1)` for every `α < A` and `k : ℕ`. -/
theorem lhVal_mul_nat {α : O} (hα : α < A) :
    ∀ k : ℕ, α * ((k + 1 : ℕ) : O) < A ∧
      lhVal (α * ((k + 1 : ℕ) : O)) = lhVal α * ((k + 1 : ℕ) : O)
  | 0 => by simpa using hα
  | k + 1 => by
    obtain ⟨ihA, ihEq⟩ := lhVal_mul_nat hα k
    have hmul : α * ((k + 2 : ℕ) : O) = α * ((k + 1 : ℕ) : O) + α := by
      rw [Nat.cast_succ, mul_add_one]
    have hA : α * ((k + 2 : ℕ) : O) < A := by
      rw [hmul]
      exact DotAnswerCoreWall.answer_add_closed ihA hα
    refine ⟨hA, ?_⟩
    rw [hmul, lhVal_add ihA hα, ihEq, ← mul_add_one, ← Nat.cast_succ]

/-- `kappaVal R (α * (k + 1)) = lhVal α * k + kappaVal R α` for every `0 < α < A` and `k : ℕ`. -/
theorem kappaVal_mul_nat (hR : presents (· ≤ 2) false R) {α : O} (hαpos : 0 < α) (hα : α < A) :
    ∀ k : ℕ, kappaVal R (α * ((k + 1 : ℕ) : O)) = lhVal α * (k : O) + kappaVal R α
  | 0 => by simp
  | k + 1 => by
    have ihA := (lhVal_mul_nat hα k).1
    have ihLh := (lhVal_mul_nat hα k).2
    have hmul : α * ((k + 2 : ℕ) : O) = α * ((k + 1 : ℕ) : O) + α := by
      rw [Nat.cast_succ, mul_add_one]
    rw [hmul, kappaVal_add hR ihA hα hαpos, ihLh]

/-- **Multiplicative `ω`-limit `κ`-law:** for every `0 < α < A`,
`α * ω < A` and `kappaVal R (α * ω) = lhVal α * ω`. -/
theorem kappaVal_mul_omega (hR : presents (· ≤ 2) false R) {α : O}
    (hαpos : 0 < α) (hα : α < A) :
    α * ω < A ∧ kappaVal R (α * ω) = lhVal α * ω := by
  have hωA : (ω : O) < A := omega_lt_A hR
  have hA : α * ω < A := canonicalAnswer_two_mul_lt hα hωA
  have hlim : IsSuccLimit (α * ω) := Ordinal.isSuccLimit_mul_right hαpos Ordinal.isSuccLimit_omega0
  refine ⟨hA, ?_⟩
  rw [kappaVal_limit hR hlim hA]
  refine le_antisymm ?_ ?_
  · refine Ordinal.iSup_le fun ⟨ξ, hξ⟩ => ?_
    have hq := (Ordinal.lt_mul_iff_div_lt hαpos.ne').1 hξ
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 (Ordinal.isSuccLimit_omega0.add_one_lt hq)
    have hξn : ξ < α * ((n + 1 : ℕ) : O) :=
      (Ordinal.lt_mul_iff_div_lt hαpos.ne').2
        (((lt_add_one _).trans_eq hn).trans (by exact_mod_cast Nat.lt_succ_self n))
    have hnA : α * ((n + 1 : ℕ) : O) < A := (lhVal_mul_nat hα n).1
    have h1 : kappaVal R ξ < kappaVal R (α * ((n + 1 : ℕ) : O)) :=
      kappaVal_strictMono hR hξn hnA
    have h2 : kappaVal R (α * ((n + 1 : ℕ) : O)) ≤ lhVal (α * ((n + 1 : ℕ) : O)) :=
      kappaVal_le_lhVal hR hnA
    rw [(lhVal_mul_nat hα n).2] at h2
    exact (h1.le.trans h2).trans
      (mul_le_mul_right (Ordinal.natCast_lt_omega0 (n + 1)).le (lhVal α))
  · rw [← Ordinal.iSup_mul_natCast (lhVal α)]
    refine Ordinal.iSup_le fun n => ?_
    cases n with
    | zero => simp
    | succ k =>
      have hk_lt : α * ((k + 2 : ℕ) : O) < α * ω :=
        (mul_lt_mul_iff_right₀ hαpos).2 (Ordinal.natCast_lt_omega0 (k + 2))
      have hle : lhVal α * ((k + 1 : ℕ) : O) ≤ kappaVal R (α * ((k + 2 : ℕ) : O)) := by
        rw [kappaVal_mul_nat hR hαpos hα (k + 1)]
        exact le_self_add
      exact hle.trans (Ordinal.le_iSup (fun ξ : Set.Iio (α * ω) => kappaVal R ξ.1)
        ⟨α * ((k + 2 : ℕ) : O), hk_lt⟩)

/-- **Unconditional `Stops` at `lhVal α * ω`:** for every `0 < α < A`,
`lhVal α * ω` satisfies `Stops`, `OpenWall`, `Min1`, and `< coreBound`. -/
theorem stops_lhVal_mul_omega (hR : presents (· ≤ 2) false R) {α : O}
    (hαpos : 0 < α) (hα : α < A) :
    Stops R (lhVal α * ω) ∧ OpenWall R (lhVal α * ω) ∧
      Min1 (R 1) (lhVal α * ω) ∧ lhVal α * ω < coreBound := by
  obtain ⟨hA, heq⟩ := kappaVal_mul_omega hR hαpos hα
  have hmin : Min1 (R 1) (lhVal α * ω) := heq ▸ (kappaVal_spec hR hA).1
  have hlhpos : 0 < lhVal α := by
    rw [← RnKappaRecursion.lhVal_zero]
    exact RnKappaRecursion.lhVal_strictMono hαpos hα
  have hlim : IsSuccLimit (lhVal α * ω) :=
    Ordinal.isSuccLimit_mul_right hlhpos Ordinal.isSuccLimit_omega0
  have hst : Stops R (lhVal α * ω) := (stops_iff_min1_of_isSuccLimit hR hlim).2 hmin
  have hop : OpenWall R (lhVal α * ω) := (min1_iff_openWall hR _).1 hmin
  have hlt : lhVal α * ω < coreBound := heq ▸ kappaVal_lt_coreBound hR hA
  exact ⟨hst, hop, hmin, hlt⟩

end MultiplicativeShiftTower

/-! ### 5. Full `nativeChainIndex` / `chainValue` Multiplicative Tower & Exact `α₁` Evaluations -/

section ChainTowerMultiplicative

variable {R : Rows}

private lemma nativeChainIndex_pos (hR : presents (· ≤ 2) false R) (n : ℕ) :
    0 < nativeChainIndex n := by
  cases n with
  | zero =>
    rw [HeightRichChainUpper.nativeChainIndex_zero_eq_eps0 hR]
    have ep0 : (ω : O) ^ (ε_ 0 : O) = ε_ 0 :=
      RnChainVeblenCube.omega0_opow_veblen_of_pos zero_lt_one 0
    exact zero_lt_one.trans (DotAnswerCoreWall.admissible_epsilon ep0).1
  | succ k =>
    have ep : (ω : O) ^ nativeChainIndex (k + 1) = nativeChainIndex (k + 1) :=
      (terminal_data_for_native_chain hR k).1
    exact zero_lt_one.trans (DotAnswerCoreWall.admissible_epsilon ep).1

private lemma nativeChainIndex_mul_omega_lt_succ (hR : presents (· ≤ 2) false R) (n : ℕ) :
    nativeChainIndex n * ω < nativeChainIndex (n + 1) := by
  have hlt : nativeChainIndex n < nativeChainIndex (n + 1) :=
    (RnCanonicalValueLimit.valueIndex_lt_iff _ _).2 (HeightChainReachUpsilon.chainValue_lt_succ n)
  have ep : (ω : O) ^ nativeChainIndex (n + 1) = nativeChainIndex (n + 1) :=
    (terminal_data_for_native_chain hR n).1
  have h1 : (1 : O) < nativeChainIndex (n + 1) := (DotAnswerCoreWall.admissible_epsilon ep).1
  have hω : (ω : O) < nativeChainIndex (n + 1) := by
    have h := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h1
    rwa [Ordinal.opow_one, ep] at h
  have hmul : IsPrincipal (· * ·) (nativeChainIndex (n + 1)) := by
    have U : (ω : O) ^ ((ω : O) ^ nativeChainIndex (n + 1)) = nativeChainIndex (n + 1) := by
      rw [ep, ep]
    exact U ▸ Ordinal.isPrincipal_mul_omega0_opow_opow (nativeChainIndex (n + 1))
  exact hmul hlt hω

/-- **Uniform multiplicative `chainValue · ω` `Stops` tower across all `n : ℕ`:**
for every `n : ℕ`, writing `αₙ := nativeChainIndex n` and `Cₙ := chainValue (n + 2)`:
- `nextOpenWall` at `kappaVal R αₙ` is `Cₙ + 1 = kappaVal R (αₙ + 1)`;
- `nextStops` at `kappaVal R αₙ` is `Cₙ + ω = kappaVal R (αₙ + ω)`;
- `lhVal (αₙ * (k + 1)) = Cₙ * (k + 1)` and `kappaVal R (αₙ * (k + 1)) = Cₙ * k + kappaVal R αₙ`;
- `kappaVal R (αₙ * ω) = Cₙ * ω`, which is unconditionally `Stops`, `OpenWall`, and `Min1`;
- strict chain: `Cₙ < Cₙ + ω < Cₙ * ω < kappaVal R (nativeChainIndex (n + 1)) < coreBound`. -/
theorem nativeChainIndex_mul_omega_stops (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let αₙ := nativeChainIndex n
    let Cₙ := chainValue (n + 2)
    let hκ : kappaVal R αₙ < coreBound := kappaVal_lt_coreBound hR (nativeChainIndex_lt_A n)
    nextOpenWall hR hκ = Cₙ + 1 ∧
    nextStops hR hκ = Cₙ + ω ∧
    (∀ k : ℕ, lhVal (αₙ * ((k + 1 : ℕ) : O)) = Cₙ * ((k + 1 : ℕ) : O) ∧
      kappaVal R (αₙ * ((k + 1 : ℕ) : O)) = Cₙ * (k : O) + kappaVal R αₙ) ∧
    kappaVal R (αₙ * ω) = Cₙ * ω ∧
    Stops R (Cₙ * ω) ∧ OpenWall R (Cₙ * ω) ∧ Min1 (R 1) (Cₙ * ω) ∧
    Cₙ < Cₙ + ω ∧ Cₙ + ω < Cₙ * ω ∧
    Cₙ * ω < kappaVal R (nativeChainIndex (n + 1)) ∧
    kappaVal R (nativeChainIndex (n + 1)) < coreBound := by
  intro αₙ Cₙ hκ
  have hαA : αₙ < A := nativeChainIndex_lt_A n
  have hαpos : 0 < αₙ := nativeChainIndex_pos hR n
  have hlh : lhVal αₙ = Cₙ := AnswerCoreChainFixed.lhVal_nativeChainIndex n
  have hCpos : 0 < Cₙ := by
    rw [← hlh, ← RnKappaRecursion.lhVal_zero]
    exact RnKappaRecursion.lhVal_strictMono hαpos hαA
  have hkle : kappaVal R αₙ ≤ lhVal αₙ := kappaVal_le_lhVal hR hαA
  have hnow : nextOpenWall hR hκ = Cₙ + 1 :=
    (nextOpenWall_eq_lhVal_add_one hR hαA le_rfl hkle hκ).1.trans (by rw [hlh])
  have hns : nextStops hR hκ = Cₙ + ω :=
    (nextStops_eq_lhVal_add_omega hR hαA le_rfl hkle hκ).1.trans (by rw [hlh])
  have hmul : ∀ k : ℕ, lhVal (αₙ * ((k + 1 : ℕ) : O)) = Cₙ * ((k + 1 : ℕ) : O) ∧
      kappaVal R (αₙ * ((k + 1 : ℕ) : O)) = Cₙ * (k : O) + kappaVal R αₙ := fun k =>
    ⟨(lhVal_mul_nat hαA k).2.trans (by rw [hlh]),
      (kappaVal_mul_nat hR hαpos hαA k).trans (by rw [hlh])⟩
  have hκω : kappaVal R (αₙ * ω) = Cₙ * ω :=
    (kappaVal_mul_omega hR hαpos hαA).2.trans (by rw [hlh])
  obtain ⟨hst, hop, hmin, _⟩ := stops_lhVal_mul_omega hR hαpos hαA
  rw [hlh] at hst hop hmin
  have hC_lt1 : Cₙ < Cₙ + ω := lt_add_of_pos_right Cₙ Ordinal.omega0_pos
  have hC_lt2 : Cₙ + ω < Cₙ * ω := by
    have hωC : ω ≤ Cₙ := by
      cases n with
      | zero =>
        have ep0 : (ω : O) ^ (ε_ 0 : O) = ε_ 0 :=
          RnChainVeblenCube.omega0_opow_veblen_of_pos zero_lt_one 0
        have h1 : (1 : O) < ε_ (0 : O) := (DotAnswerCoreWall.admissible_epsilon ep0).1
        have hωe : (ω : O) < ε_ (0 : O) := by
          have h := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h1
          rwa [Ordinal.opow_one, ep0] at h
        have hlt2 : (ε_ 0 : O) ≤ chainValue 2 := by
          rw [HeightTowerLocChains.chainValue_two_eq]
          have h : (ε_ 0 : O) * 1 ≤ (ε_ 0 : O) * (ω + 1) :=
            mul_le_mul_right (Ordinal.one_lt_omega0.le.trans le_self_add) (ε_ 0 : O)
          rwa [mul_one] at h
        exact hωe.le.trans hlt2
      | succ k =>
        have ep : (ω : O) ^ nativeChainIndex (k + 1) = nativeChainIndex (k + 1) :=
          (terminal_data_for_native_chain hR k).1
        have hlim : IsSuccLimit αₙ := by
          show IsSuccLimit (nativeChainIndex (k + 1))
          rw [← ep]
          exact RnCarlsonRecurrence.isSuccLimit_omega0_opow
            (zero_lt_one.trans (DotAnswerCoreWall.admissible_epsilon ep).1)
        have hω1 : (ω : O) ≤ αₙ := Ordinal.omega0_le_of_isSuccLimit hlim
        exact hω1.trans ((RnKappaRecursion.le_kappaVal hR hαA).trans (hkle.trans hlh.le))
    calc Cₙ + ω ≤ Cₙ + Cₙ := (add_le_add_iff_left Cₙ).2 hωC
      _ = Cₙ * 2 := (Ordinal.mul_two Cₙ).symm
      _ < Cₙ * ω := (mul_lt_mul_iff_right₀ hCpos).2 (Ordinal.natCast_lt_omega0 2)
  have hlt_next : Cₙ * ω < kappaVal R (nativeChainIndex (n + 1)) := by
    rw [← hκω]
    exact kappaVal_strictMono hR (nativeChainIndex_mul_omega_lt_succ hR n)
      (nativeChainIndex_lt_A (n + 1))
  exact ⟨hnow, hns, hmul, hκω, hst, hop, hmin, hC_lt1, hC_lt2, hlt_next,
    kappaVal_lt_coreBound hR (nativeChainIndex_lt_A (n + 1))⟩

private lemma omega_add_one_mul_omega : ((ω : O) + 1) * ω = ω ^ (2 : ℕ) := by
  have h1 : ((ω : O) + 1) * ω = ω * ω := by
    refine le_antisymm ?_ (mul_le_mul_left le_self_add ω)
    rw [← Ordinal.iSup_mul_natCast ((ω : O) + 1)]
    refine Ordinal.iSup_le fun n => ?_
    cases n with
    | zero => simp
    | succ m =>
      have hform : ∀ k : ℕ, ((ω : O) + 1) * ((k + 1 : ℕ) : O) = ω * ((k + 1 : ℕ) : O) + 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, mul_add_one, ih, add_assoc, ← add_assoc (1 : O),
            Ordinal.one_add_omega0, ← add_assoc, ← mul_add_one, ← Nat.cast_succ]
      rw [hform m]
      have hle : ω * ((m + 1 : ℕ) : O) + 1 ≤ ω * ((m + 2 : ℕ) : O) := by
        have hcast : ((m + 2 : ℕ) : O) = ((m + 1 : ℕ) : O) + 1 := Nat.cast_succ (m + 1)
        rw [hcast, mul_add_one]
        exact (add_le_add_iff_left _).2 Ordinal.one_lt_omega0.le
      exact hle.trans (mul_le_mul_right (Ordinal.natCast_lt_omega0 (m + 2)).le ω)
  rw [h1, pow_two]

private theorem alpha1_lt_coreBound (hR : presents (· ≤ 2) false R) :
    nativeChainIndex 1 < coreBound := by
  rw [← kappa_nativeChainIndex_one_fixed hR]
  exact kappaVal_lt_coreBound hR (nativeChainIndex_lt_A 1)

/-- **Exact unconditional `Stops` & `nextStops` evaluation at `α₁ = nativeChainIndex 1`:**
writing `α₁⁺ := nextEps α₁`:
- `nextOpenWall` at `α₁` is `α₁⁺ · (ω + 1) + 1`;
- `nextStops` at `α₁` is `α₁⁺ · (ω + 1) + ω`;
- `kappaVal R (α₁ * ω) = α₁⁺ · ω²`, unconditionally `Stops`, `OpenWall`, and `Min1`;
- `chainValue 3 < chainValue 3 + ω < α₁⁺ · ω² < kappaVal R (nativeChainIndex 2) < coreBound`;
- for every `0 < β` with `Stops R β` and every `k : ℕ`,
  `Stops R (α₁⁺ · (ω + 1) · (k + 1) + β)`. -/
theorem alpha1_shift_and_mul_omega_exact (hR : presents (· ≤ 2) false R) :
    let α₁ := nativeChainIndex 1
    let L := nextEps α₁
    let hα₁ : α₁ < coreBound := alpha1_lt_coreBound hR
    nextOpenWall hR hα₁ = L * (ω + 1) + 1 ∧
    nextStops hR hα₁ = L * (ω + 1) + ω ∧
    kappaVal R (α₁ * ω) = L * ω ^ (2 : ℕ) ∧
    Stops R (L * ω ^ (2 : ℕ)) ∧ OpenWall R (L * ω ^ (2 : ℕ)) ∧ Min1 (R 1) (L * ω ^ (2 : ℕ)) ∧
    chainValue 3 < chainValue 3 + ω ∧
    chainValue 3 + ω < L * ω ^ (2 : ℕ) ∧
    L * ω ^ (2 : ℕ) < kappaVal R (nativeChainIndex 2) ∧
    kappaVal R (nativeChainIndex 2) < coreBound ∧
    (∀ k : ℕ, ∀ β : O, 0 < β → Stops R β →
      Stops R (L * (ω + 1) * ((k + 1 : ℕ) : O) + β)) := by
  intro α₁ L hα₁
  have hfix : kappaVal R α₁ = α₁ := kappa_nativeChainIndex_one_fixed hR
  have hc3 : chainValue 3 = L * (ω + 1) := chainValue_three hR
  have hbase := nativeChainIndex_mul_omega_stops hR 1
  have hCeq : L * (ω + 1) * ω = L * ω ^ (2 : ℕ) := by
    rw [mul_assoc, omega_add_one_mul_omega]
  have hα₁A : α₁ < A := nativeChainIndex_lt_A 1
  have hlh1 : lhVal α₁ = L * (ω + 1) :=
    (AnswerCoreChainFixed.lhVal_nativeChainIndex 1).trans hc3
  have hnow : nextOpenWall hR hα₁ = L * (ω + 1) + 1 := by
    have h := (nextOpenWall_eq_lhVal_add_one hR hα₁A hfix.le
      (hfix.symm.le.trans (kappaVal_le_lhVal hR hα₁A)) hα₁).1
    rwa [hlh1] at h
  have hns : nextStops hR hα₁ = L * (ω + 1) + ω := by
    have h := (nextStops_eq_lhVal_add_omega hR hα₁A hfix.le
      (hfix.symm.le.trans (kappaVal_le_lhVal hR hα₁A)) hα₁).1
    rwa [hlh1] at h
  obtain ⟨_, _, _, hκω, hst, hop, hmin, hlt1, hlt2, hlt3, hlt4⟩ := hbase
  rw [hc3, hCeq] at hκω hst hop hmin hlt3
  have hlt2' : chainValue 3 + ω < L * ω ^ (2 : ℕ) := by
    simpa [hc3, hCeq] using hlt2
  refine ⟨hnow, hns, hκω, hst, hop, hmin, hlt1, hlt2', hlt3, hlt4, ?_⟩
  intro k β hβpos hβst
  have hmulA : α₁ * ((k + 1 : ℕ) : O) < A := (lhVal_mul_nat hα₁A k).1
  have hmulLh : lhVal (α₁ * ((k + 1 : ℕ) : O)) = L * (ω + 1) * ((k + 1 : ℕ) : O) :=
    (lhVal_mul_nat hα₁A k).2.trans (by rw [hlh1])
  rw [← hmulLh]
  exact ((stops_add_lhVal_iff hR hmulA hβpos).1).2 hβst

end ChainTowerMultiplicative

/-! ### 6. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaMul2 : NONote := ⟨.oadd nOne.val 2 .zero, by decide⟩
private def nOmegaMul3 : NONote := ⟨.oadd nOne.val 3 .zero, by decide⟩
private def nOmegaSq : NONote := ⟨.oadd nTwo.val 1 .zero, by decide⟩
private def nOmegaSqMul2 : NONote := ⟨.oadd nTwo.val 2 .zero, by decide⟩
private def nOmegaSqPlusOmega : NONote := ⟨.oadd nTwo.val 1 nOmega.val, by decide⟩

/-- `lh(ω · 2) = lh(ω) · 2 = ω · 2 + 1` below `ε₀`. -/
theorem r1calc_endpoint_omega_mul2 :
    endpoint nOmegaMul2.val = .oadd nOne.val 2 nOne.val := by decide

theorem r1calc_interval_omega_mul2 :
    intervalCheck nOmegaMul2 ⟨.oadd nOne.val 2 nOne.val, by decide⟩ = true := by decide

theorem r1calc_interval_omega_mul2_past :
    intervalCheck nOmegaMul2 ⟨.oadd nOne.val 2 nTwo.val, by decide⟩ = false := by decide

/-- `lh(ω · 3) = lh(ω) · 3 = ω · 3 + 1` below `ε₀`. -/
theorem r1calc_endpoint_omega_mul3 :
    endpoint nOmegaMul3.val = .oadd nOne.val 3 nOne.val := by decide

/-- `lh(ω² · 2) = lh(ω²) · 2 = ω² · 2 + 2` below `ε₀`. -/
theorem r1calc_endpoint_omegaSq_mul2 :
    endpoint nOmegaSqMul2.val = .oadd nTwo.val 2 nTwo.val := by decide

theorem r1calc_interval_omegaSq_mul2 :
    intervalCheck nOmegaSqMul2 ⟨.oadd nTwo.val 2 nTwo.val, by decide⟩ = true := by decide

theorem r1calc_interval_omegaSq_mul2_past :
    intervalCheck nOmegaSqMul2 ⟨.oadd nTwo.val 2 nThree.val, by decide⟩ = false := by decide

/-- Hard-wall shift at `ω² + 2`: `lh(ω² + ω) = (ω² + 2) + (ω + 1) = ω² + ω + 1`. -/
theorem r1calc_endpoint_omegaSq_plus_omega :
    endpoint nOmegaSqPlusOmega.val = .oadd nTwo.val 1 (.oadd nOne.val 1 nOne.val) := by decide

theorem r1calc_interval_omegaSq_plus_omega :
    intervalCheck nOmegaSqPlusOmega
      ⟨.oadd nTwo.val 1 (.oadd nOne.val 1 nOne.val), by decide⟩ = true := by decide

theorem r1calc_interval_omegaSq_plus_omega_past :
    intervalCheck nOmegaSqPlusOmega
      ⟨.oadd nTwo.val 1 (.oadd nOne.val 1 nTwo.val), by decide⟩ = false := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightStopsShiftAlgebra

#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.not_stops_succ
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.isSuccLimit_of_stops_pos
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.stops_zero
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.stops_omega
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.openWall_add_iff_of_hardWall
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.stops_add_iff_of_hardWall
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.stops_add_lhVal_iff
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.stops_sSup
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.stops_iSup
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.stops_iff_eq_sSup_le
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.lt_nextStops
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.nextStops_lt_coreBound
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.stops_nextStops
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.min1_nextStops
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.openWall_nextStops
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.no_stops_between_self_and_nextStops
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.isLeast_stops_gt
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.componentEnd_eq_lhVal_of_mem_component
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.nextOpenWall_eq_lhVal_add_one
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.nextStops_eq_lhVal_add_omega
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.lhVal_mul_nat
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.kappaVal_mul_nat
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.kappaVal_mul_omega
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.stops_lhVal_mul_omega
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.nativeChainIndex_mul_omega_stops
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.alpha1_shift_and_mul_omega_exact
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.r1calc_endpoint_omega_mul2
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.r1calc_interval_omega_mul2
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.r1calc_interval_omega_mul2_past
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.r1calc_endpoint_omega_mul3
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.r1calc_endpoint_omegaSq_mul2
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.r1calc_interval_omegaSq_mul2
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.r1calc_interval_omegaSq_mul2_past
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.r1calc_endpoint_omegaSq_plus_omega
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.r1calc_interval_omegaSq_plus_omega
#print axioms LogicUnity.CrossRepo.HeightStopsShiftAlgebra.r1calc_interval_omegaSq_plus_omega_past
