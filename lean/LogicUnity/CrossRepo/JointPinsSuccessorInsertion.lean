import LogicUnity.CrossRepo.JointPinsLaneThresholds
import LogicUnity.CrossRepo.JointPinsEps0MulOmega

/-!
# JOINTPINS (`E`-side): Successor Insertion Reduction, Witnessed Thresholds, and Toy-Model Separations

Advances `ROADMAP.md` Active #2 (`JOINTPINS + stage-1 INVARIANCE`, `E`-side `S_E = C_E`) in ZFC
(no normal measure or large-cardinal hypothesis).

## Contents

1. **General ZFC successor & reach-closure laws in `E` (any well-order):**
   - `E_cons_covBy_iff`: when `q ⋖ p = x 0 = y 0`, `E (n + 1) (cons q x) (cons q y) ↔ E n x y`.
   - `E_lower_first_fixed`: unconditional lowering of the first fixed coordinate at any width.
   - `not_reach_of_covBy`: no successor reaches strictly above itself (`q ⋖ p < c → ¬ Reach p c`).
   - `not_moving_target_zero_of_covBy`: a successor is never a moving target at slot `0`.
   - `fixed_pred_excludes_succ_moving`: if `q ⋖ p` and `q` is a fixed coordinate of `E m u v`,
     then `p` is neither a moving target nor a moving source in `(u, v)`.
   - `reach_of_cofinal_reach`: `{r ≤ b | Reach r b}` is closed under limits (cofinal reaching
     points below `p ≤ b` force `Reach p b`).

2. **Width-one thresholds & witnessed thresholds:**
   - `IsThreshold`, `WitnessedThreshold`, `threshold_isLimit_of_witnessed`.
   - `unwitnessed_threshold_of_gap`: if `S_E < C_E`, `p* = leastFailParam` is an unwitnessed
     threshold of `(S_E, C_E)` (and no `r ≤ S_E` reaches `C_E`).
   - `stageOne_eq_coreLimit_of_witnessed_thresholds`: if every width-1 threshold of `(S_E, C_E)`
     is witnessed, then `S_E = C_E`.
   - `all_thresholds_witnessed_le_eps0_mul_omega`: on `Ordinal.{0}`, every width-1 threshold
     with roof `b ≤ ε₀ · ω` is witnessed (hence a limit; no successor thresholds exist `≤ ε₀ · ω`).

3. **Successor Insertion (`SuccInsertAt`) exact induction reduction:**
   - `SuccInsertAt q p c`: for `q ⋖ p`, every row `E (n + 1) (cons q x) (cons q y)` with
     `p < x 0` and `y n ≤ c` yields `E (n + 1) (cons p x) (cons p y)`.
   - `fixedParam_succ_of_succInsert`: `SuccInsertAt` rules out successor `p*`.
   - `succInsert_le_eps0_mul_omega`: unconditional `SuccInsertAt q p (ε₀ · ω)` on `Ordinal.{0}`.
   - `succInsert_of_reset_keep`: exact well-founded induction reduction of `SuccInsertAt q p c`
     to reset-preservation (`h' z := if z = p then p else h z`) solely on test rows where `p`
     appears as an interior fixed coordinate (`0 < k < m`), a moving source (`u k < p = v k`),
     or a moving target (`u k = p < v k`, `k > 0`). All other cases (`p` absent, `h p = p`,
     roof `v m = p`, leading fixed `u 0 = v 0 = p`, leading moving target `u 0 = p < v 0`) are
     discharged unconditionally.

4. **Positive-relational toy-model separations (formalizing `jointpins-relcut-report.md`):**
   - `toySuccR` (`{(1, ω·2)} ∪ {(n, k) : 2 ≤ n < k < ω}`): every finite set copies `< ω`, yet
     parameter `1` (`0 ⋖ 1 < ω`) is a failing successor parameter (`PosLowerPin`, not `PosUpperPin`).
   - `toyLimR` (`{(ω, ω·3)} ∪ {(n, ω·2 + n) : n < ω}`): every finite set copies `< ω · 3`, yet
     parameter `ω` (`Order.IsSuccLimit ω`) is a failing limit parameter (not `PosLowerPin`).

5. **`R1Calculator` `< ε₀` kernel check (`by decide`):**
   - Checks `endpoint` and `intervalCheck` at `ω^ω` vs its successor `ω^ω + 1`.
-/

namespace LogicUnity.CrossRepo.JointPinsSuccessorInsertion

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsLaneThresholds
open LogicUnity.CrossRepo.JointPinsEps0MulOmega
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration (eps0)
open Ordinal

set_option linter.unusedSectionVars false

universe u

/-! ### Part 1: General ZFC successor non-movement and reach-closure laws in `E` -/

section GeneralSuccessorLaws

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Prepending a covered predecessor at a fixed slot 0 is an exact equivalence.**
If `q ⋖ p` and `x 0 = p = y 0`, then `E (n + 1) (cons q x) (cons q y) ↔ E n x y`. -/
theorem E_cons_covBy_iff {n : ℕ} {x y : ℕ → Ω} {q p : Ω}
    (hqp : q ⋖ p) (hx0 : x 0 = p) (hy0 : y 0 = p) :
    E (n + 1) (cons q x) (cons q y) ↔ E n x y := by
  classical
  constructor
  · intro hE
    have hsh : Shape n x y :=
      ⟨fun i j hij hj => hE.shape.left (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_le_succ hj),
       fun i j hij hj => hE.shape.right (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_le_succ hj),
       fun i hi => hE.shape.le (i + 1) (Nat.succ_le_succ hi)⟩
    refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
    have hq_lt : q < y n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hy0]; exact hqp.lt
      · exact hqp.lt.trans (hy0 ▸ hsh.right 0 n hn le_rfl)
    obtain ⟨h, rh⟩ := hE.respond (insert q F) (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hq_lt
      · exact hlow z hz)
    have sub {z} (hz : z ∈ F) : z ∈ insert q F := Finset.mem_insert_of_mem hz
    refine ⟨h, fun a ha b hb hab => rh.mono a (sub ha) b (sub hb) hab, ?_, ?_, ?_, ?_⟩
    · intro z hz hzx
      rw [hx0] at hzx
      have hzq : z ≤ q := not_lt.mp fun hqz => hqp.2 hqz hzx
      rcases hzq.lt_or_eq with hlt | rfl
      · exact rh.fix z (sub hz) hlt
      · simpa [cons] using rh.pin 0 (Nat.zero_le _) (Finset.mem_insert_self _ _)
    · intro i hi hyF
      simpa [cons] using rh.pin (i + 1) (Nat.succ_le_succ hi) (sub hyF)
    · intro z hz
      simpa [cons] using rh.bound z (sub hz)
    · intro m u v huv inF
      exact rh.keep m u v huv fun i hi => ⟨sub (inF i hi).1, sub (inF i hi).2⟩
  · intro hE
    exact hE.param (p := q) (hx0 ▸ hqp.lt)

/-- **Unconditional lowering of the first fixed coordinate (any width `n ≥ 1`).**
If `E (n + 1) (cons M x) (cons M y)` and `p < M`, then `E (n + 1) (cons p x) (cons p y)`. -/
theorem E_lower_first_fixed {n : ℕ} {x y : ℕ → Ω} {p M : Ω}
    (hE : E (n + 1) (cons M x) (cons M y)) (hpM : p < M) :
    E (n + 1) (cons p x) (cons p y) := by
  have h1 : E (n + 2) (cons p (cons M x)) (cons p (cons M y)) :=
    hE.param (p := p) hpM
  let φ : ℕ → ℕ := fun i => if i = 0 then 0 else i + 1
  have hres := h1.restrict (m := n + 1) (φ := φ)
    (by intro i j hij hj; simp only [φ]; split_ifs <;> omega)
    rfl (by simp [φ])
  refine hres.congr (fun i _ => ?_) (fun i _ => ?_)
  · rcases i with _ | i <;> rfl
  · rcases i with _ | i <;> rfl

/-- **No successor reaches strictly above itself.** -/
theorem not_reach_of_covBy {q p c : Ω} (hqp : q ⋖ p) (hpc : p < c) : ¬ Reach p c := by
  intro hR
  obtain ⟨h, rh⟩ := hR.respond {q, p} (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hqp.lt.trans hpc
    · rw [Finset.mem_singleton.mp hz]; exact hpc)
  have hq : h q = q := rh.fix q (by simp) hqp.lt
  have h1 : h q < h p := rh.mono q (by simp) p (by simp) hqp.lt
  have h2 : h p < p := rh.bound p (by simp)
  rw [hq] at h1
  exact hqp.2 h1 h2

/-- **A successor is never a moving target at slot `0`.** -/
theorem not_moving_target_zero_of_covBy {m : ℕ} {u v : ℕ → Ω} {q p : Ω}
    (hqp : q ⋖ p) (hE : E m u v) (hu0 : u 0 = p) : v 0 = p := by
  rcases (hE.shape.le 0 (Nat.zero_le _)).eq_or_lt with h | hlt
  · exact (hu0 ▸ h).symm
  · exfalso
    rw [hu0] at hlt
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact not_reach_of_covBy hqp hlt
        (hE.congr (fun i hi => (Nat.eq_zero_of_le_zero hi) ▸ hu0)
          (fun i hi => (Nat.eq_zero_of_le_zero hi) ▸ rfl))
    · have hv0_lt : v 0 < v m := hE.shape.right 0 m hm le_rfl
      obtain ⟨h, rh⟩ := hE.respond {q, p, v 0} (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (hqp.lt.trans hlt).trans hv0_lt
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hlt.trans hv0_lt
        · rw [Finset.mem_singleton.mp hz]; exact hv0_lt)
      have hq : h q = q := rh.fix q (by simp) (hu0 ▸ hqp.lt)
      have hv0 : h (v 0) = p := hu0 ▸ rh.pin 0 (Nat.zero_le _) (by simp)
      have h1 : h q < h p := rh.mono q (by simp) p (by simp) hqp.lt
      have h2 : h p < h (v 0) := rh.mono p (by simp) (v 0) (by simp) hlt
      rw [hq] at h1
      rw [hv0] at h2
      exact hqp.2 h1 h2

/-- **A fixed predecessor excludes its successor from moving in either direction.**
If `q ⋖ p` and `q` is a fixed coordinate (`u j = v j = q`) of `E m u v`, then `p` is neither
a moving target (`u k = p < v k`) nor a moving source (`u k < p = v k`). -/
theorem fixed_pred_excludes_succ_moving {m j k : ℕ} {u v : ℕ → Ω} {q p : Ω}
    (hqp : q ⋖ p) (hE : E m u v) (hj : j ≤ m) (hk : k ≤ m) (huj : u j = q) (hvj : v j = q) :
    ¬ (u k = p ∧ p < v k) ∧ ¬ (u k < p ∧ v k = p) := by
  constructor
  · rintro ⟨huk, hpk⟩
    have hjk : j < k := by
      by_contra hkj
      have hle : u k ≤ u j := by
        rcases (not_lt.mp hkj).eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (hE.shape.left k j hlt hj).le
      rw [huk, huj] at hle
      exact hqp.lt.not_ge hle
    have hkj1 : k = j + 1 := by
      by_contra hne
      have h1 : j + 1 < k := by omega
      have ha : q < u (j + 1) := huj ▸ hE.shape.left j (j + 1) (Nat.lt_succ_self j) (by omega)
      have hb : u (j + 1) < p := huk ▸ hE.shape.left (j + 1) k h1 hk
      exact hqp.2 ha hb
    rcases hk.eq_or_lt with rfl | hkm
    · obtain ⟨h, rh⟩ := hE.respond {q, p} (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hqp.lt.trans hpk
        · rw [Finset.mem_singleton.mp hz]; exact hpk)
      have hq : h q = q := by
        have := rh.pin j hj (hvj ▸ by simp)
        rwa [hvj, huj] at this
      have h1 : h q < h p := rh.mono q (by simp) p (by simp) hqp.lt
      have h2 : h p < p := huk ▸ rh.bound p (by simp)
      rw [hq] at h1
      exact hqp.2 h1 h2
    · have hvk_lt : v k < v m := hE.shape.right k m hkm le_rfl
      obtain ⟨h, rh⟩ := hE.respond {q, p, v k} (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (hqp.lt.trans hpk).trans hvk_lt
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hpk.trans hvk_lt
        · rw [Finset.mem_singleton.mp hz]; exact hvk_lt)
      have hq : h q = q := by
        have := rh.pin j hj (hvj ▸ by simp)
        rwa [hvj, huj] at this
      have hvk : h (v k) = p := huk ▸ rh.pin k hk (by simp)
      have h1 : h q < h p := rh.mono q (by simp) p (by simp) hqp.lt
      have h2 : h p < h (v k) := rh.mono p (by simp) (v k) (by simp) hpk
      rw [hq] at h1
      rw [hvk] at h2
      exact hqp.2 h1 h2
  · rintro ⟨huk, hvk⟩
    have hukq : u k ≤ q := not_lt.mp fun hqu => hqp.2 hqu huk
    have hkj : k ≤ j := by
      by_contra hjk
      have := hE.shape.left j k (not_le.mp hjk) hk
      rw [huj] at this
      exact this.not_ge hukq
    have hvle : v k ≤ v j := by
      rcases hkj.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (hE.shape.right k j hlt hj).le
    rw [hvk, hvj] at hvle
    exact hqp.lt.not_ge hvle

/-- **Closedness of `{r ≤ b | Reach r b}` under limits (ZFC, any well-order).**
If `p ≤ b`, some `q₀ < p`, and points reaching `b` are cofinal in `(· ≤ p)`, then `Reach p b`. -/
theorem reach_of_cofinal_reach {p b : Ω} (hpb : p ≤ b) (hq₀ : ∃ q₀, q₀ < p)
    (hcof : ∀ q < p, ∃ r, q < r ∧ r ≤ p ∧ Reach r b) : Reach p b := by
  classical
  by_cases heq : ∃ r, r = p ∧ Reach r b
  · obtain ⟨r, rfl, hR⟩ := heq; exact hR
  · obtain ⟨q₀, hq₀p⟩ := hq₀
    refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => hpb⟩, fun F hlow => ?_⟩
    let Low : Finset Ω := insert q₀ (F.filter (· < p))
    have hLowne : Low.Nonempty := ⟨q₀, Finset.mem_insert_self _ _⟩
    let q : Ω := Low.max' hLowne
    have hqp : q < p := by
      have hm := Low.max'_mem hLowne
      rcases Finset.mem_insert.mp hm with h | h
      · show Low.max' hLowne < p; rw [h]; exact hq₀p
      · exact (Finset.mem_filter.mp h).2
    obtain ⟨r, hqr, hrp, hRb⟩ := hcof q hqp
    have hr_lt : r < p := lt_of_le_of_ne hrp fun h => heq ⟨r, h, hRb⟩
    obtain ⟨h, rh⟩ := hRb.respond F hlow
    refine ⟨h, rh.mono, ?_, ?_, fun z hz => (rh.bound z hz).trans hr_lt, rh.keep⟩
    · intro z hz hzp
      have hzq : z ≤ q := Low.le_max' z (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz, hzp⟩))
      exact rh.fix z hz (hzq.trans_lt hqr)
    · intro i hi hyF
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      exact absurd (hlow _ hyF) (lt_irrefl _)

end GeneralSuccessorLaws

/-! ### Part 2: Width-one thresholds and witnessed thresholds -/

section WidthOneThresholds

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `p` is a nontrivial width-one threshold of `(a, b)`: some `q₀ < p`, every `q < p`
satisfies `E 1 (q, a) (q, b)`, while `p` itself does not. -/
def IsThreshold (a b p : Ω) : Prop :=
  (∃ q₀, q₀ < p) ∧ p < a ∧ a < b ∧
    (∀ q < p, E 1 (cons q (fun _ => a)) (cons q (fun _ => b))) ∧
    ¬ E 1 (cons p (fun _ => a)) (cons p (fun _ => b))

/-- A width-one threshold `p` of `(a, b)` is *witnessed* if `p` reaches `b`. -/
def WitnessedThreshold (a b p : Ω) : Prop :=
  IsThreshold a b p ∧ Reach p b

/-- Every witnessed threshold is a limit (has no covered predecessor). -/
theorem threshold_not_covBy_of_witnessed {a b p : Ω} (h : WitnessedThreshold a b p) :
    ∀ q, ¬ (q ⋖ p) := by
  intro q hqp
  exact not_reach_of_covBy hqp (h.1.2.1.trans h.1.2.2.1) h.2

/-- **In a gap `S_E < C_E`, `p* = leastFailParam` is an unwitnessed threshold of `(S_E, C_E)`.**
In fact, no point `r ≤ S_E` reaches `C_E`. -/
theorem unwitnessed_threshold_of_gap (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    IsThreshold (iterCore hreg 1).1 (coreLimit hreg) (leastFailParam hreg hgap) ∧
      ¬ Reach (leastFailParam hreg hgap) (coreLimit hreg) ∧
      ∀ r ≤ (iterCore hreg 1).1, ¬ Reach r (coreLimit hreg) := by
  have hp_lt : leastFailParam hreg hgap < (iterCore hreg 1).1 :=
    leastFailParam_lt_stageOne hreg hgap
  have hno_reach : ∀ r ≤ (iterCore hreg 1).1, ¬ Reach r (coreLimit hreg) := by
    intro r hrS hR
    rcases hrS.eq_or_lt with rfl | hlt
    · have hE : E 1 (cons (leastFailParam hreg hgap) (fun _ => (iterCore hreg 1).1))
          (cons (leastFailParam hreg hgap) (fun _ => coreLimit hreg)) :=
        hR.param (p := leastFailParam hreg hgap) hp_lt
      exact leastFailParam_not_E1 hreg hgap hE
    · have hltC := (JointPinsStageOneBarriers.E_lt_stageOne_iff hreg hR).mp hlt
      exact hgap.not_ge hltC.le
  refine ⟨⟨⟨botElem hreg, botElem_lt_leastFailParam hreg hgap⟩, hp_lt, hgap, ?_,
      leastFailParam_not_E1 hreg hgap⟩,
    hno_reach _ hp_lt.le, hno_reach⟩
  intro q hq
  exact fixedParam_of_lt_leastFailParam hreg hgap hq _ hgap.le

/-- **Sufficient witnessed-threshold criterion for `S_E = C_E`.**
If every width-1 threshold of `(S_E, C_E)` is witnessed, then `S_E = C_E`. -/
theorem stageOne_eq_coreLimit_of_witnessed_thresholds (hreg : OmegaRegular Ω)
    (hwit : ∀ p, IsThreshold (iterCore hreg 1).1 (coreLimit hreg) p →
      WitnessedThreshold (iterCore hreg 1).1 (coreLimit hreg) p) :
    (iterCore hreg 1).1 = coreLimit hreg := by
  by_contra hne
  have hgap : (iterCore hreg 1).1 < coreLimit hreg :=
    lt_of_le_of_ne (iterCore_le_core hreg (coreLimit_isCore hreg) 1) hne
  obtain ⟨hthr, hnotR, -⟩ := unwitnessed_threshold_of_gap hreg hgap
  exact hnotR (hwit _ hthr).2

end WidthOneThresholds

section ThresholdsBelowEps0MulOmega

private abbrev O := Ordinal.{0}

/-- **Every nontrivial width-1 threshold with roof `b ≤ ε₀ · ω` is witnessed (unconditional in ZFC).**
Consequently, no successor threshold exists at or below `ε₀ · ω`. -/
theorem all_thresholds_witnessed_le_eps0_mul_omega {a b p : O}
    (hb : b ≤ eps0 * ω) (hthr : IsThreshold a b p) :
    WitnessedThreshold a b p ∧ Order.IsSuccLimit p := by
  obtain ⟨hq₀, hpa, hab, hbelow, hfail⟩ := hthr
  have hR_wit : Reach p b := by
    refine reach_of_cofinal_reach (hpa.trans hab).le hq₀ fun q hq => ?_
    have hEq := hbelow q hq
    rcases hb.eq_or_lt with rfl | hb_lt
    · have hcls := (E_succ_eps0_mul_omega_iff (k := 0) (by simp [cons])).mp hEq
      rcases hcls.2.2 with h_eq | ⟨m, hm, hqm, hma⟩
      · exact absurd h_eq hab.ne
      · have hRb : Reach (eps0 * (m : O)) (eps0 * ω) := reach_eps0_mul_omega hm
        have hrp : eps0 * (m : O) ≤ p := by
          by_contra hpr
          exact hfail (E1_of_reach (not_le.mp hpr) hma hab.le hRb)
        exact ⟨eps0 * (m : O), hqm, hrp, hRb⟩
    · have hcls := (E_succ_lt_eps0_mul_omega_iff (k := 0) (by simpa [cons] using hb_lt)).mp hEq
      rcases hcls.2.2 with h_eq | ⟨r, hqr, hra, hRb⟩
      · exact absurd h_eq hab.ne
      · have hrp : r ≤ p := by
          by_contra hpr
          exact hfail (E1_of_reach (not_le.mp hpr) hra hab.le hRb)
        exact ⟨r, hqr, hrp, hRb⟩
  have hwit : WitnessedThreshold a b p := ⟨⟨hq₀, hpa, hab, hbelow, hfail⟩, hR_wit⟩
  have hlim : Order.IsSuccLimit p := by
    obtain ⟨q₀, hq₀p⟩ := hq₀
    refine ⟨not_isMin_iff.mpr ⟨q₀, hq₀p⟩, fun q hqp => threshold_not_covBy_of_witnessed hwit q hqp⟩
  exact ⟨hwit, hlim⟩

end ThresholdsBelowEps0MulOmega


/-! ### Part 3: Successor Insertion (`SuccInsertAt`) and exact reset-preservation reduction -/

section SuccessorInsertion

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Successor Insertion at `q ⋖ p` up to roof `c` (`SI`):**
every row `E (n + 1) (cons q x) (cons q y)` with `p < x 0` and `y n ≤ c` yields
`E (n + 1) (cons p x) (cons p y)`. -/
def SuccInsertAt (q p c : Ω) : Prop :=
  ∀ (n : ℕ) (x y : ℕ → Ω),
    p < x 0 → y n ≤ c →
    E (n + 1) (cons q x) (cons q y) →
    E (n + 1) (cons p x) (cons p y)

/-- `SuccInsertAt` across `q ⋖ p` transfers `FixedParam S` from `q` to `p`. -/
theorem fixedParam_succ_of_succInsert {q p S : Ω} (hpS : p < S)
    (hq : FixedParam S q) (hSI : ∀ c, S ≤ c → SuccInsertAt q p c) :
    FixedParam S p := by
  intro c hSc
  exact hSI c hSc 0 (fun _ => S) (fun _ => c) hpS le_rfl (hq c hSc)

/-- If `S_E < C_E` and `q ⋖ p*`, then `SuccInsertAt q p* C_E` must fail. -/
theorem not_succInsert_at_leastFailParam_covBy (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) {q : Ω}
    (hqp : q ⋖ leastFailParam hreg hgap) :
    ¬ SuccInsertAt q (leastFailParam hreg hgap) (coreLimit hreg) := by
  intro hSI
  have hq : FixedParam (iterCore hreg 1).1 q :=
    fixedParam_of_lt_leastFailParam hreg hgap hqp.lt
  have hE1 := hSI 0 (fun _ => (iterCore hreg 1).1) (fun _ => coreLimit hreg)
    (leastFailParam_lt_stageOne hreg hgap) le_rfl (hq (coreLimit hreg) hgap.le)
  exact leastFailParam_not_E1 hreg hgap hE1

/-- The three genuinely hard test-row shapes for the point-reset map
`h' z := if z = p then p else h z` when `p < h p`:
1. interior fixed (`0 < k < m`, `u k = p = v k`),
2. moving source (`k < m`, `u k < p = v k`), or
3. interior moving target (`0 < k ≤ m`, `u k = p < v k`).
Every other case (`p` absent, `h p = p`, roof `v m = p`, leading fixed `u 0 = v 0 = p`,
leading moving target `u 0 = p < v 0`) is discharged unconditionally in ZFC. -/
def IsHardResetRow (p : Ω) (m : ℕ) (u v : ℕ → Ω) : Prop :=
  (∃ k, 0 < k ∧ k < m ∧ u k = p ∧ v k = p) ∨
  (∃ k, k < m ∧ u k < p ∧ v k = p) ∨
  (∃ k, 0 < k ∧ k ≤ m ∧ u k = p ∧ p < v k)

/-- **Exact reset-preservation reduction for `SuccInsertAt`:**
Given `q ⋖ p`, `p < x 0`, and `E (n + 1) (cons q x) (cons q y)`, to obtain
`E (n + 1) (cons p x) (cons p y)` it is sufficient that for every finite `F ⊂ y n`
there exists a response `h` to `E (n + 1) (cons q x) (cons q y)` on `insert q (insert p F)`
whose reset `h' z := if z = p then p else h z` preserves `E m u v` solely on hard rows
`IsHardResetRow p m u v` inside `F` when `p < h p`. -/
theorem E_cons_succ_of_hard_reset_keep {n : ℕ} {x y : ℕ → Ω} {q p : Ω}
    (hqp : q ⋖ p) (hpx0 : p < x 0)
    (hE : E (n + 1) (cons q x) (cons q y))
    (hkeep_hard : ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ h : Ω → Ω,
        Response (n + 1) (cons q x) (cons q y) E E (insert q (insert p F)) h ∧
        (p < h p →
          ∀ (m : ℕ) (u v : ℕ → Ω), E m u v →
            (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) →
            IsHardResetRow p m u v →
            E m (fun i => if u i = p then p else h (u i))
                (fun i => if v i = p then p else h (v i)))) :
    E (n + 1) (cons p x) (cons p y) := by
  classical
  have hshq : Shape (n + 1) (cons q x) (cons q y) := hE.shape
  have hpy0 : p < y 0 := hpx0.trans_le (by simpa [cons] using hshq.le 1 (Nat.succ_le_succ (Nat.zero_le _)))
  have hsh : Shape (n + 1) (cons p x) (cons p y) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          rcases Nat.eq_zero_or_pos j' with rfl | hj'
          · simpa [cons] using hpx0
          · exact hpx0.trans (by simpa [cons] using hshq.left 1 (j' + 1) (Nat.succ_lt_succ hj') hj)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simpa [cons] using hshq.left (i' + 1) (j' + 1) hij hj
    · intro i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          rcases Nat.eq_zero_or_pos j' with rfl | hj'
          · simpa [cons] using hpy0
          · exact hpy0.trans (by simpa [cons] using hshq.right 1 (j' + 1) (Nat.succ_lt_succ hj') hj)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simpa [cons] using hshq.right (i' + 1) (j' + 1) hij hj
    · intro i hi
      cases i with
      | zero => exact le_rfl
      | succ i' => simpa [cons] using hshq.le (i' + 1) hi
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  obtain ⟨h, rh, hhard⟩ := hkeep_hard F hlow
  let F' : Finset Ω := insert q (insert p F)
  have hqF' : q ∈ F' := Finset.mem_insert_self _ _
  have hpF' : p ∈ F' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have sub {z} (hz : z ∈ F) : z ∈ F' := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
  have hhq : h q = q := by simpa [cons] using rh.pin 0 (Nat.zero_le _) hqF'
  have hfix_lt_p : ∀ z ∈ F', z < p → h z = z := by
    intro z hz hzp
    have hzq : z ≤ q := not_lt.mp fun hqz => hqp.2 hqz hzp
    rcases hzq.lt_or_eq with hlt | rfl
    · exact rh.fix z hz (by simpa [cons] using hlt)
    · exact hhq
  have hp_le_hp : p ≤ h p := by
    have hq_lt_hp : q < h p := hhq ▸ rh.mono q hqF' p hpF' hqp.lt
    exact not_lt.mp fun hlt => hqp.2 hq_lt_hp hlt
  let h' : Ω → Ω := fun z => if z = p then p else h z
  refine ⟨h', ?_, ?_, ?_, ?_, ?_⟩
  · -- mono
    intro a ha b hb hab
    by_cases hap : a = p
    · rw [hap] at hab ⊢
      have hbp : b ≠ p := ne_of_gt hab
      simp only [h', ite_true, ite_false, hbp]
      exact hp_le_hp.trans_lt (rh.mono p hpF' b (sub hb) hab)
    · by_cases hbp : b = p
      · rw [hbp] at hab ⊢
        simp only [h', ite_true, ite_false, hap]
        rw [hfix_lt_p a (sub ha) hab]
        exact hab
      · simp only [h', ite_false, hap, hbp]
        exact rh.mono a (sub ha) b (sub hb) hab
  · -- fix
    intro z hz hzp
    have hzp' : z < p := by simpa [cons] using hzp
    simp only [h', ite_false, ne_of_lt hzp']
    exact hfix_lt_p z (sub hz) hzp'
  · -- pin
    intro i hi hyF
    cases i with
    | zero => simp [h', cons]
    | succ i' =>
      have hy_gt : p < y i' := by
        rcases Nat.eq_zero_or_pos i' with rfl | hi'
        · exact hpy0
        · exact hpy0.trans (by simpa [cons] using hshq.right 1 (i' + 1) (Nat.succ_lt_succ hi') hi)
      simp only [h', cons, ite_false, ne_of_gt hy_gt]
      simpa [cons] using rh.pin (i' + 1) hi (sub hyF)
  · -- bound
    intro z hz
    by_cases hzp : z = p
    · subst hzp
      simp only [h', ite_true, cons]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact hpx0
      · exact hpx0.trans (by simpa [cons] using hshq.left 1 (n + 1) (Nat.succ_lt_succ hn) le_rfl)
    · simp only [h', ite_false, hzp]
      simpa [cons] using rh.bound z (sub hz)
  · -- keep
    intro m u v huv inF
    rcases hp_le_hp.eq_or_lt with hpeq | hplt
    · -- Case h p = p: h' = h everywhere
      have heq : ∀ z, h' z = h z := by
        intro z
        by_cases hzp : z = p
        · dsimp only [h']; rw [if_pos hzp, hzp]; exact hpeq
        · dsimp only [h']; rw [if_neg hzp]
      exact (rh.keep m u v huv fun i hi => ⟨sub (inF i hi).1, sub (inF i hi).2⟩).congr
        (fun i _ => (heq (u i)).symm) (fun i _ => (heq (v i)).symm)
    · -- Case p < h p
      by_cases hpres : ∃ i ≤ m, u i = p ∨ v i = p
      · -- Check roof v m = p
        by_cases hroof : v m = p
        · -- Every u i, v i ≤ p, so h' = id on {u i, v i : i ≤ m}
          have hid : ∀ z ∈ F, z ≤ p → h' z = z := by
            intro z hz hzp
            rcases hzp.eq_or_lt with rfl | hlt
            · simp [h']
            · simp only [h', ite_false, ne_of_lt hlt]
              exact hfix_lt_p z (sub hz) hlt
          refine huv.congr ?_ ?_
          · intro i hi
            have hvle : v i ≤ p := by
              rcases hi.eq_or_lt with rfl | hlt
              · exact hroof.le
              · exact (huv.shape.right i m hlt le_rfl).le.trans hroof.le
            exact (hid (u i) (inF i hi).1 ((huv.shape.le i hi).trans hvle)).symm
          · intro i hi
            have hvle : v i ≤ p := by
              rcases hi.eq_or_lt with rfl | hlt
              · exact hroof.le
              · exact (huv.shape.right i m hlt le_rfl).le.trans hroof.le
            exact (hid (v i) (inF i hi).2 hvle).symm
        · -- v m ≠ p; split on whether p appears at index 0
          obtain ⟨k, hkm, hk⟩ := hpres
          by_cases hk0 : k = 0
          · subst hk0
            rcases hk with hu0 | hv0
            · by_cases hv0' : v 0 = p
              · -- Leading fixed: u 0 = p = v 0, and k = 0 < m since v m ≠ p
                have hm_pos : 0 < m := by
                  rcases Nat.eq_zero_or_pos m with rfl | hpos
                  · exact absurd hv0' hroof
                  · exact hpos
                obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
                have hbase : E (m' + 1) (fun i => h (u i)) (fun i => h (v i)) :=
                  rh.keep (m' + 1) u v huv fun i hi => ⟨sub (inF i hi).1, sub (inF i hi).2⟩
                have hbase' : E (m' + 1)
                    (cons (h p) (fun i => h (u (i + 1))))
                    (cons (h p) (fun i => h (v (i + 1)))) :=
                  hbase.congr
                    (fun i _ => by cases i <;> simp [cons, hu0])
                    (fun i _ => by cases i <;> simp [cons, hv0'])
                have hlow' := E_lower_first_fixed hbase' hplt
                refine hlow'.congr ?_ ?_
                · intro i hi
                  cases i with
                  | zero => simp [cons, h', hu0]
                  | succ i' =>
                    have hgt : p < u (i' + 1) := hu0 ▸ huv.shape.left 0 (i' + 1) (Nat.succ_pos _) hi
                    simp [cons, h', ne_of_gt hgt]
                · intro i hi
                  cases i with
                  | zero => simp [cons, h', hv0']
                  | succ i' =>
                    have hgt : p < v (i' + 1) := hv0' ▸ huv.shape.right 0 (i' + 1) (Nat.succ_pos _) hi
                    simp [cons, h', ne_of_gt hgt]
              · -- Leading moving target: u 0 = p < v 0 (impossible!)
                exact False.elim (hv0' (not_moving_target_zero_of_covBy hqp huv hu0))
            · -- v 0 = p; either u 0 = p (handled via E_lower_first_fixed) or u 0 < p (hard moving source)
              rcases (hv0 ▸ huv.shape.le 0 (Nat.zero_le _)).lt_or_eq with hu0lt | hu0eq
              · have hm_pos : 0 < m := by
                  rcases Nat.eq_zero_or_pos m with rfl | hpos
                  · exact absurd hv0 hroof
                  · exact hpos
                exact hhard hplt m u v huv inF (Or.inr (Or.inl ⟨0, hm_pos, hu0lt, hv0⟩))
              · have hm_pos : 0 < m := by
                  rcases Nat.eq_zero_or_pos m with rfl | hpos
                  · exact absurd hv0 hroof
                  · exact hpos
                obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
                have hbase : E (m' + 1) (fun i => h (u i)) (fun i => h (v i)) :=
                  rh.keep (m' + 1) u v huv fun i hi => ⟨sub (inF i hi).1, sub (inF i hi).2⟩
                have hbase' : E (m' + 1)
                    (cons (h p) (fun i => h (u (i + 1))))
                    (cons (h p) (fun i => h (v (i + 1)))) :=
                  hbase.congr
                    (fun i _ => by cases i <;> simp [cons, hu0eq])
                    (fun i _ => by cases i <;> simp [cons, hv0])
                have hlow' := E_lower_first_fixed hbase' hplt
                refine hlow'.congr ?_ ?_
                · intro i hi
                  cases i with
                  | zero => simp [cons, h', hu0eq]
                  | succ i' =>
                    have hgt : p < u (i' + 1) := hu0eq ▸ huv.shape.left 0 (i' + 1) (Nat.succ_pos _) hi
                    simp [cons, h', ne_of_gt hgt]
                · intro i hi
                  cases i with
                  | zero => simp [cons, h', hv0]
                  | succ i' =>
                    have hgt : p < v (i' + 1) := hv0 ▸ huv.shape.right 0 (i' + 1) (Nat.succ_pos _) hi
                    simp [cons, h', ne_of_gt hgt]
          · -- k > 0: one of the three hard row types
            have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
            have hhard_row : IsHardResetRow p m u v := by
              rcases hk with huk | hvk
              · rcases (huk ▸ huv.shape.le k hkm).eq_or_lt with hvk_eq | hvk_lt
                · have hklt : k < m := lt_of_le_of_ne hkm (fun h => hroof (h ▸ hvk_eq.symm))
                  exact Or.inl ⟨k, hkpos, hklt, huk, hvk_eq.symm⟩
                · exact Or.inr (Or.inr ⟨k, hkpos, hkm, huk, hvk_lt⟩)
              · have hklt : k < m := lt_of_le_of_ne hkm (fun h => hroof (h ▸ hvk))
                rcases (hvk ▸ huv.shape.le k hkm).lt_or_eq with huk_lt | huk_eq
                · exact Or.inr (Or.inl ⟨k, hklt, huk_lt, hvk⟩)
                · exact Or.inl ⟨k, hkpos, hklt, huk_eq, hvk⟩
            exact hhard hplt m u v huv inF hhard_row
      · -- p absent from {u i, v i : i ≤ m}
        push Not at hpres
        refine (rh.keep m u v huv fun i hi => ⟨sub (inF i hi).1, sub (inF i hi).2⟩).congr ?_ ?_
        · intro i hi; simp [h', (hpres i hi).1]
        · intro i hi; simp [h', (hpres i hi).2]

/-- **Unconditional ZFC Successor Insertion at or below `ε₀ · ω` on `Ordinal.{0}`.** -/
theorem succInsert_le_eps0_mul_omega {q p : O} (hqp : q ⋖ p) :
    SuccInsertAt q p (eps0 * ω) := by
  intro n x y hpx0 hyn hE
  have hshq : Shape (n + 1) (cons q x) (cons q y) := hE.shape
  have hpy0 : p < y 0 := hpx0.trans_le (by simpa [cons] using hshq.le 1 (Nat.succ_le_succ (Nat.zero_le _)))
  have hsh : Shape (n + 1) (cons p x) (cons p y) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          rcases Nat.eq_zero_or_pos j' with rfl | hj'
          · simpa [cons] using hpx0
          · exact hpx0.trans (by simpa [cons] using hshq.left 1 (j' + 1) (Nat.succ_lt_succ hj') hj)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' => simpa [cons] using hshq.left (i' + 1) (j' + 1) hij hj
    · intro i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          rcases Nat.eq_zero_or_pos j' with rfl | hj'
          · simpa [cons] using hpy0
          · exact hpy0.trans (by simpa [cons] using hshq.right 1 (j' + 1) (Nat.succ_lt_succ hj') hj)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' => simpa [cons] using hshq.right (i' + 1) (j' + 1) hij hj
    · intro i hi
      cases i with
      | zero => exact le_rfl
      | succ i' => simpa [cons] using hshq.le (i' + 1) hi
  rcases hyn.eq_or_lt with hyn_eq | hyn_lt
  · have hcls := (E_succ_eps0_mul_omega_iff (k := n) (by simpa [cons] using hyn_eq)).mp hE
    refine (E_succ_eps0_mul_omega_iff (k := n) (by simpa [cons] using hyn_eq)).mpr ⟨hsh, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => rfl
      | succ i' => simpa [cons] using hcls.2.1 (i' + 1) hi
    · rcases hcls.2.2 with htop_eq | ⟨m, hm, hqm, hmx⟩
      · exact Or.inl htop_eq
      · refine Or.inr ⟨m, hm, ?_, hmx⟩
        cases n with
        | zero =>
          simp only [cons] at hqm ⊢
          have hp_le : p ≤ eps0 * (m : O) := not_lt.mp fun hlt => hqp.2 hqm hlt
          have hp_ne : p ≠ eps0 * (m : O) := by
            intro hpeq
            exact not_reach_of_covBy hqp (hpeq ▸ eps0_mul_nat_lt_eps0_mul_omega m)
              (hpeq ▸ reach_eps0_mul_omega hm)
          exact lt_of_le_of_ne hp_le hp_ne
        | succ n' => simpa [cons] using hqm
  · have hcls := (E_succ_lt_eps0_mul_omega_iff (k := n) (by simpa [cons] using hyn_lt)).mp hE
    refine (E_succ_lt_eps0_mul_omega_iff (k := n) (by simpa [cons] using hyn_lt)).mpr ⟨hsh, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => rfl
      | succ i' => simpa [cons] using hcls.2.1 (i' + 1) hi
    · rcases hcls.2.2 with htop_eq | ⟨r, hqr, hrx, hRr⟩
      · exact Or.inl htop_eq
      · by_cases hxy : x n = y n
        · exact Or.inl (by simpa [cons] using hxy)
        · refine Or.inr ⟨r, ?_, hrx, hRr⟩
          cases n with
          | zero =>
            simp only [cons] at hqr hrx hRr ⊢
            have hp_le : p ≤ r := not_lt.mp fun hlt => hqp.2 hqr hlt
            have hxlt : x 0 < y 0 := lt_of_le_of_ne (by simpa [cons] using hshq.le 1 le_rfl) hxy
            have hp_ne : p ≠ r := by
              intro hpeq
              exact not_reach_of_covBy hqp (hpeq ▸ hrx.trans_lt hxlt) (hpeq ▸ hRr)
            exact lt_of_le_of_ne hp_le hp_ne
          | succ n' => simpa [cons] using hqr

end SuccessorInsertion

/-! ### Part 4: Positive-relational toy-model separations (`toySuccR` and `toyLimR`)

Formalizes the two paper counterexamples from `lanes/main/agents/jointpins-relcut-report.md`
showing that positive-relation finite-copy closure (`PosCopyR`) and lower-pinning (`PosLowerPinR`)
alone do not rule out either a failing successor parameter (`toySuccR`, `p* = 1`, `S = ω`) or
a failing limit parameter (`toyLimR`, `p* = ω`, `S = ω · 3`). -/

section PositiveRelationalToyModels

/-- A finite set `F` copies `< b` in a positive binary relational structure `(Ω, <, R)`. -/
def PosCopyR {Ω : Type u} [LinearOrder Ω] (R : Ω → Ω → Prop) (F : Finset Ω) (b : Ω) : Prop :=
  ∃ h : Ω → Ω,
    (∀ a ∈ F, ∀ a' ∈ F, a < a' → h a < h a') ∧
    (∀ a ∈ F, h a < b) ∧
    (∀ a ∈ F, ∀ a' ∈ F, R a a' → R (h a) (h a'))

/-- A finite set `F` copies `< b` while fixing every element `≤ p` pointwise. -/
def PosCopyParamR {Ω : Type u} [LinearOrder Ω] (R : Ω → Ω → Prop)
    (p : Ω) (F : Finset Ω) (b : Ω) : Prop :=
  ∃ h : Ω → Ω,
    (∀ a ∈ F, ∀ a' ∈ F, a < a' → h a < h a') ∧
    (∀ a ∈ F, a ≤ p → h a = a) ∧
    (∀ a ∈ F, h a < b) ∧
    (∀ a ∈ F, ∀ a' ∈ F, R a a' → R (h a) (h a'))

/-- Parameter `p` is fixed below `S` in `(Ω, <, R)` if every finite `F` copies `< S` fixing `≤ p`. -/
def PosFixedR {Ω : Type u} [LinearOrder Ω] (R : Ω → Ω → Prop) (p S : Ω) : Prop :=
  ∀ F : Finset Ω, PosCopyParamR R p F S

/-- Lower-pinning at `p`: every `q < p` is fixed below `S`. -/
def PosLowerPinR {Ω : Type u} [LinearOrder Ω] (R : Ω → Ω → Prop) (p S : Ω) : Prop :=
  ∀ q < p, PosFixedR R q S

private lemma filter_lt_card_lt {Ω : Type u} [LinearOrder Ω] {A : Finset Ω} {a b : Ω}
    (ha : a ∈ A) (hab : a < b) :
    (A.filter (· < a)).card < (A.filter (· < b)).card := by
  classical
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, by simp⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hab⟩

/-- **Toy Model 1 (failing successor `p* = 1`, `S = ω`):**
`R = {(1, ω · 2)} ∪ {(n, k) : 2 ≤ n < k < ω}`. -/
def toySuccR (x y : O) : Prop :=
  (x = 1 ∧ y = ω * 2) ∨ (∃ n k : ℕ, 2 ≤ n ∧ n < k ∧ x = (n : O) ∧ y = (k : O))

private lemma one_lt_omega : (1 : O) < ω := by
  have h := Ordinal.natCast_lt_omega0 1
  simpa only [Nat.cast_one] using h

private lemma omega_add_omega : (ω : O) + ω = ω * 2 := by
  have h : (ω : O) * (1 + 1) = ω + ω := by rw [mul_add_one, mul_one]
  have h2 : (1 : O) + 1 = 2 := by norm_num
  rw [h2] at h
  exact h.symm

private lemma omega_mul_two_add_omega : (ω : O) * 2 + ω = ω * 3 := by
  have h : (ω : O) * (2 + 1) = ω * 2 + ω := mul_add_one ω 2
  have h3 : (2 : O) + 1 = 3 := by norm_num
  rw [h3] at h
  exact h.symm

private lemma omega_lt_omega_mul_two : (ω : O) < ω * 2 := by
  rw [← omega_add_omega]
  simp [Ordinal.omega0_pos]

private lemma omega_mul_two_lt_omega_mul_three : (ω : O) * 2 < ω * 3 := by
  rw [← omega_mul_two_add_omega]
  simp [Ordinal.omega0_pos]

/-- In `toySuccR`, every finite set copies `< ω`. -/
theorem toySuccR_copies_lt_omega (F : Finset O) : PosCopyR toySuccR F ω := by
  classical
  let h : O → O := fun z => ((2 + (F.filter (· < z)).card : ℕ) : O)
  refine ⟨h, ?_, ?_, ?_⟩
  · intro a ha b _ hab
    exact Nat.cast_lt.mpr (Nat.add_lt_add_left (filter_lt_card_lt ha hab) 2)
  · intro a _
    exact Ordinal.natCast_lt_omega0 _
  · intro a ha b _ hR
    have hab : a < b := by
      rcases hR with ⟨rfl, rfl⟩ | ⟨n, k, _, hnk, rfl, rfl⟩
      · exact one_lt_omega.trans omega_lt_omega_mul_two
      · exact Nat.cast_lt.mpr hnk
    exact Or.inr ⟨2 + (F.filter (· < a)).card, 2 + (F.filter (· < b)).card,
      Nat.le_add_right _ _, Nat.add_lt_add_left (filter_lt_card_lt ha hab) 2, rfl, rfl⟩

/-- In `toySuccR`, `0` is fixed below `ω` (so `PosLowerPinR toySuccR 1 ω` holds). -/
theorem toySuccR_lowerPin_one : PosLowerPinR toySuccR 1 ω := by
  classical
  intro q hq F
  have hq0 : q = 0 := Order.lt_one_iff.mp hq
  subst hq0
  let h : O → O := fun z => if z = 0 then 0 else ((2 + (F.filter (· < z)).card : ℕ) : O)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro a ha b _ hab
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b ≠ 0 := ne_of_gt hab
      simp only [h, ite_true, ite_false, hb0]
      exact Nat.cast_lt.mpr (Nat.add_pos_left (Nat.succ_pos 1) _)
    · have hb0 : b ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr ha0).trans hab)
      simp only [h, ite_false, ha0, hb0]
      exact Nat.cast_lt.mpr (Nat.add_lt_add_left (filter_lt_card_lt ha hab) 2)
  · intro a _ ha0
    have ha' : a = 0 := le_antisymm ha0 zero_le
    simp [h, ha']
  · intro a _
    by_cases ha0 : a = 0
    · simp [h, ha0, Ordinal.omega0_pos]
    · simp only [h, ite_false, ha0]; exact Ordinal.natCast_lt_omega0 _
  · intro a ha b _ hR
    have ha_ne0 : a ≠ 0 := by
      rcases hR with ⟨rfl, _⟩ | ⟨n, _, hn2, _, rfl, _⟩
      · exact one_ne_zero
      · exact Nat.cast_ne_zero.mpr (by omega)
    have hab : a < b := by
      rcases hR with ⟨rfl, rfl⟩ | ⟨n, k, _, hnk, rfl, rfl⟩
      · exact one_lt_omega.trans omega_lt_omega_mul_two
      · exact Nat.cast_lt.mpr hnk
    have hb_ne0 : b ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr ha_ne0).trans hab)
    simp only [h, ite_false, ha_ne0, hb_ne0]
    exact Or.inr ⟨2 + (F.filter (· < a)).card, 2 + (F.filter (· < b)).card,
      Nat.le_add_right _ _, Nat.add_lt_add_left (filter_lt_card_lt ha hab) 2, rfl, rfl⟩

/-- In `toySuccR`, the successor `1` (`0 ⋖ 1 < ω`) fails to be fixed below `ω`. -/
theorem toySuccR_not_fixed_one : ¬ PosFixedR toySuccR 1 ω := by
  classical
  intro hfix
  obtain ⟨h, -, hpin, hbd, hR⟩ := hfix {1, ω * 2}
  have h1 : h 1 = 1 := hpin 1 (by simp) le_rfl
  have hR' : toySuccR 1 (h (ω * 2)) := by
    simpa [h1] using hR 1 (by simp) (ω * 2) (by simp) (Or.inl ⟨rfl, rfl⟩)
  rcases hR' with ⟨-, heq⟩ | ⟨n, _, hn2, _, hn1, _⟩
  · have hlt : ω * 2 < ω := heq ▸ hbd (ω * 2) (by simp)
    exact not_lt_of_gt omega_lt_omega_mul_two hlt
  · have : (1 : ℕ) = n := Nat.cast_injective (by simpa using hn1)
    omega

/-- **Toy Model 2 (failing limit `p* = ω`, `S = ω · 3`):**
`R = {(ω, ω · 3)} ∪ {(n, ω · 2 + n) : n < ω}`. -/
def toyLimR (x y : O) : Prop :=
  (x = ω ∧ y = ω * 3) ∨ (∃ n : ℕ, x = (n : O) ∧ y = ω * 2 + (n : O))

private lemma omega_add_nat_lt_omega_mul_two (n : ℕ) : (ω : O) + (n : O) < ω * 2 := by
  rw [← omega_add_omega]
  exact add_lt_add_right (Ordinal.natCast_lt_omega0 n) ω

private lemma omega_mul_two_add_nat_lt_omega_mul_three (n : ℕ) :
    (ω : O) * 2 + (n : O) < ω * 3 := by
  rw [← omega_mul_two_add_omega]
  exact add_lt_add_right (Ordinal.natCast_lt_omega0 n) (ω * 2)

private lemma omega_mul_two_add_nat_add_nat_lt_omega_mul_three (m n : ℕ) :
    (ω : O) * 2 + (m : O) + (n : O) < ω * 3 := by
  rw [add_assoc, ← Nat.cast_add]
  exact omega_mul_two_add_nat_lt_omega_mul_three (m + n)

/-- Core helper for `toyLimR`: for any `m : ℕ` and finite `F`, `F` copies `< ω · 3`
while fixing all `a ≤ m` pointwise. -/
private theorem toyLimR_copy_fixing_nat (m : ℕ) (F : Finset O) :
    PosCopyParamR toyLimR (m : O) F (ω * 3) := by
  classical
  let A : Finset O :=
    (F.filter (· ≤ ω)) ∪
    ((F.filter (fun z => ω * 2 ≤ z ∧ z ≤ ω * 3)).image (· - ω * 2)) ∪
    ((Finset.range (m + 1)).image (Nat.cast : ℕ → O))
  let g : O → ℕ := fun a => (A.filter (· < a)).card
  let h : O → O := fun z =>
    if z ≤ ω then (g z : O)
    else if z < ω * 2 then ω + ((F.filter (fun w => ω < w ∧ w < z)).card : O)
    else if z ≤ ω * 3 then ω * 2 + (g (z - ω * 2) : O)
    else ω * 2 + (A.card : O) + ((F.filter (fun w => ω * 3 < w ∧ w < z)).card : O)
  have hmemA_lo : ∀ z ∈ F, z ≤ ω → z ∈ A := fun z hz hzw =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hzw⟩))
  have hmemA_hi : ∀ z ∈ F, ω * 2 ≤ z → z ≤ ω * 3 → z - ω * 2 ∈ A := fun z hz h1 h2 =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, h1, h2⟩, rfl⟩))
  have hg_lt_card : ∀ a ∈ A, g a < A.card := fun a ha =>
    Finset.card_lt_card (by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨a, ha, by simp⟩
      · exact Finset.filter_subset _ _)
  have hsub_lt : ∀ {a b : O}, ω * 2 ≤ a → a < b → a - ω * 2 < b - ω * 2 := by
    intro a b ha hab
    have h1 : ω * 2 + (a - ω * 2) = a := Ordinal.add_sub_cancel_of_le ha
    have h2 : ω * 2 + (b - ω * 2) = b := Ordinal.add_sub_cancel_of_le (ha.trans hab.le)
    by_contra hge
    have hle : b - ω * 2 ≤ a - ω * 2 := not_lt.mp hge
    have hba : b ≤ a := h2 ▸ h1 ▸ add_le_add_right hle (ω * 2)
    exact not_le_of_gt hab hba
  have hw2_lt_w3 : (ω : O) * 2 < ω * 3 := omega_mul_two_lt_omega_mul_three
  have hw_lt_w2 : (ω : O) < ω * 2 := omega_lt_omega_mul_two
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · -- mono
    intro a ha b hb hab
    by_cases ha1 : a ≤ ω
    · by_cases hb1 : b ≤ ω
      · simp only [h, if_pos ha1, if_pos hb1]
        exact Nat.cast_lt.mpr (filter_lt_card_lt (hmemA_lo a ha ha1) hab)
      · have hga : (g a : O) < ω := Ordinal.natCast_lt_omega0 _
        simp only [h, if_pos ha1, if_neg hb1]
        by_cases hb2 : b < ω * 2
        · rw [if_pos hb2]; exact hga.trans_le le_self_add
        · rw [if_neg hb2]
          by_cases hb3 : b ≤ ω * 3
          · rw [if_pos hb3]; exact (hga.trans hw_lt_w2).trans_le le_self_add
          · rw [if_neg hb3]
            exact (hga.trans hw_lt_w2).trans_le (le_self_add.trans le_self_add)
    · have hb1 : ¬ b ≤ ω := fun h' => ha1 (hab.le.trans h')
      by_cases ha2 : a < ω * 2
      · by_cases hb2 : b < ω * 2
        · simp only [h, if_neg ha1, if_neg hb1, if_pos ha2, if_pos hb2]
          refine add_lt_add_right (Nat.cast_lt.mpr (Finset.card_lt_card ?_)) ω
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨a, Finset.mem_filter.mpr ⟨ha, lt_of_not_ge ha1, hab⟩, by simp⟩
          · intro x hx
            obtain ⟨hxF, hxw, hxa⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxF, hxw, hxa.trans hab⟩
        · simp only [h, if_neg ha1, if_neg hb1, if_pos ha2, if_neg hb2]
          have hlt2 : ω + ((F.filter (fun w => ω < w ∧ w < a)).card : O) < ω * 2 :=
            omega_add_nat_lt_omega_mul_two _
          by_cases hb3 : b ≤ ω * 3
          · rw [if_pos hb3]; exact hlt2.trans_le le_self_add
          · rw [if_neg hb3]; exact hlt2.trans_le (le_self_add.trans le_self_add)
      · have hb2 : ¬ b < ω * 2 := fun h' => ha2 (hab.trans h')
        have ha_ge2 : ω * 2 ≤ a := not_lt.mp ha2
        by_cases ha3 : a ≤ ω * 3
        · by_cases hb3 : b ≤ ω * 3
          · simp only [h, if_neg ha1, if_neg hb1, if_neg ha2, if_neg hb2, if_pos ha3, if_pos hb3]
            exact add_lt_add_right
              (Nat.cast_lt.mpr (filter_lt_card_lt (hmemA_hi a ha ha_ge2 ha3) (hsub_lt ha_ge2 hab))) _
          · simp only [h, if_neg ha1, if_neg hb1, if_neg ha2, if_neg hb2, if_pos ha3, if_neg hb3]
            have hltc : ω * 2 + (g (a - ω * 2) : O) < ω * 2 + (A.card : O) :=
              add_lt_add_right (Nat.cast_lt.mpr (hg_lt_card _ (hmemA_hi a ha ha_ge2 ha3))) _
            exact hltc.trans_le le_self_add
        · have hb3 : ¬ b ≤ ω * 3 := fun h' => ha3 (hab.le.trans h')
          simp only [h, if_neg ha1, if_neg hb1, if_neg ha2, if_neg hb2, if_neg ha3, if_neg hb3]
          refine add_lt_add_right (Nat.cast_lt.mpr (Finset.card_lt_card ?_)) _
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨a, Finset.mem_filter.mpr ⟨ha, lt_of_not_ge ha3, hab⟩, by simp⟩
          · intro x hx
            obtain ⟨hxF, hxw, hxa⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxF, hxw, hxa.trans hab⟩
  · -- fix ≤ m
    intro a _ ham
    have ha_lt_w : a < ω := ham.trans_lt (Ordinal.natCast_lt_omega0 m)
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp ha_lt_w
    have hkm : k ≤ m := Nat.cast_le.mp ham
    simp only [h, if_pos ha_lt_w.le]
    have hflt : A.filter (· < (k : O)) = (Finset.range k).image (Nat.cast : ℕ → O) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨_, hxk⟩
        obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp (hxk.trans (Ordinal.natCast_lt_omega0 k))
        exact ⟨j, Nat.cast_lt.mp hxk, rfl⟩
      · rintro ⟨j, hjk, rfl⟩
        refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨j, Finset.mem_range.mpr (by omega), rfl⟩), Nat.cast_lt.mpr hjk⟩
    have hcard : g (k : O) = k := by
      change (A.filter (· < (k : O))).card = k
      rw [hflt, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    rw [hcard]
  · -- bound < ω * 3
    intro a _
    by_cases ha1 : a ≤ ω
    · simp only [h, if_pos ha1]
      exact (Ordinal.natCast_lt_omega0 _).trans (hw_lt_w2.trans hw2_lt_w3)
    · by_cases ha2 : a < ω * 2
      · simp only [h, if_neg ha1, if_pos ha2]
        exact (omega_add_nat_lt_omega_mul_two _).trans hw2_lt_w3
      · by_cases ha3 : a ≤ ω * 3
        · simp only [h, if_neg ha1, if_neg ha2, if_pos ha3]
          exact omega_mul_two_add_nat_lt_omega_mul_three _
        · simp only [h, if_neg ha1, if_neg ha2, if_neg ha3]
          exact omega_mul_two_add_nat_add_nat_lt_omega_mul_three _ _
  · -- keep toyLimR
    intro a _ b _ hR
    rcases hR with ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩
    · have hnot1 : ¬ (ω : O) * 3 ≤ ω := not_le_of_gt (hw_lt_w2.trans hw2_lt_w3)
      have hnot2 : ¬ (ω : O) * 3 < ω * 2 := not_lt_of_gt hw2_lt_w3
      have hsub : (ω : O) * 3 - ω * 2 = ω := by
        rw [← omega_mul_two_add_omega, Ordinal.add_sub_cancel]
      simp only [h, if_pos (le_refl (ω : O)), if_neg hnot1, if_neg hnot2]
      rw [if_pos (le_refl ((ω : O) * 3)), hsub]
      exact Or.inr ⟨g ω, rfl, rfl⟩
    · have hn_le : (n : O) ≤ ω := (Ordinal.natCast_lt_omega0 n).le
      have hb_not1 : ¬ (ω : O) * 2 + (n : O) ≤ ω :=
        not_le_of_gt (hw_lt_w2.trans_le le_self_add)
      have hb_not2 : ¬ (ω : O) * 2 + (n : O) < ω * 2 :=
        not_lt_of_ge le_self_add
      have hb_le3 : (ω : O) * 2 + (n : O) ≤ ω * 3 := (omega_mul_two_add_nat_lt_omega_mul_three n).le
      simp only [h, if_pos hn_le, if_neg hb_not1, if_neg hb_not2, if_pos hb_le3,
        Ordinal.add_sub_cancel]
      exact Or.inr ⟨g (n : O), rfl, rfl⟩

/-- In `toyLimR`, every finite set copies `< ω · 3`. -/
theorem toyLimR_copies_lt_omega_mul_three (F : Finset O) : PosCopyR toyLimR F (ω * 3) := by
  obtain ⟨h, hmono, -, hbd, hR⟩ := toyLimR_copy_fixing_nat 0 F
  exact ⟨h, hmono, hbd, hR⟩

/-- In `toyLimR`, every `q < ω` is fixed below `ω · 3` (`PosLowerPinR toyLimR ω (ω · 3)`). -/
theorem toyLimR_lowerPin_omega : PosLowerPinR toyLimR ω (ω * 3) := by
  intro q hq F
  obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hq
  exact toyLimR_copy_fixing_nat m F

/-- In `toyLimR`, the limit `ω` (`Order.IsSuccLimit ω`) fails to be fixed below `ω · 3`. -/
theorem toyLimR_not_fixed_omega :
    Order.IsSuccLimit (ω : O) ∧ ¬ PosFixedR toyLimR ω (ω * 3) := by
  classical
  refine ⟨Ordinal.isSuccLimit_omega0, fun hfix => ?_⟩
  obtain ⟨h, -, hpin, hbd, hR⟩ := hfix {ω, ω * 3}
  have hw : h ω = ω := hpin ω (by simp) le_rfl
  have hR' : toyLimR ω (h (ω * 3)) := by
    have := hR ω (by simp) (ω * 3) (by simp) (Or.inl ⟨rfl, rfl⟩)
    rwa [hw] at this
  rcases hR' with ⟨-, heq⟩ | ⟨n, hn, -⟩
  · have hlt := hbd (ω * 3) (by simp)
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · exact (Ordinal.natCast_lt_omega0 n).ne hn.symm

end PositiveRelationalToyModels

/-! ### Part 5: `R1Calculator` kernel check below `ε₀` (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 ONote.zero
private def oOmegaPowOmegaPlusOne : ONote := ONote.oadd oOmega 1 oOne
private def oOmegaPowOmegaPlusTwo : ONote := ONote.oadd oOmega 1 (ONote.oadd ONote.zero 2 ONote.zero)
private def oOmegaPowOmegaMulTwo : ONote := ONote.oadd oOmega 2 ONote.zero

private def oOmegaPowOmegaPlusOmega : ONote := ONote.oadd oOmega 1 oOmega

/-- `R1Calculator` kernel checks (`by decide`) corroborating `not_reach_of_covBy` and
witnessed-threshold reachability below `ε₀`:
- `ω^ω` is a limit and `ω^ω ≤₁ ω^ω + ω` holds (`intervalCheck = true`);
- its successor `ω^ω + 1` has `endpoint(ω^ω + 1) = ω^ω + 1`, so `ω^ω + 1 ≤₁ ω^ω + 2`
  and `ω^ω + 1 ≤₁ ω^ω · 2` both fail. -/
theorem r1calc_succ_nonreach_check :
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaPlusOmega, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaPlusOne, by decide⟩ ⟨oOmegaPowOmegaPlusTwo, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaPowOmegaPlusOne, by decide⟩ ⟨oOmegaPowOmegaMulTwo, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaPlusOne = oOmegaPowOmegaPlusOne := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.JointPinsSuccessorInsertion

open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms E_cons_covBy_iff
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms E_lower_first_fixed
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms not_reach_of_covBy
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms not_moving_target_zero_of_covBy
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms fixed_pred_excludes_succ_moving
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms reach_of_cofinal_reach
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms threshold_not_covBy_of_witnessed
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms unwitnessed_threshold_of_gap
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms stageOne_eq_coreLimit_of_witnessed_thresholds
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms all_thresholds_witnessed_le_eps0_mul_omega
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms fixedParam_succ_of_succInsert
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms not_succInsert_at_leastFailParam_covBy
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms E_cons_succ_of_hard_reset_keep
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms succInsert_le_eps0_mul_omega
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms toySuccR_copies_lt_omega
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms toySuccR_lowerPin_one
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms toySuccR_not_fixed_one
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms toyLimR_copies_lt_omega_mul_three
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms toyLimR_lowerPin_omega
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms toyLimR_not_fixed_omega
open LogicUnity.CrossRepo.JointPinsSuccessorInsertion in
#print axioms r1calc_succ_nonreach_check
