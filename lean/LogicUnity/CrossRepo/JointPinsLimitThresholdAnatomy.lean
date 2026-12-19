import LogicUnity.CrossRepo.JointPinsLaneThresholds
import LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
import LogicUnity.CrossRepo.JointPinsParamClosureEquiv
import LogicUnity.CrossRepo.JointPinsOpusRestart
import R1Calculator.Correctness

/-!
# JOINTPINS (`E` side): Limit-Threshold Anatomy, Cofinal Cut Closure, One-Sided Pinning Obstructions, and General-Width Row-Maximum Upper-Pinning

Advances Active Target #2 (`JOINTPINS`, `E` side — the open limit case of `A-R1616` /
`JointPinsLaneThresholds` and `A-R1613` / `JointPinsLaneTwoSidedPin`).
All results are unconditional in ZFC (no normal measure or large-cardinal hypothesis).
This file does **not** settle `S_E = C_E`; it establishes four ZFC structural laws for limit
thresholds and the least failing parameter `p* < S_E` in any putative gap `S_E < C_E`:

1. **Witnessed vs. unwitnessed limit thresholds & cofinal-reach collapse:**
   - `reach_of_cofinal_reach`: for any `p < c` with `∃ q₀, q₀ < p`, if `{r < p | Reach r c}`
     is cofinal in `p`, then `Reach p c`.
   - `not_cofinal_reach_at_unwitnessed_threshold`: at any unwitnessed threshold `p` of `(a, b)`
     (including `p*` at `(S_E, C_E)` when `S_E < C_E`), `Reach · b` is strictly bounded below
     `p` (and at `(S_E, C_E)`, `¬ Reach q b` for every `q < S_E` and `b ≥ S_E`).
   - `no_reach_in_Ioc_of_isThreshold`: if `IsThreshold a b p` and `a ≤ b`, no `r ∈ (p, a]`
     reaches `b`.
   - `not_relCut1_above_threshold`: if `IsThreshold a b p`, `a ≤ b`, and `∃ q₀, q₀ < p`, then
     `¬ RelCut1 D` for every `D ∈ (p, b]`.
   - `eps0_witnessedThreshold_family`: for every `n ≥ 2`, `(ε₀ + 1, ε₀ + n)` has witnessed
     limit threshold `ε₀`.

2. **Cofinal-supremum closure of `RelCut1`, `RelCut`, and `NoCross`:**
   - `relCut1_of_cofinal`, `relCut_of_cofinal`, `noCross_of_cofinal`: all three cut predicates
     are closed under cofinal suprema in any well-order `Ω`.
   - `exists_bound_relCut1_lt_leastFailParam_of_not_relCut1`: when `S_E < C_E`, if `¬ RelCut1 p*`,
     then `{D ≤ S_E | RelCut1 D}` is strictly bounded below `p*` (and analogously for `RelCut`).

3. **One-sided pinning laws & forced-direction finite obstructions (sharpening `A-R1613`):**
   - `fixedParam_of_lowerPin_and_exists_le` and `fixedParam_of_upperPin_and_exists_ge`: to pin
     `p` as a `FixedParam a p`, only **one** side needs to be a universal pin (`LowerPinBelow`
     or `UpperPinBelow`); the other side only needs an *existential* response on each finite
     test set `G ∋ p`.
   - `exists_strict_up_obstruction_of_lowerPin` / `exists_strict_down_obstruction_of_upperPin`:
     at any failing parameter `p < a` (`¬ FixedParam a p`), `LowerPinBelow a p` forces a single
     finite test set `G ∋ p` on which *every* `< p`-fixing response below `a` strictly pushes
     `p` up (`p < h p`); symmetrically `UpperPinBelow a p` forces a single finite `G ∋ p` on
     which *every* `< p`-fixing response below `a` strictly pushes `p` down (`h p < p`).
   - `isSuccLimit_of_upperPin_and_not_fixedParam` / `leastFailParam_isSuccLimit_of_upperPin`:
     if `∀ q < p, FixedParam a q`, `UpperPinBelow a p`, and `¬ FixedParam a p` (in particular,
     at `p*` when `UpperPinBelow S_E p*`), then `Order.IsSuccLimit p`.

4. **General width-`n` row-maximum upper-pinning (`upperPinBelow_of_rowMax`):**
   - Generalizing `upperPin_of_reachLength` (`n = 0`) and `upperPin_of_rowLength` (`n = 1`),
     if `E n u v` has `v s = p`, all other coordinates of `u` and `v` strictly below `p`, and
     no `c ∈ (p, a)` satisfies `E n u (Function.update v s c)`, then `UpperPinBelow a p`.
   - Consequently, when `S_E < C_E`: if `LowerPinBelow S_E p*`, then `p*` cannot be such a
     width-`n` row maximum below `S_E`; and if `p*` IS such a row maximum below `S_E`, then
     `Order.IsSuccLimit p*` and `p*` admits a finite strict-downward obstruction.

5. **`R1Calculator` kernel verification (`by decide`)** for pure `R₁` limit endpoints below `ε₀`.
-/

namespace LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsLaneThresholds
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open Ordinal

set_option linter.unusedSectionVars false

universe u

/-! ## Part 1: Witnessed vs. Unwitnessed Limit Thresholds & Cofinal-Reach Collapse -/

section LimitThresholds

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `p` is the exact width-one threshold of `(a, b)`: every smaller parameter works, `p` does not. -/
def IsThreshold (a b p : Ω) : Prop :=
  (∀ q < p, E 1 (cons q (fun _ => a)) (cons q (fun _ => b))) ∧
    ¬ E 1 (cons p (fun _ => a)) (cons p (fun _ => b))

/-- A threshold `p` of `(a, b)` is *witnessed* if `p` itself reaches `b`. -/
def WitnessedThreshold (a b p : Ω) : Prop :=
  IsThreshold a b p ∧ Reach p b

/-- **Cofinal-reach collapse:** for any `p < c` with some element below `p`, if points reaching
`c` are cofinal below `p`, then `p` itself reaches `c`. -/
theorem reach_of_cofinal_reach {p c : Ω} (hpc : p < c) (hq₀ : ∃ q₀, q₀ < p)
    (hcof : ∀ q < p, ∃ r, q < r ∧ r < p ∧ Reach r c) : Reach p c := by
  classical
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j hij hj; omega
  · intro i j hij hj; omega
  · intro i hi; exact hpc.le
  · let Low : Finset Ω := F.filter (· < p)
    rcases Low.eq_empty_or_nonempty with hEmpty | hNe
    · obtain ⟨q₀, hq₀p⟩ := hq₀
      obtain ⟨r, -, hrp, hR⟩ := hcof q₀ hq₀p
      obtain ⟨h, rh⟩ := hR.respond F low
      refine ⟨h, rh.mono, ?_, ?_, ?_, rh.keep⟩
      · intro x hx hxp
        have hxLow : x ∈ Low := Finset.mem_filter.mpr ⟨hx, hxp⟩
        rw [hEmpty] at hxLow
        exact absurd hxLow (Finset.notMem_empty _)
      · intro i hi hcF
        exact absurd (low c hcF) (lt_irrefl c)
      · intro x hx
        exact (rh.bound x hx).trans hrp
    · let q : Ω := Low.max' hNe
      have hqp : q < p := (Finset.mem_filter.mp (Low.max'_mem hNe)).2
      obtain ⟨r, hqr, hrp, hR⟩ := hcof q hqp
      obtain ⟨h, rh⟩ := hR.respond F low
      refine ⟨h, rh.mono, ?_, ?_, ?_, rh.keep⟩
      · intro x hx hxp
        have hxle : x ≤ q := Low.le_max' x (Finset.mem_filter.mpr ⟨hx, hxp⟩)
        exact rh.fix x hx (hxle.trans_lt hqr)
      · intro i hi hcF
        exact absurd (low c hcF) (lt_irrefl c)
      · intro x hx
        exact (rh.bound x hx).trans hrp

/-- **Unwitnessed thresholds cannot be cofinally approached by reaches:** if `p` is an unwitnessed
threshold of `(a, b)` with `p < b` and `∃ q₀, q₀ < p`, then `{r < p | Reach r b}` is bounded
strictly below `p`. -/
theorem not_cofinal_reach_at_unwitnessed_threshold {a b p : Ω} (hpb : p < b)
    (hq₀ : ∃ q₀, q₀ < p) (hT : IsThreshold a b p) (hU : ¬ WitnessedThreshold a b p) :
    ∃ q < p, ∀ r, q < r → r < p → ¬ Reach r b := by
  have hnoR : ¬ Reach p b := fun hR => hU ⟨hT, hR⟩
  by_contra hall
  push Not at hall
  exact hnoR (reach_of_cofinal_reach hpb hq₀ hall)

/-- No point in `(p, a]` can reach `b` when `p` is the threshold of `(a, b)` and `a ≤ b`. -/
theorem no_reach_in_Ioc_of_isThreshold {a b p r : Ω} (hab : a ≤ b)
    (hT : IsThreshold a b p) (hpr : p < r) (hra : r ≤ a) : ¬ Reach r b := by
  intro hR
  exact hT.2 (E1_of_reach hpr hra hab hR)

/-- **General `RelCut1` ceiling above any threshold:** if `p` is the threshold of `(a, b)` with
`∃ q₀, q₀ < p`, then `¬ RelCut1 D` for every `D` with `p < D ≤ b`. -/
theorem not_relCut1_above_threshold {a b p D : Ω}
    (hq₀ : ∃ q₀, q₀ < p) (hT : IsThreshold a b p) (hpD : p < D) (hDb : D ≤ b) :
    ¬ RelCut1 D := by
  intro hRC
  obtain ⟨q₀, hq₀p⟩ := hq₀
  have hE1 : E 1 (cons q₀ (fun _ => a)) (cons q₀ (fun _ => b)) := hT.1 q₀ hq₀p
  have hq₀D : q₀ < D := hq₀p.trans hpD
  have hEp := (hRC _ _ hE1 (by simpa [cons] using hq₀D) (by simpa [cons] using hDb)).2
    p (by simpa [cons] using hq₀p) hpD
  exact hT.2 hEp

/-- In any gap `S_E < C_E`, `leastFailParam` is an **unwitnessed** threshold of `(S_E, C_E)`. -/
theorem leastFailParam_isThreshold (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    IsThreshold (iterCore hreg 1).1 (coreLimit hreg) (leastFailParam hreg hgap) := by
  refine ⟨fun q hq => ?_, leastFailParam_not_E1 hreg hgap⟩
  exact fixedParam_of_lt_leastFailParam hreg hgap hq (coreLimit hreg) hgap.le

theorem leastFailParam_unwitnessed (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    ¬ WitnessedThreshold (iterCore hreg 1).1 (coreLimit hreg) (leastFailParam hreg hgap) := by
  rintro ⟨-, hR⟩
  have hlt := noCross_stageOne hreg 0 _ _ hR 0 le_rfl (leastFailParam_lt_stageOne hreg hgap)
  exact hlt.not_ge hgap.le

end LimitThresholds

section Eps0Family

private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration (eps0)

/-- **Infinite family of witnessed limit thresholds:** for every `n ≥ 2`, `(ε₀ + 1, ε₀ + n)`
has witnessed limit threshold `ε₀`. -/
theorem eps0_witnessedThreshold_family {n : ℕ} (hn : 2 ≤ n) :
    Order.IsSuccLimit (eps0 : O) ∧
      WitnessedThreshold (eps0 + 1) (eps0 + (n : O)) (eps0 : O) := by
  have hR : Reach (eps0 : O) (eps0 + (n : O)) :=
    LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.reach_eps0_add_nat n
  have hcov : (eps0 : O) ⋖ eps0 + 1 := Order.covBy_add_one _
  have h1n : (1 : O) < (n : O) := by
    have : (1 : ℕ) < n := by omega
    exact_mod_cast this
  have hlt : (eps0 : O) + 1 < eps0 + (n : O) := (add_lt_add_iff_left eps0).mpr h1n
  exact ⟨LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.isSuccLimit_eps0,
    threshold_of_reach_succ hcov hlt hR, hR⟩

end Eps0Family

/-! ## Part 2: Cofinal-Supremum Closure of `RelCut1`, `RelCut`, and `NoCross` -/

section CofinalCutClosure

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `RelCut1` is closed under cofinal suprema. -/
theorem relCut1_of_cofinal {D : Ω}
    (hcof : ∀ a < D, ∃ B, a < B ∧ B < D ∧ RelCut1 B) : RelCut1 D := by
  intro x y hE hy0 hy1
  obtain ⟨B₀, hy0B₀, hB₀D, hRC₀⟩ := hcof (y 0) hy0
  have hfix : x 0 = y 0 := (hRC₀ x y hE hy0B₀ (hB₀D.le.trans hy1)).1
  refine ⟨hfix, fun w hy0w hwD => ?_⟩
  obtain ⟨B, hwB, hBD, hRCB⟩ := hcof w hwD
  exact (hRCB x y hE (hy0w.trans hwB) (hBD.le.trans hy1)).2 w hy0w hwB

/-- `RelCut` is closed under cofinal suprema. -/
theorem relCut_of_cofinal {D : Ω}
    (hcof : ∀ a < D, ∃ B, a < B ∧ B < D ∧ RelCut B) : RelCut D := by
  intro n x y hE s hs hy_lt hy_ge
  cases s with
  | zero =>
    refine ⟨fun i hi => by omega, fun w _ hwD => ?_⟩
    obtain ⟨B, hwB, hBD, hRCB⟩ := hcof w hwD
    exact (hRCB n x y hE 0 hs (fun i hi => by omega) (hBD.le.trans hy_ge)).2
      w (fun i hi => by omega) hwB
  | succ s' =>
    have hys' : y s' < D := hy_lt s' (Nat.lt_succ_self s')
    obtain ⟨B₀, hys'B₀, hB₀D, hRC₀⟩ := hcof (y s') hys'
    have hy_lt_B₀ : ∀ i < s' + 1, y i < B₀ := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact (hE.shape.right i s' hlt (by omega)).trans hys'B₀
      · exact hys'B₀
    have hfix : ∀ i < s' + 1, x i = y i :=
      (hRC₀ n x y hE (s' + 1) hs hy_lt_B₀ (hB₀D.le.trans hy_ge)).1
    refine ⟨hfix, fun w hlw hwD => ?_⟩
    obtain ⟨B, hwB, hBD, hRCB⟩ := hcof w hwD
    have hy_lt_B : ∀ i < s' + 1, y i < B := fun i hi => (hlw i hi).trans hwB
    exact (hRCB n x y hE (s' + 1) hs hy_lt_B (hBD.le.trans hy_ge)).2 w hlw hwB

/-- `NoCross` is closed under cofinal suprema. -/
theorem noCross_of_cofinal {D : Ω}
    (hcof : ∀ a < D, ∃ B, a < B ∧ B < D ∧ NoCross B) : NoCross D := by
  intro n x y hE i hi hxi
  obtain ⟨B, hxiB, hBD, hNCB⟩ := hcof (x i) hxi
  exact (hNCB n x y hE i hi hxiB).trans hBD

/-- **Gap dichotomy for `RelCut1` at `p*`:** when `S_E < C_E`, either `RelCut1 p*` holds or
every `RelCut1` cut `D ≤ S_E` is bounded below a single point `q < p*`. -/
theorem relCut1_leastFailParam_or_bounded (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    RelCut1 (leastFailParam hreg hgap) ∨
      ∃ q < leastFailParam hreg hgap, ∀ D ≤ (iterCore hreg 1).1, RelCut1 D → D ≤ q := by
  by_cases hR : RelCut1 (leastFailParam hreg hgap)
  · exact Or.inl hR
  · right
    by_contra hunb
    push Not at hunb
    apply hR
    refine relCut1_of_cofinal fun a ha => ?_
    obtain ⟨D, hDS, hRD, haD⟩ := hunb a ha
    have hDle : D ≤ leastFailParam hreg hgap := by
      by_contra hgt
      exact not_relCut1_of_gt_leastFailParam hreg hgap (not_le.mp hgt) hDS hRD
    have hDlt : D < leastFailParam hreg hgap :=
      lt_of_le_of_ne hDle (fun heq => hR (heq ▸ hRD))
    exact ⟨D, haD, hDlt, hRD⟩

/-- Analogous gap dichotomy for full `RelCut` at `p*`. -/
theorem relCut_leastFailParam_or_bounded (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) :
    RelCut (leastFailParam hreg hgap) ∨
      ∃ q < leastFailParam hreg hgap, ∀ D ≤ (iterCore hreg 1).1, RelCut D → D ≤ q := by
  by_cases hR : RelCut (leastFailParam hreg hgap)
  · exact Or.inl hR
  · right
    by_contra hunb
    push Not at hunb
    apply hR
    refine relCut_of_cofinal fun a ha => ?_
    obtain ⟨D, hDS, hRD, haD⟩ := hunb a ha
    have hDle : D ≤ leastFailParam hreg hgap := by
      by_contra hgt
      exact not_relCut_of_gt_leastFailParam hreg hgap (not_le.mp hgt) hDS hRD
    have hDlt : D < leastFailParam hreg hgap :=
      lt_of_le_of_ne hDle (fun heq => hR (heq ▸ hRD))
    exact ⟨D, haD, hDlt, hRD⟩

end CofinalCutClosure

/-! ## Part 3: One-Sided Pinning Laws & Forced-Direction Finite Obstructions -/

section OneSidedPinning

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- A response `h` on a finite set `G` that is strictly monotone, fixes every `x ∈ G` strictly
below `p`, maps `G` below `a`, and preserves all `E`-rows inside `G`. -/
def FixBelowResp (a p : Ω) (G : Finset Ω) (h : Ω → Ω) : Prop :=
  (∀ x ∈ G, ∀ y ∈ G, x < y → h x < h y) ∧
    (∀ x ∈ G, x < p → h x = x) ∧
    (∀ x ∈ G, h x < a) ∧
    (∀ m u v, E m u v → (∀ i ≤ m, u i ∈ G ∧ v i ∈ G) → E m (h ∘ u) (h ∘ v))

/-- Exact finite-set characterization of `FixedParam a p` in any `[NoMaxOrder Ω]`. -/
theorem fixedParam_iff_forall_finset_fix [NoMaxOrder Ω] {a p : Ω} (hpa : p < a) :
    FixedParam a p ↔ ∀ G : Finset Ω, p ∈ G → ∃ h, FixBelowResp a p G h ∧ h p = p := by
  constructor
  · intro hfp G hpG
    obtain ⟨m, hm⟩ := (insert a G).exists_max_image id ⟨a, Finset.mem_insert_self _ _⟩
    obtain ⟨b, hb⟩ := exists_gt m
    have hab : a ≤ b := ((hm.2 a (Finset.mem_insert_self _ _)).trans_lt hb).le
    have hGb : ∀ x ∈ G, x < b := fun x hx =>
      (hm.2 x (Finset.mem_insert_of_mem hx)).trans_lt hb
    obtain ⟨h, rh⟩ := (hfp b hab).respond G (by simpa [cons] using hGb)
    refine ⟨h, ⟨rh.mono, fun x hx hxp => rh.fix x hx (by simpa [cons] using hxp),
      fun x hx => by simpa [cons] using rh.bound x hx, rh.keep⟩, ?_⟩
    simpa [cons] using rh.pin 0 (Nat.zero_le _) (by simpa [cons] using hpG)
  · intro hex b hab
    refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
    · intro i j hij hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      exact hpa
    · intro i j hij hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      exact hpa.trans_le hab
    · intro i hi
      rcases i with _ | i
      · exact le_rfl
      · exact hab
    · let G : Finset Ω := insert p F
      have hFG : F ⊆ G := Finset.subset_insert p F
      obtain ⟨h, ⟨hmono, hfix, hbound, hkeep⟩, hpp⟩ := hex G (Finset.mem_insert_self _ _)
      refine ⟨h, fun x hx y hy hxy => hmono x (hFG hx) y (hFG hy) hxy,
        fun x hx hxp => hfix x (hFG hx) (by simpa [cons] using hxp), ?_,
        fun x hx => by simpa [cons] using hbound x (hFG hx),
        fun m u v hE inF => hkeep m u v hE fun i hi => ⟨hFG (inF i hi).1, hFG (inF i hi).2⟩⟩
      intro i hi hyF
      rcases i with _ | i
      · simpa [cons] using hpp
      · have : b ∈ F := by simpa [cons] using hyF
        exact absurd (by simpa [cons] using low b this) (lt_irrefl b)

/-- **One-sided Lower-Pin Law:** if `p < a`, `LowerPinBelow a p`, and every finite `G ∋ p`
admits *some* `< p`-fixing response below `a` with `h p ≤ p`, then `FixedParam a p`. -/
theorem fixedParam_of_lowerPin_and_exists_le [NoMaxOrder Ω] {a p : Ω} (hpa : p < a)
    (hL : LowerPinBelow a p)
    (hEx : ∀ G : Finset Ω, p ∈ G → ∃ h, FixBelowResp a p G h ∧ h p ≤ p) :
    FixedParam a p := by
  classical
  obtain ⟨kL, QL, iL, ⟨vL, hvL, hvLi⟩, hLmin⟩ := hL
  refine (fixedParam_iff_forall_finset_fix hpa).mpr fun G hpG => ?_
  let G' : Finset Ω := G ∪ Finset.univ.image vL
  have hGG' : G ⊆ G' := Finset.subset_union_left
  have hvLG' (j : Fin (kL + 1)) : vL j ∈ G' :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem vL (Finset.mem_univ j))
  obtain ⟨h, ⟨hmono, hfix, hbound, hkeep⟩, hp_le⟩ := hEx G' (hGG' hpG)
  have hreal := realizesParam_map hvL hvLG' hmono hkeep hfix
  have hp_ge : p ≤ h p := by
    have := hLmin (h ∘ vL) hreal (fun j => hbound _ (hvLG' j))
    simpa [Function.comp_apply, hvLi] using this
  exact ⟨h, ⟨fun x hx y hy hxy => hmono x (hGG' hx) y (hGG' hy) hxy,
    fun x hx hxp => hfix x (hGG' hx) hxp,
    fun x hx => hbound x (hGG' hx),
    fun m u v hE inG => hkeep m u v hE fun i hi => ⟨hGG' (inG i hi).1, hGG' (inG i hi).2⟩⟩,
    le_antisymm hp_le hp_ge⟩

/-- **One-sided Upper-Pin Law:** if `p < a`, `UpperPinBelow a p`, and every finite `G ∋ p`
admits *some* `< p`-fixing response below `a` with `p ≤ h p`, then `FixedParam a p`. -/
theorem fixedParam_of_upperPin_and_exists_ge [NoMaxOrder Ω] {a p : Ω} (hpa : p < a)
    (hU : UpperPinBelow a p)
    (hEx : ∀ G : Finset Ω, p ∈ G → ∃ h, FixBelowResp a p G h ∧ p ≤ h p) :
    FixedParam a p := by
  classical
  obtain ⟨kU, QU, iU, ⟨vU, hvU, hvUi⟩, hUmax⟩ := hU
  refine (fixedParam_iff_forall_finset_fix hpa).mpr fun G hpG => ?_
  let G' : Finset Ω := G ∪ Finset.univ.image vU
  have hGG' : G ⊆ G' := Finset.subset_union_left
  have hvUG' (j : Fin (kU + 1)) : vU j ∈ G' :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem vU (Finset.mem_univ j))
  obtain ⟨h, ⟨hmono, hfix, hbound, hkeep⟩, hp_ge⟩ := hEx G' (hGG' hpG)
  have hreal := realizesParam_map hvU hvUG' hmono hkeep hfix
  have hp_le : h p ≤ p := by
    have := hUmax (h ∘ vU) hreal (fun j => hbound _ (hvUG' j))
    simpa [Function.comp_apply, hvUi] using this
  exact ⟨h, ⟨fun x hx y hy hxy => hmono x (hGG' hx) y (hGG' hy) hxy,
    fun x hx hxp => hfix x (hGG' hx) hxp,
    fun x hx => hbound x (hGG' hx),
    fun m u v hE inG => hkeep m u v hE fun i hi => ⟨hGG' (inG i hi).1, hGG' (inG i hi).2⟩⟩,
    le_antisymm hp_le hp_ge⟩

/-- **Forced strict-upward finite obstruction:** if `p < a`, `LowerPinBelow a p`, and
`¬ FixedParam a p`, then a single finite test set `G ∋ p` forces *every* `< p`-fixing response
below `a` to push `p` strictly upward (`p < h p`). -/
theorem exists_strict_up_obstruction_of_lowerPin [NoMaxOrder Ω] {a p : Ω} (hpa : p < a)
    (hL : LowerPinBelow a p) (hnf : ¬ FixedParam a p) :
    ∃ G : Finset Ω, p ∈ G ∧ ∀ h, FixBelowResp a p G h → p < h p := by
  by_contra hno
  push Not at hno
  exact hnf (fixedParam_of_lowerPin_and_exists_le hpa hL hno)

/-- **Forced strict-downward finite obstruction:** if `p < a`, `UpperPinBelow a p`, and
`¬ FixedParam a p`, then a single finite test set `G ∋ p` forces *every* `< p`-fixing response
below `a` to push `p` strictly downward (`h p < p`). -/
theorem exists_strict_down_obstruction_of_upperPin [NoMaxOrder Ω] {a p : Ω} (hpa : p < a)
    (hU : UpperPinBelow a p) (hnf : ¬ FixedParam a p) :
    ∃ G : Finset Ω, p ∈ G ∧ ∀ h, FixBelowResp a p G h → h p < p := by
  by_contra hno
  push Not at hno
  exact hnf (fixedParam_of_upperPin_and_exists_ge hpa hU hno)

/-- **Any upper-pinned failing boundary point is a limit:** if `∀ q < p, FixedParam a q`,
`∃ q₀, q₀ < p`, `UpperPinBelow a p`, and `¬ FixedParam a p`, then `Order.IsSuccLimit p`. -/
theorem isSuccLimit_of_upperPin_and_not_fixedParam [NoMaxOrder Ω] {a p : Ω} (hpa : p < a)
    (hq₀ : ∃ q₀, q₀ < p) (hfix : ∀ q < p, FixedParam a q)
    (hU : UpperPinBelow a p) (hnf : ¬ FixedParam a p) :
    Order.IsSuccLimit p := by
  refine ⟨?_, ?_⟩
  · intro hmin
    obtain ⟨q₀, hq₀p⟩ := hq₀
    exact (hmin hq₀p.le).not_gt hq₀p
  · intro q hqp
    exact hnf (fixedParam_of_twoSidedPin hfix hpa hq₀ ((lowerPin_of_covBy hqp).below a) hU)

/-- At `S_E < C_E`: if `LowerPinBelow S_E p*`, then a single finite test set `G ∋ p*` forces
every `< p*`-fixing response below `S_E` to push `p*` strictly upward. -/
theorem leastFailParam_strict_up_obstruction_of_lowerPin (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    (hL : LowerPinBelow (iterCore hreg 1).1 (leastFailParam hreg hgap)) :
    ∃ G : Finset Ω, leastFailParam hreg hgap ∈ G ∧
      ∀ h, FixBelowResp (iterCore hreg 1).1 (leastFailParam hreg hgap) G h →
        leastFailParam hreg hgap < h (leastFailParam hreg hgap) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  exact exists_strict_up_obstruction_of_lowerPin
    (leastFailParam_lt_stageOne hreg hgap) hL (leastFailParam_not_fixedParam hreg hgap)

/-- At `S_E < C_E`: if `UpperPinBelow S_E p*`, then `p*` is a limit (`Order.IsSuccLimit p*`)
and a single finite test set `G ∋ p*` forces every `< p*`-fixing response below `S_E` to push
`p*` strictly downward. -/
theorem leastFailParam_isSuccLimit_and_down_obstruction_of_upperPin (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    (hU : UpperPinBelow (iterCore hreg 1).1 (leastFailParam hreg hgap)) :
    Order.IsSuccLimit (leastFailParam hreg hgap) ∧
      ∃ G : Finset Ω, leastFailParam hreg hgap ∈ G ∧
        ∀ h, FixBelowResp (iterCore hreg 1).1 (leastFailParam hreg hgap) G h →
          h (leastFailParam hreg hgap) < leastFailParam hreg hgap := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine ⟨isSuccLimit_of_upperPin_and_not_fixedParam
    (leastFailParam_lt_stageOne hreg hgap)
    ⟨_, botElem_lt_leastFailParam hreg hgap⟩
    (fun q hq => fixedParam_of_lt_leastFailParam hreg hgap hq)
    hU (leastFailParam_not_fixedParam hreg hgap),
    exists_strict_down_obstruction_of_upperPin
      (leastFailParam_lt_stageOne hreg hgap) hU (leastFailParam_not_fixedParam hreg hgap)⟩

end OneSidedPinning

/-! ## Part 4: General Width-`n` Row-Maximum Upper-Pinning -/

section GeneralRowMaxUpperPin

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **General width-`n` row-maximum upper-pinning** (generalizing `upperPin_of_reachLength`
at `n = 0` and `upperPin_of_rowLength` at `n = 1`): if `E n u v` has `v s = p`, every other
coordinate of `u` and `v` is `< p`, and no `c ∈ (p, a)` satisfies `E n u (Function.update v s c)`,
then `UpperPinBelow a p`. -/
theorem upperPinBelow_of_rowMax {a p : Ω} {n s : ℕ} {u v : ℕ → Ω}
    (hE : E n u v) (hs : s ≤ n) (hvs : v s = p)
    (hu_lt : ∀ i ≤ n, u i < p)
    (hv_lt : ∀ i ≤ n, i ≠ s → v i < p)
    (hmax : ∀ c, p < c → c < a → ¬ E n u (Function.update v s c)) :
    UpperPinBelow a p := by
  classical
  let S : Finset Ω :=
    (Finset.range (n + 1)).image u ∪ (Finset.range (n + 1)).image v
  have hu_mem : ∀ i ≤ n, u i ∈ S := fun i hi =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
  have hv_mem : ∀ i ≤ n, v i ∈ S := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
  have hpS : p ∈ S := hvs ▸ hv_mem s hs
  have hSne : S.Nonempty := ⟨p, hpS⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hSne)
  let e : Fin (k + 1) ↪o Ω := S.orderEmbOfFin hk
  have surjS : ∀ r ∈ S, ∃ j : Fin (k + 1), e j = r := by
    intro r hr
    have : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hr
    exact this
  let idxU : Fin (n + 1) → Fin (k + 1) :=
    fun i => (surjS (u i.1) (hu_mem i.1 (Nat.le_of_lt_succ i.2))).choose
  let idxV : Fin (n + 1) → Fin (k + 1) :=
    fun i => (surjS (v i.1) (hv_mem i.1 (Nat.le_of_lt_succ i.2))).choose
  have hU (i : Fin (n + 1)) : e (idxU i) = u i.1 :=
    (surjS (u i.1) (hu_mem i.1 (Nat.le_of_lt_succ i.2))).choose_spec
  have hV (i : Fin (n + 1)) : e (idxV i) = v i.1 :=
    (surjS (v i.1) (hv_mem i.1 (Nat.le_of_lt_succ i.2))).choose_spec
  have hn_lt : n < k + 1 := by
    have hinj : Function.Injective idxU := by
      intro i j hij
      have hueq : u i.1 = u j.1 := by rw [← hU i, ← hU j, hij]
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact (hE.shape.left i.1 j.1 hlt (Nat.le_of_lt_succ j.2)).ne hueq
      · exact (hE.shape.left j.1 i.1 hlt (Nat.le_of_lt_succ i.2)).ne hueq.symm
    simpa using Fintype.card_le_of_injective idxU hinj
  let pinMap : Fin (k + 1) → Option (Set.Iio p) :=
    fun j => if hj : e j < p then some ⟨e j, hj⟩ else none
  let req : RowReq (k + 1) := ⟨⟨n, hn_lt⟩, idxU, idxV⟩
  let Q : ParamDemand p (k + 1) := (pinMap, {req})
  let ip : Fin (k + 1) := idxV ⟨s, Nat.lt_succ_of_le hs⟩
  have heip : e ip = p := by
    simpa [ip, hvs] using hV ⟨s, Nat.lt_succ_of_le hs⟩
  refine ⟨k, Q, ip, ⟨e, ?_, heip⟩, fun w hw hw_lt => ?_⟩
  · refine ⟨⟨e.strictMono, fun r hr => ?_⟩, fun j q hj => ?_⟩
    · rw [Finset.mem_singleton.mp hr]
      exact hE.congr
        (fun i hi => by
          simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi), req]
          exact (hU ⟨i, Nat.lt_succ_of_le hi⟩).symm)
        (fun i hi => by
          simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi), req]
          exact (hV ⟨i, Nat.lt_succ_of_le hi⟩).symm)
    · dsimp only [Q, pinMap] at hj
      split_ifs at hj with hlt
      exact congrArg Subtype.val (Option.some.inj hj)
  · have hfix_lt : ∀ j : Fin (k + 1), e j < p → w j = e j := fun j hlt =>
      hw.2 j ⟨e j, hlt⟩ (by simp [Q, pinMap, hlt])
    have hrow := hw.1.2 req (Finset.mem_singleton_self req)
    have hE' : E n u (Function.update v s (w ip)) := by
      refine hrow.congr (fun i hi => ?_) (fun i hi => ?_)
      · simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi), req]
        rw [hfix_lt (idxU ⟨i, Nat.lt_succ_of_le hi⟩) (by rw [hU]; exact hu_lt i hi), hU]
      · simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi), req]
        by_cases his : i = s
        · subst his
          simp [ip, Function.update]
        · rw [Function.update_of_ne his,
            hfix_lt (idxV ⟨i, Nat.lt_succ_of_le hi⟩) (by rw [hV]; exact hv_lt i hi his), hV]
    by_contra hgt
    exact hmax (w ip) (not_le.mp hgt) (hw_lt ip) hE'

/-- At `S_E < C_E`: if `LowerPinBelow S_E p*`, then `p*` cannot be the `< S_E`-maximal value of
coordinate `v s` of ANY width-`n` row `E n u v` whose remaining coordinates lie below `p*`. -/
theorem leastFailParam_not_rowMax_of_lowerPin (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    (hL : LowerPinBelow (iterCore hreg 1).1 (leastFailParam hreg hgap))
    {n s : ℕ} {u v : ℕ → Ω} (hE : E n u v) (hs : s ≤ n)
    (hvs : v s = leastFailParam hreg hgap)
    (hu_lt : ∀ i ≤ n, u i < leastFailParam hreg hgap)
    (hv_lt : ∀ i ≤ n, i ≠ s → v i < leastFailParam hreg hgap) :
    ∃ c, leastFailParam hreg hgap < c ∧ c < (iterCore hreg 1).1 ∧
      E n u (Function.update v s c) := by
  by_contra hno
  push Not at hno
  exact leastFailParam_not_twoSided hreg hgap
    ⟨hL, upperPinBelow_of_rowMax hE hs hvs hu_lt hv_lt hno⟩

/-- At `S_E < C_E`: if `p*` IS the `< S_E`-maximal value of coordinate `v s` of some width-`n`
row `E n u v` with all other coordinates `< p*`, then `p*` is a limit (`Order.IsSuccLimit p*`)
and admits a finite strict-downward obstruction. -/
theorem leastFailParam_isSuccLimit_of_rowMax (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    {n s : ℕ} {u v : ℕ → Ω} (hE : E n u v) (hs : s ≤ n)
    (hvs : v s = leastFailParam hreg hgap)
    (hu_lt : ∀ i ≤ n, u i < leastFailParam hreg hgap)
    (hv_lt : ∀ i ≤ n, i ≠ s → v i < leastFailParam hreg hgap)
    (hmax : ∀ c, leastFailParam hreg hgap < c → c < (iterCore hreg 1).1 →
      ¬ E n u (Function.update v s c)) :
    Order.IsSuccLimit (leastFailParam hreg hgap) ∧
      ∃ G : Finset Ω, leastFailParam hreg hgap ∈ G ∧
        ∀ h, FixBelowResp (iterCore hreg 1).1 (leastFailParam hreg hgap) G h →
          h (leastFailParam hreg hgap) < leastFailParam hreg hgap :=
  leastFailParam_isSuccLimit_and_down_obstruction_of_upperPin hreg hgap
    (upperPinBelow_of_rowMax hE hs hvs hu_lt hv_lt hmax)

end GeneralRowMaxUpperPin

/-! ## Part 5: `R1Calculator` Kernel Verification Below `ε₀` -/

section R1CalcChecks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaPlusOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaPlusTwo : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaSq : ONote := ONote.oadd oTwo 1 ONote.zero
private def oOmegaSqPlusTwo : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaSqPlusThree : ONote := ONote.oadd oTwo 1 oThree
private def oOmegaToOmega : ONote := ONote.oadd oOmega 1 ONote.zero
private def oOmegaToOmegaPlusOmegaPlusOne : ONote := ONote.oadd oOmega 1 oOmegaPlusOne

/-- Kernel-checked (`by decide`) pure-`R₁` verification of limit endpoints below `ε₀`:
- `endpoint ω = ω + 1` (`ω ≤₁ ω + 1` holds, `ω ≤₁ ω + 2` fails);
- `endpoint (ω^2) = ω^2 + 2` (`ω^2 ≤₁ ω^2 + 2` holds, `ω^2 ≤₁ ω^2 + 3` fails);
- `endpoint (ω^ω) = ω^ω + ω + 1` (`ω^ω ≤₁ ω^ω + ω + 1` holds). -/
theorem r1calc_limit_endpoint_checks :
    endpoint oOmega = oOmegaPlusOne ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusTwo, by decide⟩ = false ∧
    endpoint oOmegaSq = oOmegaSqPlusTwo ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusTwo, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusThree, by decide⟩ = false ∧
    endpoint oOmegaToOmega = oOmegaToOmegaPlusOmegaPlusOne ∧
    intervalCheck ⟨oOmegaToOmega, by decide⟩ ⟨oOmegaToOmegaPlusOmegaPlusOne, by decide⟩ = true := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy

open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms reach_of_cofinal_reach
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms not_cofinal_reach_at_unwitnessed_threshold
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms no_reach_in_Ioc_of_isThreshold
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms not_relCut1_above_threshold
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms leastFailParam_isThreshold
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms leastFailParam_unwitnessed
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms eps0_witnessedThreshold_family
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms relCut1_of_cofinal
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms relCut_of_cofinal
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms noCross_of_cofinal
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms relCut1_leastFailParam_or_bounded
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms relCut_leastFailParam_or_bounded
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms fixedParam_iff_forall_finset_fix
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms fixedParam_of_lowerPin_and_exists_le
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms fixedParam_of_upperPin_and_exists_ge
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms exists_strict_up_obstruction_of_lowerPin
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms exists_strict_down_obstruction_of_upperPin
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms isSuccLimit_of_upperPin_and_not_fixedParam
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms leastFailParam_strict_up_obstruction_of_lowerPin
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms leastFailParam_isSuccLimit_and_down_obstruction_of_upperPin
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms upperPinBelow_of_rowMax
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms leastFailParam_not_rowMax_of_lowerPin
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms leastFailParam_isSuccLimit_of_rowMax
open LogicUnity.CrossRepo.JointPinsLimitThresholdAnatomy in
#print axioms r1calc_limit_endpoint_checks
