import LogicUnity.CrossRepo.NativeMuFirstLevel
import LogicUnity.CrossRepo.DotWilkenHeightTerminalGrowth
import LogicUnity.CrossRepo.DotWilkenHeightPowerGrowth
import LogicUnity.CrossRepo.DotWilkenHeightTrailingPower

/-!
# A = C, link 5 (continued): the wall law at the first level and the first 3-chain exactly

Under the named hypothesis `FirstLevelRelative` (links 3 and 4; see `NativeMuFirstLevel`):

1. `nuVal_le_of_width_bound`: `ν_ξ ≤ D·(1+ξ)` when `κ_α ≤ D` and every earlier block width is `≤ D`.
2. `lhVal_lt_next_of_mu_lt`: **first-level wall law.** If `μ_α < α⁺` and `κ_α < α⁺` then the wall of
   the component of `κ_α` lies below `α⁺` (`α⁺` the next epsilon number).
3. `nativeChainIndex_one_mu`: at `α₁ = nativeChainIndex 1`, **`μ_{α₁} = α₁⁺`** exactly, the terminal
   chart is exactly `α₁⁺·(ω+1)`, and `ν_{α₁, μ} = α₁⁺`.
4. `chainValue_three_eq`: **`chainValue 3 = α₁⁺·(ω+1)`**, i.e. the least pure row-two chain of length 3
   is `α₁⁺ <₂ α₁⁺·ω <₂ α₁⁺·(ω+1)` with `α₁⁺ = ε_{α₁+1}`, the page-21 form of Wilken's BH example.
   In particular `chainValue 3 < nextEps (nextEps α₁)`.
-/

namespace LogicUnity.CrossRepo.NativeMuFirstLevel

open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one
  rel1 rel2 rel1_refl rel1_between rel2_le_rel1 on_grid)
open LogicUnity.CrossRepo.DotWilkenHeight
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps
  nextEps_le_of_lt_eps)

/-! ### 1. Block starts from block widths -/

/-- `ν_ξ ≤ D·(1+ξ)` if `κ_α ≤ D` and all block widths before `ξ` are at most `D`. -/
theorem nuVal_le_of_width_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    {α D : O} (aa : α < A) (ep : (ω : O) ^ α = α) (κD : kappaVal R α ≤ D) :
    ∀ ξ, ξ ≤ muVal R α → (∀ ζ < ξ, nuWidth R α ζ ≤ D) → nuVal R α ξ ≤ D * (1 + ξ) := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have Dp : 0 < D := (zero_lt_one.trans (native_kappa_gt_one hR aa ep)).trans_le κD
  intro ξ
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    intro _ _
    rw [nuVal_zero hR a1 aa ai, add_zero, mul_one]
    exact κD
  | add_one ζ ih =>
    intro ξμ W
    have ζμ : ζ < muVal R α := (lt_add_one ζ).trans_le ξμ
    rw [← nuWidth_endpoint hR aa ep ζμ]
    calc nuVal R α ζ + nuWidth R α ζ ≤ D * (1 + ζ) + D :=
          add_le_add (ih ζμ.le fun z hz => W z (hz.trans (lt_add_one ζ))) (W ζ (lt_add_one ζ))
      _ = D * (1 + (ζ + 1)) := by rw [← add_assoc, mul_add_one]
  | limit ζ lim ih =>
    intro ξμ W
    rw [nuVal_isLimit_eq_iSup hR a1 aa ai lim ξμ]
    refine Ordinal.iSup_le fun z => ?_
    exact (ih z.1 z.2 (z.2.le.trans ξμ) fun w hw => W w (hw.trans z.2)).trans
      ((mul_le_mul_iff_right₀ Dp).2 (add_le_add_right z.2.le 1))

/-- `ξ ≤ ν_ξ` on the block indices. -/
theorem le_nuVal {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (aa : α < A) (ep : (ω : O) ^ α = α) :
    ∀ ξ, ξ ≤ muVal R α → ξ ≤ nuVal R α ξ := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro ξμ
    by_contra h
    push Not at h
    have m := (nuVal_lt_nuVal_iff hR a1 aa ai (h.le.trans ξμ) ξμ).2 h
    exact (ih _ h (h.le.trans ξμ)).not_gt m

/-- The width of block `0` is `κ_α`. -/
theorem nuWidth_zero {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (aa : α < A) (ep : (ω : O) ^ α = α) : nuWidth R α 0 = kappaVal R α := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have μp := muVal_pos_of_epsilon hR aa ep
  have e := nuWidth_endpoint hR aa ep μp
  have s := nuVal_succ_eq_lh2_add_kappa hR a1 aa ai μp
  rw [s, lh2_nuVal_zero hR a1 aa ai, nuVal_zero hR a1 aa ai] at e
  exact (add_left_cancel e)

/-- Every positive block index below `μ` has the width of its last power. -/
theorem nuWidth_last_power {R : Rows} (hR : presents (· ≤ 2) false R)
    {α ζ : O} (aa : α < A) (ep : (ω : O) ^ α = α) (ζp : 0 < ζ) (ζμ : ζ < muVal R α) :
    ∃ r : O, (ω : O) ^ r ≤ ζ ∧ nuWidth R α ζ = nuWidth R α ((ω : O) ^ r) := by
  obtain ⟨r, j, E⟩ := exact_last_power ζp
  have E' : ζ = (ω : O) ^ r * j + (ω : O) ^ r := by rw [E, mul_add_one]
  refine ⟨r, E' ▸ le_add_self, ?_⟩
  rw [E'] at ζμ ⊢
  exact nuWidth_shift hR aa ep (Ordinal.opow_pos _ Ordinal.omega0_pos) ζμ

/-! ### 2. The first-level wall law -/

/-- **If `μ_α < α⁺` and `κ_α < α⁺`, the wall of the component of `κ_α` lies below `α⁺`.** -/
theorem lhVal_lt_next_of_mu_lt {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (aa : α < A) (ep : (ω : O) ^ α = α) (H : BelowNextRelative α)
    (small : muVal R α < nextEps α) (κs : kappaVal R α < nextEps α) :
    lhVal α < nextEps α := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have E := nextEps_isEps α
  have lim := eps_limit E (nextEps_pos α)
  have P := eps_principal E
  obtain ⟨η, -, hη⟩ := muVal_exists_opow hR aa ep
  have ηs : η < nextEps α := (opow_exp_lt_iff E).1 (hη ▸ small)
  have tc := terminalCap_lt_next_of_mu_lt hR aa ep H hη.symm ηs
  rw [terminalCap, ← hη] at tc
  let v := nuVal R α (muVal R α)
  let k := kappaVal R α
  let c := lowerChart R α v (lhVal α)
  let q := (c + 1) / α
  have vL := (nuVal_mem_nuSet hR a1 aa ai le_rfl).1.2
  have up : lhVal α < liftChart R α v (c + 1) := by
    by_contra h
    push Not at h
    exact (lt_add_one c).not_ge ((chart_adjunction hR aa ep vL).1 h)
  have lift_le : liftChart R α v (c + 1) ≤ v + k * (q + 1) := by
    change v + k * q + kappaVal R ((c + 1) % α) ≤ v + k * (q + 1)
    rw [mul_add_one, ← add_assoc]
    exact add_le_add le_rfl (kappaVal_strictMono hR (Ordinal.mod_lt _ p.ne') aa).le
  have wall : lhVal α < v + k * (q + 1) := up.trans_le lift_le
  have W : ∀ ζ < muVal R α, nuWidth R α ζ ≤ k * (q + 1) := by
    intro ζ ζμ
    rcases eq_zero_or_pos ζ with ζ0 | ζp
    · rw [ζ0, nuWidth_zero hR aa ep]
      exact Ordinal.le_mul_left k (zero_lt_one.trans_le le_add_self)
    · obtain ⟨r, rζ, er⟩ := nuWidth_last_power hR aa ep ζp ζμ
      have rη : r < η := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1
        (rζ.trans_lt (ζμ.trans_eq hη))
      have g := nu_width_strict_power_terminal hR aa ep rη hη.symm
      rw [← hη] at g
      rw [er]
      exact g.le.trans (Ordinal.sub_le.2 (Order.add_one_le_of_lt wall))
  have κD : k ≤ k * (q + 1) := Ordinal.le_mul_left k (zero_lt_one.trans_le le_add_self)
  have vb := nuVal_le_of_width_bound hR aa ep κD (muVal R α) le_rfl W
  have qs : q + 1 < nextEps α := lim.add_one_lt
    ((Ordinal.div_le_of_le_mul (Ordinal.le_mul_right (c + 1) p)).trans_lt (lim.add_one_lt tc))
  have Ds : k * (q + 1) < nextEps α := P.2 κs qs
  have one : (1 : O) < nextEps α := by simpa using lim.add_one_lt (nextEps_pos α)
  have vs : v < nextEps α := vb.trans_lt (P.2 Ds (P.1 one small))
  exact wall.trans (P.1 vs Ds)

/-! ### 3. The first 3-chain component exactly -/

/-- Membership in a block bar plus divisibility puts a grid point below the block's `lh₂`. -/
theorem grid_le_lh2 {R : Rows} (hR : presents (· ≤ 2) false R)
    {α ξ g : O} (aa : α < A) (ep : (ω : O) ^ α = α) (ξμ : ξ ≤ muVal R α)
    (bar : nuVal R α ξ + kappaVal R α * g ∈ blockJBar R α ξ) :
    nuVal R α ξ + kappaVal R α * g ≤ lh2 R (nuVal R α ξ) := by
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have dv := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have r2 := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai ξμ).2
    ⟨bar, dvd_add dv (dvd_mul_right _ _)⟩
  exact ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai ξμ).1 r2).1.2

theorem lift_grid {R : Rows} (hR : presents (· ≤ 2) false R) {α v g : O} (p : 0 < α) :
    liftChart R α v (α * g) = v + kappaVal R α * g := by
  rw [← add_zero (α * g), lift_mul_add p, kappaVal_zero hR, add_zero]

theorem top_isSuccLimit (L : O) (Lp : 0 < L) (lim : Order.IsSuccLimit L) :
    Order.IsSuccLimit (L * (ω + 1)) := by
  rw [mul_add_one]
  exact Ordinal.isSuccLimit_add _ lim

/-- **At `α₁ = nativeChainIndex 1`: `κ_{α₁} = α₁`, `μ_{α₁} = α₁⁺`, the terminal chart is exactly
`α₁⁺·(ω+1)`, the terminal block starts at `α₁⁺`, and the wall is `α₁⁺ + α₁⁺·(ω+1)`.** -/
theorem nativeChainIndex_one_mu {R : Rows} (hR : presents (· ≤ 2) false R)
    (H : ∀ β ≤ nativeChainIndex 1, (ω : O) ^ β = β → FirstLevelRelative β) :
    let α := nativeChainIndex 1
    let L := nextEps α
    kappaVal R α = α ∧ muVal R α = L ∧
      lowerChart R α (nuVal R α (muVal R α)) (lhVal α) = L * (ω + 1) ∧
      nuVal R α (muVal R α) = L ∧ lhVal α = L + L * (ω + 1) := by
  intro α L
  have aa : α < A := nativeChainIndex_lt_A 1
  obtain ⟨ep, lh, -⟩ := terminal_data_for_native_chain hR 0
  change (ω : O) ^ α = α at ep
  have Hα := H α le_rfl ep
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have kfix : kappaVal R α = α :=
    kappa_nativeChainIndex_one hR fun β b e => H β b.le e
  have E : (ω : O) ^ L = L := nextEps_isEps α
  have Lp := nextEps_pos α
  have lim := eps_limit E Lp
  have P := eps_principal E
  have aL : α < L := lt_nextEps α
  have aL' : α * L = L := mul_absorb ep E aL
  let T := L * (ω + 1)
  let g := L * (ω + 1)
  have hT : T = α * g := by
    change L * (ω + 1) = α * (L * (ω + 1))
    rw [← mul_assoc, aL']
  have LT : L * ω < T := by
    change L * ω < L * (ω + 1)
    rw [mul_add_one]; exact lt_add_of_pos_right _ Lp
  obtain ⟨⟨-, -, t0, F0, cap0⟩, -⟩ := native_chain_first_terminal_host hR 0
  have big : L ≤ muVal R α := next_le_mu_of_terminal_host hR aa ep Hα.toBelowNextRelative F0 cap0
  have VD := (nuVal_mem_nuSet hR a1 aa ai le_rfl).2.1
  have vL := (nuVal_mem_nuSet hR a1 aa ai le_rfl).1.2
  have kp : 0 < kappaVal R α := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  -- the terminal chart is exactly `T`
  have tcT : lowerChart R α (nuVal R α (muVal R α)) (lhVal α) = T := by
    have X := native_terminal_chain_exact_relative_minimum hR 0
    refine X.unique ⟨relativeChainTop_pair LT Hα.pair, ?_⟩
    rintro t ⟨f, sm, edge, last⟩
    have f01 : f nativeChainFirst < f nativeChainLast := sm (by decide)
    exact last ▸ Hα.first_pair _ _ f01 (edge nativeChainFirst nativeChainLast (by decide))
  -- `μ_α = L`
  obtain ⟨η, -, hη⟩ := muVal_exists_opow hR aa ep
  have Lη : L ≤ η := (le_opow_exp_iff E).1 (hη ▸ big)
  have AG0 : α * (L * ω) = L * ω := by rw [← mul_assoc, aL']
  have ηle : η ≤ L := by
    by_contra hc
    push Not at hc
    have h : (ω : O) ^ L < muVal R α := by
      rw [hη]; exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hc
    obtain ⟨lo, -⟩ := native_power_root_sandwich hR aa ep h
    have rk : Ordinal.lift.{1} L ≤ relativeIndex α (relRoot α (powerCap R α L)) :=
      (Ordinal.lift_le.2 (Ordinal.le_mul_right L p)).trans lo
    have Lpc : L ≤ powerCap R α L :=
      (next_le_root_of_rank Hα.toBelowNextRelative p rk).trans (relRoot_le (rel1_refl _ _))
    have Tpc : T ≤ powerCap R α L := by
      by_contra hlt
      push Not at hlt
      exact powerCap_closed hR aa ep h L Lpc
        (rel1_between (Lpc.trans le_self_add) (Order.add_one_le_of_lt hlt) Hα.reach_top)
    have Tne : T ≠ powerCap R α L := by
      intro eq
      obtain ⟨j, J⟩ := nuWidth_grid hR aa ep h
      have M := (powerWidthIdx_mul hR aa ep h).trans J
      have pw : powerWidthIdx R α L = j + 1 :=
        le_antisymm ((mul_le_mul_iff_right₀ kp).1 M.le) ((mul_le_mul_iff_right₀ kp).1 M.ge)
      have e2 : α * g = α * (j + 1) := by rw [← hT, eq, powerCap, pw]
      have gj : g = j + 1 :=
        le_antisymm ((mul_le_mul_iff_right₀ p).1 e2.le) ((mul_le_mul_iff_right₀ p).1 e2.ge)
      have gl : Order.IsSuccLimit g := top_isSuccLimit L Lp lim
      rw [gj] at gl
      exact (gl.add_one_lt (lt_add_one j)).ne rfl
    have Tlt := lt_of_le_of_ne Tpc Tne
    have img := powerCap_image hR aa ep h
    have liftlt : liftChart R α (nuVal R α ((ω : O) ^ L)) T < nuVal R α ((ω : O) ^ L + 1) :=
      img ▸ chart_strictMono hR aa ep Tlt
    let G : Fin 2 → O := ![L * ω, g]
    have AG : ∀ i, α * G i ≤ T := by
      intro i
      fin_cases i
      · exact (AG0.trans_le LT.le)
      · exact hT.symm.le
    have inside : ∀ i, nuVal R α ((ω : O) ^ L) + kappaVal R α * G i ≤
        lh2 R (nuVal R α ((ω : O) ^ L)) := by
      intro i
      apply grid_le_lh2 hR aa ep h.le
      simp only [blockJBar, h, ↓reduceIte]
      refine ⟨le_self_add, ?_⟩
      rw [← lift_grid hR p]
      exact ((chart_strictMono hR aa ep).monotone (AG i)).trans_lt liftlt
    have D : GridChainBelow R (lh2 R (nuVal R α ((ω : O) ^ L)) + 1) 1 := by
      refine ⟨α, aa, ep, (ω : O) ^ L, h.le, G, ?_, ?_, ?_⟩
      · intro i j ij
        fin_cases i <;> fin_cases j
        · exact absurd ij (lt_irrefl _)
        · exact LT
        · exact absurd ij (by decide)
        · exact absurd ij (lt_irrefl _)
      · intro i
        refine ⟨?_, inside i, (inside i).trans_lt (lt_add_one _)⟩
        fin_cases i
        · exact mul_pos Lp Ordinal.omega0_pos
        · exact mul_pos Lp (zero_lt_one.trans_le le_add_self)
      · intro i j ij
        fin_cases i <;> fin_cases j
        · exact rel2_refl _ _
        · change rel2 α (α * (L * ω)) (α * g)
          rw [AG0, ← hT]; exact Hα.pair
        · exact absurd ij (by decide)
        · exact rel2_refl _ _
    have cv := chainValue_lt_of_gridChain hR D
    have e3 : lhVal α = chainValue (1 + 2) := AnswerCoreChainFixed.lhVal_nativeChainIndex 1
    have s1 := lh2_lt_nuVal_succ hR a1 aa ai h
    have s2 := (nuVal_le_nuVal_iff hR a1 aa ai (Order.add_one_le_of_lt h) le_rfl).2
      (Order.add_one_le_of_lt h)
    have chain := (Order.le_of_lt_succ cv).trans_lt (s1.trans_le (s2.trans vL))
    exact (chain.trans_eq e3).false
  have μL : muVal R α = L := by rw [hη, ηle.antisymm Lη, E]
  -- the terminal block starts at `L`
  have νL : nuVal R α (muVal R α) = L := by
    rw [μL]
    apply le_antisymm
    · rw [nuVal_isLimit_eq_iSup hR a1 aa ai lim μL.ge]
      refine Ordinal.iSup_le fun z => ?_
      obtain ⟨z, zL⟩ := z
      change nuVal R α z ≤ L
      have hz : (ω : O) ^ z < muVal R α := μL ▸ (opow_exp_lt_iff E).2 zL
      let D := max (kappaVal R α) (nuWidth R α ((ω : O) ^ z))
      have W : ∀ ζ < z, nuWidth R α ζ ≤ D := by
        intro ζ ζz
        rcases eq_zero_or_pos ζ with ζ0 | ζp
        · rw [ζ0, nuWidth_zero hR aa ep]; exact le_max_left _ _
        · have ζμ : ζ < muVal R α :=
            ζz.trans_le ((Ordinal.right_le_opow z Ordinal.one_lt_omega0).trans hz.le)
          obtain ⟨r, rζ, er⟩ := nuWidth_last_power hR aa ep ζp ζμ
          have rz : r < z := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1
            (rζ.trans_lt (ζz.trans_le (Ordinal.right_le_opow z Ordinal.one_lt_omega0)))
          rw [er]
          exact (nu_width_strict_power_nonterminal hR aa ep rz hz).le.trans (le_max_right _ _)
      have zb := nuVal_le_of_width_bound hR aa ep (le_max_left _ _) z
        (hz.le.trans' (Ordinal.right_le_opow z Ordinal.one_lt_omega0)) W
      obtain ⟨-, hi⟩ := native_power_root_sandwich hR aa ep hz
      have pc : powerCap R α z < L := lt_next_of_rank_lt Hα.toBelowNextRelative
        (hi.trans_lt (Ordinal.lift_lt.2 (P.2 aL (lim.add_one_lt zL))))
      have wz : nuWidth R α ((ω : O) ^ z) = powerCap R α z := by
        rw [← powerWidthIdx_mul hR aa ep hz, kfix, powerCap]
      have Ds : D < L := max_lt (by rw [kfix]; exact aL) (by rw [wz]; exact pc)
      have one : (1 : O) < L := by simpa using lim.add_one_lt Lp
      exact (zb.trans_lt (P.2 Ds (P.1 one zL))).le
    · exact le_nuVal hR aa ep L μL.ge
  -- the wall
  have lhdv := (nuVal_le_lh2_le_lhVal hR a1 aa ai le_rfl).2.2
  rw [lh] at lhdv
  obtain ⟨j, J⟩ := on_grid kp VD lhdv vL
  have liftj : liftChart R α (nuVal R α (muVal R α)) (α * j) = lhVal α := (lift_grid hR p).trans J.symm
  have jT : α * j ≤ T := tcT ▸ (chart_adjunction hR aa ep vL).1 liftj.le
  have up : lhVal α ≤ liftChart R α (nuVal R α (muVal R α)) T :=
    liftj.symm.le.trans ((chart_strictMono hR aa ep).monotone jT)
  have down : liftChart R α (nuVal R α (muVal R α)) T ≤ lhVal α :=
    (chart_adjunction hR aa ep vL).2 tcT.ge
  have wall : lhVal α = L + T := by
    rw [up.antisymm down, hT, lift_grid hR p, νL, kfix]
  exact ⟨kfix, μL, tcT, νL, wall⟩

/-- **The least pure row-two chain of length 3 ends at `α₁⁺·(ω+1)`, `α₁ = nativeChainIndex 1`.** -/
theorem chainValue_three_eq {R : Rows} (hR : presents (· ≤ 2) false R)
    (H : ∀ β ≤ nativeChainIndex 1, (ω : O) ^ β = β → FirstLevelRelative β) :
    chainValue 3 = nextEps (nativeChainIndex 1) * (ω + 1) := by
  obtain ⟨-, -, -, -, wall⟩ := nativeChainIndex_one_mu hR H
  rw [← AnswerCoreChainFixed.lhVal_nativeChainIndex 1]
  refine wall.trans ?_
  calc nextEps (nativeChainIndex 1) + nextEps (nativeChainIndex 1) * (ω + 1)
      = nextEps (nativeChainIndex 1) * 1 + nextEps (nativeChainIndex 1) * (ω + 1) := by
        rw [mul_one]
    _ = nextEps (nativeChainIndex 1) * (1 + (ω + 1)) := (mul_add _ _ _).symm
    _ = nextEps (nativeChainIndex 1) * (ω + 1) := by rw [← add_assoc, Ordinal.one_add_omega0]

/-- A named bound: `chainValue 3` lies below the second epsilon number after `nativeChainIndex 1`. -/
theorem chainValue_three_lt_nextEps_nextEps {R : Rows} (hR : presents (· ≤ 2) false R)
    (H : ∀ β ≤ nativeChainIndex 1, (ω : O) ^ β = β → FirstLevelRelative β) :
    chainValue 3 < nextEps (nextEps (nativeChainIndex 1)) := by
  rw [chainValue_three_eq hR H]
  set L := nextEps (nativeChainIndex 1)
  have E' := nextEps_isEps L
  have lim := eps_limit E' (nextEps_pos L)
  have P := eps_principal E'
  have Ll : L < nextEps L := lt_nextEps L
  have ωL : (ω : O) ≤ L := Ordinal.omega0_le_of_isSuccLimit
    (eps_limit (nextEps_isEps (nativeChainIndex 1)) (nextEps_pos _))
  exact P.2 Ll (lim.add_one_lt (ωL.trans_lt Ll))

end LogicUnity.CrossRepo.NativeMuFirstLevel

open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms nuVal_le_of_width_bound
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms lhVal_lt_next_of_mu_lt
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms nativeChainIndex_one_mu
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms chainValue_three_eq
open LogicUnity.CrossRepo.NativeMuFirstLevel in
#print axioms chainValue_three_lt_nextEps_nextEps
