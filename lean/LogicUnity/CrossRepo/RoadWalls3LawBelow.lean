import LogicUnity.CrossRepo.RoadWalls3Law
import LogicUnity.CrossRepo.HeightStopsSmallMuClosure
import LogicUnity.CrossRepo.RoadWalls3FirstRoof

/-! The law for the walls of pure order 3, part 4: what it gives.
* `targets`, `target_reach`: the second-row targets of `Q = k i · ω^ζ` are the points `Q + k i · ξ`, `0 < ξ ≤ ζ`; such a point reaches in the
  first row exactly up to `Q + k i · ξ + w (lastE ξ)`.
* `power_law`: `k (ω^(β+δ)) = w (ω^β) · ω^δ`, if no epsilon number lies in `(β, β+δ]`, `δ > 0`.
* `epsilon_kappa`: `k i = w (ω^β) · i` for an epsilon number `i`, if none lies in `(β, i)`.
* `critical_lower`: at a strongly critical number `i` the wall is at least `k i · ω^i`.
* `agree_two`: below `canonicalAnswer 2` the walls of order 3 are the values of order 2; so `law_two`.
* `kappa_fixed`: `k i = i` for epsilon numbers `i ≤ Γ₀`, so there the law is explicit (`law_explicit`). -/
namespace LogicUnity.CrossRepo.RoadWalls3Law
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open DotWallsPositiveCode Walls3GlobalBoundBarrier DotWalls3EpsilonRoof
open RoadWalls3Levels RoadWalls3Values RoadWalls3FirstRoof
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents exists_least_third_pair)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.RnKappaRecursion LogicUnity.CrossRepo.RnGeneralWallShiftKappa
open DotWalls3Transfinite (lhB_mul_nat_stage lhB_eq_lhValN_two_below_first first_target_index)
open scoped Ordinal
open Classical

local notation "R₃" => canon (· ≤ 3) false
local notation "C" => coreBoundN 3
local notation "w" => lhB R₃ C
local notation "k" => kappaB R₃ C
variable {ζ i β δ : O}

theorem targets (p : 0 < ζ) (hi : i < canonicalAnswer 3) (ζi : ζ < i) (V : Lev ζ i) {y : O} (hy : k i * ω ^ ζ < y) :
    R₃ 2 (k i * ω ^ ζ) y ↔ ∃ ξ, 0 < ξ ∧ ξ ≤ ζ ∧ y = k i * ω ^ ζ + k i * ξ := by
  obtain ⟨_, G⟩ := supply ζ p i hi ζi V
  have K := ctx hi (V.eps p)
  refine ⟨fun r => ?_, ?_⟩
  swap
  · rintro ⟨ξ, ξ0, ξζ, rfl⟩; exact (G 0).tgt ξ ξ0 ξζ
  obtain ⟨c, rfl⟩ := exists_add_of_le hy.le
  have c0 : 0 < c := by simpa using hy
  rcases lt_or_ge c (k i * ζ) with l | l
  · have dm := Ordinal.div_add_mod c (k i)
    have ql := (Ordinal.lt_mul_iff_div_lt K.base.pos.ne').1 l
    have m0 : c % k i = 0 := by
      by_contra h
      refine (G 0).notgt (c / k i) (c % k i) (Or.inl ⟨ql, Ordinal.mod_lt _ K.base.pos.ne'⟩) (pos_iff_ne_zero.2 h) ?_
      rwa [add_assoc, dm]
    rw [m0, add_zero] at dm
    refine ⟨c / k i, pos_iff_ne_zero.2 fun h => ?_, ql.le, by rw [dm]⟩
    rw [h, mul_zero] at dm; exact c0.ne dm
  · obtain ⟨b, rfl⟩ := exists_add_of_le l
    rcases eq_zero_or_pos b with rfl | b0
    · exact ⟨ζ, p, le_rfl, by rw [add_zero]⟩
    · exact ((G (b + 1)).notgt ζ b (Or.inr ⟨rfl, lt_add_one _⟩) b0 (by rwa [add_assoc])).elim

theorem target_reach {ξ b : O} (p : 0 < ζ) (hi : i < canonicalAnswer 3) (ζi : ζ < i) (V : Lev ζ i) (ξ0 : 0 < ξ) (ξζ : ξ ≤ ζ) (b0 : 0 < b) :
    R₃ 1 (k i * ω ^ ζ + k i * ξ) (k i * ω ^ ζ + k i * ξ + b) ↔ b ≤ w (lastE ξ) := by
  obtain ⟨_, G⟩ := supply ζ p i hi ζi V
  have K := ctx hi (V.eps p)
  rcases ξζ.lt_or_eq with l | rfl
  swap
  · exact (G (b + 1)).dead1 ξ b p (Or.inr ⟨rfl, lt_add_one _⟩) b0
  rcases lt_or_ge b (k i) with h | h
  · exact (G 0).dead1 ξ b ξ0 (Or.inl ⟨l, h⟩) b0
  · refine iff_of_false (fun r => ?_) ((K.wL _ ((lastE_le ξ).trans_lt (l.trans ζi))).trans_le h).not_ge
    refine (G 0).cut (ξ + 1) (Order.add_one_le_of_lt l) _ (lt_add_of_pos_right _ (mul_pos K.base.pos ξ0)) ?_ _ ?_ r
    · rw [add_lt_add_iff_left, mul_add_one]; exact lt_add_of_pos_right _ K.base.pos
    · rw [mul_add_one, ← add_assoc]; exact (add_le_add_iff_left _).2 h

theorem add_absorb {b s : O} (h : s ≤ b) : (b + s) * ω = b * ω := by
  refine le_antisymm ?_ (mul_le_mul_left le_self_add ω)
  calc (b + s) * ω ≤ (b * 2) * ω := by
        refine mul_le_mul_left ?_ ω
        rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]; exact (add_le_add_iff_left _).2 h
    _ = b * ω := by rw [mul_assoc, show (2 : O) = ((2 : ℕ) : O) by norm_num, natCast_mul_omega0 (by decide)]

theorem step_law (hi : ω ^ (β + 1) < canonicalAnswer 3) : k (ω ^ (β + 1)) = w (ω ^ β) * ω := by
  have bl : (ω : O) ^ β < ω ^ (β + 1) := (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one β)
  have hb := bl.trans hi
  have st := lhB_mul_nat_stage (B := C) h3 (by decide) (coreBoundN_add_indecomp (by decide)) (ix hb)
  have ll : Order.IsSuccLimit ((ω : O) ^ (β + 1)) := isSuccLimit_opow_left isSuccLimit_omega0 (by
    exact (zero_le.trans_lt (lt_add_one β)).ne')
  have e : (ω : O) ^ (β + 1) = ω ^ β * ω := by rw [opow_add, opow_one]
  have w0 : 0 < w (ω ^ β) := zero_le.trans_lt (w_mono (i := 0) (opos β) hb)
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
  · obtain ⟨j, jl, hj⟩ := w_sup hi ll h
    rw [e] at jl
    obtain ⟨m, hm⟩ := lt_mul_nat jl
    have ml : ω ^ β * (m : O) < ω ^ (β + 1) := by
      rw [e]; exact (isNormal_mul_right (opos β)).strictMono (natCast_lt_omega0 m)
    have := hj.trans (w_mono hm (ml.trans hi))
    rw [(st m).2] at this
    exact this.not_gt ((isNormal_mul_right w0).strictMono (natCast_lt_omega0 m))
  · obtain ⟨m, hm⟩ := lt_mul_nat h
    have ml : ω ^ β * (m : O) < ω ^ (β + 1) := by
      rw [e]; exact (isNormal_mul_right (opos β)).strictMono (natCast_lt_omega0 m)
    have := wk ml hi
    rw [(st m).2] at this
    exact hm.not_gt this

/-- Between epsilon numbers. -/
theorem power_law (δ : O) : 0 < δ → ω ^ (β + δ) < canonicalAnswer 3 → (∀ j, β < j → j ≤ β + δ → ω ^ j ≠ j) →
    k (ω ^ (β + δ)) = w (ω ^ β) * ω ^ δ := by
  induction δ using Ordinal.limitRecOn with
  | zero => exact fun h => (lt_irrefl _ h).elim
  | add_one δ ih =>
    intro _ hi no
    rcases eq_zero_or_pos δ with rfl | d0
    · simp only [zero_add, opow_one] at hi ⊢; exact step_law hi
    have l : β + δ < β + (δ + 1) := (add_lt_add_iff_left _).2 (lt_add_one δ)
    have hj := ((opow_lt_opow_iff_right one_lt_omega0).2 l).trans hi
    have := ih d0 hj fun j a b => no j a (b.trans l.le)
    have ne := no (β + δ) (lt_add_of_pos_right _ d0) l.le
    have lt : β + δ < ω ^ (β + δ) := lt_of_le_of_ne (right_le_opow _ one_lt_omega0) (Ne.symm ne)
    have rc := sum_law (c := 0) (b := β + δ) (by rwa [zero_add])
    rw [zero_add, this] at rc
    rw [← add_assoc] at hi ⊢
    have small := wk lt hj
    rw [this] at small
    rw [step_law hi, rc, add_absorb small.le, mul_assoc, opow_add, opow_one]
  | limit δ dl ih =>
    intro _ hi no
    have bl : Order.IsSuccLimit (β + δ) := isSuccLimit_add _ dl
    have ll : Order.IsSuccLimit ((ω : O) ^ (β + δ)) := isSuccLimit_opow_left isSuccLimit_omega0 bl.bot_lt.ne'
    have below : ∀ η < δ, 0 < η → k (ω ^ (β + η)) = w (ω ^ β) * ω ^ η := fun η h h0 => by
      have l : β + η < β + δ := (add_lt_add_iff_left _).2 h
      exact ih η h h0 (((opow_lt_opow_iff_right one_lt_omega0).2 l).trans hi) fun j a b => no j a (b.trans l.le)
    have dd : Order.IsSuccLimit ((ω : O) ^ δ) := isSuccLimit_opow_left isSuccLimit_omega0 dl.bot_lt.ne'
    refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
    · obtain ⟨j, jl, hj⟩ := w_sup hi ll h
      obtain ⟨c, hc, jc⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero bl).1 jl
      obtain ⟨η, hη, cη⟩ : ∃ η < δ, c ≤ β + η := by
        rcases lt_or_ge c β with l | l
        · exact ⟨0, dl.bot_lt, by simpa using l.le⟩
        · obtain ⟨η, rfl⟩ := exists_add_of_le l
          exact ⟨η, (add_lt_add_iff_left _).1 hc, le_rfl⟩
      have η1 := dl.add_one_lt hη
      have l1 : j < ω ^ (β + (η + 1)) := jc.trans_le (opow_le_opow_right omega0_pos (cη.trans ((add_le_add_iff_left _).2 le_self_add)))
      have hj1 : ω ^ (β + (η + 1)) < canonicalAnswer 3 :=
        ((opow_lt_opow_iff_right one_lt_omega0).2 ((add_lt_add_iff_left β).2 η1)).trans hi
      have := hj.trans (wk l1 hj1)
      rw [below _ η1 (zero_le.trans_lt (lt_add_one η))] at this
      exact this.not_ge (mul_le_mul_right (opow_le_opow_right omega0_pos η1.le) _)
    · obtain ⟨c, hc, lt⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit dd).1 h
      obtain ⟨η, hη, cη⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero dl).1 hc
      have η1 := dl.add_one_lt hη
      have l1 : (ω : O) ^ (β + (η + 1)) < ω ^ (β + δ) := (opow_lt_opow_iff_right one_lt_omega0).2 ((add_lt_add_iff_left β).2 η1)
      have a := lt.trans_le (mul_le_mul_right (cη.le.trans (opow_le_opow_right omega0_pos (le_self_add (a := η) (b := 1)))) _)
      rw [← below _ η1 (zero_le.trans_lt (lt_add_one η))] at a
      exact ((a.trans_le (kappaB_le_lhB h3 (by decide))).trans (wk l1 hi)).false

/-- The first point of the wall numbered by the next epsilon number. -/
theorem epsilon_kappa (hi : i < canonicalAnswer 3) (e : ω ^ i = i) (βi : β < i) (no : ∀ j, β < j → j < i → ω ^ j ≠ j) :
    k i = w (ω ^ β) * i := by
  have ll := eps_limit e
  have add : ∀ η < i, β + η < i := fun η h => by
    have := isPrincipal_add_omega0_opow i
    rw [e] at this; exact this βi h
  have opl : ∀ η < i, ω ^ η < i := fun η h => by
    conv_rhs => rw [← e]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 h
  have below : ∀ η < i, 0 < η → k (ω ^ (β + η)) = w (ω ^ β) * ω ^ η := fun η h h0 =>
    power_law η h0 ((opl _ (add η h)).trans hi) fun j a b => no j a (b.trans_lt (add η h))
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
  · obtain ⟨j, jl, hj⟩ := w_sup hi ll h
    have j1 := ll.add_one_lt jl
    have l1 : j < ω ^ (β + (j + 1)) := (lt_add_one j).trans_le (le_add_self.trans (right_le_opow _ one_lt_omega0))
    have := hj.trans (wk l1 ((opl _ (add _ j1)).trans hi))
    rw [below _ j1 (zero_le.trans_lt (lt_add_one j))] at this
    exact this.not_ge (mul_le_mul_right (opl _ j1).le _)
  · obtain ⟨c, hc, lt⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit ll).1 h
    have c1 := ll.add_one_lt hc
    have a := lt.trans_le (mul_le_mul_right ((le_self_add (a := c) (b := 1)).trans (right_le_opow _ one_lt_omega0)) (w (ω ^ β)))
    rw [← below _ c1 (zero_le.trans_lt (lt_add_one c))] at a
    exact ((a.trans_le (kappaB_le_lhB h3 (by decide))).trans (wk (opl _ (add _ c1)) hi)).false

/-- A lower bound at the strongly critical numbers, where there is no law. -/
theorem critical_lower (hi : i < canonicalAnswer 3) (h0 : 0 < i) (h : veblen i 0 = i) : k i * ω ^ i ≤ w i := by
  have V : Lev i i := (lev_range h0 i).2 ⟨0, h⟩
  have e := V.eps h0
  have ll := eps_limit e
  have K := ctx hi e
  refine le_of_not_gt fun h => ?_
  have dd : Order.IsSuccLimit ((ω : O) ^ i) := isSuccLimit_opow_left isSuccLimit_omega0 h0.ne'
  obtain ⟨c, hc, lt⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit dd).1 h
  rw [e] at hc
  have c1 := ll.add_one_lt hc
  have p : 0 < c + 1 := zero_le.trans_lt (lt_add_one c)
  obtain ⟨F, _⟩ := supply (c + 1) p i hi c1 (V.mono c1.le)
  refine (lt.trans_le (mul_le_mul_right ?_ _)).not_ge (F.QH K)
  exact (le_self_add (a := c) (b := 1)).trans (right_le_opow _ one_lt_omega0)

/-! ### Order 2 -/

/-- A first pair with the third relation, inside the core. -/
theorem first_pair : ∃ T a, RowTargetsAbove R₃ 3 T ∧ a < T ∧ R₃ 3 a T ∧ T < C := by
  obtain ⟨f, cov, great⟩ := (canonicalValue_spec nest_pattern).1
  have s := nest_size
  let p : Fin 4 → Fin (size nest) := fun i => ⟨i, by omega⟩
  have cb := canonicalValue_lt_coreBoundN nest_pattern
  have agree := all_row_coreAgreement_N h3 (by decide : 1 ≤ 3) (fun _ _ h => h)
  have r : ∀ l, 1 ≤ l → l ≤ 3 → ∀ i j : Fin 4, nestRel l i j = true → R₃ l (f (p i)) (f (p j)) := fun l l1 l3 i j h =>
    (agree (f (p j)) ((great.2 (Set.mem_range_self _)).trans cb.le) l l3 _).2.2 (cov.2 l l3 _ _ ((nest_rel l3 i.2 j.2).2 h))
  have lt : ∀ i j : Fin 4, i < j → f (p i) < f (p j) := fun i j h => cov.1 h
  obtain ⟨a, T, aT, e, F, _⟩ := exists_least_third_pair (lt 1 2 (by decide)) (r 3 (by decide) (by decide) 1 2 (by decide))
  have m := Walls3OmegaPowOmegaClosure.first_row3_target_mem_posMinSet h3 aT e F
  rw [posMinSet_eq_canonicalRange (by decide) h3] at m
  obtain ⟨c, hc, eq⟩ := m
  exact ⟨T, a, F, aT, e, eq ▸ canonicalValue_lt_coreBoundN hc⟩

/-- Below `canonicalAnswer 2` the wall number `i` of order 3 is the value number `i` of order 2. -/
theorem agree_two (hi : i < canonicalAnswer 2) : i < canonicalAnswer 3 ∧ w i = lhVal i := by
  obtain ⟨T, a, F, aT, e, TC⟩ := first_pair
  refine ⟨?_, by rw [lhB_eq_lhValN_two_below_first h3 F aT e TC i hi, lhValN_two_eq]⟩
  have := hi.trans (first_target_index h3 F aT e TC).1
  rwa [thetaB_eq (exact_three h3) h3 (by decide)] at this

theorem kappa_two (hi : i < canonicalAnswer 2) (l : Order.IsSuccLimit i) : k i = kappaVal S2 i := by
  rw [← iSup_lhVal_eq_kappaVal_limit S2_presents l hi, ← iSup_lhB_eq_kappaB_limit h3 (by decide) l (ix (agree_two hi).1)]
  exact iSup_congr fun j => (agree_two (j.2.trans hi)).2

/-- The law for the values of order 2. -/
theorem law_two {x : O} (p : 0 < ζ) (hζ : ζ < veblen ζ x) (hx : x < veblen ζ x) (hi : veblen ζ x < canonicalAnswer 2) :
    lhVal (veblen ζ x) = kappaVal S2 (veblen ζ x) * ω ^ ζ + kappaVal S2 (veblen ζ x) * ζ + lhVal (lastE ζ) + lhVal (lastE x) := by
  have V : Lev ζ (veblen ζ x) := (lev_range p _).2 ⟨x, rfl⟩
  rw [← (agree_two hi).2, ← kappa_two hi (eps_limit (V.eps p)), ← (agree_two ((lastE_lt hζ).trans hi)).2,
    ← (agree_two ((lastE_lt hx).trans hi)).2]
  exact law_phi p hζ hx (agree_two hi).1

/-! ### Where the first points are the numbers themselves -/

open LogicUnity.CrossRepo.DotWilkenHeight in
theorem kappa_fixed (hi : i ≤ nativeChainIndex 1) (e : ω ^ i = i) : i < canonicalAnswer 3 ∧ k i = i := by
  have h := HeightChainIndexMuDichotomy.stops_and_walls_of_eps_le_nativeChainIndex_one S2_presents hi e
  exact ⟨(agree_two h.1).1, (kappa_two h.1 (eps_limit e)).trans h.2.2.1⟩

theorem gamma_below : Γ₀ < canonicalAnswer 3 := (agree_two RnGammaZero.gamma0_lt_canonicalAnswer).1

/-- **Below `Γ₀` the law is explicit.** `Γ₀` itself is the first number without a law, and `w j < Γ₀` for `j < Γ₀`. -/
theorem law_explicit {x : O} (p : 0 < ζ) (hζ : ζ < veblen ζ x) (hx : x < veblen ζ x) (hi : veblen ζ x ≤ Γ₀) :
    w (veblen ζ x) = veblen ζ x * ω ^ ζ + veblen ζ x * ζ + w (lastE ζ) + w (lastE x) := by
  have V : Lev ζ (veblen ζ x) := (lev_range p _).2 ⟨x, rfl⟩
  have := kappa_fixed (hi.trans (HeightStopsSmallMuClosure.gamma0_lt_nativeChainIndex_one S2_presents).le) (V.eps p)
  have l := law_phi p hζ hx this.1
  rwa [this.2] at l

theorem kappa_gamma : k Γ₀ = Γ₀ :=
  (kappa_fixed (HeightStopsSmallMuClosure.gamma0_lt_nativeChainIndex_one S2_presents).le RnGammaZero.omega0_opow_gamma0).2

theorem closed_gamma (hi : i < Γ₀) : w i < Γ₀ := by
  have := wk hi gamma_below
  rwa [kappa_gamma] at this

/-- The four cases below `Γ₀`: the fifth, a strongly critical number, does not occur. -/
theorem cases_gamma (hi : i < Γ₀) : i = 0 ∨ (∃ γ α, i = γ + ω ^ α ∧ α < i) ∨ ∃ ζ x, 0 < ζ ∧ ζ < i ∧ x < i ∧ veblen ζ x = i := by
  rcases cases_all i with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact ((gamma_zero_le_of_veblen_le h.le).not_gt hi).elim

#print axioms targets
#print axioms target_reach
#print axioms power_law
#print axioms epsilon_kappa
#print axioms critical_lower
#print axioms agree_two
#print axioms law_two
#print axioms law_explicit
#print axioms closed_gamma
end LogicUnity.CrossRepo.RoadWalls3Law
