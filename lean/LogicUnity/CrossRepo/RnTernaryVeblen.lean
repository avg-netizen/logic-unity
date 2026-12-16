import LogicUnity.CrossRepo.RnChainVeblenCube
import LogicUnity.CrossRepo.FiniteArityVeblen

/-!
# Unconditional Ternary Veblen `φ(ω, 0, 0)` Lower Bound on `chain2Code` and `canonicalAnswer 2` in Pure `R₂`

Generalizes the pure-`R₂` (`presents (· ≤ 2) false rows`) Veblen `PatBase`/`Cov` domination-and-κ-index
engine from binary Veblen (`< Γ₀ = V (ω^·) [1, 0] 0`) to the ternary Veblen hierarchy
`V (ω^·) [j, α] β = veblenWith (Sec 1 (ω^·) j) α β` for all `j : ℕ`, over a single inductive term type
`TTm` and iterated `Σ₂`-reflection relations `P rows j`.

Main theorems proved unconditionally from `presents (· ≤ 2) false rows` (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]`):
1. `P_chain_upgrade`: in any 3-point `<₂`-chain `c <₂ b <₂ d`, `P rows j c b` holds for every `j : ℕ`.
2. `dom`, `rank`, `rank_idx`: unified domination and divisibility for every `t : TTm`.
3. `veblen_dvd_patBase`, `veblen_dvd_idxBelow_patBase`: `tveb j (lvlOrd j t k) 0` divides `c` and
   (below `coreBound`) `idxBelow c` for every `PatBase rows j t k c d`.
4. `sec_dvd_P`, `sec_dvd_idxBelow_P`: `V (ω^·) [j, 0] 0` divides `c` and `idxBelow c` for every `P rows j c d`.
5. `phiOmega00_dvd_chain2`, `phiOmega00_le_chain2`, `phiOmega00_dvd_idxBelow_chain2`,
   `phiOmega00_le_idxBelow_chain2`: every `<₂`-chain `c <₂ b <₂ d` satisfies
   `V (ω^·) [ω, 0] 0 ∣ c`, `≤ c`, and (below `coreBound`) `∣ idxBelow c`, `≤ idxBelow c`.
6. `chain2Code_pattern`, `gamma0_lt_phiOmega00`, `phiOmega00_lt_chain2Value`,
   `phiOmega00_le_valueIndex_chain2`, `phiOmega00_lt_canonicalAnswer`, `phiOmega00_lt_unmarkedOrderType`.
-/

namespace LogicUnity.CrossRepo.RnTernaryVeblen

open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open Order (IsNormal IsSuccLimit isNormal_iff)
open Alexander313.Carlson (coreBound)
open LogicUnity.TrackA
open LogicUnity.Lanes.AstraA (diagonal)
open LogicUnity.Lanes.AstraA6 (rangeHierarchy rangeHierarchy_zero rangeHierarchy_succ
  higherDerivative higherDerivative_step finiteVeblen_eq_rangeHierarchy
  mem_range_finiteVeblen_leading leadingCoordinates)
open LogicUnity.CrossRepo.FiniteArityVeblen (Sec V sec_props sec_zero base_fixes)
open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnCodedMinima (codeValue_eq_canonical codeValue_valueIs)
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnIndexOmegaOmega (idxBelow exists_lt_of_lt_idxBelow
  succ_valueIndex_le_idxBelow idxBelow_mono idxBelow_eq_valueIndex lt_root_of_canonical_lt
  idxBelow_lt_of_lt_root idxBelow_pos_of_pos)
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedOrderType)
open scoped Ordinal

variable {rows : Rows}

/-! ### 1. Ternary Veblen functions and splitting lemmas -/

/-- Base exponential function `ω ^ ·`. -/
noncomputable abbrev F : Ord → Ord := fun x => (ω : Ord) ^ x

theorem F_normal : IsNormal F := isNormal_opow one_lt_omega0

theorem F_pos : (0 : Ord) < F 0 := by simp [F]

/-- The `j`-th ternary Veblen section `Sec 1 F j = V F [j, 0]`. -/
noncomputable def sec (j : ℕ) : Ord → Ord := Sec 1 F (j : Ord)

/-- The ternary Veblen function `tveb j α β = V F [j, α] β = veblenWith (sec j) α β`. -/
noncomputable def tveb (j : ℕ) (α β : Ord) : Ord := veblenWith (sec j) α β

/-- The target ordinal `φ(ω, 0, 0) = V F [ω, 0] 0`. -/
noncomputable def phiOmega00 : Ord := V F [ω, 0] 0

theorem sec_zero_eq : sec 0 = F := by
  simpa [sec] using sec_zero 1 F_normal F_pos

theorem sec_normal (j : ℕ) : IsNormal (sec j) :=
  (sec_props 1 F_normal F_pos (j : Ord)).1

theorem sec_pos (j : ℕ) : (0 : Ord) < sec j 0 :=
  (sec_props 1 F_normal F_pos (j : Ord)).2.1

theorem sec_eq_rangeHierarchy (a : Ord) :
    Sec 1 F a = rangeHierarchy (higherDerivative 0) F a :=
  finiteVeblen_eq_rangeHierarchy 0 F_normal F_pos a

theorem sec_succ_eq (j : ℕ) :
    sec (j + 1) = deriv (fun α => tveb j α 0) := by
  unfold sec
  rw [Nat.cast_succ, sec_eq_rangeHierarchy, rangeHierarchy_succ, ← sec_eq_rangeHierarchy]
  rfl

theorem tveb_eq_V (j : ℕ) (α β : Ord) : tveb j α β = V F [(j : Ord), α] β := rfl

theorem sec_eq_V (j : ℕ) (x : Ord) : sec j x = V F [(j : Ord), 0] x := by
  rw [← tveb_eq_V, tveb, veblenWith_zero]

theorem tveb_zero_eq_veblen (α β : Ord) : tveb 0 α β = veblen α β := by
  simp [tveb, sec_zero_eq, veblen]

theorem tveb_pos (j : ℕ) (α β : Ord) : (0 : Ord) < tveb j α β :=
  veblenWith_pos (sec_normal j) (sec_pos j)

theorem sec_one_eq_gamma : sec 1 = Ordinal.gamma := by
  rw [sec_succ_eq 0]
  ext x
  simp [Ordinal.gamma, tveb_zero_eq_veblen]

theorem omega0_opow_tveb (j : ℕ) {α : Ord} (h : 0 < j ∨ (0 : Ord) < α) (β : Ord) :
    (ω : Ord) ^ tveb j α β = tveb j α β := by
  rcases h with hj | hα
  · rw [tveb_eq_V]
    exact base_fixes F_normal F_pos (by exact_mod_cast hj : (0 : Ord) < (j : Ord)) [α] β
  · cases j with
    | zero =>
      rw [tveb_zero_eq_veblen, ← veblen_zero_apply]
      exact veblen_veblen_of_lt hα β
    | succ j' =>
      rw [tveb_eq_V]
      exact base_fixes F_normal F_pos
        (by exact_mod_cast Nat.succ_pos j' : (0 : Ord) < ((j' + 1 : ℕ) : Ord)) [α] β

theorem omega0_opow_phiOmega00 : (ω : Ord) ^ phiOmega00 = phiOmega00 :=
  base_fixes F_normal F_pos omega0_pos [0] 0

theorem omega0_mul_lt_of_opow_eq {x y : Ord} (hx : (ω : Ord) ^ x = x) (hy : y < x) :
    ω * y < x := by
  have h1 : (1 : Ord) + y < x := by
    have hlim : IsSuccLimit x := by
      have hxpos : (0 : Ord) < x := by
        by_contra h0
        have : x = 0 := le_antisymm (not_lt.mp h0) zero_le
        rw [this, opow_zero] at hx
        exact one_ne_zero hx
      rw [← hx]
      exact isSuccLimit_opow_left isSuccLimit_omega0 hxpos.ne'
    rcases lt_or_ge y ω with hyw | hwy
    · have h1y : (1 : Ord) + y < ω := by
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hyw
        have : (1 : Ord) + (n : Ord) = ((1 + n : ℕ) : Ord) := by norm_cast
        rw [this]; exact natCast_lt_omega0 _
      have hw_lt : ω < x := by
        have h1lt : (1 : Ord) < x := by
          have : (0 : Ord) < x := hlim.bot_lt
          simpa using hlim.succ_lt this
        calc ω = (ω : Ord) ^ (1 : Ord) := (opow_one ω).symm
          _ < (ω : Ord) ^ x := (isNormal_opow one_lt_omega0).strictMono h1lt
          _ = x := hx
      exact h1y.trans hw_lt
    · rw [one_add_of_omega0_le hwy]; exact hy
  calc ω * y ≤ ω * (ω ^ y) := mul_le_mul_right (right_le_opow y one_lt_omega0) ω
    _ = (ω : Ord) ^ ((1 : Ord) + y) := by rw [opow_add, opow_one]
    _ < (ω : Ord) ^ x := (isNormal_opow one_lt_omega0).strictMono h1
    _ = x := hx

theorem isSuccLimit_of_opow_eq {x : Ord} (hx : (ω : Ord) ^ x = x) : IsSuccLimit x := by
  have hxpos : (0 : Ord) < x := by
    by_contra h0
    have : x = 0 := le_antisymm (not_lt.mp h0) zero_le
    rw [this, opow_zero] at hx
    exact one_ne_zero hx
  rw [← hx]
  exact isSuccLimit_opow_left isSuccLimit_omega0 hxpos.ne'

theorem sec_lt_phiOmega00 (j : ℕ) : sec j 0 < phiOmega00 := by
  have hmem : phiOmega00 ∈ Set.range (Sec 1 F ω) := by
    refine ⟨0, ?_⟩
    simp [phiOmega00, V, FiniteArityVeblen.sec_zero_len, veblenWith_zero]
  have hfix : tveb j phiOmega00 0 = phiOmega00 := by
    have h := (mem_range_finiteVeblen_leading 0 F_normal F_pos omega0_ne_zero).1 hmem
      (j : Ord) (natCast_lt_omega0 j)
    simpa [tveb, sec, Sec, FiniteArityVeblen.V, leadingCoordinates,
      LogicUnity.Lanes.AstraA6.finiteVeblen] using h
  have hpos : (0 : Ord) < phiOmega00 := (isSuccLimit_of_opow_eq omega0_opow_phiOmega00).bot_lt
  have h1 : sec j 0 = tveb j 0 0 := by rw [tveb, veblenWith_zero]
  rw [h1, ← hfix]
  exact (isNormal_veblenWith_zero (sec_normal j) (sec_pos j)).strictMono hpos

theorem phiOmega00_eq_iSup : phiOmega00 = ⨆ j : ℕ, sec j 0 := by
  apply le_antisymm
  · set z : Ord := ⨆ j : ℕ, sec j 0
    have hmem : z ∈ Set.range (Sec 1 F ω) := by
      rw [Sec, mem_range_finiteVeblen_leading 0 F_normal F_pos omega0_ne_zero]
      intro b hb
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hb
      have hgoal : LogicUnity.Lanes.AstraA6.finiteVeblen (0 + 1) F
          (Fin.cons (k : Ord) (leadingCoordinates 0 z)) 0 = tveb k z 0 := by
        simp [tveb, sec, Sec, leadingCoordinates, LogicUnity.Lanes.AstraA6.finiteVeblen]
      rw [hgoal]
      have hf : IsNormal (fun α => tveb k α 0) :=
        isNormal_veblenWith_zero (sec_normal k) (sec_pos k)
      apply le_antisymm _ (hf.strictMono.le_apply)
      have hsup : z = ⨆ j : ℕ, sec j 0 := rfl
      rw [hsup, hf.map_iSup Ordinal.bddAbove_of_small]
      refine Ordinal.iSup_le fun m => ?_
      have hfix_succ : ∀ n : ℕ, k < n → tveb k (sec n 0) 0 = sec n 0 := by
        intro n hkn
        have hmem_n : sec n 0 ∈ Set.range (Sec 1 F (n : Ord)) := ⟨0, rfl⟩
        have h := (mem_range_finiteVeblen_leading 0 F_normal F_pos
          (Nat.cast_ne_zero.mpr (by omega))).1 hmem_n (k : Ord) (by exact_mod_cast hkn)
        simpa [tveb, sec, Sec, leadingCoordinates,
          LogicUnity.Lanes.AstraA6.finiteVeblen] using h
      by_cases hkm : k < m
      · rw [hfix_succ m hkm]
        exact Ordinal.le_iSup (fun j : ℕ => sec j 0) m
      · have hle : sec m 0 ≤ sec (k + 1) 0 := by
          have hmle : (m : Ord) ≤ ((k + 1 : ℕ) : Ord) := by exact_mod_cast (show m ≤ k + 1 by omega)
          rcases eq_or_lt_of_le hmle with heq | hlt
          · rw [show m = k + 1 by exact_mod_cast heq]
          · have hmem_s : sec (k + 1) 0 ∈ Set.range (Sec 1 F ((k + 1 : ℕ) : Ord)) := ⟨0, rfl⟩
            have h := (mem_range_finiteVeblen_leading 0 F_normal F_pos
              (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))).1 hmem_s (m : Ord) hlt
            have hfix_m : tveb m (sec (k + 1) 0) 0 = sec (k + 1) 0 := by
              simpa [tveb, sec, Sec, leadingCoordinates,
                LogicUnity.Lanes.AstraA6.finiteVeblen] using h
            rw [← hfix_m]
            have h0 : sec m 0 = tveb m 0 0 := by rw [tveb, veblenWith_zero]
            rw [h0]
            exact (isNormal_veblenWith_zero (sec_normal m) (sec_pos m)).monotone zero_le
        calc tveb k (sec m 0) 0
            ≤ tveb k (sec (k + 1) 0) 0 := hf.monotone hle
          _ = sec (k + 1) 0 := hfix_succ (k + 1) (Nat.lt_succ_self k)
          _ ≤ z := Ordinal.le_iSup (fun j : ℕ => sec j 0) (k + 1)
    obtain ⟨x, hx⟩ := hmem
    have h0 : phiOmega00 = Sec 1 F ω 0 := by
      simp [phiOmega00, V, FiniteArityVeblen.sec_zero_len, veblenWith_zero]
    rw [h0, ← hx]
    exact (sec_props 1 F_normal F_pos ω).1.monotone zero_le
  · exact Ordinal.iSup_le fun j => (sec_lt_phiOmega00 j).le

theorem gamma0_lt_phiOmega00 : (Γ₀ : Ord) < phiOmega00 := by
  have h1 : (Γ₀ : Ord) = sec 1 0 := by rw [sec_one_eq_gamma]
  rw [h1]
  exact sec_lt_phiOmega00 1

/-- Fundamental decomposition below `deriv f β` for any normal function `f`. -/
theorem deriv_split {f : Ord → Ord} (_hf : IsNormal f) (β γ : Ord) (h : γ < deriv f β) :
    (∃ k : ℕ, γ < f^[k] 0) ∨
    (∃ ν < β, ∃ k : ℕ, γ < f^[k] (deriv f ν + 1)) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨ν, rfl⟩ | hlim
  · left
    rw [deriv_zero_right] at h
    exact lt_nfp_iff.1 h
  · right
    rw [Order.succ_eq_add_one, deriv_add_one] at h
    obtain ⟨k, hk⟩ := lt_nfp_iff.1 h
    exact ⟨ν, lt_add_one ν, k, hk⟩
  · rw [deriv_limit _ hlim] at h
    haveI : Small.{0} { a : Ordinal.{0} // a < β } := small_Iio β
    obtain ⟨⟨ν, hν⟩, hγ⟩ := Ordinal.lt_iSup_iff.1 h
    right
    refine ⟨ν, hν, 0, ?_⟩
    simp only [Function.iterate_zero, id_eq]
    exact hγ.trans (lt_add_one _)

/-- Fundamental decomposition below `veblenWith g (α + 1) β`. -/
theorem veblenWith_succ_split {g : Ord → Ord} (hg : IsNormal g) (α β γ : Ord)
    (h : γ < veblenWith g (α + 1) β) :
    (∃ k : ℕ, γ < (veblenWith g α)^[k] 0) ∨
    (∃ ν < β, ∃ k : ℕ, γ < (veblenWith g α)^[k] (veblenWith g (α + 1) ν + 1)) := by
  rw [veblenWith_add_one hg] at h
  rcases deriv_split (isNormal_veblenWith hg α) β γ h with ⟨k, hk⟩ | ⟨ν, hν, k, hk⟩
  · exact Or.inl ⟨k, hk⟩
  · exact Or.inr ⟨ν, hν, k, by simpa only [← veblenWith_add_one hg] using hk⟩

private theorem list_Iio_limit_bound {lam : Ord} (hlam : IsSuccLimit lam)
    (l : List (Set.Iio lam)) :
    ∃ ξ < lam, ∀ i ∈ l, i.1 < ξ := by
  induction l with
  | nil => exact ⟨0, hlam.bot_lt, fun _ hi => (List.not_mem_nil hi).elim⟩
  | cons a tl ih =>
    obtain ⟨ξ, hξ, hm⟩ := ih
    refine ⟨Order.succ (max a.1 ξ), hlam.succ_lt (max_lt a.2 hξ), fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact (le_max_left i.1 ξ).trans_lt (Order.lt_succ _)
    · exact ((hm i hi).le.trans (le_max_right a.1 ξ)).trans_lt (Order.lt_succ _)

private theorem list_foldr_veblenWith_lt {g : Ord → Ord} (hg : IsNormal g) {lam ξ : Ord}
    (l : List (Set.Iio lam)) (hξ : ∀ i ∈ l, i.1 < ξ) :
    ∀ {a : Ord}, a < veblenWith g ξ a ∨ a = 0 →
      l.foldr (fun i x => veblenWith g i.1 x) a ≤ veblenWith g ξ a := by
  induction l with
  | nil =>
    intro a _
    exact (isNormal_veblenWith hg ξ).strictMono.le_apply
  | cons hd tl ih =>
    intro a ha
    simp only [List.foldr_cons]
    have hhd : hd.1 < ξ := hξ hd (List.mem_cons_self ..)
    have htl := ih (fun i hi => hξ i (List.mem_cons_of_mem hd hi)) ha
    have hmono := (isNormal_veblenWith hg hd.1).monotone htl
    exact hmono.trans_eq (veblenWith_veblenWith_of_lt hg hhd a)

/-- Fundamental decomposition below `veblenWith g lam β` for a limit ordinal `lam`. -/
theorem veblenWith_limit_split {g : Ord → Ord} (hg : IsNormal g) {lam : Ord}
    (hlam : IsSuccLimit lam) (β γ : Ord) (h : γ < veblenWith g lam β) :
    (∃ ξ < lam, γ < veblenWith g ξ 0) ∨
    (∃ ν < β, ∃ ξ < lam, γ < veblenWith g ξ (veblenWith g lam ν + 1)) := by
  have heq : veblenWith g lam = derivFamily (fun i : Set.Iio lam => veblenWith g i.1) := by
    exact veblenWith_of_ne_zero g hlam.bot_lt.ne'
  rw [heq] at h
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨ν, rfl⟩ | hblim
  · left
    rw [derivFamily_zero] at h
    obtain ⟨l, hl⟩ := lt_nfpFamily_iff.1 h
    obtain ⟨ξ, hξ, hbound⟩ := list_Iio_limit_bound hlam l
    have hle := list_foldr_veblenWith_lt hg l hbound (Or.inr rfl)
    exact ⟨ξ, hξ, hl.trans_le hle⟩
  · right
    rw [Order.succ_eq_add_one, derivFamily_add_one] at h
    obtain ⟨l, hl⟩ := lt_nfpFamily_iff.1 h
    obtain ⟨ξ, hξ, hbound⟩ := list_Iio_limit_bound hlam l
    let a := derivFamily (fun i : Set.Iio lam => veblenWith g i.1) ν + 1
    have hle : l.foldr (fun i x => veblenWith g i.1 x) a ≤ veblenWith g ξ a := by
      have ha : a ≤ veblenWith g ξ a := (isNormal_veblenWith hg ξ).strictMono.le_apply
      clear hl
      induction l with
      | nil => exact ha
      | cons hd tl ih =>
        simp only [List.foldr_cons]
        have hhd : hd.1 < ξ := hbound hd (List.mem_cons_self ..)
        have htl := ih (fun i hi => hbound i (List.mem_cons_of_mem hd hi))
        exact ((isNormal_veblenWith hg hd.1).monotone htl).trans_eq
          (veblenWith_veblenWith_of_lt hg hhd a)
    exact ⟨ν, lt_add_one ν, ξ, hξ, by simpa [a, heq] using hl.trans_le hle⟩
  · rw [derivFamily_limit _ hblim] at h
    haveI : Small.{0} { a : Ordinal.{0} // a < β } := small_Iio β
    obtain ⟨⟨ν, hν⟩, hγ⟩ := Ordinal.lt_iSup_iff.1 h
    right
    refine ⟨ν, hν, 0, hlam.bot_lt, ?_⟩
    rw [← heq] at hγ
    have h1 : veblenWith g lam ν < veblenWith g lam ν + 1 := lt_add_one _
    exact (hγ.trans h1).trans_le (isNormal_veblenWith hg 0).strictMono.le_apply

theorem iterate_veblenWith_lt {g : Ord → Ord} (hg : IsNormal g) {α β γ δ : Ord}
    (hα : α < β) (hγ : γ < veblenWith g β δ) :
    ∀ k : ℕ, (veblenWith g α)^[k] γ < veblenWith g β δ
  | 0 => hγ
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := iterate_veblenWith_lt hg hα hγ k
    have hfp : veblenWith g α (veblenWith g β δ) = veblenWith g β δ :=
      veblenWith_veblenWith_of_lt hg hα δ
    exact ((isNormal_veblenWith hg α).strictMono ih).trans_eq hfp

theorem iterate_deriv_lt {f : Ord → Ord} (hf : IsNormal f) {γ δ : Ord}
    (hγ : γ < deriv f δ) : ∀ k : ℕ, f^[k] γ < deriv f δ
  | 0 => hγ
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := iterate_deriv_lt hf hγ k
    exact (hf.strictMono ih).trans_eq (deriv_fp hf δ)

theorem one_add_omega0_mul_of_pos {α : Ord} (hα : (0 : Ord) < α) :
    (1 : Ord) + ω * α = ω * α := by
  have hle : (ω : Ord) ≤ ω * α := by
    simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.2 hα) (ω : Ord)
  exact one_add_of_omega0_le hle

theorem lt_omega0_mul_split {α ξ : Ord} (h : ξ < ω * α) :
    ∃ α' < α, ∃ m : ℕ, ξ = ω * α' + (m : Ord) := by
  have hdiv : ξ / ω < α := (Ordinal.lt_mul_iff_div_lt omega0_ne_zero).1 h
  have hmod : ξ % ω < ω := Ordinal.mod_lt ξ omega0_ne_zero
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hmod
  refine ⟨ξ / ω, hdiv, m, ?_⟩
  rw [← hm, Ordinal.div_add_mod]

theorem isSuccLimit_of_rowTwo_left (hR : presents (· ≤ 2) false rows) {c d : Ord}
    (hcd : c < d) (h2 : rows 2 c d) : IsSuccLimit c :=
  Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcd h2

theorem isSuccLimit_of_rowTwo_right (hR : presents (· ≤ 2) false rows) {c d : Ord}
    (hcd : c < d) (h2 : rows 2 c d) : IsSuccLimit d :=
  RnAllRowCore313.strict_row_target_isLimit hR (by decide : 2 ≤ 2) le_rfl (by decide : 2 ≤ 2) hcd h2

/-! ### 2. Iterated `Σ₂`-reflection relations `P rows j` and `Matrix` reflection lemmas -/

/-- `P rows j c d`:
- `j = 0`: `c < d ∧ rows 2 c d`
- `j + 1`: `(∃ b, P rows j c b ∧ b < d ∧ rows 1 b d) ∧ rows 2 c d` (`G₀` for `j = 0`). -/
def P (rows : Rows) : ℕ → Ord → Ord → Prop
  | 0, c, d => c < d ∧ rows 2 c d
  | j + 1, c, d => (∃ b, P rows j c b ∧ b < d ∧ rows 1 b d) ∧ rows 2 c d

theorem P.lt : ∀ {j : ℕ} {c d : Ord}, P rows j c d → c < d
  | 0, _, _, h => h.1
  | _ + 1, _, _, ⟨⟨_, hb, hbd, _⟩, _⟩ => (P.lt hb).trans hbd

theorem P.rowTwo : ∀ {j : ℕ} {c d : Ord}, P rows j c d → rows 2 c d
  | 0, _, _, h => h.2
  | _ + 1, _, _, h => h.2

theorem P.rowOne (hR : presents (· ≤ 2) false rows) {j : ℕ} {c d : Ord} (h : P rows j c d) :
    rows 1 c d :=
  rowOne_of_rowTwo hR (P.rowTwo h)

theorem P.ex : ∀ j : ℕ, Ex rows (P rows j)
  | 0 => Ex.lt.guard (k := 2) (by decide)
  | j + 1 =>
      ((P.ex j).comp (Ex.lt.guard (k := 1) (by decide)) (fun _ _ h => h.1.le)).guard
        (k := 2) (by decide)

/-- Witness-sequence characterization of `P rows j c d`:
`f 0 = c`, `f (j + 1) = d`, strictly increasing `f i < f (i + 1)`,
`rows 2 (f 0) (f (i + 1))` for all `i ≤ j`, and `rows 1 (f (i + 1)) (f (i + 2))` for `i < j`. -/
def PSeq (rows : Rows) (j : ℕ) (f : Fin (j + 2) → Ord) : Prop :=
  (∀ i : Fin (j + 1), f i.castSucc < f i.succ) ∧
  (∀ i : Fin (j + 1), rows 2 (f 0) (f i.succ)) ∧
  (∀ i : Fin j, rows 1 (f i.succ.castSucc) (f i.succ.succ))

theorem P_iff_exists_PSeq :
    ∀ (j : ℕ) (c d : Ord),
      P rows j c d ↔ ∃ f : Fin (j + 2) → Ord, f 0 = c ∧ f (Fin.last (j + 1)) = d ∧ PSeq rows j f
  | 0, c, d => by
    constructor
    · rintro ⟨hcd, h2⟩
      refine ⟨fun i => if i.val = 0 then c else d, rfl, rfl, ?_, ?_, ?_⟩
      · intro i; fin_cases i; exact hcd
      · intro i; fin_cases i; exact h2
      · intro i; exact i.elim0
    · rintro ⟨f, h0, h1, hlt, h2, -⟩
      have h1' : f 1 = d := h1
      exact ⟨by simpa [h0, h1'] using hlt 0, by simpa [h0, h1'] using h2 0⟩
  | j + 1, c, d => by
    constructor
    · rintro ⟨⟨b, hb, hbd, h1bd⟩, h2cd⟩
      obtain ⟨g, hg0, hglast, hlt, h2, h1⟩ := (P_iff_exists_PSeq j c b).1 hb
      let f : Fin (j + 3) → Ord := Fin.snoc (α := fun _ => Ord) g d
      have hf0 : f 0 = c := by
        change Fin.snoc (α := fun _ => Ord) g d (0 : Fin (j + 2)).castSucc = c
        rw [Fin.snoc_castSucc, hg0]
      have hflast : f (Fin.last (j + 2)) = d := Fin.snoc_last (α := fun _ => Ord) d g
      refine ⟨f, hf0, hflast, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · have hs : (Fin.last (j + 1)).succ = Fin.last (j + 2) := rfl
          rw [hs, hflast]
          change Fin.snoc (α := fun _ => Ord) g d (Fin.last (j + 1)).castSucc < d
          rw [Fin.snoc_castSucc, hglast]; exact hbd
        · intro k
          have h2k : k.castSucc.succ = k.succ.castSucc := rfl
          rw [h2k]
          change Fin.snoc (α := fun _ => Ord) g d k.castSucc.castSucc <
            Fin.snoc (α := fun _ => Ord) g d k.succ.castSucc
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hlt k
      · intro i
        rw [hf0]
        refine Fin.lastCases ?_ ?_ i
        · have hs : (Fin.last (j + 1)).succ = Fin.last (j + 2) := rfl
          rw [hs, hflast]; exact h2cd
        · intro k
          have h2k : k.castSucc.succ = k.succ.castSucc := rfl
          rw [h2k]
          change rows 2 c (Fin.snoc (α := fun _ => Ord) g d k.succ.castSucc)
          rw [Fin.snoc_castSucc, ← hg0]; exact h2 k
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · have hs : (Fin.last j).succ.succ = Fin.last (j + 2) := rfl
          have hc : (Fin.last j).succ.castSucc = (Fin.last (j + 1)).castSucc := rfl
          rw [hs, hflast, hc]
          change rows 1 (Fin.snoc (α := fun _ => Ord) g d (Fin.last (j + 1)).castSucc) d
          rw [Fin.snoc_castSucc, hglast]; exact h1bd
        · intro k
          have h1k : k.castSucc.succ.castSucc = k.succ.castSucc.castSucc := rfl
          have h2k : k.castSucc.succ.succ = k.succ.succ.castSucc := rfl
          rw [h1k, h2k]
          change rows 1 (Fin.snoc (α := fun _ => Ord) g d k.succ.castSucc.castSucc)
            (Fin.snoc (α := fun _ => Ord) g d k.succ.succ.castSucc)
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact h1 k
    · rintro ⟨f, h0, hlast, hlt, h2, h1⟩
      let g : Fin (j + 2) → Ord := fun i => f i.castSucc
      have hgb : P rows j c (f (Fin.last (j + 1)).castSucc) := by
        rw [P_iff_exists_PSeq]
        refine ⟨g, h0, rfl, ?_, ?_, ?_⟩
        · intro i; exact hlt i.castSucc
        · intro i; exact h2 i.castSucc
        · intro i; exact h1 i.castSucc
      have hs : (Fin.last (j + 1)).succ = Fin.last (j + 2) := rfl
      refine ⟨⟨f (Fin.last (j + 1)).castSucc, hgb, by simpa [hs, hlast] using hlt (Fin.last (j + 1)),
        by simpa [hlast] using h1 (Fin.last j)⟩, by simpa [h0, hs, hlast] using h2 (Fin.last (j + 1))⟩

private theorem PSeq.monotone {j : ℕ} {f : Fin (j + 2) → Ord} (hf : PSeq rows j f) :
    Monotone f := by
  intro a₁ a₂ hle
  have hdiff : ∀ d : ℕ, ∀ x y : Fin (j + 2), y.val = x.val + d → f x ≤ f y := by
    intro d
    induction d with
    | zero =>
      intro x y hxy
      have : x = y := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ k ih =>
      intro x y hxy
      have hlt : x.val < j + 1 := by omega
      let x' : Fin (j + 2) := ⟨x.val + 1, by omega⟩
      have hstep : f x < f x' := by simpa [x'] using hf.1 ⟨x.val, hlt⟩
      exact hstep.le.trans (ih x' y (by simp [x']; omega))
  exact hdiff (a₂.val - a₁.val) a₁ a₂ (by omega)

/-- `Matrix` conjunction over `k` formulas `φ 0, ..., φ (k - 1)`. -/
def matAll : (k : ℕ) → (Fin k → Matrix) → Matrix
  | 0, _ => .le 0 0
  | k + 1, φ => .conj (φ 0) (matAll k (fun i => φ i.succ))

theorem matAll_inScope :
    ∀ {k n : ℕ} {φ : Fin k → Matrix}, 0 < n → (∀ i, (φ i).inScope n) → (matAll k φ).inScope n
  | 0, _, _, hn, _ => by simp [matAll, Matrix.inScope, hn]
  | k + 1, _, _, hn, h => by
    simp only [matAll, Matrix.inScope]
    exact ⟨h 0, matAll_inScope hn (fun i => h i.succ)⟩

theorem matAll_eval {env : ℕ → Ord} :
    ∀ {k : ℕ} {φ : Fin k → Matrix},
      (matAll k φ).eval rows (· ≤ 2) false env ↔ ∀ i : Fin k, (φ i).eval rows (· ≤ 2) false env
  | 0, _ => by simp [matAll, Matrix.eval]
  | k + 1, φ => by
    simp only [matAll, Matrix.eval, matAll_eval]
    exact ⟨fun ⟨h0, hs⟩ i => Fin.cases h0 hs i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

/-- `Matrix` encoding `PSeq rows j` on variables `var 0, ..., var (j + 1)`. -/
def pseqMat (j : ℕ) (var : Fin (j + 2) → ℕ) : Matrix :=
  .conj
    (matAll (j + 1) fun i => .neg (.le (var i.succ) (var i.castSucc)))
    (.conj
      (matAll (j + 1) fun i => .row 2 (var 0) (var i.succ))
      (matAll j fun i => .row 1 (var i.succ.castSucc) (var i.succ.succ)))

theorem pseqMat_inScope {j n : ℕ} {var : Fin (j + 2) → ℕ} (hv : ∀ i, var i < n) :
    (pseqMat j var).inScope n := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (hv 0)
  simp only [pseqMat, Matrix.inScope]
  refine ⟨matAll_inScope hn fun i => ?_, matAll_inScope hn fun i => ?_, matAll_inScope hn fun i => ?_⟩
  · simp [Matrix.inScope, hv]
  · simp [Matrix.inScope, hv]
  · simp [Matrix.inScope, hv]

theorem pseqMat_eval {j : ℕ} {var : Fin (j + 2) → ℕ} {env : ℕ → Ord} :
    (pseqMat j var).eval rows (· ≤ 2) false env ↔ PSeq rows j (fun i => env (var i)) := by
  simp [pseqMat, Matrix.eval, matAll_eval, PSeq, not_le]

/-- **Chain-Upgrade `Σ₂`-Reflection Lemma:**
In any `<₂`-chain `c <₂ b <₂ d`, if `P rows j c b` holds, then `P rows (j + 1) c b` holds. -/
theorem P_chain_upgrade (hR : presents (· ≤ 2) false rows) {j : ℕ} {c b d : Ord}
    (hbd : b < d) (h2bd : rows 2 b d) (hP : P rows j c b) :
    P rows (j + 1) c b := by
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  have hcb : c < b := P.lt hP
  have h2cb : rows 2 c b := P.rowTwo hP
  have h1bd : rows 1 b d := rowOne_of_rowTwo hR h2bd
  obtain ⟨f, hf0, hflast, hfseq⟩ := (P_iff_exists_PSeq j c b).1 hP
  -- Existential block of size `j + 1`: `a i` represents `f i.succ` (for `i : Fin (j + 1)`).
  -- Universal variable `0` is `z`; parameter `j + 2` is `c`.
  let var : Fin (j + 2) → ℕ := fun i => if i.val = 0 then j + 2 else i.val
  let mat : Matrix :=
    .conj (pseqMat j var)
      (.neg (.conj (.le (j + 1) 0) (.neg (.row 1 (j + 1) 0))))
  have hvar : ∀ i : Fin (j + 2), var i < ([j + 1, 1].sum + 1) := by
    intro i; simp [var]; split_ifs <;> omega
  have hscope : mat.inScope ([j + 1, 1].sum + 1) := by
    refine ⟨pseqMat_inScope hvar, ⟨⟨by simp, by simp⟩, by simp, by simp⟩⟩
  let v : ℕ → Ord := fun _ => c
  have hv : ∀ i < 1, v i < b := fun _ _ => hcb
  have hsat_d : sigma rows (· ≤ 2) false d mat [j + 1, 1] v := by
    simp only [sigma]
    refine ⟨fun i : Fin (j + 1) => f i.succ, ?_, ?_⟩
    · intro i
      exact (hfseq.monotone (Fin.le_last i.succ)).trans_eq hflast |>.trans_lt hbd
    · rintro ⟨w, hw, hnot⟩
      apply hnot
      let env : ℕ → Ord := fun i =>
        if h : i < 1 then w ⟨i, h⟩
        else if h' : i - 1 < j + 1 then f (Fin.succ ⟨i - 1, h'⟩) else v (i - 1 - (j + 1))
      have hmap : (fun i : Fin (j + 2) => env (var i)) = f := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [env, var, v, hf0]
        · intro k
          have hk : k.val ≤ j := Nat.lt_succ_iff.mp k.isLt
          simp [env, var, hk]; rfl
      have hlast_env : env (j + 1) = b := by
        simp [env, ← hflast, Fin.last]
      have hz_env : env 0 = w 0 := by simp [env]
      change mat.eval rows (· ≤ 2) false env
      simp only [mat, Matrix.eval, pseqMat_eval, hmap, hlast_env, hz_env, not_and]
      refine ⟨hfseq, fun hbw hbad => hbad (by decide) (rowOne_between hR (by decide) hbw (hw 0).le h1bd)⟩
  have hsat_b : sigma rows (· ≤ 2) false b mat [j + 1, 1] v :=
    (((hR.2 2 (by decide) h2 b d).mp h2bd).2 [j + 1, 1] (by simp) 1 mat hscope v hv).mpr hsat_d
  simp only [sigma] at hsat_b
  obtain ⟨a, ha, hall⟩ := hsat_b
  have hstep : ∀ z < b, PSeq rows j (Fin.cons c a) ∧ (a (Fin.last j) ≤ z → rows 1 (a (Fin.last j)) z) := by
    intro z hz
    by_contra hbad
    apply hall
    refine ⟨fun _ => z, fun _ => hz, ?_⟩
    let env : ℕ → Ord := fun i =>
      if h : i < 1 then (fun _ : Fin 1 => z) ⟨i, h⟩
      else if h' : i - 1 < j + 1 then a ⟨i - 1, h'⟩ else v (i - 1 - (j + 1))
    have hmap : (fun i : Fin (j + 2) => env (var i)) = Fin.cons c a := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [env, var, v]
      · intro k
        have hk : k.val ≤ j := Nat.lt_succ_iff.mp k.isLt
        simp [env, var, hk]
    have hlast_env : env (j + 1) = a (Fin.last j) := by
      simp [env, Fin.last]
    have hz_env : env 0 = z := by simp [env]
    change ¬ mat.eval rows (· ≤ 2) false env
    simpa [mat, Matrix.eval, pseqMat_eval, hmap, hlast_env, hz_env] using hbad
  have h0 := hstep (a (Fin.last j)) (ha (Fin.last j))
  have hP_cm : P rows j c (a (Fin.last j)) := by
    rw [P_iff_exists_PSeq]
    exact ⟨Fin.cons c a, rfl, rfl, h0.1⟩
  have h1mb : rows 1 (a (Fin.last j)) b := by
    refine closed hR (a (Fin.last j)) b (ha (Fin.last j)).le fun γ hγ => ?_
    have hlim := isSuccLimit_of_rowTwo_right hR hcb h2cb
    let z := max (a (Fin.last j)) (Order.succ γ)
    have hzb : z < b := max_lt (ha (Fin.last j)) (hlim.succ_lt hγ)
    exact ⟨z, (Order.lt_succ γ).trans_le (le_max_right _ _), hzb,
      (hstep z hzb).2 (le_max_left _ _)⟩
  exact ⟨⟨a (Fin.last j), hP_cm, ha (Fin.last j), h1mb⟩, h2cb⟩

/-- **In any 3-point `<₂`-chain `c <₂ b <₂ d`, `P rows j c b` holds for every `j : ℕ`.** -/
theorem chain2_P (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h2bd : rows 2 b d) :
    ∀ j : ℕ, P rows j c b
  | 0 => ⟨hcb, h2cb⟩
  | j + 1 => P_chain_upgrade hR hbd h2bd (chain2_P hR hcb hbd h2cb h2bd j)

/-- **Generalized Alternating-Chain `Σ₂`-Reflection Lemma:**
Given `P rows (j + 1) c d` and `u < c`, there exist `α, β < c` with `u < α`, `P rows j α β`,
and `rows 1 β c`. -/
theorem P_alt_reflect (hR : presents (· ≤ 2) false rows) {j : ℕ} {c d u : Ord}
    (hP : P rows (j + 1) c d) (hu : u < c) :
    ∃ α β, u < α ∧ α < β ∧ β < c ∧ P rows j α β ∧ rows 1 β c := by
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  obtain ⟨⟨b, hPb, hbd, h1bd⟩, h2cd⟩ := hP
  have hcb : c < b := P.lt hPb
  obtain ⟨f, hf0, hflast, hfseq⟩ := (P_iff_exists_PSeq j c b).1 hPb
  -- Existential block of size `j + 2`: `a i` represents `f i` (for `i : Fin (j + 2)`).
  -- Universal variable `0` is `z`; parameter `j + 3` is `u`.
  let var : Fin (j + 2) → ℕ := fun i => i.val + 1
  let mat : Matrix :=
    .conj (.neg (.le 1 (j + 3)))
      (.conj (pseqMat j var)
        (.neg (.conj (.le (j + 2) 0) (.neg (.row 1 (j + 2) 0)))))
  have hvar : ∀ i : Fin (j + 2), var i < ([j + 2, 1].sum + 1) := by
    intro i; simp [var]
  have hscope : mat.inScope ([j + 2, 1].sum + 1) := by
    refine ⟨⟨by simp, by simp⟩, pseqMat_inScope hvar,
      ⟨⟨by simp, by simp⟩, by simp, by simp⟩⟩
  let v : ℕ → Ord := fun _ => u
  have hv : ∀ i < 1, v i < c := fun _ _ => hu
  have hsat_d : sigma rows (· ≤ 2) false d mat [j + 2, 1] v := by
    simp only [sigma]
    refine ⟨f, ?_, ?_⟩
    · intro i
      exact (hfseq.monotone (Fin.le_last i)).trans_eq hflast |>.trans_lt hbd
    · rintro ⟨w, hw, hnot⟩
      apply hnot
      let env : ℕ → Ord := fun i =>
        if h : i < 1 then w ⟨i, h⟩
        else if h' : i - 1 < j + 2 then f ⟨i - 1, h'⟩ else v (i - 1 - (j + 2))
      have hmap : (fun i : Fin (j + 2) => env (var i)) = f := by
        funext i
        simp [env, var, i.isLt]
      have h1_env : env 1 = c := by simp [env, hf0]
      have hu_env : env (j + 3) = u := by
        simp [env, v]
      have hlast_env : env (j + 2) = b := by
        simp [env, ← hflast, Fin.last]
      have hz_env : env 0 = w 0 := by simp [env]
      change mat.eval rows (· ≤ 2) false env
      simp only [mat, Matrix.eval, pseqMat_eval, hmap, h1_env, hu_env, hlast_env, hz_env,
        not_and, not_le]
      exact ⟨hu, hfseq, fun hbw hbad => hbad (by decide) (rowOne_between hR (by decide) hbw (hw 0).le h1bd)⟩
  have hsat_c : sigma rows (· ≤ 2) false c mat [j + 2, 1] v :=
    (((hR.2 2 (by decide) h2 c d).mp h2cd).2 [j + 2, 1] (by simp) 1 mat hscope v hv).mpr hsat_d
  simp only [sigma] at hsat_c
  obtain ⟨a, ha, hall⟩ := hsat_c
  have hstep : ∀ z < c, u < a 0 ∧ PSeq rows j a ∧
      (a (Fin.last (j + 1)) ≤ z → rows 1 (a (Fin.last (j + 1))) z) := by
    intro z hz
    by_contra hbad
    apply hall
    refine ⟨fun _ => z, fun _ => hz, ?_⟩
    let env : ℕ → Ord := fun i =>
      if h : i < 1 then (fun _ : Fin 1 => z) ⟨i, h⟩
      else if h' : i - 1 < j + 2 then a ⟨i - 1, h'⟩ else v (i - 1 - (j + 2))
    have hmap : (fun i : Fin (j + 2) => env (var i)) = a := by
      funext i
      simp [env, var, i.isLt]
    have h1_env : env 1 = a 0 := by simp [env]
    have hu_env : env (j + 3) = u := by
      simp [env, v]
    have hlast_env : env (j + 2) = a (Fin.last (j + 1)) := by
      simp [env, Fin.last]
    have hz_env : env 0 = z := by simp [env]
    change ¬ mat.eval rows (· ≤ 2) false env
    simpa [mat, Matrix.eval, pseqMat_eval, hmap, h1_env, hu_env, hlast_env, hz_env] using hbad
  have h0 := hstep (a (Fin.last (j + 1))) (ha (Fin.last (j + 1)))
  have hP_ab : P rows j (a 0) (a (Fin.last (j + 1))) := by
    rw [P_iff_exists_PSeq]; exact ⟨a, rfl, rfl, h0.2.1⟩
  have h1βc : rows 1 (a (Fin.last (j + 1))) c := by
    refine closed hR (a (Fin.last (j + 1))) c (ha (Fin.last (j + 1))).le fun γ hγ => ?_
    have hlim := isSuccLimit_of_rowTwo_left hR (hcb.trans hbd) h2cd
    let z := max (a (Fin.last (j + 1))) (Order.succ γ)
    have hzc : z < c := max_lt (ha (Fin.last (j + 1))) (hlim.succ_lt hγ)
    exact ⟨z, (Order.lt_succ γ).trans_le (le_max_right _ _), hzc,
      (hstep z hzc).2.2 (le_max_left _ _)⟩
  exact ⟨a 0, a (Fin.last (j + 1)), h0.1, P.lt hP_ab, ha (Fin.last (j + 1)), hP_ab, h1βc⟩

/-- Reflecting `P rows j c γ` below `γ` above any `u < γ` using `γ <₁ d`. -/
theorem P_below_of_rowOne (hR : presents (· ≤ 2) false rows) {j : ℕ} {c γ d u : Ord}
    (hP : P rows j c γ) (hγd : γ < d) (h1γd : rows 1 γ d) (hu : u < γ) :
    ∃ b' < γ, u < b' ∧ P rows j c b' := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  have hcγ : c < γ := P.lt hP
  obtain ⟨f, hf0, hflast, hfseq⟩ := (P_iff_exists_PSeq j c γ).1 hP
  -- Existential block of size `j + 1`: `a i` represents `f i.succ` (`0..j`).
  -- Parameters: `j + 1` is `c`, `j + 2` is `u`.
  let var : Fin (j + 2) → ℕ := fun i => if i.val = 0 then j + 1 else i.val - 1
  let mat : Matrix :=
    .neg (.conj (.neg (.le j (j + 2))) (pseqMat j var))
  have hvar : ∀ i : Fin (j + 2), var i < ([j + 1].sum + 2) := by
    intro i; simp [var]; split_ifs <;> omega
  have hscope : mat.inScope ([j + 1].sum + 2) := by
    exact ⟨⟨by simp; omega, by simp⟩, pseqMat_inScope hvar⟩
  let v : ℕ → Ord := fun i => if i = 0 then c else u
  have hv : ∀ i < 2, v i < γ := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simpa [v]
  have hsat_d : sigma rows (· ≤ 2) false d mat [j + 1] v := by
    simp only [sigma]
    refine ⟨fun i : Fin (j + 1) => f i.succ, ?_, ?_⟩
    · intro i
      exact (hfseq.monotone (Fin.le_last i.succ)).trans_eq hflast |>.trans_lt hγd
    · let env : ℕ → Ord := fun i =>
        if h : i < j + 1 then f (Fin.succ ⟨i, h⟩) else v (i - (j + 1))
      have hmap : (fun i : Fin (j + 2) => env (var i)) = f := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [env, var, v, hf0]
        · intro k
          have hk : k.val ≤ j := Nat.lt_succ_iff.mp k.isLt
          simp [env, var, hk]; rfl
      have hj_env : env j = γ := by
        simp [env, ← hflast, Fin.last]
      have hu_env : env (j + 2) = u := by
        simp [env, v]
      change ¬ mat.eval rows (· ≤ 2) false env
      simp [mat, Matrix.eval, pseqMat_eval, hmap, hj_env, hu_env, not_le.mpr hu, hfseq]
  have hsat_γ : sigma rows (· ≤ 2) false γ mat [j + 1] v :=
    (((hR.2 1 Nat.one_pos h1 γ d).mp h1γd).2 [j + 1] (by simp) 2 mat hscope v hv).mpr hsat_d
  simp only [sigma] at hsat_γ
  obtain ⟨a, ha, heval⟩ := hsat_γ
  let env : ℕ → Ord := fun i => if h : i < j + 1 then a ⟨i, h⟩ else v (i - (j + 1))
  have hmap : (fun i : Fin (j + 2) => env (var i)) = Fin.cons c a := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [env, var, v]
    · intro k
      have hk : k.val ≤ j := Nat.lt_succ_iff.mp k.isLt
      simp [env, var, hk]
  have hj_env : env j = a (Fin.last j) := by
    simp [env, Fin.last]
  have hu_env : env (j + 2) = u := by
    simp [env, v]
  change ¬ mat.eval rows (· ≤ 2) false env at heval
  simp only [mat, Matrix.eval, pseqMat_eval, hmap, hj_env, hu_env, not_not, not_le] at heval
  refine ⟨a (Fin.last j), ha (Fin.last j), heval.1, ?_⟩
  rw [P_iff_exists_PSeq]
  exact ⟨Fin.cons c a, rfl, rfl, heval.2⟩

/-! ### 3. `TTm`, `PatSucc`, `PatLim`, `Cov`, `PatBase`, `Pat`, and `Ex` preservation -/

/-- Ordinal terms below `φ(ω, 0, 0) = V (ω^·) [ω, 0] 0`:
- `nil`: `0`
- `zeroNode b r`: `ω ^ val b + val r`
- `baseNode j t k b r`: `tveb j (lvlOrd j t k) (val b) + val r` -/
inductive TTm where
  | nil : TTm
  | zeroNode (b r : TTm) : TTm
  | baseNode (j : ℕ) (t : TTm) (k : ℕ) (b r : TTm) : TTm

/-- Ordinal value of a `TTm` term. -/
noncomputable def val : TTm → Ord
  | .nil => 0
  | .zeroNode b r => (ω : Ord) ^ val b + val r
  | .baseNode j t k b r =>
      let lvl := match j with
        | 0 => ((1 : Ord) + ω * val t) + (k : Ord)
        | _ + 1 => ω * val t + (k : Ord)
      tveb j lvl (val b) + val r

/-- Veblen level for `baseNode j t k`. -/
noncomputable def lvlOrd (j : ℕ) (t : TTm) (k : ℕ) : Ord :=
  match j with
  | 0 => ((1 : Ord) + ω * val t) + (k : Ord)
  | _ + 1 => ω * val t + (k : Ord)

theorem val_baseNode (j : ℕ) (t : TTm) (k : ℕ) (b r : TTm) :
    val (.baseNode j t k b r) = tveb j (lvlOrd j t k) (val b) + val r := by
  cases j <;> rfl

theorem lvlOrd_succ (j : ℕ) (t : TTm) (k : ℕ) :
    lvlOrd j t (k + 1) = lvlOrd j t k + 1 := by
  cases j <;> simp [lvlOrd, Nat.cast_succ, add_assoc]

theorem lvlOrd_pos_or_j_pos (j : ℕ) (t : TTm) (k : ℕ) :
    0 < j ∨ (0 : Ord) < lvlOrd j t k := by
  cases j with
  | zero => right; exact lt_of_lt_of_le (zero_lt_one.trans_le le_self_add) le_self_add
  | succ j' => left; exact Nat.succ_pos j'

theorem omega0_opow_tveb_lvl (j : ℕ) (t : TTm) (k : ℕ) (β : Ord) :
    (ω : Ord) ^ tveb j (lvlOrd j t k) β = tveb j (lvlOrd j t k) β :=
  omega0_opow_tveb j (lvlOrd_pos_or_j_pos j t k) β

theorem add_one_lt_tveb_lvl {j : ℕ} {t : TTm} {k : ℕ} {β γ : Ord} (h : β < γ) :
    tveb j (lvlOrd j t k) β + 1 < tveb j (lvlOrd j t k) γ := by
  have hlt : tveb j (lvlOrd j t k) β < tveb j (lvlOrd j t k) γ :=
    (isNormal_veblenWith (sec_normal j) _).strictMono h
  exact (isSuccLimit_of_opow_eq (omega0_opow_tveb_lvl j t k γ)).add_one_lt hlt

theorem val_pos_of_ne_nil : ∀ {t : TTm}, t ≠ .nil → (0 : Ord) < val t
  | .nil, h => (h rfl).elim
  | .zeroNode b _, _ => (opow_pos (val b) omega0_pos).trans_le le_self_add
  | .baseNode j t k b _, _ => by
    rw [val_baseNode]
    exact (tveb_pos j _ _).trans_le le_self_add

theorem lvlOrd_zero_of_ne_nil (j : ℕ) {t : TTm} (ht : t ≠ .nil) :
    lvlOrd j t 0 = ω * val t := by
  cases j with
  | zero =>
    simp only [lvlOrd, Nat.cast_zero, add_zero]
    exact one_add_omega0_mul_of_pos (val_pos_of_ne_nil ht)
  | succ j' =>
    simp [lvlOrd]

/-- Iterate `<₂`-extensions `k` times above a base relation `Q` on `(c, b)`. -/
def PatSucc (rows : Rows) (Q : Ord → Ord → Prop) : ℕ → Ord → Ord → Prop
  | 0, c, d => Q c d
  | k + 1, c, d => (∃ b, PatSucc rows Q k c b ∧ b < d) ∧ rows 2 c d

/-- Base `R₂`-pattern for `j` and limit-term `t`:
- `t = .nil`: `P rows j c d`
- `t ≠ .nil`: `∃ γ, P rows j c γ ∧ Cov_t γ d ∧ rows 1 γ d`. -/
def PatLim (rows : Rows) (j : ℕ) (t : TTm) (Cov_t : Ord → Ord → Prop) (c d : Ord) : Prop :=
  match t with
  | .nil => P rows j c d
  | _ => ∃ γ, P rows j c γ ∧ (Cov_t γ d ∧ rows 1 γ d)

/-- Covering relation `Cov rows t u y` by plain structural recursion on `TTm`. -/
def Cov (rows : Rows) : TTm → Ord → Ord → Prop
  | .nil, u, y => u ≤ y
  | .zeroNode b r, u, y =>
      ∃ z₁, (∃ x, u < x ∧ (Cov rows b x z₁ ∧ rows 1 x z₁)) ∧ Cov rows r z₁ y
  | .baseNode j t k b r, u, y =>
      ∃ e, (∃ c, u < c ∧
        (∃ d, PatSucc rows (PatLim rows j t (Cov rows t)) k c d ∧ Cov rows b d e) ∧
        rows 1 c e) ∧ Cov rows r e y

/-- Unified base `R₂`-pattern for `j`, term `t`, and finite successor `k`. -/
abbrev PatBase (rows : Rows) (j : ℕ) (t : TTm) (k : ℕ) (c d : Ord) : Prop :=
  PatSucc rows (PatLim rows j t (Cov rows t)) k c d

/-- Full pattern for `baseNode j t k b` at `(c, e)`. -/
def Pat (rows : Rows) (j : ℕ) (t : TTm) (k : ℕ) (b : TTm) (c e : Ord) : Prop :=
  (∃ d, PatBase rows j t k c d ∧ Cov rows b d e) ∧ rows 1 c e

theorem PatSucc.lt {Q : Ord → Ord → Prop} (hQ : ∀ {c d}, Q c d → c < d) :
    ∀ {k : ℕ} {c d : Ord}, PatSucc rows Q k c d → c < d
  | 0, _, _, h => hQ h
  | _ + 1, _, _, ⟨⟨_, hb, hbd⟩, _⟩ => (PatSucc.lt hQ hb).trans hbd

theorem PatSucc.rowOne (hR : presents (· ≤ 2) false rows) {Q : Ord → Ord → Prop}
    (hQ : ∀ {c d}, Q c d → rows 1 c d) :
    ∀ {k : ℕ} {c d : Ord}, PatSucc rows Q k c d → rows 1 c d
  | 0, _, _, h => hQ h
  | _ + 1, _, _, ⟨_, h2⟩ => rowOne_of_rowTwo hR h2

theorem PatSucc.ex {Q : Ord → Ord → Prop} (hQ : Ex rows Q) (hQle : ∀ {c d}, Q c d → c ≤ d) :
    ∀ k : ℕ, Ex rows (PatSucc rows Q k)
  | 0 => hQ
  | k + 1 =>
      ((PatSucc.ex hQ hQle k).comp Ex.lt (fun _ _ h => h.le)).guard (k := 2) (by decide)

theorem Cov.le_and_lt :
    ∀ (t : TTm) {u y : Ord}, Cov rows t u y → u ≤ y ∧ (t ≠ .nil → u < y) := by
  intro t
  induction t with
  | nil => intro u y h; exact ⟨h, fun hne => (hne rfl).elim⟩
  | zeroNode b r ihb ihr =>
    rintro u y ⟨z₁, ⟨x, hux, hCb, _⟩, hCr⟩
    have hlt : u < y := hux.trans_le ((ihb hCb).1.trans (ihr hCr).1)
    exact ⟨hlt.le, fun _ => hlt⟩
  | baseNode j t k b r iht ihb ihr =>
    rintro u y ⟨e, ⟨c, huc, ⟨d, hd, hCb⟩, _⟩, hCr⟩
    have hlim_lt : ∀ {x z}, PatLim rows j t (Cov rows t) x z → x < z := by
      cases t with
      | nil => intro x z h; exact P.lt h
      | zeroNode _ _ =>
        rintro x z ⟨γ, hP, hCt, _⟩
        exact (P.lt hP).trans ((iht hCt).2 (by simp))
      | baseNode _ _ _ _ _ =>
        rintro x z ⟨γ, hP, hCt, _⟩
        exact (P.lt hP).trans ((iht hCt).2 (by simp))
    have hcd : c < d := PatSucc.lt hlim_lt hd
    have hlt : u < y := huc.trans (hcd.trans_le ((ihb hCb).1.trans (ihr hCr).1))
    exact ⟨hlt.le, fun _ => hlt⟩

theorem Cov.le {t : TTm} {u y : Ord} (h : Cov rows t u y) : u ≤ y :=
  (Cov.le_and_lt t h).1

theorem Cov.lt_of_ne_nil {t : TTm} (ht : t ≠ .nil) {u y : Ord} (h : Cov rows t u y) : u < y :=
  (Cov.le_and_lt t h).2 ht

theorem PatLim.lt {j : ℕ} {t : TTm} {c d : Ord} (h : PatLim rows j t (Cov rows t) c d) : c < d := by
  cases t with
  | nil => exact P.lt h
  | zeroNode _ _ =>
    obtain ⟨γ, hP, hCt, _⟩ := h
    exact (P.lt hP).trans (Cov.lt_of_ne_nil (by simp) hCt)
  | baseNode _ _ _ _ _ =>
    obtain ⟨γ, hP, hCt, _⟩ := h
    exact (P.lt hP).trans (Cov.lt_of_ne_nil (by simp) hCt)

theorem PatLim.rowOne (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {c d : Ord}
    (h : PatLim rows j t (Cov rows t) c d) : rows 1 c d := by
  cases t with
  | nil => exact P.rowOne hR h
  | zeroNode _ _ =>
    obtain ⟨γ, hP, _, h1γd⟩ := h
    exact (laws hR).trans (P.rowOne hR hP) h1γd
  | baseNode _ _ _ _ _ =>
    obtain ⟨γ, hP, _, h1γd⟩ := h
    exact (laws hR).trans (P.rowOne hR hP) h1γd

theorem PatLim.source_pos (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {c d : Ord}
    (h : PatLim rows j t (Cov rows t) c d) : (0 : Ord) < c := by
  cases t with
  | nil => exact (isSuccLimit_of_rowTwo_left hR (P.lt h) (P.rowTwo h)).pos
  | zeroNode _ _ =>
    obtain ⟨γ, hP, _, _⟩ := h
    exact (isSuccLimit_of_rowTwo_left hR (P.lt hP) (P.rowTwo hP)).pos
  | baseNode _ _ _ _ _ =>
    obtain ⟨γ, hP, _, _⟩ := h
    exact (isSuccLimit_of_rowTwo_left hR (P.lt hP) (P.rowTwo hP)).pos

theorem PatBase.lt {j : ℕ} {t : TTm} {k : ℕ} {c d : Ord} (h : PatBase rows j t k c d) : c < d :=
  PatSucc.lt (fun h' => PatLim.lt h') h

theorem PatBase.rowOne (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {k : ℕ} {c d : Ord}
    (h : PatBase rows j t k c d) : rows 1 c d :=
  PatSucc.rowOne hR (fun h' => PatLim.rowOne hR h') h

theorem PatBase.source_pos (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {k : ℕ} {c d : Ord}
    (h : PatBase rows j t k c d) : (0 : Ord) < c := by
  induction k generalizing d with
  | zero => exact PatLim.source_pos hR h
  | succ k' ih =>
    obtain ⟨⟨b, hb, _⟩, _⟩ := h
    exact ih hb

theorem PatLim.ex_of_ex {j : ℕ} {t : TTm} (hC : Ex rows (Cov rows t)) :
    Ex rows (PatLim rows j t (Cov rows t)) := by
  cases t with
  | nil => exact P.ex j
  | zeroNode _ _ =>
    exact (P.ex j).comp (hC.guard (k := 1) (by decide)) (fun _ _ h => h.1.le)
  | baseNode _ _ _ _ _ =>
    exact (P.ex j).comp (hC.guard (k := 1) (by decide)) (fun _ _ h => h.1.le)

theorem Cov.ex : ∀ t : TTm, Ex rows (Cov rows t)
  | .nil => Ex.le
  | .zeroNode b r =>
      (Ex.lt.comp ((Cov.ex b).guard (k := 1) (by decide)) (fun _ _ h => h.1.le)).comp
        (Cov.ex r) (fun _ _ h => h.le)
  | .baseNode j t k b r =>
      let hPB : Ex rows (PatBase rows j t k) :=
        PatSucc.ex (PatLim.ex_of_ex (Cov.ex t)) (fun h => (PatLim.lt h).le) k
      (Ex.lt.comp
        ((hPB.comp (Cov.ex b) (fun _ _ h => h.le)).guard (k := 1) (by decide))
        (fun _ _ h => (PatBase.lt h.1.choose_spec.1).le.trans h.1.choose_spec.2.le)).comp
        (Cov.ex r) (fun _ _ h => h.le)

theorem Pat.ex (j : ℕ) (t : TTm) (k : ℕ) (b : TTm) : Ex rows (Pat rows j t k b) :=
  ((PatSucc.ex (PatLim.ex_of_ex (Cov.ex t)) (fun h => (PatLim.lt h).le) k).comp
    (Cov.ex b) (fun _ _ h => h.le)).guard (k := 1) (by decide)

/-! ### 4. Reflection, iteration, and `PatBase` helpers -/

theorem Cov.mono {t : TTm} {u₁ u₂ y : Ord} (hle : u₁ ≤ u₂) (h : Cov rows t u₂ y) :
    Cov rows t u₁ y := by
  cases t with
  | nil => exact hle.trans h
  | zeroNode b r =>
    obtain ⟨z₁, ⟨x, hux, hCb, h1⟩, hCr⟩ := h
    exact ⟨z₁, ⟨x, lt_of_le_of_lt hle hux, hCb, h1⟩, hCr⟩
  | baseNode j t k b r =>
    obtain ⟨e, ⟨c, huc, ⟨d, hd, hCb⟩, h1⟩, hCr⟩ := h
    exact ⟨e, ⟨c, lt_of_le_of_lt hle huc, ⟨d, hd, hCb⟩, h1⟩, hCr⟩

theorem Cov.trans_nil {t : TTm} {u y y' : Ord} (h : Cov rows t u y) (hy : y ≤ y') :
    Cov rows t u y' := by
  induction t generalizing u y y' with
  | nil => exact h.trans hy
  | zeroNode b r _ ihr =>
    obtain ⟨z₁, h1, hCr⟩ := h
    exact ⟨z₁, h1, ihr hCr hy⟩
  | baseNode j t k b r _ _ ihr =>
    obtain ⟨e, h1, hCr⟩ := h
    exact ⟨e, h1, ihr hCr hy⟩

/-- Appending a `TTm` tail `r` to a `TTm` term `t`. -/
def appTm : TTm → TTm → TTm
  | .nil, r => r
  | .zeroNode b t', r => .zeroNode b (appTm t' r)
  | .baseNode j t₀ k b t', r => .baseNode j t₀ k b (appTm t' r)

theorem val_appTm : ∀ (t r : TTm), val (appTm t r) = val t + val r
  | .nil, r => by simp [appTm, val]
  | .zeroNode b t', r => by simp [appTm, val, val_appTm t' r, add_assoc]
  | .baseNode j t₀ k b t', r => by
    simp only [appTm, val_baseNode, val_appTm t' r, add_assoc]

theorem Cov.app {t r : TTm} {u y z : Ord} (ht : Cov rows t u y) (hr : Cov rows r y z) :
    Cov rows (appTm t r) u z := by
  induction t generalizing u y with
  | nil => exact Cov.mono ht hr
  | zeroNode b t' _ iht' =>
    obtain ⟨z₁, h1, hCt'⟩ := ht
    exact ⟨z₁, h1, iht' hCt' hr⟩
  | baseNode j t₀ k b t' _ _ iht' =>
    obtain ⟨e, h1, hCt'⟩ := ht
    exact ⟨e, h1, iht' hCt' hr⟩

/-- Reflecting a `Pat` witness below `c` using `rows 1 c e`. -/
theorem pat_reflect (hR : presents (· ≤ 2) false rows) {j : ℕ} {t b : TTm} {k : ℕ} {c e e' : Ord}
    (h1ce : rows 1 c e) (he'e : e' < e) (hP : Pat rows j t k b c e') :
    ∀ u < c, ∃ z < c, Cov rows (.baseNode j t k b .nil) u z := by
  intro u hu
  have hEx : Ex rows (fun a z => ∃ x, a < x ∧ Pat rows j t k b x z) :=
    Ex.lt.comp (Pat.ex j t k b)
      (fun _ _ h => (PatBase.lt h.1.choose_spec.1).le.trans h.1.choose_spec.2.le)
  obtain ⟨z, hzc, x, hux, hPx⟩ := hEx.reflect hR h1ce hu ⟨e', he'e, c, hu, hP⟩
  exact ⟨z, hzc, z, ⟨x, hux, hPx.1, hPx.2⟩, le_rfl⟩

/-- Adding `+ 1` (`zeroNode .nil .nil`) to any `Cov`-cofinal term below a limit ordinal `y`. -/
theorem cov_add_one_cofinal (hR : presents (· ≤ 2) false rows) {s : TTm} {y : Ord}
    (hy : IsSuccLimit y) (hC : ∀ u < y, ∃ z < y, Cov rows s u z) :
    ∀ u < y, ∃ z < y, Cov rows (appTm s (.zeroNode .nil .nil)) u z := by
  intro u hu
  obtain ⟨e, hey, hCs⟩ := hC u hu
  have hsucc : Order.succ e < y := hy.succ_lt hey
  refine ⟨Order.succ e, hsucc, hCs.app ?_⟩
  exact ⟨Order.succ e, ⟨Order.succ e, Order.lt_succ e, le_rfl, (laws hR).refl _⟩, le_rfl⟩

/-- Reflecting `Cov rows s c z` below `c` via `rows 1 c d` (for `zeroNode`). -/
theorem wrap_reflect (hR : presents (· ≤ 2) false rows) {s : TTm} {c d z : Ord}
    (h1cd : rows 1 c d) (hzd : z < d) (hCs : Cov rows s c z) :
    ∀ u < c, ∃ z' < c, ∃ x', u < x' ∧ Cov rows s x' z' ∧ rows 1 x' z' := by
  intro u hu
  have hcz1 : rows 1 c z := rowOne_between hR (by decide) hCs.le hzd.le h1cd
  have hEx : Ex rows (fun a z => ∃ x, a < x ∧ Cov rows s x z ∧ rows 1 x z) :=
    Ex.lt.comp ((Cov.ex s).guard (k := 1) (by decide)) (fun _ _ h => h.1.le)
  obtain ⟨z', hz'c, x', hux', hCx, hx'1⟩ := hEx.reflect hR h1cd hu ⟨z, hzd, c, hu, hCs, hcz1⟩
  exact ⟨z', hz'c, x', hux', hCx, hx'1⟩

theorem wrap_reflect_at (hR : presents (· ≤ 2) false rows) {s : TTm} {r c d z : Ord}
    (h1rd : rows 1 r d) (hrc : r ≤ c) (hzd : z < d) (hCs : Cov rows s c z)
    (h1cz : rows 1 c z) :
    ∀ u < r, ∃ z' < r, ∃ x', u < x' ∧ Cov rows s x' z' ∧ rows 1 x' z' := by
  intro u hu
  have hEx : Ex rows (fun a z => ∃ x, a < x ∧ Cov rows s x z ∧ rows 1 x z) :=
    Ex.lt.comp ((Cov.ex s).guard (k := 1) (by decide)) (fun _ _ h => h.1.le)
  obtain ⟨z', hz'r, x', hux', hCx, hx'1⟩ :=
    hEx.reflect hR h1rd hu ⟨z, hzd, c, hu.trans_le hrc, hCs, h1cz⟩
  exact ⟨z', hz'r, x', hux', hCx, hx'1⟩

/-- Iterating `baseNode j t k · .nil` `m` times over a seed `s`. -/
def iterBase (j : ℕ) (t : TTm) (k : ℕ) : ℕ → TTm → TTm
  | 0, s => s
  | m + 1, s => .baseNode j t k (iterBase j t k m s) .nil

theorem val_iterBase (j : ℕ) (t : TTm) (k : ℕ) (s : TTm) :
    ∀ m : ℕ, val (iterBase j t k m s) = (tveb j (lvlOrd j t k))^[m] (val s)
  | 0 => rfl
  | m + 1 => by
    rw [iterBase, val_baseNode, val, add_zero, Function.iterate_succ_apply',
      val_iterBase j t k s m]

/-- Iterating `baseNode j t k` cofinally below `c` and `d`, given `PatBase j t k c b₀`, `b₀ < d`,
and `rows 2 c d`. -/
theorem iterBase_cofinal (hR : presents (· ≤ 2) false rows) {j : ℕ} {t s : TTm} {k : ℕ}
    {c b₀ d : Ord} (hb₀ : PatBase rows j t k c b₀) (hb₀d : b₀ < d) (h2cd : rows 2 c d)
    (hs_c : ∀ u < c, ∃ z < c, Cov rows s u z)
    (hs_d : ∀ u < d, ∃ z < d, Cov rows s u z) :
    ∀ m : ℕ,
      (∀ u < c, ∃ z < c, Cov rows (iterBase j t k m s) u z) ∧
      (∀ u < d, ∃ z < d, Cov rows (iterBase j t k m s) u z)
  | 0 => ⟨hs_c, hs_d⟩
  | m + 1 => by
    obtain ⟨ihc, ihd⟩ := iterBase_cofinal hR hb₀ hb₀d h2cd hs_c hs_d m
    have hcd : c < d := (PatBase.lt hb₀).trans hb₀d
    have h1cd : rows 1 c d := rowOne_of_rowTwo hR h2cd
    obtain ⟨e, hed, hCe⟩ := ihd b₀ hb₀d
    have h1ce : rows 1 c e := rowOne_between hR (by decide) ((PatBase.lt hb₀).le.trans hCe.le) hed.le h1cd
    have hP : Pat rows j t k (iterBase j t k m s) c e := ⟨⟨b₀, hb₀, hCe⟩, h1ce⟩
    have hc_cof : ∀ u < c, ∃ z < c, Cov rows (iterBase j t k (m + 1) s) u z :=
      pat_reflect hR h1cd hed hP
    have hd_cof : ∀ u < d, ∃ z < d, Cov rows (iterBase j t k (m + 1) s) u z :=
      (Cov.ex _).lift hR h2cd hc_cof
    exact ⟨hc_cof, hd_cof⟩

/-- One diagonal step at index `j'`: maps `t` to a term of value `≥ tveb j' (val t) 0`. -/
def stepDiag (j' : ℕ) (t : TTm) : TTm :=
  match t with
  | .nil => match j' with
    | 0 => .zeroNode .nil .nil
    | _ + 1 => .baseNode j' .nil 0 .nil .nil
  | _ => .baseNode j' t 0 .nil .nil

/-- Iterating `stepDiag j'` `m` times from a seed `s`. -/
def iterDiag (j' : ℕ) : ℕ → TTm → TTm
  | 0, s => s
  | m + 1, s => stepDiag j' (iterDiag j' m s)

theorem tveb_le_val_stepDiag (j' : ℕ) (t : TTm) :
    tveb j' (val t) 0 ≤ val (stepDiag j' t) := by
  cases t with
  | nil =>
    cases j' with
    | zero =>
      simp [stepDiag, val, tveb_zero_eq_veblen]
    | succ j'' =>
      simp [stepDiag, val_baseNode, val, lvlOrd]
  | zeroNode b r =>
    have ht : (TTm.zeroNode b r) ≠ .nil := by simp
    simp only [stepDiag, val_baseNode, val, add_zero, lvlOrd_zero_of_ne_nil j' ht]
    have hle : val (.zeroNode b r) ≤ ω * val (.zeroNode b r) :=
      Ordinal.le_mul_right _ omega0_pos
    exact (isNormal_veblenWith_zero (sec_normal j') (sec_pos j')).monotone hle
  | baseNode j₀ t₀ k₀ b₀ r₀ =>
    have ht : (TTm.baseNode j₀ t₀ k₀ b₀ r₀) ≠ .nil := by simp
    simp only [stepDiag, val_baseNode, val, add_zero, lvlOrd_zero_of_ne_nil j' ht]
    have hle : val (.baseNode j₀ t₀ k₀ b₀ r₀) ≤ ω * val (.baseNode j₀ t₀ k₀ b₀ r₀) :=
      Ordinal.le_mul_right _ omega0_pos
    exact (isNormal_veblenWith_zero (sec_normal j') (sec_pos j')).monotone hle

theorem val_stepDiag_lt_of_lt {j' : ℕ} {t : TTm} {x : Ord}
    (hx_opow : (ω : Ord) ^ x = x)
    (hx_fix : tveb j' x 0 = x)
    (ht : val t < x) : val (stepDiag j' t) < x := by
  have hf : IsNormal (fun α => tveb j' α 0) :=
    isNormal_veblenWith_zero (sec_normal j') (sec_pos j')
  have hxpos : (0 : Ord) < x := (isSuccLimit_of_opow_eq hx_opow).bot_lt
  cases t with
  | nil =>
    cases j' with
    | zero =>
      have h0 : val (stepDiag 0 .nil) = tveb 0 0 0 := by
        simp [stepDiag, val, tveb_zero_eq_veblen]
      rw [h0, ← hx_fix]; exact hf.strictMono hxpos
    | succ j'' =>
      have h0 : val (stepDiag (j'' + 1) .nil) = tveb (j'' + 1) 0 0 := by
        simp [stepDiag, val_baseNode, val, lvlOrd]
      rw [h0, ← hx_fix]; exact hf.strictMono hxpos
  | zeroNode b r =>
    have hne : (TTm.zeroNode b r) ≠ .nil := by simp
    simp only [stepDiag, val_baseNode, val, add_zero, lvlOrd_zero_of_ne_nil j' hne]
    rw [← hx_fix]
    exact hf.strictMono (omega0_mul_lt_of_opow_eq hx_opow ht)
  | baseNode j₀ t₀ k₀ b₀ r₀ =>
    have hne : (TTm.baseNode j₀ t₀ k₀ b₀ r₀) ≠ .nil := by simp
    simp only [stepDiag, val_baseNode, val, add_zero, lvlOrd_zero_of_ne_nil j' hne]
    rw [← hx_fix]
    exact hf.strictMono (omega0_mul_lt_of_opow_eq hx_opow ht)

theorem iter_tveb_le_val_iterDiag (j' : ℕ) (s : TTm) :
    ∀ m : ℕ, (fun α => tveb j' α 0)^[m] (val s) ≤ val (iterDiag j' m s)
  | 0 => le_rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterDiag]
    have ih := iter_tveb_le_val_iterDiag j' s m
    have hf : IsNormal (fun α => tveb j' α 0) :=
      isNormal_veblenWith_zero (sec_normal j') (sec_pos j')
    exact (hf.monotone ih).trans (tveb_le_val_stepDiag j' _)

theorem val_iterDiag_lt {j' : ℕ} {s : TTm} {x : Ord}
    (hx_opow : (ω : Ord) ^ x = x) (hx_fix : tveb j' x 0 = x) (hs : val s < x) :
    ∀ m : ℕ, val (iterDiag j' m s) < x
  | 0 => hs
  | m + 1 => val_stepDiag_lt_of_lt hx_opow hx_fix (val_iterDiag_lt hx_opow hx_fix hs m)

/-- Cofinal iteration of `stepDiag j'` below `c` from `P rows (j' + 1) c d`. -/
theorem iterDiag_cofinal (hR : presents (· ≤ 2) false rows) {j' : ℕ} {s : TTm} {c d : Ord}
    (hP : P rows (j' + 1) c d) (hs_c : ∀ u < c, ∃ z < c, Cov rows s u z) :
    ∀ m : ℕ, ∀ u < c, ∃ z < c, Cov rows (iterDiag j' m s) u z
  | 0, u, hu => hs_c u hu
  | m + 1, u, hu => by
    have ih := iterDiag_cofinal hR hP hs_c m
    obtain ⟨α, β, huα, hαβ, hβc, hPαβ, h1βc⟩ := P_alt_reflect hR hP hu
    simp only [iterDiag]
    generalize ht : iterDiag j' m s = t
    cases t with
    | nil =>
      cases j' with
      | zero =>
        simp only [stepDiag]
        refine ⟨β, hβc, β, ⟨α, huα, hPαβ.1.le, P.rowOne hR hPαβ⟩, le_rfl⟩
      | succ j'' =>
        simp only [stepDiag]
        refine ⟨β, hβc, β, ⟨α, huα, ⟨β, hPαβ, le_rfl⟩, P.rowOne hR hPαβ⟩, le_rfl⟩
    | zeroNode b r =>
      obtain ⟨z, hzc, hCz⟩ := ih β hβc
      rw [ht] at hCz
      have h1βz : rows 1 β z := rowOne_between hR (by decide) hCz.le hzc.le h1βc
      have h1αz : rows 1 α z := (laws hR).trans (P.rowOne hR hPαβ) h1βz
      simp only [stepDiag]
      refine ⟨z, hzc, z, ⟨α, huα, ⟨z, ⟨β, hPαβ, hCz, h1βz⟩, le_rfl⟩, h1αz⟩, le_rfl⟩
    | baseNode j₀ t₀ k₀ b₀ r₀ =>
      obtain ⟨z, hzc, hCz⟩ := ih β hβc
      rw [ht] at hCz
      have h1βz : rows 1 β z := rowOne_between hR (by decide) hCz.le hzc.le h1βc
      have h1αz : rows 1 α z := (laws hR).trans (P.rowOne hR hPαβ) h1βz
      simp only [stepDiag]
      refine ⟨z, hzc, z, ⟨α, huα, ⟨z, ⟨β, hPαβ, hCz, h1βz⟩, le_rfl⟩, h1αz⟩, le_rfl⟩

/-- Reflecting `c <₂ γ` below `γ` above any `u < γ` using `γ <₁ d` (special case `j = 0`). -/
theorem exists_rowTwo_between_of_rowOne_above (hR : presents (· ≤ 2) false rows) {c γ d u : Ord}
    (hcγ : c < γ) (hγd : γ < d) (h2cγ : rows 2 c γ) (h1γd : rows 1 γ d) (hu : u < γ) :
    ∃ b' < γ, u < b' ∧ c < b' ∧ rows 2 c b' := by
  obtain ⟨b', hb'γ, hub', hP⟩ := P_below_of_rowOne hR (j := 0) ⟨hcγ, h2cγ⟩ hγd h1γd hu
  exact ⟨b', hb'γ, hub', hP.1, hP.2⟩

/-- Extend any `PatBase rows j t' 0 c b₀` (`b₀ < γ`) by `m` `<₂`-steps strictly below `γ`,
given `P rows j c γ` and `γ <₁ d`. -/
theorem patBase_extend_below (hR : presents (· ≤ 2) false rows) {j : ℕ} {t' : TTm}
    {c γ d b₀ : Ord} (hP : P rows j c γ) (hγd : γ < d) (h1γd : rows 1 γ d)
    (hb₀γ : b₀ < γ) (hP₀ : PatBase rows j t' 0 c b₀) :
    ∀ m : ℕ, ∃ b < γ, PatBase rows j t' m c b
  | 0 => ⟨b₀, hb₀γ, hP₀⟩
  | m + 1 => by
    obtain ⟨b, hbγ, hPb⟩ := patBase_extend_below hR hP hγd h1γd hb₀γ hP₀ m
    obtain ⟨b', hb'γ, hbb', _, h2'⟩ :=
      exists_rowTwo_between_of_rowOne_above hR (P.lt hP) hγd (P.rowTwo hP) h1γd hbγ
    exact ⟨b', hb'γ, ⟨b, hPb, hbb'⟩, h2'⟩

/-- Given `P rows j c γ`, `γ <₁ d`, and `Cov rows t' γ d'` (`d' < d`), build
`PatBase rows j t' m c b` strictly below `γ` for every `m : ℕ`. -/
theorem patBase_below_of_cov (hR : presents (· ≤ 2) false rows) {j : ℕ} {t' : TTm}
    {c γ d d' : Ord} (hP : P rows j c γ) (hγd : γ < d) (h1γd : rows 1 γ d)
    (hd'd : d' < d) (hCt' : Cov rows t' γ d') (m : ℕ) :
    ∃ b < γ, PatBase rows j t' m c b := by
  have hb0 : ∃ b₀ < γ, PatBase rows j t' 0 c b₀ := by
    cases t' with
    | nil =>
      obtain ⟨b₀, hb₀γ, _, hPb₀⟩ := P_below_of_rowOne hR hP hγd h1γd (P.lt hP)
      exact ⟨b₀, hb₀γ, hPb₀⟩
    | zeroNode b₁ r₁ =>
      have h1γd' : rows 1 γ d' := rowOne_between hR (by decide) hCt'.le hd'd.le h1γd
      have hPL : PatLim rows j (.zeroNode b₁ r₁) (Cov rows (.zeroNode b₁ r₁)) c d' :=
        ⟨γ, hP, hCt', h1γd'⟩
      exact (PatLim.ex_of_ex (Cov.ex (.zeroNode b₁ r₁))).reflect hR h1γd (P.lt hP) ⟨d', hd'd, hPL⟩
    | baseNode j₁ t₁ k₁ b₁ r₁ =>
      have h1γd' : rows 1 γ d' := rowOne_between hR (by decide) hCt'.le hd'd.le h1γd
      have hPL : PatLim rows j (.baseNode j₁ t₁ k₁ b₁ r₁)
          (Cov rows (.baseNode j₁ t₁ k₁ b₁ r₁)) c d' := ⟨γ, hP, hCt', h1γd'⟩
      exact (PatLim.ex_of_ex (Cov.ex (.baseNode j₁ t₁ k₁ b₁ r₁))).reflect hR h1γd (P.lt hP)
        ⟨d', hd'd, hPL⟩
  obtain ⟨b₀, hb₀γ, hP₀⟩ := hb0
  exact patBase_extend_below hR hP hγd h1γd hb₀γ hP₀ m

/-! ### 5. Unified Domination Lemma (`dom`) by plain structural induction on `TTm` -/

/-- Helper: repeating `zeroNode b` `n` times (value `ω ^ val b * n`). -/
def mulNatTm (b : TTm) : ℕ → TTm
  | 0 => .nil
  | n + 1 => .zeroNode b (mulNatTm b n)

theorem val_mulNatTm (b : TTm) : ∀ n : ℕ, val (mulNatTm b n) = (ω : Ord) ^ val b * (n : Ord)
  | 0 => by simp [mulNatTm, val]
  | n + 1 => by
    rw [mulNatTm, val, val_mulNatTm b n]
    calc (ω : Ord) ^ val b + (ω : Ord) ^ val b * (n : Ord)
        = (ω : Ord) ^ val b * (1 + (n : Ord)) := by rw [mul_add, mul_one]
      _ = (ω : Ord) ^ val b * ((n + 1 : ℕ) : Ord) := by
          congr 1; norm_cast; rw [Nat.add_comm]

/-- Helper: repeating `zeroNode b` cofinally below `y` given `zeroNode b .nil` cofinal below `y`. -/
theorem mulNatTm_cofinal {b : TTm} {y : Ord}
    (hC : ∀ u < y, ∃ z < y, Cov rows (.zeroNode b .nil) u z) :
    ∀ n : ℕ, ∀ u < y, ∃ z < y, Cov rows (mulNatTm b n) u z
  | 0, u, hu => ⟨u, hu, le_rfl⟩
  | n + 1, u, hu => by
    obtain ⟨z₁, hz₁y, hC1⟩ := hC u hu
    obtain ⟨z₂, hz₂y, hCn⟩ := mulNatTm_cofinal hC n z₁ hz₁y
    obtain ⟨w, h1, hwz₁⟩ := hC1
    exact ⟨z₂, hz₂y, w, h1, Cov.mono hwz₁ hCn⟩

/-- Helper for `zeroNode b r`: domination below `(ω : Ord) ^ val b`. -/
theorem dom_zeroNode (hR : presents (· ≤ 2) false rows) {b r : TTm} {u x z₁ y : Ord}
    (hux : u < x) (hCb : Cov rows b x z₁) (h1xz₁ : rows 1 x z₁) (hCr : Cov rows r z₁ y)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < z₁ ∧ Cov rows s x z)
    {β : Ord} (hβ : β < (ω : Ord) ^ val b) :
    ∃ s z, β ≤ val s ∧ val s < (ω : Ord) ^ val b ∧ z < y ∧ Cov rows s u z := by
  have hxy : x ≤ y := hCb.le.trans hCr.le
  rcases eq_zero_or_pos (val b) with hb0 | hbpos
  · rw [hb0, opow_zero] at hβ
    have hβ0 : β = 0 := Order.lt_one_iff.1 hβ
    subst hβ0
    exact ⟨.nil, u, le_rfl, by rw [val, hb0, opow_zero]; exact zero_lt_one, hux.trans_le hxy, le_rfl⟩
  · have hsplit : ∃ ν < val b, ∃ n : ℕ, β < (ω : Ord) ^ ν * (n : Ord) := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit (val b) with h0 | ⟨ν, hν⟩ | hblim
      · exact (hbpos.ne' h0).elim
      · rw [← hν, Order.succ_eq_add_one, opow_add, opow_one] at hβ
        obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt (opow_pos ν omega0_pos).ne').1 hβ)
        refine ⟨ν, by rw [← hν]; exact Order.lt_succ ν, n + 1, ?_⟩
        have hlt : β < (ω : Ord) ^ ν * ((n : Ord) + 1) := by
          calc β = (ω : Ord) ^ ν * (β / (ω : Ord) ^ ν) + β % (ω : Ord) ^ ν :=
                (Ordinal.div_add_mod β _).symm
            _ < (ω : Ord) ^ ν * (β / (ω : Ord) ^ ν) + (ω : Ord) ^ ν :=
                (add_lt_add_iff_left _).2 (Ordinal.mod_lt β (opow_pos ν omega0_pos).ne')
            _ = (ω : Ord) ^ ν * (β / (ω : Ord) ^ ν + 1) := (mul_add_one _ _).symm
            _ = (ω : Ord) ^ ν * ((n : Ord) + 1) := by rw [hn]
        simpa [Nat.cast_succ] using hlt
      · by_contra hnot
        push Not at hnot
        have hle : (ω : Ord) ^ val b ≤ β :=
          (isNormal_iff.1 (isNormal_opow one_lt_omega0)).2 (val b) hblim β
            (fun ν hν => by simpa using hnot ν hν 1)
        exact hβ.not_ge hle
    obtain ⟨ν, hν, n, hn⟩ := hsplit
    obtain ⟨b', z', hνb', hb'b, hz'z₁, hCb'⟩ := ihb ν hν
    have hcof : ∀ w < x, ∃ z < x, Cov rows (.zeroNode b' .nil) w z := by
      intro w hw
      obtain ⟨z'', hz''x, x', hwx', hCx', h1x'⟩ := wrap_reflect hR h1xz₁ hz'z₁ hCb' w hw
      exact ⟨z'', hz''x, z'', ⟨x', hwx', hCx', h1x'⟩, le_rfl⟩
    obtain ⟨z, hzx, hCz⟩ := mulNatTm_cofinal hcof n u hux
    refine ⟨mulNatTm b' n, z, ?_, ?_, hzx.trans_le hxy, hCz⟩
    · rw [val_mulNatTm]
      exact hn.le.trans (mul_le_mul_left ((isNormal_opow one_lt_omega0).monotone hνb') _)
    · rw [val_mulNatTm]
      have hpow : (ω : Ord) ^ val b' * (n : Ord) < (ω : Ord) ^ val b' * ω :=
        (isNormal_mul_right (opow_pos (val b') omega0_pos)).strictMono (natCast_lt_omega0 n)
      calc (ω : Ord) ^ val b' * (n : Ord)
          < (ω : Ord) ^ val b' * ω := hpow
        _ = (ω : Ord) ^ (val b' + 1) := by rw [opow_add, opow_one]
        _ ≤ (ω : Ord) ^ val b := (isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hb'b)

/-- Helper for successor-level domination (`baseNode j t (k + 1) b r`). -/
theorem dom_base_succ (hR : presents (· ≤ 2) false rows) {j : ℕ} {t b r : TTm} {k : ℕ}
    {u c b₀ d e y : Ord}
    (huc : u < c) (hb₀ : PatBase rows j t k c b₀) (hb₀d : b₀ < d) (h2cd : rows 2 c d)
    (hCb : Cov rows b d e) (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < tveb j (lvlOrd j t (k + 1)) (val b)) :
    ∃ s z, β ≤ val s ∧ val s < tveb j (lvlOrd j t (k + 1)) (val b) ∧ z < y ∧ Cov rows s u z := by
  have hl : lvlOrd j t (k + 1) = lvlOrd j t k + 1 := lvlOrd_succ j t k
  have hlt : lvlOrd j t k < lvlOrd j t (k + 1) := by rw [hl]; exact lt_add_one _
  have hβ' : β < veblenWith (sec j) (lvlOrd j t k + 1) (val b) := by
    simpa [tveb, hl] using hβ
  have hcd : c < d := (PatBase.lt hb₀).trans hb₀d
  have hcy : c < y := (hcd.trans_le hCb.le).trans_le hCr.le
  rcases veblenWith_succ_split (sec_normal j) (lvlOrd j t k) (val b) β hβ' with
      ⟨m, hm⟩ | ⟨ν, hν, m, hm⟩
  · obtain ⟨z, hzc, hCz⟩ :=
      (iterBase_cofinal hR hb₀ hb₀d h2cd (s := .nil)
        (fun w hw => ⟨w, hw, le_rfl⟩) (fun w hw => ⟨w, hw, le_rfl⟩) m).1 u huc
    refine ⟨iterBase j t k m .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_iterBase, val]; exact hm.le
    · rw [val_iterBase, val]
      exact iterate_veblenWith_lt (sec_normal j) hlt (tveb_pos j _ _) m
  · obtain ⟨b', e', hνb', hb'b, he'e, hCb'⟩ := ihb ν hν
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) (hcd.le.trans hCb'.le) he'e.le h1ce
    have hPb' : Pat rows j t (k + 1) b' c e' := ⟨⟨d, ⟨⟨b₀, hb₀, hb₀d⟩, h2cd⟩, hCb'⟩, h1ce'⟩
    have hnb'_c := pat_reflect hR h1ce he'e hPb'
    have hnb'_d := (Cov.ex _).lift hR h2cd hnb'_c
    have hs_c := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_left hR hcd h2cd) hnb'_c
    have hs_d := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_right hR hcd h2cd) hnb'_d
    set s0 : TTm := appTm (.baseNode j t (k + 1) b' .nil) (.zeroNode .nil .nil)
    obtain ⟨z, hzc, hCz⟩ := (iterBase_cofinal hR hb₀ hb₀d h2cd hs_c hs_d m).1 u huc
    have hs0_val : val s0 = tveb j (lvlOrd j t (k + 1)) (val b') + 1 := by
      rw [val_appTm, val_baseNode, val, val, val, opow_zero, add_zero, add_zero]
    refine ⟨iterBase j t k m s0, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_iterBase, hs0_val]
      have hmono : veblenWith (sec j) (lvlOrd j t k + 1) ν + 1 ≤
          tveb j (lvlOrd j t (k + 1)) (val b') + 1 := by
        rw [← hl]
        exact add_le_add_left ((isNormal_veblenWith (sec_normal j) _).monotone hνb') 1
      have hiter : ∀ i : ℕ, (tveb j (lvlOrd j t k))^[i]
            (veblenWith (sec j) (lvlOrd j t k + 1) ν + 1) ≤
          (tveb j (lvlOrd j t k))^[i] (tveb j (lvlOrd j t (k + 1)) (val b') + 1) := by
        intro i; induction i with
        | zero => exact hmono
        | succ i ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact (isNormal_veblenWith (sec_normal j) _).monotone ih
      exact hm.le.trans (hiter m)
    · rw [val_iterBase, hs0_val]
      exact iterate_veblenWith_lt (sec_normal j) hlt (add_one_lt_tveb_lvl hb'b) m

/-- Helper for `baseNode 0 .nil 0 b r` (`veblen 1 (val b) = ε_(val b)`). -/
theorem dom_base_zero_one (hR : presents (· ≤ 2) false rows) {b r : TTm} {u c d e y : Ord}
    (huc : u < c) (hcd : c < d) (h2cd : rows 2 c d) (hCb : Cov rows b d e)
    (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < tveb 0 (lvlOrd 0 .nil 0) (val b)) :
    ∃ s z, β ≤ val s ∧ val s < tveb 0 (lvlOrd 0 .nil 0) (val b) ∧ z < y ∧ Cov rows s u z := by
  have hl1 : lvlOrd 0 .nil 0 = 1 := by simp [lvlOrd, val]
  have hβ' : β < veblenWith F (0 + 1) (val b) := by
    simpa [tveb, sec_zero_eq, hl1] using hβ
  have hcy : c < y := (hcd.trans_le hCb.le).trans_le hCr.le
  have h1cd : rows 1 c d := rowOne_of_rowTwo hR h2cd
  -- Iterating `zeroNode · .nil` `m` times over seed `s`.
  let iterZero : ℕ → TTm → TTm := fun m s => Nat.rec s (fun _ acc => .zeroNode acc .nil) m
  have hval_iz : ∀ (s : TTm) (m : ℕ), val (iterZero m s) = F^[m] (val s) := by
    intro s m; induction m with
    | zero => rfl
    | succ m ih =>
      change val (.zeroNode (iterZero m s) .nil) = F^[m + 1] (val s)
      rw [val, val, add_zero, Function.iterate_succ_apply', ih]
  have hcof_iz : ∀ {s : TTm}, (∀ w < c, ∃ z < c, Cov rows s w z) →
      (∀ w < d, ∃ z < d, Cov rows s w z) →
      ∀ m : ℕ, (∀ w < c, ∃ z < c, Cov rows (iterZero m s) w z) ∧
               (∀ w < d, ∃ z < d, Cov rows (iterZero m s) w z) := by
    intro s hsc hsd m
    induction m with
    | zero => exact ⟨hsc, hsd⟩
    | succ m ih =>
      obtain ⟨_, ihd⟩ := ih
      obtain ⟨z, hzd, hCz⟩ := ihd c hcd
      have hc : ∀ w < c, ∃ z' < c, Cov rows (iterZero (m + 1) s) w z' := by
        intro w hw
        obtain ⟨z', hz'c, x', hwx', hCx', h1x'⟩ := wrap_reflect hR h1cd hzd hCz w hw
        exact ⟨z', hz'c, z', ⟨x', hwx', hCx', h1x'⟩, le_rfl⟩
      exact ⟨hc, (Cov.ex _).lift hR h2cd hc⟩
  rcases veblenWith_succ_split F_normal 0 (val b) β hβ' with ⟨m, hm⟩ | ⟨ν, hν, m, hm⟩
  · obtain ⟨z, hzc, hCz⟩ :=
      (hcof_iz (s := .nil) (fun w hw => ⟨w, hw, le_rfl⟩) (fun w hw => ⟨w, hw, le_rfl⟩) m).1 u huc
    refine ⟨iterZero m .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [hval_iz, val]; simpa [veblenWith_zero] using hm.le
    · rw [hval_iz, val]
      have h0 : F^[m] 0 = (veblenWith F 0)^[m] 0 := by simp [veblenWith_zero]
      rw [h0]
      have hpos1 : (0 : Ord) < veblenWith F 1 (val b) := by
        simpa [tveb, sec_zero_eq, hl1] using tveb_pos 0 (lvlOrd 0 .nil 0) (val b)
      simpa [tveb, sec_zero_eq, hl1] using
        iterate_veblenWith_lt F_normal zero_lt_one hpos1 m
  · obtain ⟨b', e', hνb', hb'b, he'e, hCb'⟩ := ihb ν hν
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) (hcd.le.trans hCb'.le) he'e.le h1ce
    have hPb' : Pat rows 0 .nil 0 b' c e' := ⟨⟨d, ⟨hcd, h2cd⟩, hCb'⟩, h1ce'⟩
    have hnb'_c := pat_reflect hR h1ce he'e hPb'
    have hnb'_d := (Cov.ex _).lift hR h2cd hnb'_c
    have hs_c := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_left hR hcd h2cd) hnb'_c
    have hs_d := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_right hR hcd h2cd) hnb'_d
    set s0 : TTm := appTm (.baseNode 0 .nil 0 b' .nil) (.zeroNode .nil .nil)
    obtain ⟨z, hzc, hCz⟩ := (hcof_iz hs_c hs_d m).1 u huc
    have hs0_val : val s0 = tveb 0 (lvlOrd 0 .nil 0) (val b') + 1 := by
      rw [val_appTm, val_baseNode, val, val, val, opow_zero, add_zero, add_zero]
    refine ⟨iterZero m s0, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [hval_iz, hs0_val]
      have hmono : veblenWith F (0 + 1) ν + 1 ≤ tveb 0 (lvlOrd 0 .nil 0) (val b') + 1 := by
        simp only [tveb, sec_zero_eq, hl1, zero_add]
        exact add_le_add_left ((isNormal_veblenWith F_normal 1).monotone hνb') 1
      have hiter : ∀ i : ℕ, F^[i] (veblenWith F (0 + 1) ν + 1) ≤
          F^[i] (tveb 0 (lvlOrd 0 .nil 0) (val b') + 1) := by
        intro i; induction i with
        | zero => exact hmono
        | succ i ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact F_normal.monotone ih
      have hm' : β ≤ F^[m] (veblenWith F (0 + 1) ν + 1) := by
        simpa [veblenWith_zero] using hm.le
      exact hm'.trans (hiter m)
    · rw [hval_iz, hs0_val]
      have h0 : ∀ x, F^[m] x = (veblenWith F 0)^[m] x := by intro x; simp [veblenWith_zero]
      rw [h0]
      have hlt1 : veblenWith F 1 (val b') + 1 < veblenWith F 1 (val b) := by
        simpa [tveb, sec_zero_eq, hl1] using add_one_lt_tveb_lvl (j := 0) (t := .nil) (k := 0) hb'b
      simpa [tveb, sec_zero_eq, hl1] using
        iterate_veblenWith_lt F_normal zero_lt_one hlt1 m

/-- Helper for `baseNode (j' + 1) .nil 0 b r` (`sec (j' + 1) (val b) = deriv (tveb j' · 0) (val b)`). -/
theorem dom_base_diag (hR : presents (· ≤ 2) false rows) {j' : ℕ} {b r : TTm} {u c d e y : Ord}
    (huc : u < c) (hP : P rows (j' + 1) c d) (hCb : Cov rows b d e)
    (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < tveb (j' + 1) (lvlOrd (j' + 1) .nil 0) (val b)) :
    ∃ s z, β ≤ val s ∧ val s < tveb (j' + 1) (lvlOrd (j' + 1) .nil 0) (val b) ∧
      z < y ∧ Cov rows s u z := by
  have hl0 : lvlOrd (j' + 1) .nil 0 = 0 := by simp [lvlOrd, val]
  have hf : IsNormal (fun α => tveb j' α 0) :=
    isNormal_veblenWith_zero (sec_normal j') (sec_pos j')
  have hval_eq : tveb (j' + 1) (lvlOrd (j' + 1) .nil 0) (val b) =
      deriv (fun α => tveb j' α 0) (val b) := by
    rw [hl0, tveb, veblenWith_zero, sec_succ_eq]
  have hx_opow : (ω : Ord) ^ (deriv (fun α => tveb j' α 0) (val b)) =
      deriv (fun α => tveb j' α 0) (val b) := by
    rw [← hval_eq]; exact omega0_opow_tveb_lvl (j' + 1) .nil 0 (val b)
  have hx_fix : tveb j' (deriv (fun α => tveb j' α 0) (val b)) 0 =
      deriv (fun α => tveb j' α 0) (val b) := deriv_fp hf (val b)
  have hcd : c < d := P.lt hP
  have hcy : c < y := (hcd.trans_le hCb.le).trans_le hCr.le
  have hβ' : β < deriv (fun α => tveb j' α 0) (val b) := by rwa [← hval_eq]
  rcases deriv_split hf (val b) β hβ' with ⟨m, hm⟩ | ⟨ν, hν, m, hm⟩
  · obtain ⟨z, hzc, hCz⟩ :=
      iterDiag_cofinal hR hP (s := .nil) (fun w hw => ⟨w, hw, le_rfl⟩) m u huc
    refine ⟨iterDiag j' m .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · exact hm.le.trans (by simpa [val] using iter_tveb_le_val_iterDiag j' .nil m)
    · rw [hval_eq]
      exact val_iterDiag_lt hx_opow hx_fix
        (by rw [val]; exact (isSuccLimit_of_opow_eq hx_opow).bot_lt) m
  · obtain ⟨b', e', hνb', hb'b, he'e, hCb'⟩ := ihb ν hν
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) (hcd.le.trans hCb'.le) he'e.le h1ce
    have hPb' : Pat rows (j' + 1) .nil 0 b' c e' := ⟨⟨d, hP, hCb'⟩, h1ce'⟩
    have hnb'_c := pat_reflect hR h1ce he'e hPb'
    have hs_c := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_left hR hcd (P.rowTwo hP)) hnb'_c
    set s0 : TTm := appTm (.baseNode (j' + 1) .nil 0 b' .nil) (.zeroNode .nil .nil)
    obtain ⟨z, hzc, hCz⟩ := iterDiag_cofinal hR hP hs_c m u huc
    have hs0_val : val s0 = deriv (fun α => tveb j' α 0) (val b') + 1 := by
      rw [val_appTm, val_baseNode, val, val, val, opow_zero, add_zero, add_zero,
        hl0, tveb, veblenWith_zero, sec_succ_eq]
    refine ⟨iterDiag j' m s0, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · have hmono : deriv (fun α => tveb j' α 0) ν + 1 ≤ val s0 := by
        rw [hs0_val]
        exact add_le_add_left ((isNormal_deriv (fun α => tveb j' α 0)).monotone hνb') 1
      have hiter : ∀ i : ℕ, (fun α => tveb j' α 0)^[i] (deriv (fun α => tveb j' α 0) ν + 1) ≤
          (fun α => tveb j' α 0)^[i] (val s0) := by
        intro i; induction i with
        | zero => exact hmono
        | succ i ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hf.monotone ih
      exact hm.le.trans ((hiter m).trans (iter_tveb_le_val_iterDiag j' s0 m))
    · rw [hval_eq]
      have hs0_lt : val s0 < deriv (fun α => tveb j' α 0) (val b) := by
        rw [hs0_val, ← hval_eq]
        simpa [hl0, tveb, veblenWith_zero, sec_succ_eq] using
          add_one_lt_tveb_lvl (j := j' + 1) (t := .nil) (k := 0) hb'b
      exact val_iterDiag_lt hx_opow hx_fix hs0_lt m

/-- Helper for limit-level domination (`baseNode j t 0 b r` with `t ≠ .nil`). -/
theorem dom_base_lim (hR : presents (· ≤ 2) false rows) {j : ℕ} {t b r : TTm} (ht : t ≠ .nil)
    {u c γ d e y : Ord}
    (huc : u < c) (hP : P rows j c γ) (hCt : Cov rows t γ d) (h1γd : rows 1 γ d)
    (hCb : Cov rows b d e) (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (iht : ∀ α < val t, ∃ s z, α ≤ val s ∧ val s < val t ∧ z < d ∧ Cov rows s γ z)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < tveb j (lvlOrd j t 0) (val b)) :
    ∃ s z, β ≤ val s ∧ val s < tveb j (lvlOrd j t 0) (val b) ∧ z < y ∧ Cov rows s u z := by
  have htpos : (0 : Ord) < val t := val_pos_of_ne_nil ht
  have hlam_eq : lvlOrd j t 0 = ω * val t := lvlOrd_zero_of_ne_nil j ht
  have hlam : IsSuccLimit (ω * val t) := isSuccLimit_mul_left isSuccLimit_omega0 htpos
  have hγd : γ < d := Cov.lt_of_ne_nil ht hCt
  have hcd : c < d := (P.lt hP).trans hγd
  have hcy : c < y := (hcd.trans_le hCb.le).trans_le hCr.le
  have hβ' : β < veblenWith (sec j) (ω * val t) (val b) := by
    simpa [tveb, hlam_eq] using hβ
  have hlevel_lt : ∀ {α' : Ord} {t' : TTm} (hα' : α' < val t) (ht' : val t' < val t) (m : ℕ),
      lvlOrd j t' (m + 1) < ω * val t := by
    intro α' t' _ ht' m
    have h1 : lvlOrd j t' (m + 1) ≤ ω * val t' + ((m + 2 : ℕ) : Ord) := by
      cases j with
      | zero =>
        have h1' : (1 : Ord) + ω * val t' ≤ ω * val t' + 1 := by
          rcases eq_zero_or_pos (val t') with h0 | hp
          · simp [h0]
          · rw [one_add_omega0_mul_of_pos hp]; exact le_self_add
        calc ((1 : Ord) + ω * val t') + ((m + 1 : ℕ) : Ord)
            ≤ (ω * val t' + 1) + ((m + 1 : ℕ) : Ord) := add_le_add_left h1' _
          _ = ω * val t' + ((1 : Ord) + ((m + 1 : ℕ) : Ord)) := add_assoc _ _ _
          _ = ω * val t' + ((m + 2 : ℕ) : Ord) := by congr 1; norm_cast; omega
      | succ j' =>
        simp only [lvlOrd]
        exact add_le_add_right (by exact_mod_cast (show m + 1 ≤ m + 2 by omega)) _
    have hlt : ω * val t' + ((m + 2 : ℕ) : Ord) < ω * val t' + ω :=
      (add_lt_add_iff_left _).2 (natCast_lt_omega0 (m + 2))
    have hle : ω * val t' + ω ≤ ω * val t := by
      rw [← mul_add_one]
      exact mul_le_mul_right (Order.add_one_le_of_lt ht') ω
    exact h1.trans_lt (hlt.trans_le hle)
  have hξ_lt_lvl : ∀ {α' : Ord} {t' : TTm} (hα't' : α' ≤ val t') (m : ℕ),
      ω * α' + (m : Ord) < lvlOrd j t' (m + 1) := by
    intro α' t' hα't' m
    have h1 : ω * α' ≤ lvlOrd j t' 0 := by
      cases j with
      | zero =>
        simp only [lvlOrd, Nat.cast_zero, add_zero]
        exact (mul_le_mul_right hα't' ω).trans le_add_self
      | succ j' =>
        simp only [lvlOrd, Nat.cast_zero, add_zero]
        exact mul_le_mul_right hα't' ω
    have h2 : (m : Ord) < ((m + 1 : ℕ) : Ord) := by exact_mod_cast Nat.lt_succ_self m
    have h3 : lvlOrd j t' (m + 1) = lvlOrd j t' 0 + ((m + 1 : ℕ) : Ord) := by
      cases j <;> simp [lvlOrd]
    rw [h3]
    exact (add_le_add_left h1 (m : Ord)).trans_lt ((add_lt_add_iff_left _).2 h2)
  rcases veblenWith_limit_split (sec_normal j) hlam (val b) β hβ' with
      ⟨ξ, hξ, hβξ⟩ | ⟨ν, hν, ξ, hξ, hβξ⟩
  · obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
    obtain ⟨t', d', hα't', ht't, hd'd, hCt'⟩ := iht α' hα'
    obtain ⟨b', hb'γ, hPb'⟩ := patBase_below_of_cov hR hP hγd h1γd hd'd hCt' (m + 1)
    have h1cb' : rows 1 c b' := PatBase.rowOne hR hPb'
    have hP' : Pat rows j t' (m + 1) .nil c b' := ⟨⟨b', hPb', le_rfl⟩, h1cb'⟩
    obtain ⟨z, hzc, hCz⟩ := pat_reflect hR (P.rowOne hR hP) hb'γ hP' u huc
    refine ⟨.baseNode j t' (m + 1) .nil .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_baseNode, val, add_zero]
      exact hβξ.le.trans ((isNormal_veblenWith_zero (sec_normal j) (sec_pos j)).monotone
        (hξ_lt_lvl hα't' m).le)
    · rw [val_baseNode, val, add_zero, hlam_eq]
      have hlt_l := hlevel_lt hα' ht't m
      have hfp : veblenWith (sec j) (lvlOrd j t' (m + 1)) (veblenWith (sec j) (ω * val t) (val b)) =
          veblenWith (sec j) (ω * val t) (val b) :=
        veblenWith_veblenWith_of_lt (sec_normal j) hlt_l (val b)
      have hpos : (0 : Ord) < veblenWith (sec j) (ω * val t) (val b) :=
        veblenWith_pos (sec_normal j) (sec_pos j)
      exact ((isNormal_veblenWith (sec_normal j) _).strictMono hpos).trans_eq hfp
  · obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
    obtain ⟨t', d', hα't', ht't, hd'd, hCt'⟩ := iht α' hα'
    obtain ⟨b', e', hνb', hb'b, he'e, hCb'⟩ := ihb ν hν
    obtain ⟨b₀, hb₀γ, hPb₀⟩ := patBase_below_of_cov hR hP hγd h1γd hd'd hCt' (m + 1)
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) (hcd.le.trans hCb'.le) he'e.le h1ce
    have hPL : PatLim rows j t (Cov rows t) c d := by
      cases t with
      | nil => exact (ht rfl).elim
      | zeroNode _ _ => exact ⟨γ, hP, hCt, h1γd⟩
      | baseNode _ _ _ _ _ => exact ⟨γ, hP, hCt, h1γd⟩
    have hPb' : Pat rows j t 0 b' c e' := ⟨⟨d, hPL, hCb'⟩, h1ce'⟩
    have hnb'_c := pat_reflect hR h1ce he'e hPb'
    have hnb'_γ := (Cov.ex _).lift hR (P.rowTwo hP) hnb'_c
    have hs_γ := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_right hR (P.lt hP) (P.rowTwo hP))
      hnb'_γ
    set s0 : TTm := appTm (.baseNode j t 0 b' .nil) (.zeroNode .nil .nil)
    obtain ⟨e₀, he₀γ, hCs0⟩ := hs_γ b₀ hb₀γ
    have h1ce₀ : rows 1 c e₀ :=
      rowOne_between hR (by decide) ((PatBase.lt hPb₀).le.trans hCs0.le) he₀γ.le (P.rowOne hR hP)
    have hPfinal : Pat rows j t' (m + 1) s0 c e₀ := ⟨⟨b₀, hPb₀, hCs0⟩, h1ce₀⟩
    obtain ⟨z, hzc, hCz⟩ := pat_reflect hR (P.rowOne hR hP) he₀γ hPfinal u huc
    have hs0_val : val s0 = veblenWith (sec j) (ω * val t) (val b') + 1 := by
      rw [val_appTm, val_baseNode, val, val, val, opow_zero, add_zero, add_zero, tveb, hlam_eq]
    refine ⟨.baseNode j t' (m + 1) s0 .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_baseNode, val, add_zero, hs0_val]
      have harg : veblenWith (sec j) (ω * val t) ν + 1 ≤
          veblenWith (sec j) (ω * val t) (val b') + 1 :=
        add_le_add_left ((isNormal_veblenWith (sec_normal j) _).monotone hνb') 1
      have h1 : veblenWith (sec j) (ω * α' + (m : Ord)) (veblenWith (sec j) (ω * val t) ν + 1) ≤
          veblenWith (sec j) (lvlOrd j t' (m + 1)) (veblenWith (sec j) (ω * val t) ν + 1) := by
        have hlt_ξ := hξ_lt_lvl hα't' m
        have hle_right := (isNormal_veblenWith (sec_normal j) (lvlOrd j t' (m + 1))).strictMono.le_apply
          (x := veblenWith (sec j) (ω * val t) ν + 1)
        exact ((isNormal_veblenWith (sec_normal j) _).monotone hle_right).trans_eq
          (veblenWith_veblenWith_of_lt (sec_normal j) hlt_ξ _)
      exact hβξ.le.trans (h1.trans ((isNormal_veblenWith (sec_normal j) _).monotone harg))
    · rw [val_baseNode, val, add_zero, hs0_val, hlam_eq]
      have hlt_l := hlevel_lt hα' ht't m
      have hfp : veblenWith (sec j) (lvlOrd j t' (m + 1)) (veblenWith (sec j) (ω * val t) (val b)) =
          veblenWith (sec j) (ω * val t) (val b) :=
        veblenWith_veblenWith_of_lt (sec_normal j) hlt_l (val b)
      have hs0_lt : veblenWith (sec j) (ω * val t) (val b') + 1 <
          veblenWith (sec j) (ω * val t) (val b) := by
        simpa [tveb, hlam_eq] using add_one_lt_tveb_lvl (j := j) (t := t) (k := 0) hb'b
      exact ((isNormal_veblenWith (sec_normal j) _).strictMono hs0_lt).trans_eq hfp

/-- **Unified Domination Theorem (`dom`) by plain structural induction on `TTm`.** -/
theorem dom (hR : presents (· ≤ 2) false rows) :
    ∀ (t : TTm) (u y : Ord), Cov rows t u y →
      ∀ β < val t, ∃ s z, β ≤ val s ∧ val s < val t ∧ z < y ∧ Cov rows s u z := by
  intro t
  induction t with
  | nil =>
    intro u y _ β hβ
    exact absurd hβ (not_lt.2 zero_le)
  | zeroNode b r ihb ihr =>
    rintro u y ⟨z₁, ⟨x, hux, hCb, h1xz₁⟩, hCr⟩ β hβ
    rcases lt_add_cases hβ with hβ1 | ⟨δ, hδ, rfl⟩
    · obtain ⟨s, z, hβs, hsv, hzy, hCs⟩ :=
        dom_zeroNode hR hux hCb h1xz₁ hCr (fun α hα => ihb x z₁ hCb α hα) hβ1
      exact ⟨s, z, hβs, hsv.trans_le le_self_add, hzy, hCs⟩
    · obtain ⟨s, z, hδs, hsv, hzy, hCs⟩ := ihr z₁ y hCr δ hδ
      exact ⟨.zeroNode b s, z,
        by rw [val]; exact add_le_add_right hδs _,
        by rw [val]; exact (add_lt_add_iff_left _).2 hsv,
        hzy, ⟨z₁, ⟨x, hux, hCb, h1xz₁⟩, hCs⟩⟩
  | baseNode j t k b r iht ihb ihr =>
    rintro u y ⟨e, ⟨c, huc, ⟨d, hPB, hCb⟩, h1ce⟩, hCr⟩ β hβ
    rw [val_baseNode] at hβ
    rcases lt_add_cases hβ with hβ1 | ⟨δ, hδ, rfl⟩
    · have hmain : ∃ s z, β ≤ val s ∧ val s < tveb j (lvlOrd j t k) (val b) ∧
          z < y ∧ Cov rows s u z := by
        cases k with
        | succ k' =>
          obtain ⟨⟨b₀, hb₀, hb₀d⟩, h2cd⟩ := hPB
          exact dom_base_succ hR huc hb₀ hb₀d h2cd hCb h1ce hCr
            (fun α hα => ihb d e hCb α hα) hβ1
        | zero =>
          cases t with
          | nil =>
            cases j with
            | zero =>
              exact dom_base_zero_one hR huc hPB.1 hPB.2 hCb h1ce hCr
                (fun α hα => ihb d e hCb α hα) hβ1
            | succ j' =>
              exact dom_base_diag hR huc hPB hCb h1ce hCr
                (fun α hα => ihb d e hCb α hα) hβ1
          | zeroNode b₁ r₁ =>
            obtain ⟨γ, hPγ, hCt, h1γd⟩ := hPB
            exact dom_base_lim hR (by simp) huc hPγ hCt h1γd hCb h1ce hCr
              (fun α hα => iht γ d hCt α hα) (fun α hα => ihb d e hCb α hα) hβ1
          | baseNode j₁ t₁ k₁ b₁ r₁ =>
            obtain ⟨γ, hPγ, hCt, h1γd⟩ := hPB
            exact dom_base_lim hR (by simp) huc hPγ hCt h1γd hCb h1ce hCr
              (fun α hα => iht γ d hCt α hα) (fun α hα => ihb d e hCb α hα) hβ1
      obtain ⟨s, z, hβs, hsv, hzy, hCs⟩ := hmain
      exact ⟨s, z, hβs, by rw [val_baseNode]; exact hsv.trans_le le_self_add, hzy, hCs⟩
    · obtain ⟨s, z, hδs, hsv, hzy, hCs⟩ := ihr e y hCr δ hδ
      exact ⟨.baseNode j t k b s, z,
        by rw [val_baseNode]; exact add_le_add_right hδs _,
        by rw [val_baseNode]; exact (add_lt_add_iff_left _).2 hsv,
        hzy, ⟨e, ⟨c, huc, ⟨d, hPB, hCb⟩, h1ce⟩, hCs⟩⟩

/-! ### 6. Rank, `idxBelow`, `PatBase` divisibility, and `P rows j` divisibility -/

/-- Every `Cov rows t x y` with `rows 1 x y` forces `(ω : Ord) ^ val t ∣ x`. -/
theorem rank (hR : presents (· ≤ 2) false rows) :
    ∀ β : Ord, ∀ t : TTm, val t = β → ∀ x y : Ord, rows 1 x y → Cov rows t x y →
      (ω : Ord) ^ β ∣ x := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro t ht x y h1xy hCt
    subst ht
    refine opow_dvd_of_forall_lt fun γ hγ => opow_succ_dvd_of_cofinal fun u hu => ?_
    obtain ⟨s, z, hγs, hsv, hzy, hCs⟩ := dom hR t x y hCt γ hγ
    obtain ⟨z', hz'x, x', hux', hCx', hx'1⟩ := wrap_reflect hR h1xy hzy hCs u hu
    exact ⟨x', hux', hCx'.le.trans_lt hz'x,
      (opow_dvd_opow ω hγs).trans (ih (val s) hsv s rfl x' z' hx'1 hCx')⟩

/-- Below `coreBound`, every `Cov rows t x y` with `rows 1 x y` forces
`(ω : Ord) ^ val t ∣ idxBelow x`. -/
theorem rank_idx (hR : presents (· ≤ 2) false rows) :
    ∀ β : Ord, ∀ t : TTm, val t = β → ∀ x y : Ord, x < coreBound →
      rows 1 x y → Cov rows t x y → (ω : Ord) ^ β ∣ idxBelow x := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro t ht x y hxcb h1xy hCt
    subst ht
    refine opow_dvd_of_forall_lt fun γ hγ => opow_succ_dvd_of_cofinal fun α hα => ?_
    obtain ⟨w, hwx, hαw⟩ := exists_lt_of_lt_idxBelow hα
    have hw_lt_rx : w.1 < root (rows 1) x := lt_root_of_canonical_lt hR hwx
    obtain ⟨s, z, hγs, hsv, hzy, hCs⟩ := dom hR t x y hCt γ hγ
    have h1xz : rows 1 x z := rowOne_between hR (by decide) hCs.le hzy.le h1xy
    have h1ry : rows 1 (root (rows 1) x) y := (laws hR).trans (root_mem (laws hR) x) h1xy
    obtain ⟨z', hz'r, x', hwx', hCx', hx'1⟩ :=
      wrap_reflect_at hR h1ry (root_le (laws hR) x) hzy hCs h1xz w.1 hw_lt_rx
    have hx'_lt_rx : x' < root (rows 1) x := hCx'.le.trans_lt hz'r
    have hx'_cb : x' < coreBound := (hx'_lt_rx.trans_le (root_le (laws hR) x)).trans hxcb
    refine ⟨idxBelow x', hαw.trans_le (succ_valueIndex_le_idxBelow hwx'),
      idxBelow_lt_of_lt_root hR hxcb hx'_lt_rx, ?_⟩
    exact (opow_dvd_opow ω hγs).trans (ih (val s) hsv s rfl x' z' hx'_cb hx'1 hCx')

/-- Every `PatBase rows j t k c d` has a `<₂`-target `d' ≤ d` (`c < d' ∧ rows 2 c d'`). -/
theorem PatBase.exists_rowTwo {j : ℕ} {t : TTm} {k : ℕ} {c d : Ord}
    (hP : PatBase rows j t k c d) : ∃ d' ≤ d, c < d' ∧ rows 2 c d' := by
  cases k with
  | succ k' =>
    exact ⟨d, le_rfl, PatBase.lt hP, hP.2⟩
  | zero =>
    cases t with
    | nil => exact ⟨d, le_rfl, P.lt hP, P.rowTwo hP⟩
    | zeroNode _ _ =>
      obtain ⟨γ, hPγ, hCt, _⟩ := hP
      exact ⟨γ, hCt.le, P.lt hPγ, P.rowTwo hPγ⟩
    | baseNode _ _ _ _ _ =>
      obtain ⟨γ, hPγ, hCt, _⟩ := hP
      exact ⟨γ, hCt.le, P.lt hPγ, P.rowTwo hPγ⟩

/-- Every `PatBase rows j t k c d` and `β < tveb j (lvlOrd j t k) 0` yields a term `s : TTm`
with `β ≤ val s` that is `Cov`-cofinal below `c`. -/
theorem patBase_cofinal_c (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {k : ℕ}
    {c d : Ord} (hP : PatBase rows j t k c d) {β : Ord} (hβ : β < tveb j (lvlOrd j t k) 0) :
    ∃ s : TTm, β ≤ val s ∧ ∀ u < c, ∃ z < c, Cov rows s u z := by
  cases k with
  | succ k' =>
    obtain ⟨⟨b₀, hb₀, hb₀d⟩, h2cd⟩ := hP
    have hl : lvlOrd j t (k' + 1) = lvlOrd j t k' + 1 := lvlOrd_succ j t k'
    have hβ' : β < veblenWith (sec j) (lvlOrd j t k' + 1) 0 := by
      simpa [tveb, hl] using hβ
    rcases veblenWith_succ_split (sec_normal j) (lvlOrd j t k') 0 β hβ' with
        ⟨m, hm⟩ | ⟨ν, hν, _⟩
    · refine ⟨iterBase j t k' m .nil, ?_, ?_⟩
      · rw [val_iterBase, val]; exact hm.le
      · exact (iterBase_cofinal hR hb₀ hb₀d h2cd (s := .nil)
          (fun w hw => ⟨w, hw, le_rfl⟩) (fun w hw => ⟨w, hw, le_rfl⟩) m).1
    · exact absurd hν (not_lt.2 zero_le)
  | zero =>
    cases t with
    | nil =>
      cases j with
      | zero =>
        have hl1 : lvlOrd 0 .nil 0 = 1 := by simp [lvlOrd, val]
        have hβ' : β < veblenWith F (0 + 1) 0 := by
          simpa [tveb, sec_zero_eq, hl1] using hβ
        have hcd : c < d := hP.1
        have h2cd : rows 2 c d := hP.2
        have h1cd : rows 1 c d := rowOne_of_rowTwo hR h2cd
        let iterZero : ℕ → TTm → TTm := fun m s => Nat.rec s (fun _ acc => .zeroNode acc .nil) m
        have hval_iz : ∀ (s : TTm) (m : ℕ), val (iterZero m s) = F^[m] (val s) := by
          intro s m; induction m with
          | zero => rfl
          | succ m ih =>
            change val (.zeroNode (iterZero m s) .nil) = F^[m + 1] (val s)
            rw [val, val, add_zero, Function.iterate_succ_apply', ih]
        have hcof_iz : ∀ m : ℕ,
            (∀ w < c, ∃ z < c, Cov rows (iterZero m .nil) w z) ∧
            (∀ w < d, ∃ z < d, Cov rows (iterZero m .nil) w z) := by
          intro m; induction m with
          | zero => exact ⟨fun w hw => ⟨w, hw, le_rfl⟩, fun w hw => ⟨w, hw, le_rfl⟩⟩
          | succ m ih =>
            obtain ⟨_, ihd⟩ := ih
            obtain ⟨z, hzd, hCz⟩ := ihd c hcd
            have hc : ∀ w < c, ∃ z' < c, Cov rows (iterZero (m + 1) .nil) w z' := by
              intro w hw
              obtain ⟨z', hz'c, x', hwx', hCx', h1x'⟩ := wrap_reflect hR h1cd hzd hCz w hw
              exact ⟨z', hz'c, z', ⟨x', hwx', hCx', h1x'⟩, le_rfl⟩
            exact ⟨hc, (Cov.ex _).lift hR h2cd hc⟩
        rcases veblenWith_succ_split F_normal 0 0 β hβ' with ⟨m, hm⟩ | ⟨ν, hν, _⟩
        · refine ⟨iterZero m .nil, ?_, (hcof_iz m).1⟩
          rw [hval_iz, val]; simpa [veblenWith_zero] using hm.le
        · exact absurd hν (not_lt.2 zero_le)
      | succ j' =>
        have hl0 : lvlOrd (j' + 1) .nil 0 = 0 := by simp [lvlOrd, val]
        have hf : IsNormal (fun α => tveb j' α 0) :=
          isNormal_veblenWith_zero (sec_normal j') (sec_pos j')
        have hβ' : β < deriv (fun α => tveb j' α 0) 0 := by
          simpa [hl0, tveb, veblenWith_zero, sec_succ_eq] using hβ
        rcases deriv_split hf 0 β hβ' with ⟨m, hm⟩ | ⟨ν, hν, _⟩
        · refine ⟨iterDiag j' m .nil, ?_, ?_⟩
          · exact hm.le.trans (by simpa [val] using iter_tveb_le_val_iterDiag j' .nil m)
          · exact iterDiag_cofinal hR hP (s := .nil) (fun w hw => ⟨w, hw, le_rfl⟩) m
        · exact absurd hν (not_lt.2 zero_le)
    | zeroNode b₁ r₁ =>
      set t₀ : TTm := .zeroNode b₁ r₁
      have ht₀ : t₀ ≠ .nil := by simp [t₀]
      obtain ⟨γ, hPγ, hCt, h1γd⟩ := hP
      have htpos : (0 : Ord) < val t₀ := val_pos_of_ne_nil ht₀
      have hlam_eq : lvlOrd j t₀ 0 = ω * val t₀ := lvlOrd_zero_of_ne_nil j ht₀
      have hlam : IsSuccLimit (ω * val t₀) := isSuccLimit_mul_left isSuccLimit_omega0 htpos
      have hγd : γ < d := Cov.lt_of_ne_nil ht₀ hCt
      have hβ' : β < veblenWith (sec j) (ω * val t₀) 0 := by
        simpa [tveb, hlam_eq] using hβ
      rcases veblenWith_limit_split (sec_normal j) hlam 0 β hβ' with ⟨ξ, hξ, hβξ⟩ | ⟨ν, hν, _⟩
      · obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
        obtain ⟨t', d', hα't', _, hd'd, hCt'⟩ := dom hR t₀ γ d hCt α' hα'
        obtain ⟨b', hb'γ, hPb'⟩ := patBase_below_of_cov hR hPγ hγd h1γd hd'd hCt' (m + 1)
        have hP' : Pat rows j t' (m + 1) .nil c b' := ⟨⟨b', hPb', le_rfl⟩, PatBase.rowOne hR hPb'⟩
        refine ⟨.baseNode j t' (m + 1) .nil .nil, ?_, pat_reflect hR (P.rowOne hR hPγ) hb'γ hP'⟩
        rw [val_baseNode, val, add_zero]
        have hξ_lt : ω * α' + (m : Ord) < lvlOrd j t' (m + 1) := by
          have h1 : ω * α' ≤ lvlOrd j t' 0 := by
            cases j with
            | zero =>
              simp only [lvlOrd, Nat.cast_zero, add_zero]
              exact (mul_le_mul_right hα't' ω).trans le_add_self
            | succ j' =>
              simp only [lvlOrd, Nat.cast_zero, add_zero]
              exact mul_le_mul_right hα't' ω
          have h2 : (m : Ord) < ((m + 1 : ℕ) : Ord) := by exact_mod_cast Nat.lt_succ_self m
          have h3 : lvlOrd j t' (m + 1) = lvlOrd j t' 0 + ((m + 1 : ℕ) : Ord) := by
            cases j <;> simp [lvlOrd]
          rw [h3]
          exact (add_le_add_left h1 (m : Ord)).trans_lt ((add_lt_add_iff_left _).2 h2)
        exact hβξ.le.trans ((isNormal_veblenWith_zero (sec_normal j) (sec_pos j)).monotone hξ_lt.le)
      · exact absurd hν (not_lt.2 zero_le)
    | baseNode j₁ t₁ k₁ b₁ r₁ =>
      set t₀ : TTm := .baseNode j₁ t₁ k₁ b₁ r₁
      have ht₀ : t₀ ≠ .nil := by simp [t₀]
      obtain ⟨γ, hPγ, hCt, h1γd⟩ := hP
      have htpos : (0 : Ord) < val t₀ := val_pos_of_ne_nil ht₀
      have hlam_eq : lvlOrd j t₀ 0 = ω * val t₀ := lvlOrd_zero_of_ne_nil j ht₀
      have hlam : IsSuccLimit (ω * val t₀) := isSuccLimit_mul_left isSuccLimit_omega0 htpos
      have hγd : γ < d := Cov.lt_of_ne_nil ht₀ hCt
      have hβ' : β < veblenWith (sec j) (ω * val t₀) 0 := by
        simpa [tveb, hlam_eq] using hβ
      rcases veblenWith_limit_split (sec_normal j) hlam 0 β hβ' with ⟨ξ, hξ, hβξ⟩ | ⟨ν, hν, _⟩
      · obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
        obtain ⟨t', d', hα't', _, hd'd, hCt'⟩ := dom hR t₀ γ d hCt α' hα'
        obtain ⟨b', hb'γ, hPb'⟩ := patBase_below_of_cov hR hPγ hγd h1γd hd'd hCt' (m + 1)
        have hP' : Pat rows j t' (m + 1) .nil c b' := ⟨⟨b', hPb', le_rfl⟩, PatBase.rowOne hR hPb'⟩
        refine ⟨.baseNode j t' (m + 1) .nil .nil, ?_, pat_reflect hR (P.rowOne hR hPγ) hb'γ hP'⟩
        rw [val_baseNode, val, add_zero]
        have hξ_lt : ω * α' + (m : Ord) < lvlOrd j t' (m + 1) := by
          have h1 : ω * α' ≤ lvlOrd j t' 0 := by
            cases j with
            | zero =>
              simp only [lvlOrd, Nat.cast_zero, add_zero]
              exact (mul_le_mul_right hα't' ω).trans le_add_self
            | succ j' =>
              simp only [lvlOrd, Nat.cast_zero, add_zero]
              exact mul_le_mul_right hα't' ω
          have h2 : (m : Ord) < ((m + 1 : ℕ) : Ord) := by exact_mod_cast Nat.lt_succ_self m
          have h3 : lvlOrd j t' (m + 1) = lvlOrd j t' 0 + ((m + 1 : ℕ) : Ord) := by
            cases j <;> simp [lvlOrd]
          rw [h3]
          exact (add_le_add_left h1 (m : Ord)).trans_lt ((add_lt_add_iff_left _).2 h2)
        exact hβξ.le.trans ((isNormal_veblenWith_zero (sec_normal j) (sec_pos j)).monotone hξ_lt.le)
      · exact absurd hν (not_lt.2 zero_le)

/-- Every `PatBase rows j t k c d` satisfies `tveb j (lvlOrd j t k) 0 ∣ c`. -/
theorem veblen_dvd_patBase (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {k : ℕ}
    {c d : Ord} (hP : PatBase rows j t k c d) : tveb j (lvlOrd j t k) 0 ∣ c := by
  rw [← omega0_opow_tveb_lvl j t k 0]
  obtain ⟨d', _, hcd', h2cd'⟩ := PatBase.exists_rowTwo hP
  have h1cd' : rows 1 c d' := rowOne_of_rowTwo hR h2cd'
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  obtain ⟨s, hβs, hcof⟩ := patBase_cofinal_c hR hP hβ
  obtain ⟨z, hzd', hCs⟩ := (Cov.ex s).lift hR h2cd' hcof c hcd'
  obtain ⟨z', hz'c, x', hux', hCx', hx'1⟩ := wrap_reflect hR h1cd' hzd' hCs u hu
  exact ⟨x', hux', hCx'.le.trans_lt hz'c,
    (opow_dvd_opow ω hβs).trans (rank hR _ s rfl x' z' hx'1 hCx')⟩

/-- Every `PatBase rows j t k c d` satisfies `tveb j (lvlOrd j t k) 0 ≤ c`. -/
theorem veblen_le_patBase (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {k : ℕ}
    {c d : Ord} (hP : PatBase rows j t k c d) : tveb j (lvlOrd j t k) 0 ≤ c :=
  Ordinal.le_of_dvd (PatBase.source_pos hR hP).ne' (veblen_dvd_patBase hR hP)

/-- Below `coreBound`, every `PatBase rows j t k c d` satisfies
`tveb j (lvlOrd j t k) 0 ∣ idxBelow c`. -/
theorem veblen_dvd_idxBelow_patBase (hR : presents (· ≤ 2) false rows) {j : ℕ} {t : TTm} {k : ℕ}
    {c d : Ord} (hc : c < coreBound) (hP : PatBase rows j t k c d) :
    tveb j (lvlOrd j t k) 0 ∣ idxBelow c := by
  rw [← omega0_opow_tveb_lvl j t k 0]
  obtain ⟨d', _, hcd', h2cd'⟩ := PatBase.exists_rowTwo hP
  have h1cd' : rows 1 c d' := rowOne_of_rowTwo hR h2cd'
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun α hα => ?_
  obtain ⟨w, hwc, hαw⟩ := exists_lt_of_lt_idxBelow hα
  have hw_lt_rc : w.1 < root (rows 1) c := lt_root_of_canonical_lt hR hwc
  obtain ⟨s, hβs, hcof⟩ := patBase_cofinal_c hR hP hβ
  obtain ⟨z, hzd', hCs⟩ := (Cov.ex s).lift hR h2cd' hcof c hcd'
  have hcz1 : rows 1 c z := rowOne_between hR (by decide) hCs.le hzd'.le h1cd'
  have hrd1 : rows 1 (root (rows 1) c) d' := (laws hR).trans (root_mem (laws hR) c) h1cd'
  obtain ⟨z', hz'r, x', hwx', hCx', hx'1⟩ :=
    wrap_reflect_at hR hrd1 (root_le (laws hR) c) hzd' hCs hcz1 w.1 hw_lt_rc
  have hx'_lt_rc : x' < root (rows 1) c := hCx'.le.trans_lt hz'r
  have hx'_cb : x' < coreBound := (hx'_lt_rc.trans_le (root_le (laws hR) c)).trans hc
  refine ⟨idxBelow x', hαw.trans_le (succ_valueIndex_le_idxBelow hwx'),
    idxBelow_lt_of_lt_root hR hc hx'_lt_rc, ?_⟩
  exact (opow_dvd_opow ω hβs).trans (rank_idx hR _ s rfl x' z' hx'_cb hx'1 hCx')

/-- Every `P rows (j + 1) c d` satisfies `sec (j + 1) 0 ∣ c`. -/
theorem sec_dvd_P (hR : presents (· ≤ 2) false rows) {j : ℕ} {c d : Ord}
    (hP : P rows (j + 1) c d) : sec (j + 1) 0 ∣ c := by
  have h := veblen_dvd_patBase hR (j := j + 1) (t := .nil) (k := 0) hP
  simpa [lvlOrd, val, tveb, veblenWith_zero] using h

/-- Below `coreBound`, every `P rows (j + 1) c d` satisfies `sec (j + 1) 0 ∣ idxBelow c`. -/
theorem sec_dvd_idxBelow_P (hR : presents (· ≤ 2) false rows) {j : ℕ} {c d : Ord}
    (hc : c < coreBound) (hP : P rows (j + 1) c d) : sec (j + 1) 0 ∣ idxBelow c := by
  have h := veblen_dvd_idxBelow_patBase hR (j := j + 1) (t := .nil) (k := 0) hc hP
  simpa [lvlOrd, val, tveb, veblenWith_zero] using h

/-! ### 7. Unconditional `φ(ω, 0, 0)` bounds on `chain2Code` and `canonicalAnswer 2` -/

/-- **Unconditional `φ(ω, 0, 0) ∣ c` for every 3-point `<₂`-chain `c <₂ b <₂ d`.** -/
theorem phiOmega00_dvd_chain2 (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h2bd : rows 2 b d) :
    phiOmega00 ∣ c := by
  rw [← omega0_opow_phiOmega00]
  refine opow_dvd_of_forall_lt fun β hβ => ?_
  rw [phiOmega00_eq_iSup] at hβ
  obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.1 hβ
  have hP : P rows (j + 1) c b := chain2_P hR hcb hbd h2cb h2bd (j + 1)
  have hdvd : sec (j + 1) 0 ∣ c := sec_dvd_P hR hP
  have hsec_le : sec j 0 ≤ sec (j + 1) 0 := by
    have hmem : sec (j + 1) 0 ∈ Set.range (Sec 1 F ((j + 1 : ℕ) : Ord)) := ⟨0, rfl⟩
    have hfix : tveb j (sec (j + 1) 0) 0 = sec (j + 1) 0 := by
      have h := (mem_range_finiteVeblen_leading 0 F_normal F_pos
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))).1 hmem (j : Ord)
        (by exact_mod_cast Nat.lt_succ_self j)
      simpa [tveb, sec, Sec, leadingCoordinates,
        LogicUnity.Lanes.AstraA6.finiteVeblen] using h
    rw [← hfix]
    have h0 : sec j 0 = tveb j 0 0 := by rw [tveb, veblenWith_zero]
    rw [h0]
    exact (isNormal_veblenWith_zero (sec_normal j) (sec_pos j)).monotone zero_le
  have hβ_lt : β < sec (j + 1) 0 := hj.trans_le hsec_le
  have hopow_sec : (ω : Ord) ^ sec (j + 1) 0 = sec (j + 1) 0 := by
    simpa [tveb, veblenWith_zero] using omega0_opow_tveb (j + 1) (α := 0) (Or.inl (Nat.succ_pos j)) 0
  have hβ1_le : Order.succ β ≤ sec (j + 1) 0 := Order.succ_le_of_lt hβ_lt
  have hpow_dvd : (ω : Ord) ^ (β + 1) ∣ sec (j + 1) 0 := by
    rw [← Order.succ_eq_add_one, ← hopow_sec]
    exact opow_dvd_opow ω hβ1_le
  exact hpow_dvd.trans hdvd

/-- **Unconditional `φ(ω, 0, 0) ≤ c` for every 3-point `<₂`-chain `c <₂ b <₂ d`.** -/
theorem phiOmega00_le_chain2 (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h2bd : rows 2 b d) :
    phiOmega00 ≤ c :=
  Ordinal.le_of_dvd (isSuccLimit_of_rowTwo_left hR hcb h2cb).pos.ne'
    (phiOmega00_dvd_chain2 hR hcb hbd h2cb h2bd)

/-- **Unconditional `φ(ω, 0, 0) ∣ idxBelow c` for every `<₂`-chain below `coreBound`.** -/
theorem phiOmega00_dvd_idxBelow_chain2 (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hc : c < coreBound)
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h2bd : rows 2 b d) :
    phiOmega00 ∣ idxBelow c := by
  rw [← omega0_opow_phiOmega00]
  refine opow_dvd_of_forall_lt fun β hβ => ?_
  rw [phiOmega00_eq_iSup] at hβ
  obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.1 hβ
  have hP : P rows (j + 1) c b := chain2_P hR hcb hbd h2cb h2bd (j + 1)
  have hdvd : sec (j + 1) 0 ∣ idxBelow c := sec_dvd_idxBelow_P hR hc hP
  have hsec_le : sec j 0 ≤ sec (j + 1) 0 := by
    have hmem : sec (j + 1) 0 ∈ Set.range (Sec 1 F ((j + 1 : ℕ) : Ord)) := ⟨0, rfl⟩
    have hfix : tveb j (sec (j + 1) 0) 0 = sec (j + 1) 0 := by
      have h := (mem_range_finiteVeblen_leading 0 F_normal F_pos
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))).1 hmem (j : Ord)
        (by exact_mod_cast Nat.lt_succ_self j)
      simpa [tveb, sec, Sec, leadingCoordinates,
        LogicUnity.Lanes.AstraA6.finiteVeblen] using h
    rw [← hfix]
    have h0 : sec j 0 = tveb j 0 0 := by rw [tveb, veblenWith_zero]
    rw [h0]
    exact (isNormal_veblenWith_zero (sec_normal j) (sec_pos j)).monotone zero_le
  have hβ_lt : β < sec (j + 1) 0 := hj.trans_le hsec_le
  have hopow_sec : (ω : Ord) ^ sec (j + 1) 0 = sec (j + 1) 0 := by
    simpa [tveb, veblenWith_zero] using omega0_opow_tveb (j + 1) (α := 0) (Or.inl (Nat.succ_pos j)) 0
  have hβ1_le : Order.succ β ≤ sec (j + 1) 0 := Order.succ_le_of_lt hβ_lt
  have hpow_dvd : (ω : Ord) ^ (β + 1) ∣ sec (j + 1) 0 := by
    rw [← Order.succ_eq_add_one, ← hopow_sec]
    exact opow_dvd_opow ω hβ1_le
  exact hpow_dvd.trans hdvd

/-- **Unconditional `φ(ω, 0, 0) ≤ idxBelow c` for every `<₂`-chain below `coreBound`.** -/
theorem phiOmega00_le_idxBelow_chain2 (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hc : c < coreBound)
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h2bd : rows 2 b d) :
    phiOmega00 ≤ idxBelow c :=
  Ordinal.le_of_dvd (idxBelow_pos_of_pos (isSuccLimit_of_rowTwo_left hR hcb h2cb).pos).ne'
    (phiOmega00_dvd_idxBelow_chain2 hR hc hcb hbd h2cb h2bd)

/-- Valid 3-point order-2 code for the `<₂`-chain `0 <₂ 1 <₂ 2` (Wilken 2021 §3.1 p. 21). -/
abbrev chain2Code : ℕ := RnChainVeblenCube.chainCode 3

theorem chain2Code_size : size chain2Code = 3 := RnChainVeblenCube.chainCode_size 3

theorem chain2Code_rel {r i j : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hi : i < 3) (hj : j < 3) :
    rel chain2Code r i j ↔ i ≤ j := by
  rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
  · exact RnChainVeblenCube.chainCode_first hi hj
  · exact RnChainVeblenCube.chainCode_second hi hj

theorem chain2Code_pattern : pattern 2 chain2Code :=
  RnChainVeblenCube.chainCode_pattern (by decide)

noncomputable abbrev chain2Value : Ord := RnChainVeblenCube.chainValue 3

theorem chain2Value_mem : chain2Value ∈ canonicalRange 2 :=
  RnChainVeblenCube.chainValue_mem (by decide)

noncomputable abbrev chain2Canon : canonicalRange 2 :=
  RnChainVeblenCube.chainCanon (N := 3) (by decide)

theorem chain2Value_spec (hR : presents (· ≤ 2) false rows) :
    valueIs rows 2 chain2Code chain2Value :=
  RnChainVeblenCube.chainValue_spec hR (by decide)

theorem exists_chain2_of_chain2Value (hR : presents (· ≤ 2) false rows) :
    ∃ c b d : Ord, c < b ∧ b < d ∧ d ≤ chain2Value ∧ rows 2 c b ∧ rows 2 b d := by
  obtain ⟨⟨f, ⟨hf_mono, hf_rel⟩, _, hf_max⟩, -⟩ := chain2Value_spec hR
  let i0 : Fin (size chain2Code) := ⟨0, by rw [chain2Code_size]; decide⟩
  let i1 : Fin (size chain2Code) := ⟨1, by rw [chain2Code_size]; decide⟩
  let i2 : Fin (size chain2Code) := ⟨2, by rw [chain2Code_size]; decide⟩
  have h01 : f i0 < f i1 := hf_mono (show i0 < i1 by decide)
  have h12 : f i1 < f i2 := hf_mono (show i1 < i2 by decide)
  have h2_01 : rows 2 (f i0) (f i1) :=
    hf_rel 2 (by decide) i0 i1 ((chain2Code_rel (by decide) (by decide) (by decide) (by decide)).2 (by decide))
  have h2_12 : rows 2 (f i1) (f i2) :=
    hf_rel 2 (by decide) i1 i2 ((chain2Code_rel (by decide) (by decide) (by decide) (by decide)).2 (by decide))
  exact ⟨f i0, f i1, f i2, h01, h12, hf_max ⟨i2, rfl⟩, h2_01, h2_12⟩

/-- **`φ(ω, 0, 0) < V(chain2Code)`** unconditionally. -/
theorem phiOmega00_lt_chain2Value : phiOmega00 < chain2Value := by
  obtain ⟨c, b, d, hcb, hbd, hd, h2cb, h2bd⟩ :=
    exists_chain2_of_chain2Value RnWilken313.presents_rows
  exact (phiOmega00_le_chain2 RnWilken313.presents_rows hcb hbd h2cb h2bd).trans_lt
    ((hcb.trans hbd).trans_le hd)

/-- **`φ(ω, 0, 0) ≤ valueIndex (V(chain2Code))`** unconditionally. -/
theorem phiOmega00_le_valueIndex_chain2 : phiOmega00 ≤ valueIndex chain2Canon := by
  obtain ⟨c, b, d, hcb, hbd, hd, h2cb, h2bd⟩ :=
    exists_chain2_of_chain2Value RnWilken313.presents_rows
  have hcv : c < chain2Value := (hcb.trans hbd).trans_le hd
  have hcb_lt : c < coreBound := hcv.trans (canonical_lt_coreBound chain2Canon)
  have hle := phiOmega00_le_idxBelow_chain2 RnWilken313.presents_rows hcb_lt hcb hbd h2cb h2bd
  exact hle.trans ((idxBelow_mono hcv.le).trans_eq (idxBelow_eq_valueIndex chain2Canon))

/-- **`φ(ω, 0, 0) < canonicalAnswer 2`** unconditionally. -/
theorem phiOmega00_lt_canonicalAnswer : phiOmega00 < canonicalAnswer 2 :=
  phiOmega00_le_valueIndex_chain2.trans_lt (valueIndex_lt_answer chain2Canon)

/-- **`φ(ω, 0, 0) < unmarkedOrderType`** unconditionally. -/
theorem phiOmega00_lt_unmarkedOrderType : phiOmega00 < unmarkedOrderType := by
  rw [← RnCanonicalOrderTypeLaws.canonicalAnswer_two_eq_unmarkedOrderType]
  exact phiOmega00_lt_canonicalAnswer

end LogicUnity.CrossRepo.RnTernaryVeblen

#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.gamma0_lt_phiOmega00
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.P_chain_upgrade
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.chain2_P
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.P_alt_reflect
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.dom
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.rank
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.rank_idx
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.veblen_dvd_patBase
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.veblen_dvd_idxBelow_patBase
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.sec_dvd_P
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.sec_dvd_idxBelow_P
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.phiOmega00_dvd_chain2
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.phiOmega00_le_chain2
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.phiOmega00_dvd_idxBelow_chain2
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.phiOmega00_le_idxBelow_chain2
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.chain2Code_pattern
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.phiOmega00_lt_chain2Value
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.phiOmega00_le_valueIndex_chain2
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
#print axioms LogicUnity.CrossRepo.RnTernaryVeblen.phiOmega00_lt_unmarkedOrderType
