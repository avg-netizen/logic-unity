import LogicUnity.CrossRepo.ReflectionLeastSelectors

/-! Uniform arithmetic for proposed higher-scale intervals.
For depth beyond two this is geometry, not native classification. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleGeometry

open Ordinal Order
open TransfiniteWaveInduction (rho)
abbrev O := Ordinal.{0}

noncomputable def width (h : ℕ) : O := rho^((h+1:ℕ):O)

theorem width_pos (h : ℕ) : 0 < width h := opow_pos _ WaveGeometry.rho_pos

theorem width_limit (h : ℕ) : IsSuccLimit (width h) := by
  unfold width
  rw [Nat.cast_succ,opow_add_one]
  exact isSuccLimit_mul_right (opow_pos _ WaveGeometry.rho_pos) WaveGeometry.rho_limit

theorem width_product (h k : ℕ) : width (h+k+1)=width h*width k := by
  rw [width,width,width,←opow_add]
  congr 1
  simp only [Nat.cast_add,Nat.cast_one]
  have hn : h+k+1+1 = h+1+(k+1) := by omega
  exact_mod_cast hn

theorem width_factor {h k : ℕ} (hk : h < k) : ∃ d, width k=width h*width d := by
  refine ⟨k-h-1,?_⟩
  have eq : h+(k-h-1)+1=k := by omega
  rw [←width_product,eq]

noncomputable def low (h : ℕ) (i : O) : O := width h*(2*i+1)
noncomputable def high (h : ℕ) (i : O) : O := width h*(2*i+2)

theorem low_lt_high (h : ℕ) (i : O) : low h i < high h i := by
  apply (isNormal_mul_right (width_pos h)).strictMono
  rw [show (2:O)=1+1 by norm_num,←add_assoc]
  exact lt_add_one _

private theorem two_pos : (0:O) < 2 := by exact_mod_cast (show (0:ℕ) < 2 by decide)

theorem separated {h : ℕ} {i j : O} (ij : i < j) : high h i < low h j := by
  apply (isNormal_mul_right (width_pos h)).strictMono
  have h := (isNormal_mul_right two_pos).strictMono.monotone (add_one_le_iff.mpr ij)
  rw [mul_add,mul_one] at h
  exact h.trans_lt (lt_add_one _)

theorem long_coordinates {h k : ℕ} (hk : h < k) (j : O) :
    ∃ a b, IsSuccLimit a ∧ IsSuccLimit b ∧ low k j=width h*a ∧ high k j=width h*b := by
  obtain ⟨d,e⟩ := width_factor hk
  refine ⟨width d*(2*j+1),width d*(2*j+2),?_,?_,?_,?_⟩
  · exact isSuccLimit_mul_left (width_limit d) (zero_le.trans_lt (lt_add_of_pos_right _ one_pos))
  · exact isSuccLimit_mul_left (width_limit d) (zero_le.trans_lt (lt_add_of_pos_right _ two_pos))
  · rw [low,e,mul_assoc]
  · rw [high,e,mul_assoc]

private theorem succ_before_limit {q b : O} (lim : IsSuccLimit b) (lt : q < b) : q+1 < b := by
  rw [←succ_eq_add_one]
  exact lim.isSuccPrelimit.succ_lt lt

private theorem succ_not_limit {q b : O} (lim : IsSuccLimit b) : q+1≠b := by
  intro eq
  have h := succ_before_limit lim (eq ▸ lt_add_one q)
  rw [eq] at h
  exact (lt_irrefl _) h

/-- A smaller-scale interval never crosses or shares a boundary with
a larger-scale interval. The larger endpoints have limit quotients
on the smaller grid. -/
theorem cross_scale {h k : ℕ} (hk : h < k) (i j : O) :
    high h i < low k j ∨ high k j < low h i ∨
      (low k j < low h i ∧ high h i < high k j) := by
  obtain ⟨a,b,la,lb,he,re⟩ := long_coordinates hk j
  let w := width h
  let q : O := 2*i+1
  have hm : low h i=w*q := rfl
  have rm : high h i=w*(q+1) := by
    change width h*(2*i+2)=width h*((2*i+1)+1)
    rw [add_assoc,show (1:O)+1=2 by norm_num]
  have order := (isNormal_mul_right (width_pos h)).strictMono
  have qa : q≠a := succ_not_limit la
  have qb : q≠b := succ_not_limit lb
  rw [he,re,hm,rm]
  rcases lt_or_gt_of_ne qa with smaller|larger
  · exact Or.inl (order (succ_before_limit la smaller))
  · rcases lt_or_gt_of_ne qb with inside|outside
    · exact Or.inr (Or.inr ⟨order larger,order (succ_before_limit lb inside)⟩)
    · exact Or.inr (Or.inl (order outside))

/-- The local least selector dominates every placement of the
required minimum scale or a larger one. -/
theorem least_against_larger {h k : ℕ} (hk : h ≤ k) {t j : O} (fit : t < low k j) :
    LeastSelectors.head (width h) t ≤ low k j ∧ LeastSelectors.roof (width h) t ≤ high k j := by
  rcases lt_or_eq_of_le hk with lt|rfl
  · obtain ⟨a,_,la,_,he,_⟩ := long_coordinates lt j
    have r : LeastSelectors.roof (width h) t < low k j := by
      rw [he] at fit ⊢
      exact LeastSelectors.below_limit_boundary (width_pos h) la fit
    exact ⟨(LeastSelectors.roof_after_head _ _ (width_pos h)).le.trans r.le,
      r.le.trans (low_lt_high k j).le⟩
  · exact LeastSelectors.same_scale_le (width_pos _) fit

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleGeometry

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleGeometry.cross_scale
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleGeometry.least_against_larger
