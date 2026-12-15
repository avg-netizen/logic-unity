import LogicUnity.CrossRepo.ReflectionFiniteScaleGrid

/-! Uniform translation of lower-scale row endpoints between
right-closed cells at the next scale. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleTranslation
open Ordinal Order FiniteScaleGeometry FiniteScaleGrid
abbrev O := Ordinal.{0}

theorem aligned {h k : ℕ} (hk : h ≤ k) (i : O) :
    ∃ j, grid k i=grid h j := by
  rcases lt_or_eq_of_le hk with lt|rfl
  · obtain ⟨d,wd⟩ := width_factor lt
    have dvd : (ω:O)∣width d :=
      isSuccPrelimit_iff_omega0_dvd.mp (width_limit d).isSuccPrelimit
    have absorb : 2*width d=width d := Ordinal.mul_omega0_dvd
      (by exact_mod_cast (show (0:ℕ) < 2 by decide))
      (by exact_mod_cast (natCast_lt_omega0 2)) dvd
    refine ⟨width d*(2*i),?_⟩
    rw [grid,grid,wd,mul_assoc,←mul_assoc (2:O) (width d),absorb]
  · exact ⟨i,rfl⟩

theorem low_translate (h : ℕ) (j i : O) :
    grid h j+low h i=low h (j+i) := by
  rw [grid,low,low,mul_add (2:O),add_assoc,mul_add (width h) (2*j) (2*i+1)]

theorem high_translate (h : ℕ) (j i : O) :
    grid h j+high h i=high h (j+i) := by
  rw [grid,high,high,mul_add (2:O),add_assoc,mul_add (width h) (2*j) (2*i+2)]

theorem index_after {h : ℕ} {j i : O} (inside : grid h j ≤ low h i) : j ≤ i := by
  by_contra! ij
  have two : (0:O) < 2 := by exact_mod_cast (show (0:ℕ) < 2 by decide)
  have bound := (isNormal_mul_right two).strictMono.monotone (add_one_le_iff.mpr ij)
  rw [mul_add,mul_one] at bound
  have before : 2*i+1 < 2*j :=
    (by
      apply lt_of_lt_of_le _ bound
      rw [show (2:O)=1+1 by norm_num,←add_assoc]
      exact lt_add_one _)
  exact (not_lt_of_ge inside) ((isNormal_mul_right (width_pos h)).strictMono before)

/-- Endpoint coordinates in any aligned later block are precisely
the translated lower-scale coordinates, in both directions. -/
theorem translated_pair_iff {h k : ℕ} (hk : h ≤ k) (j : O) {a c : O}
    (start : grid k j ≤ a) :
    (∃ i, a=low h i ∧ c=high h i) ↔
      ∃ i, a=grid k j+low h i ∧ c=grid k j+high h i := by
  obtain ⟨b,eq⟩ := aligned hk j
  rw [eq] at start ⊢
  constructor
  · rintro ⟨i,ha,hc⟩
    have bi : b ≤ i := index_after (ha ▸ start)
    let r := i-b
    have sum : b+r=i := Ordinal.add_sub_cancel_of_le bi
    refine ⟨r,?_,?_⟩
    · rwa [low_translate,sum]
    · rwa [high_translate,sum]
  · rintro ⟨i,ha,hc⟩
    exact ⟨b+i,ha.trans (low_translate _ _ _),hc.trans (high_translate _ _ _)⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleTranslation

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleTranslation.translated_pair_iff
