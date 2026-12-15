import LogicUnity.CrossRepo.ReflectionTwoScaleExact

/-! Lower bounds for actual signed realizations in the complete
two-scale region, beginning with the nested five-pin pattern. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleLeast

open Ordinal Order WaveBoundary TwoScaleCore TwoScaleExact
open TransfiniteWaveInduction (rho cutoff D H D_mono D_zero H_lt_next)
open FirstLongWave (target below_target)
open FirstLongExact (exact_long_roof canonical_first_nesting)

abbrev O := Ordinal.{0}

theorem ordinary_end_not_nested {a b c d : O} (ab : a < b) (dc : d < c)
    (bd : b < d) (outer : Ends a c) (inner : Ends b d) :
    ∃ j, c=G (j+1) ∧ a=D (center j) := by
  rcases outer with ⟨j,jc,ja⟩|long
  · have dj : D j < a := ja.symm ▸ TransfiniteWaveInduction.H_gt_D j
    obtain ⟨i,id⟩ : ∃ i, D i=d := by
      rcases inner with ⟨k,e,_⟩|⟨k,e,_⟩
      · exact ⟨k+1,e.symm⟩
      · exact ⟨D (k+1),e.symm⟩
    have ji : j < i := D_mono.lt_iff_lt.mp (id.symm ▸ dj.trans (ab.trans bd))
    have ij : i < j+1 := D_mono.lt_iff_lt.mp (id.symm ▸ jc ▸ dc)
    exact ((not_lt_of_ge (add_one_le_iff.mpr ji)) ij).elim
  · exact long

theorem no_nested_long {a b c d : O} {j : O} (ab : a < b) (bd : b < d)
    (dc : d < c) (outerH : a=D (center j)) (outerR : c=G (j+1))
    (inner : Ends b d) : ∃ k, d=D (k+1) ∧ b=H k := by
  rcases inner with ordinary|⟨k,kd,_⟩
  · exact ordinary
  · have kj : k+1 < j+1 := G_mono.lt_iff_lt.mp (kd ▸ outerR ▸ dc)
    have dt : d ≤ G j := kd.symm ▸ G_mono.monotone (lt_add_one_iff.mp kj)
    have gj : G j < a := by
      rw [outerH]
      exact D_mono (lt_add_of_pos_right _ WaveGeometry.rho_pos)
    exact ((not_lt_of_ge dt) (gj.trans (ab.trans bd))).elim

structure Nested where
  a : O
  b : O
  p : O
  d : O
  c : O
  ab : a < b
  bp : b < p
  pd : p < d
  dc : d < c
  cap : c ≤ G rho
  outer : Fact [a,p,c] 2
  inner : Fact [b,p,d] 2

theorem target_eq : target=G 1 := by simp [target,G,D]

theorem h_mono : Monotone H := fun _ _ h =>
  add_le_add_left (D_mono.monotone h) _

noncomputable def least : Nested := by
  have ca := canonical_first_nesting
  have bp : H rho < H rho+1 := lt_add_one _
  have pd : H rho+1 < D (rho+1) := by
    rw [TransfiniteWaveInduction.D_succ]
    exact (isNormal_add_right _).strictMono
      (one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0))
  have pc := pd.trans ca.2.1
  have ap := ca.1.trans bp
  have one : (1:O) ≤ rho := (one_lt_omega0.trans_le (Ordinal.right_le_opow ω one_lt_omega0)).le
  refine ⟨cutoff,H rho,H rho+1,D (rho+1),target,ca.1,bp,pd,ca.2.1,?_,?_,ca.2.2.2⟩
  · rw [target_eq]; exact G_mono.monotone one
  · exact (exact_long_roof rfl).mpr ⟨by simp [ap,pc,ap.trans pc],rfl,by decide,rfl⟩

/-- No other five-pin realization in the full two-scale region has
a smaller value at any of the five coordinates. -/
theorem least_nested (s : Nested) :
    least.a ≤ s.a ∧ least.b ≤ s.b ∧ least.p ≤ s.p ∧ least.d ≤ s.d ∧ least.c ≤ s.c := by
  obtain ⟨_,_,_,a,ha,outer⟩ := (exact_two_scale s.c s.cap _ _ rfl).mp s.outer
  obtain ⟨_,_,_,b,hb,inner⟩ := (exact_two_scale s.d (s.dc.le.trans s.cap) _ _ rfl).mp s.inner
  have aa : s.a=a := Option.some.inj ha
  have bb : s.b=b := Option.some.inj hb
  rw [←aa] at outer
  rw [←bb] at inner
  obtain ⟨j,jc,ja⟩ := ordinary_end_not_nested s.ab s.dc (s.bp.trans s.pd) outer inner
  obtain ⟨k,kd,kb⟩ := no_nested_long s.ab (s.bp.trans s.pd) s.dc ja jc inner
  have la : cutoff ≤ s.a := by
    rw [ja]
    exact D_mono.monotone (le_add_self : rho ≤ D j+rho)
  have kr : rho ≤ k := by
    by_contra! h
    have p : H k < cutoff := (H_lt_next k).trans_le (D_mono.monotone (add_one_le_iff.mpr h))
    exact not_lt_of_ge (la.trans s.ab.le) (kb.symm ▸ p)
  have lh : H rho ≤ s.b := by rw [kb]; exact h_mono kr
  have lp : H rho+1 ≤ s.p := add_one_le_iff.mpr (lh.trans_lt s.bp)
  have ld : D (rho+1) ≤ s.d := by
    rw [kd]
    exact D_mono.monotone (add_le_add_left kr _)
  have lc : target ≤ s.c := by
    rw [target_eq,jc]
    exact G_mono.monotone (le_add_self : (1:O) ≤ j+1)
  exact ⟨la,lh,lp,ld,lc⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleLeast

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleLeast.least_nested
