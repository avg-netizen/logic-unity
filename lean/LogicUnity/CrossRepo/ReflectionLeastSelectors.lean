import LogicUnity.CrossRepo.ReflectionTwoScaleLeast

/-! Pointwise least placement of a required endpoint pair after a pin.
This includes competing realizations at the larger of the two
native scales, not just comparisons within a fixed scale. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LeastSelectors

open Ordinal Order TwoScaleCore
open TransfiniteWaveInduction (rho cutoff D H D_succ D_mono)
abbrev O := Ordinal.{0}

noncomputable def slot (w t : O) : O :=
  (t/w)/2 + if (t/w)%2=0 then 0 else 1

noncomputable def head (w t : O) : O := w*(2*slot w t+1)
noncomputable def roof (w t : O) : O := w*(2*slot w t+2)

private theorem two_pos : (0:O) < 2 := by exact_mod_cast (show (0:ℕ) < 2 by decide)

private theorem two_normal : IsNormal (fun a : O => 2*a) := isNormal_mul_right two_pos

private theorem small_rem (q : O) : q%2=0 ∨ q%2=1 := by
  have lt : q%2<1+1 := by rw [show (1:O)+1=2 by norm_num]; exact mod_lt q two_pos.ne'
  rcases lt_or_eq_of_le (lt_add_one_iff.mp lt) with h|e
  · exact Or.inl (lt_one_iff.mp h)
  · exact Or.inr e

private theorem quotient_strict (q : O) :
    q < 2*(q/2 + if q%2=0 then 0 else 1)+1 := by
  have split := div_add_mod q (2:O)
  rcases small_rem q with r|r
  · rw [r,add_zero] at split
    have e : 2*(q/2 + if q%2=0 then 0 else 1)+1=q+1 := by
      rw [r,if_pos rfl,add_zero,split]
    rw [e]
    exact lt_add_one q
  · rw [r] at split
    have e : 2*(q/2 + if q%2=0 then 0 else 1)+1=q+2 := by
      rw [r,if_neg (by norm_num : (1:O)≠0),mul_add,mul_one]
      conv_rhs => rw [←split]
      rw [add_assoc,add_assoc]
      norm_num
    rw [e]
    exact lt_add_of_pos_right _ two_pos

theorem head_after (w t : O) (wp : 0 < w) : t < head w t :=
  (lt_mul_iff_div_lt wp.ne').mpr (quotient_strict (t/w))

theorem roof_after_head (w t : O) (wp : 0 < w) : head w t < roof w t :=
  (isNormal_mul_right wp).strictMono (by
    rw [show (2:O)=1+1 by norm_num,←add_assoc]
    exact lt_add_one _)

theorem same_scale_le {w t j : O} (wp : 0 < w) (fit : t < w*(2*j+1)) :
    head w t ≤ w*(2*j+1) ∧ roof w t ≤ w*(2*j+2) := by
  let q := t/w
  have qj : q < 2*j+1 := (lt_mul_iff_div_lt wp.ne').mp fit
  have split := div_add_mod q (2:O)
  have idx : slot w t ≤ j := by
    change q/2+(if q%2=0 then 0 else 1) ≤ j
    rcases small_rem q with r|r
    · rw [r,if_pos rfl,add_zero]
      by_contra! lt
      rw [r,add_zero] at split
      have h := two_normal.strictMono.monotone (add_one_le_iff.mpr lt)
      rw [mul_add,mul_one,split] at h
      have l : 2*j+1 < 2*j+2 := by
        rw [show (2:O)=1+1 by norm_num,←add_assoc]
        exact lt_add_one _
      exact (not_lt_of_ge (l.le.trans h)) qj
    · rw [r,if_neg (by norm_num : (1:O)≠0)]
      apply add_one_le_iff.mpr
      by_contra! le
      rw [r] at split
      have le' := add_le_add_left (two_normal.strictMono.monotone le) (1:O)
      rw [split] at le'
      exact (not_lt_of_ge le') qj
  exact ⟨(isNormal_mul_right wp).strictMono.monotone
      (add_le_add_left (two_normal.strictMono.monotone idx) _),
    (isNormal_mul_right wp).strictMono.monotone
      (add_le_add_left (two_normal.strictMono.monotone idx) _)⟩

/-- A strictly later limit cell boundary leaves room for the entire
least pair, not just for its head. -/
theorem below_limit_boundary {w t b : O} (wp : 0 < w) (lim : IsSuccLimit b) (fit : t < w*b) :
    roof w t < w*b := by
  let q := t/w
  have qb : q < b := (lt_mul_iff_div_lt wp.ne').mp fit
  have mul := (mul_div_le q (2:O)).trans_lt qb
  have b4 : 2*(q/2)+4 < b := by
    have r1 := lim.isSuccPrelimit.succ_lt mul
    have r2 := lim.isSuccPrelimit.succ_lt r1
    have r3 := lim.isSuccPrelimit.succ_lt r2
    have r4 := lim.isSuccPrelimit.succ_lt r3
    simpa only [succ_eq_add_one,add_assoc,show (1:O)+(1+(1+1))=4 by norm_num] using r4
  have up : slot w t ≤ q/2+1 := by
    change q/2+(if q%2=0 then 0 else 1) ≤ _
    split <;> simp
  have mulup := add_le_add_left (two_normal.strictMono.monotone up) (2:O)
  rw [mul_add,mul_one,add_assoc,show (2:O)+2=4 by norm_num] at mulup
  exact (isNormal_mul_right wp).strictMono (mulup.trans_lt b4)

theorem ordinary_head (j : O) : H j=rho*(2*j+1) := by
  rw [H,D,mul_add,mul_one]

theorem ordinary_roof (j : O) : D (j+1)=rho*(2*j+2) := by
  rw [D,mul_add 2 j 1,mul_one]

theorem double_D (j : O) : 2*D j=D j := by
  rw [D,←mul_assoc,show 2*rho=rho from WaveGeometry.two_mul_rho]

theorem long_head_as_limit (j : O) : D (center j)=rho*center j := by
  unfold center
  rw [D,mul_add,double_D,show 2*rho=rho from WaveGeometry.two_mul_rho]

theorem theta_eq : cutoff=rho*rho := by
  change D rho=rho*rho
  rw [D,show 2*rho=rho from WaveGeometry.two_mul_rho]

theorem macro_grid (j : O) : G j=cutoff*(2*j) := by
  change D (D j)=_
  rw [D,double_D,D,←mul_assoc,theta_eq]

theorem long_head (j : O) : D (center j)=cutoff*(2*j+1) := by
  have h : D (center j)=G j+cutoff := by
    rw [long_head_as_limit,center,mul_add,←theta_eq,G]
    congr 1
    conv_rhs => rw [D]
    rw [double_D]
  rw [h,macro_grid,mul_add,mul_one]

theorem long_roof (j : O) : G (j+1)=cutoff*(2*j+2) := by
  rw [macro_grid,mul_add 2 j 1,mul_one]

theorem small_end (t : O) : Ends (head rho t) (roof rho t) := by
  exact Or.inl ⟨slot rho t,(ordinary_roof _).symm,(ordinary_head _).symm⟩

theorem large_end (t : O) : Ends (head cutoff t) (roof cutoff t) := by
  exact Or.inr ⟨slot cutoff t,(long_roof _).symm,(long_head _).symm⟩

/-- If no positive nesting forces a long wave, the first ordinary
wave is pointwise least even among possible long alternatives. -/
theorem place_small_le {t a c : O} (ta : t < a) (endp : Ends a c) :
    head rho t ≤ a ∧ roof rho t ≤ c := by
  rcases endp with ⟨j,rfl,rfl⟩|⟨j,rfl,rfl⟩
  · rw [ordinary_head,ordinary_roof]
    exact same_scale_le WaveGeometry.rho_pos (by rwa [←ordinary_head])
  · have h : roof rho t < rho*center j := below_limit_boundary WaveGeometry.rho_pos (center_lim j)
        (by rwa [←long_head_as_limit] : t < rho*center j)
    rw [←long_head_as_limit] at h
    have ac : D (center j) < G (j+1) := D_mono (center_before_stop j)
    exact ⟨(roof_after_head _ _ WaveGeometry.rho_pos).le.trans h.le,(h.trans ac).le⟩

theorem place_large_le {t a c : O} (ta : t < a)
    (endp : ∃ j, c=G (j+1) ∧ a=D (center j)) :
    head cutoff t ≤ a ∧ roof cutoff t ≤ c := by
  obtain ⟨j,rfl,rfl⟩ := endp
  rw [long_head,long_roof]
  exact same_scale_le FirstLongWave.cutoff_pos (by rwa [←long_head])

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LeastSelectors

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LeastSelectors.place_small_le
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.LeastSelectors.place_large_le
