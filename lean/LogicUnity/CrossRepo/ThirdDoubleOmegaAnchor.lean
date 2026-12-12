import LogicUnity.CrossRepo.TwoAnchorSecondBandWhole

/-! The successor rule carries the whole lower double-omega band.
Its diagonal puts a third copy of the original anchor in the cut. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem anchoredDoubleOmega_diagonal_step : DiagonalStep anchoredDoubleOmegaRange := by
  constructor
  · intro f _ _
    exact isNormal_derivFamily _
  · intro f nf fp i
    let a := anchoredDoubleOmegaRange f i
    have H : ∀ n, finiteOmegaCarry n f a=a :=
      (mem_range_derivFamily (fun n=>(finiteOmegaCarry_diagonal n).1 nf fp)).mp ⟨i,rfl⟩
    change f a=a
    calc f a=f (finiteOmegaCarry 0 f a) := congrArg f (H 0).symm
      _=finiteOmegaCarry 0 f a := (finiteOmegaCarry_diagonal 0).2 nf fp a
      _=a := H 0

private noncomputable abbrev base := twoAnchorSourcesRange 0

private theorem base_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(base i)=base i := (two_anchor_sources_endpoint hR 0).eps i

private theorem base_normal (hR : presents (·≤1) true R) : IsNormal base :=
  (two_anchor_sources_endpoint hR 0).normal

private theorem base_pos (hR : presents (·≤1) true R) : 0<base 0 :=
  epsilon_pos (base_eps hR 0)

noncomputable def secondBandStage : O→O→O := rangeHierarchy anchoredDoubleOmegaRange base

theorem secondBandStage_normal (hR : presents (·≤1) true R) (u : O) :
    IsNormal (secondBandStage u) :=
  (rangeHierarchy_stages anchoredDoubleOmega_diagonal_step (base_normal hR) (base_pos hR) u).1

theorem secondBandStage_eps (hR : presents (·≤1) true R) (u i : O) :
    (ω:O)^(secondBandStage u i)=secondBandStage u i := by
  rcases eq_zero_or_pos u with rfl|up
  · rw [secondBandStage,rangeHierarchy_zero]
    exact base_eps hR i
  · have H := (rangeHierarchy_stages anchoredDoubleOmega_diagonal_step
      (base_normal hR) (base_pos hR) u).2.2 0 up i
    rw [rangeHierarchy_zero] at H
    change base (secondBandStage u i)=secondBandStage u i at H
    simpa only [H] using base_eps hR (secondBandStage u i)

theorem secondBandStage_base (hR : presents (·≤1) true R) (u : O) :
    EpsilonBase (secondBandStage u) :=
  ⟨secondBandStage_normal hR u,epsilon_pos (secondBandStage_eps hR u 0),
    fun i h=>h ▸ secondBandStage_eps hR u i⟩

private theorem second_band_limit_iff (hR : presents (·≤1) true R)
    {u a : O} (lim : IsSuccLimit u) :
    a∈Set.range (secondBandStage u) ↔ ∀ v<u,a∈Set.range (secondBandStage v) := by
  have unbd : ¬ BddAbove {z | ∀ v<u,z∈Set.range (secondBandStage v)} := by
    rintro ⟨b,hb⟩
    let y := secondBandStage u (Order.succ b)
    have ge : Order.succ b≤y := (secondBandStage_normal hR u).strictMono.le_apply
    have mem : y∈{z | ∀ v<u,z∈Set.range (secondBandStage v)} := fun j hj=>
      ⟨y,(rangeHierarchy_stages anchoredDoubleOmega_diagonal_step
        (base_normal hR) (base_pos hR) u).2.2 j hj (Order.succ b)⟩
    exact (Order.lt_succ b).not_ge (ge.trans (hb mem))
  rw [secondBandStage,rangeHierarchy_limit _ _ lim]
  change a∈Set.range (enumOrd {z | ∀ v<u,z∈Set.range (secondBandStage v)}) ↔ _
  rw [range_enumOrd unbd]
  rfl

theorem two_anchor_second_band_coefficients (hR : presents (·≤1) true R) (u a : O)
    (ea : (ω:O)^a=a) (ua : u≤a) :
    R 1 a (twoAnchorSecondBand u a) ↔ a∈Set.range (secondBandStage u) := by
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [secondBandStage,rangeHierarchy_zero,twoAnchorSecondBand,anchorCopiesSecondBand,mul_zero,add_zero]
    simpa [doubleOmegaCopiesSource] using (two_anchor_sources_endpoint hR 0).base ea (epsilon_pos ea)
  | add_one u ih =>
    have uA : u<a := by
      rw [←Order.succ_eq_add_one] at ua
      exact (Order.lt_succ u).trans_le ua
    have E : twoAnchorSecondBand (u+1) a=twoAnchorSecondBand u a+omegaMultiplePower a 2 := by
      simp only [twoAnchorSecondBand,anchorCopiesSecondBand,mul_add,mul_one,add_assoc]
    rw [E,secondBandStage,rangeHierarchy_succ]
    exact two_anchor_second_band_whole hR u (secondBandStage_base hR u) (secondBandStage_eps hR u)
      (fun {x} ex fl=>ih x ex fl.le) ea uA
  | limit u lu ih =>
    rw [second_band_limit_iff hR lu]
    let M := (isNormal_add_right (doubleOmegaCopies 2 a)).comp
      (isNormal_mul_right ((epsilon_pos ea).trans (omegaMultiplePower_gt_source ea (by decide : 0<(2:ℕ)))))
    have A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
    have eq : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
      simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
    have lo : a<doubleOmegaCopies 2 a := eq.symm ▸ A.trans_le le_self_add
    constructor
    · intro H j ju
      exact (ih j ju a ea (ju.le.trans ua)).mp
        (rowOne_between hR le_rfl (lo.le.trans le_self_add) (M.monotone ju.le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      apply rowOne_right_at_limit hR le_rfl (lo.trans_le le_self_add)
        (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
      intro x ax xu
      obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lu).mp xu
      exact rowOne_between hR le_rfl ax xj.le
        ((ih j ju a ea (ju.le.trans ua)).mpr (H j ju))

noncomputable def secondBandDiagonal (u : O) : O := secondBandStage u 0

theorem secondBandDiagonal_normal (hR : presents (·≤1) true R) : IsNormal secondBandDiagonal :=
  rangeHierarchy_diag_normal anchoredDoubleOmega_diagonal_step (base_normal hR) (base_pos hR)

noncomputable def thirdDoubleOmegaAnchorRange : O→O := deriv secondBandDiagonal

theorem third_double_omega_anchor_iff (hR : presents (·≤1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopies 3 a) ↔ a∈Set.range thirdDoubleOmegaAnchorRange := by
  have E : doubleOmegaCopies 3 a=twoAnchorSecondBand a a := by
    have W : omegaMultiplePower a 2*a=doubleOmegaAnchor a := by
      rw [doubleOmegaAnchor,show (1:ℕ)=0+1 by rfl,multipleSuccessorPower_step,multipleSuccessorPower_zero]
    rw [twoAnchorSecondBand,anchorCopiesSecondBand,W]
    change doubleOmegaAnchor a*(3:O)=doubleOmegaAnchor a*(2:O)+doubleOmegaAnchor a
    rw [show (3:O)=2+1 by norm_num,mul_add,mul_one]
  rw [E,two_anchor_second_band_coefficients hR a a ea le_rfl,thirdDoubleOmegaAnchorRange,
    mem_range_deriv (secondBandDiagonal_normal hR)]
  refine ⟨?_,fun h=>⟨0,h⟩⟩
  rintro ⟨i,ie⟩
  exact le_antisymm ((secondBandStage_normal hR a).monotone (zero_le : (0:O) ≤ i) |>.trans_eq ie)
    (secondBandDiagonal_normal hR).strictMono.le_apply

noncomputable def thirdDoubleOmegaAnchorMinimum : O := thirdDoubleOmegaAnchorRange 0

theorem thirdDoubleOmegaAnchorRange_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(thirdDoubleOmegaAnchorRange i)=thirdDoubleOmegaAnchorRange i := by
  let a := thirdDoubleOmegaAnchorRange i
  have F : secondBandDiagonal a=a := deriv_fp (secondBandDiagonal_normal hR) i
  have ea := secondBandStage_eps hR a 0
  change (ω:O)^(secondBandDiagonal a)=secondBandDiagonal a at ea
  rwa [F] at ea

theorem thirdDoubleOmegaAnchorMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (doubleOmegaCopies 3 a)} thirdDoubleOmegaAnchorMinimum := by
  have ea := thirdDoubleOmegaAnchorRange_eps hR 0
  refine ⟨⟨ea,(third_double_omega_anchor_iff hR ea).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro b ⟨eb,reach⟩
  obtain ⟨j,rfl⟩ := (third_double_omega_anchor_iff hR eb).mp reach
  exact (isNormal_deriv _).monotone zero_le

theorem twoAnchorDoubleOmegaTailMinimum_lt_third (hR : presents (·≤1) true R) :
    twoAnchorDoubleOmegaTailMinimum<thirdDoubleOmegaAnchorMinimum := by
  let a := thirdDoubleOmegaAnchorMinimum
  have F : secondBandDiagonal a=a := deriv_fp (secondBandDiagonal_normal hR) 0
  have ea := (thirdDoubleOmegaAnchorMinimum_least hR).1.1
  have EQ : secondBandDiagonal 1=twoAnchorDoubleOmegaTailMinimum := by
    rw [secondBandDiagonal,secondBandStage,show (1:O)=0+1 by simp,rangeHierarchy_succ,rangeHierarchy_zero]
    rfl
  exact EQ ▸ ((secondBandDiagonal_normal hR).strictMono
    (one_lt_omega0.trans (omega_lt_of_epsilon ea))).trans_eq F

theorem thirdDoubleOmegaAnchorMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    thirdDoubleOmegaAnchorMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principle : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have A : doubleOmegaAnchor a<b :=
    (multipleSuccessorPower_lt_next ep 2 1).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  have E : doubleOmegaCopies 3 a=doubleOmegaAnchor a+doubleOmegaAnchor a+doubleOmegaAnchor a := by
    simp only [doubleOmegaCopies,show ((3:ℕ):O)=1+1+1 by norm_num,mul_add,mul_one]
  have high : doubleOmegaCopies 3 a<b := by rw [E]; exact principle (principle A A) A
  have lo : a≤doubleOmegaCopies 3 a := by
    rw [E]
    exact (epsilon_lt_multipleSuccessorPower ep (by decide : 0<(2:ℕ)) 1).le.trans
      (le_self_add.trans le_self_add)
  exact (thirdDoubleOmegaAnchorMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl lo high.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.third_double_omega_anchor_iff

#print axioms LogicUnity.CrossRepo.twoAnchorDoubleOmegaTailMinimum_lt_third
#print axioms LogicUnity.CrossRepo.thirdDoubleOmegaAnchorMinimum_le_of_iv6
