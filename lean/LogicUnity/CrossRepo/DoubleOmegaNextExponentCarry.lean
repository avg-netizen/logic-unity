import LogicUnity.CrossRepo.DoubleOmegaAnchorScalarBoundary
import LogicUnity.CrossRepo.AnchoredDoubleOmegaAbove

/-! Reenter the entire W-coefficient chart above the newly
calibrated next exponent. Its moving endpoint is a full original
anchor, not just a fixed lower coefficient. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem multiple_successor_held_coefficients (hR : presents (·≤1) true R) {j : ℕ} (jp : 0<j)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B : ∀ {a : O}, (ω:O)^a=a → (R 1 a (multipleSuccessorPower a 2 j) ↔ a∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (ua : u≤a) :
    R 1 a (multipleSuccessorPower a 2 j+omegaMultiplePower a 2*u) ↔
      a∈Set.range (anchorBandStages f u) := by
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [anchorBandStages,rangeHierarchy_zero,mul_zero,add_zero]
    exact B ea
  | add_one u ih =>
    rw [anchorBandStages,rangeHierarchy_succ]
    rcases eq_zero_or_pos u with rfl|up
    · rw [zero_add,mul_one,rangeHierarchy_zero]
      have H := anchored_double_omega_power hR
        (A:=fun a=>multipleSuccessorPower a 2 j)
        (fun e=>(epsilon_lt_multipleSuccessorPower e (by decide : 0<(2:ℕ)) j).le)
        (multiple_successor_upper_band_carry hR (by decide) jp 0) hf fe B ea
      simpa only [omegaMultiplePower,Nat.cast_two] using H
    · have U : u<a := (lt_add_one u).trans_le ua
      obtain ⟨b,e⟩ := epsilon_range_stages_base anchoredDoubleOmega_diagonal_step hf fe u
      have H := anchored_double_omega_successor_coefficient hR jp up b e
        (fun {x} ex ux=>by simpa only [omegaMultiplePower,Nat.cast_two] using ih x ex ux.le)
        ea U
      simpa only [omegaMultiplePower,Nat.cast_two] using H
  | limit u lu ih =>
    rw [anchorBandStages,epsilon_range_stages_limit anchoredDoubleOmega_diagonal_step hf lu]
    have alo := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j
    let M := (isNormal_add_right (multipleSuccessorPower a 2 j)).comp
      (isNormal_mul_right ((epsilon_pos ea).trans (omegaMultiplePower_gt_source ea (by decide : 0<(2:ℕ)))))
    constructor
    · intro H v vu
      exact (ih v vu a ea (vu.le.trans ua)).mp
        (rowOne_between hR le_rfl (alo.le.trans le_self_add) (M.monotone vu.le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      apply rowOne_right_at_limit hR le_rfl (alo.trans_le le_self_add)
        (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
      intro y ay yu
      obtain ⟨v,vu,yv⟩ := (M.lt_iff_exists_lt lu).mp yu
      exact rowOne_between hR le_rfl ay yv.le
        ((ih v vu a ea (vu.le.trans ua)).mpr (H v vu))

theorem multiple_successor_held_anchor (hR : presents (·≤1) true R) {j : ℕ} (jp : 0<j)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (B : ∀ {a : O}, (ω:O)^a=a → (R 1 a (multipleSuccessorPower a 2 j) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 2 j+doubleOmegaAnchor a) ↔
      a∈Set.range (anchorCountCarry f) := by
  have E : omegaMultiplePower a 2*a=doubleOmegaAnchor a := by
    rw [doubleOmegaAnchor,show (1:ℕ)=0+1 by rfl,multipleSuccessorPower_step,multipleSuccessorPower_zero]
  have H := multiple_successor_held_coefficients hR jp hf fe B a a ea le_rfl
  rw [E] at H
  have N := rangeHierarchy_diag_normal anchoredDoubleOmega_diagonal_step hf.normal hf.positive
  rw [H,anchorCountCarry,mem_range_deriv N]
  refine ⟨?_,fun e=>⟨0,e⟩⟩
  rintro ⟨i,e⟩
  exact le_antisymm
    (((anchorBandStages_normal hf a).monotone (show (0:O) ≤ i from zero_le)).trans_eq e)
    N.strictMono.le_apply

theorem anchorScalarDiagonal_base (hR : presents (·≤1) true R) : EpsilonBase anchorScalarDiagonal :=
  ⟨isNormal_deriv _,epsilon_pos (anchorScalarDiagonal_eps hR 0),
    fun a f=>f ▸ anchorScalarDiagonal_eps hR a⟩

noncomputable def nextExponentAnchorRange : O→O := anchorCountCarry anchorScalarDiagonal

theorem next_exponent_plus_anchor_iff (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 2 2+doubleOmegaAnchor a) ↔
      a∈Set.range nextExponentAnchorRange := by
  apply multiple_successor_held_anchor hR (by decide : 0<(2:ℕ)) (anchorScalarDiagonal_base hR)
    (anchorScalarDiagonal_eps hR) _ ea
  intro b eb
  rw [show multipleSuccessorPower b 2 2=doubleOmegaAnchor b*b from (multipleSuccessorPower_step 2 1)]
  exact double_omega_anchor_scalar_diagonal_iff hR eb

noncomputable def nextExponentAnchorMinimum : O := nextExponentAnchorRange 0

theorem nextExponentAnchorRange_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(nextExponentAnchorRange i)=nextExponentAnchorRange i := by
  have F := anchorCountCarry_diagonal.2 (anchorScalarDiagonal_base hR).normal
    (anchorScalarDiagonal_base hR).positive i
  simpa only [nextExponentAnchorRange,F] using anchorScalarDiagonal_eps hR (nextExponentAnchorRange i)

theorem nextExponentAnchorMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (multipleSuccessorPower a 2 2+doubleOmegaAnchor a)}
      nextExponentAnchorMinimum := by
  have ep := nextExponentAnchorRange_eps hR 0
  refine ⟨⟨ep,(next_exponent_plus_anchor_iff hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨ea,h⟩
  obtain ⟨i,rfl⟩ := (next_exponent_plus_anchor_iff hR ea).mp h
  exact (anchorCountCarry_diagonal.1 (anchorScalarDiagonal_base hR).normal
    (anchorScalarDiagonal_base hR).positive).monotone zero_le

theorem anchorScalarMinimum_lt_nextExponentAnchorMinimum (hR : presents (·≤1) true R) :
    anchorScalarMinimum<nextExponentAnchorMinimum := by
  have F := anchorCountCarry_diagonal.2 (anchorScalarDiagonal_base hR).normal
    (anchorScalarDiagonal_base hR).positive 0
  exact ((anchorScalarDiagonal_base hR).normal.strictMono
    (epsilon_pos (nextExponentAnchorRange_eps hR 0))).trans_eq F

theorem nextExponentAnchorMinimum_le_of_iv6 {a : O} (ha : iv6 a) : nextExponentAnchorMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have alo := epsilon_lt_multipleSuccessorPower ep (by decide : 0<(2:ℕ)) 2
  have H (j : ℕ) : multipleSuccessorPower a 2 j<b :=
    (multipleSuccessorPower_lt_next ep 2 j).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  exact (nextExponentAnchorMinimum_least hR).2 ⟨ep,
    rowOne_between hR le_rfl (alo.le.trans le_self_add) (principal (H 2) (H 1)).le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.multiple_successor_held_anchor
#print axioms LogicUnity.CrossRepo.anchorScalarMinimum_lt_nextExponentAnchorMinimum
#print axioms LogicUnity.CrossRepo.nextExponentAnchorMinimum_le_of_iv6
