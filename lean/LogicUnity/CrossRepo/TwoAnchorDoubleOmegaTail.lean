import LogicUnity.CrossRepo.TwoAnchorOmegaCoefficientRange
import LogicUnity.CrossRepo.AnchoredDoubleOmegaBoundary

/-! Plug the two-anchor polynomial witness into the anchored
upper-band carry. This closes the entire lower omega spectrum. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem two_anchor_upper_carry_seed (hR : presents (·≤1) true R) :
    HasAnchoredUpperCarry R (doubleOmegaCopies 2) 0 := by
  intro cs f hf fe base a ea ca
  have H := two_anchor_poly_omega_tail hR (UpperBand.polynomial 0 cs) hf fe
    (fun {x} ex fx=>by
      rw [UpperBand.polynomial_floor] at fx
      exact base ex fx) ea (by rwa [UpperBand.polynomial_floor])
  simpa only [UpperBand.eval,higherOmegaPower,Nat.cast_zero,add_zero,
    finiteOmegaCarry,omegaCarryStep_of_epsilonBase hf] using H

private noncomputable abbrev base := twoAnchorSourcesRange 0

private theorem base_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(base i)=base i := (two_anchor_sources_endpoint hR 0).eps i

private theorem base_epsilon (hR : presents (·≤1) true R) : EpsilonBase base :=
  ⟨(two_anchor_sources_endpoint hR 0).normal,epsilon_pos (base_eps hR 0),
    fun i h=>h ▸ base_eps hR i⟩

private theorem anchors_low {a : O} (ea : (ω:O)^a=a) : a≤doubleOmegaCopies 2 a := by
  have A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
  have E : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
    simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
  rw [E]
  exact A.le.trans le_self_add

private theorem anchor_seed (hR : presents (·≤1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopies 2 a) ↔ a∈Set.range base := by
  simpa [doubleOmegaCopiesSource] using (two_anchor_sources_endpoint hR 0).base ea (epsilon_pos ea)

theorem two_anchor_finite_omega_power (hR : presents (·≤1) true R)
    (n : ℕ) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopies 2 a+higherOmegaPower a n) ↔ a∈Set.range (finiteOmegaCarry n base) :=
  anchored_finite_omega_power hR (fun e=>anchors_low e) (two_anchor_upper_carry_seed hR)
    (base_epsilon hR) (base_eps hR) (fun e=>anchor_seed hR e) n ea

noncomputable def twoAnchorDoubleOmegaTailRange : O→O := anchoredDoubleOmegaRange base

theorem two_anchor_double_omega_tail_iff (hR : presents (·≤1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopies 2 a+a^((ω:O)*2)) ↔ a∈Set.range twoAnchorDoubleOmegaTailRange :=
  anchored_double_omega_power hR (fun e=>anchors_low e) (two_anchor_upper_carry_seed hR)
    (base_epsilon hR) (base_eps hR) (fun e=>anchor_seed hR e) ea

noncomputable def twoAnchorDoubleOmegaTailMinimum := twoAnchorDoubleOmegaTailRange 0

theorem twoAnchorDoubleOmegaTailRange_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(twoAnchorDoubleOmegaTailRange i)=twoAnchorDoubleOmegaTailRange i := by
  let a := twoAnchorDoubleOmegaTailRange i
  have hf := base_epsilon hR
  have F : ∀ n, finiteOmegaCarry n base a=a :=
    (mem_range_derivFamily (fun n=>(finiteOmegaCarry_diagonal n).1 hf.normal hf.positive)).mp ⟨i,rfl⟩
  exact (epsilonBase_step (finiteOmegaCarry_diagonal 0) hf).epsilon a (F 0)

theorem twoAnchorDoubleOmegaTailMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (doubleOmegaCopies 2 a+a^((ω:O)*2))}
      twoAnchorDoubleOmegaTailMinimum := by
  have ep := twoAnchorDoubleOmegaTailRange_eps hR 0
  refine ⟨⟨ep,(two_anchor_double_omega_tail_iff hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro b ⟨eb,reach⟩
  obtain ⟨i,rfl⟩ := (two_anchor_double_omega_tail_iff hR eb).mp reach
  exact (isNormal_derivFamily _).monotone zero_le

theorem twoAnchorFiniteOmegaMinimum_lt_double (hR : presents (·≤1) true R) (n : ℕ) :
    finiteOmegaCarry n base 0<twoAnchorDoubleOmegaTailMinimum := by
  let a := twoAnchorDoubleOmegaTailMinimum
  have hf := base_epsilon hR
  have F : ∀ n, finiteOmegaCarry n base a=a :=
    (mem_range_derivFamily (fun n=>(finiteOmegaCarry_diagonal n).1 hf.normal hf.positive)).mp ⟨0,rfl⟩
  have ap := epsilon_pos (twoAnchorDoubleOmegaTailMinimum_least hR).1.1
  exact (((finiteOmegaCarry_diagonal n).1 hf.normal hf.positive).strictMono ap).trans_eq (F n)

theorem twoAnchorOmegaSuccessorMinimum_lt_double (hR : presents (·≤1) true R) :
    twoAnchorOmegaSuccessorMinimum<twoAnchorDoubleOmegaTailMinimum := by
  let a := finiteOmegaCarry 1 base 0
  have hf := base_epsilon hR
  have ep : (ω:O)^a=a := hf.epsilon a ((finiteOmegaCarry_diagonal 1).2 hf.normal hf.positive 0)
  have H := (two_anchor_finite_omega_power hR 1 ep).mpr ⟨0,rfl⟩
  have r : R 1 a (doubleOmegaCopies 2 a+a^(ω+1:O)) := by
    simpa only [higherOmegaPower,Nat.cast_one] using H
  exact ((twoAnchorOmegaSuccessorMinimum_least hR).2 ⟨ep,r⟩).trans_lt
    (twoAnchorFiniteOmegaMinimum_lt_double hR 1)

theorem twoAnchorDoubleOmegaTailMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    twoAnchorDoubleOmegaTailMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have A : doubleOmegaAnchor a<b :=
    (multipleSuccessorPower_lt_next ep 2 1).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  have T : a^((ω:O)*2)<b := by
    simpa only [omegaMultiplePower,Nat.cast_two] using omegaMultiplePower_lt_epsilon ep eb ab 2
  have E : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
    simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
  have high : doubleOmegaCopies 2 a+a^((ω:O)*2)<b := by
    rw [E]
    exact principal (principal A A) T
  exact (twoAnchorDoubleOmegaTailMinimum_least hR).2
    ⟨ep,rowOne_between hR le_rfl ((anchors_low ep).trans le_self_add) high.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.twoAnchorDoubleOmegaTailMinimum_le_of_iv6

#print axioms LogicUnity.CrossRepo.twoAnchorOmegaSuccessorMinimum_lt_double
