import LogicUnity.CrossRepo.DoubleOmegaAnchorOmegaSquared

/-! The omega-square source boundary is an exact least-source
threshold below every IV-6 witness and above every calibrated
finite number of omega blocks and finite trailing atoms. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def twoAnchorOmegaSquaredMinimum : O := twoAnchorOmegaSquaredRange 0

theorem twoAnchorOmegaSquaredMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (doubleOmegaCopies 2 a+(a*ω)*ω)}
      twoAnchorOmegaSquaredMinimum := by
  let a := twoAnchorOmegaSquaredMinimum
  have F : ∀ k, twoAnchorBlockSeed k a=a :=
    (mem_range_derivFamily (fun k=>(two_anchor_block_endpoints hR k 0).normal)).mp ⟨0,rfl⟩
  have ep := (two_anchor_block_endpoints hR 0 0).eps a
  change (ω:O)^(twoAnchorBlockSeed 0 a)=twoAnchorBlockSeed 0 a at ep
  rw [F 0] at ep
  refine ⟨⟨ep,(two_anchor_omega_squared_iff hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro x ⟨ex,rx⟩
  obtain ⟨i,rfl⟩ := (two_anchor_omega_squared_iff hR ex).mp rx
  exact (isNormal_derivFamily _).monotone zero_le

theorem finite_block_range_min_lt_omega_squared (hR : presents (·≤1) true R)
    (k j : ℕ) : twoAnchorBlockRanges k j 0<twoAnchorOmegaSquaredMinimum := by
  let a := twoAnchorOmegaSquaredMinimum
  have F : ∀ k, twoAnchorBlockSeed k a=a :=
    (mem_range_derivFamily (fun k=>(two_anchor_block_endpoints hR k 0).normal)).mp ⟨0,rfl⟩
  have Range : a∈Set.range (derivFamily (atomDerivatives (twoAnchorBlockSeed k))) :=
    ⟨a,F (k+1)⟩
  have J := (mem_range_derivFamily (fun j=>(two_anchor_block_endpoints hR k j).normal)).mp Range j
  have pos := epsilon_pos (twoAnchorOmegaSquaredMinimum_least hR).1.1
  have L := (two_anchor_block_endpoints hR k j).normal.strictMono pos
  rwa [J] at L

theorem twoAnchorOmegaSquaredMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    twoAnchorOmegaSquaredMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have H : doubleOmegaAnchor a<b :=
    (multipleSuccessorPower_lt_next ep 2 1).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  have s1 : a+1<b := by
    rw [←Order.succ_eq_add_one]
    exact (epsilon_is_limit eb).isSuccPrelimit.succ_lt ab
  have s2 : (a+1)+1<b := by
    rw [←Order.succ_eq_add_one]
    exact (epsilon_is_limit eb).isSuccPrelimit.succ_lt s1
  have term : (a*ω)*ω=(ω:O)^((a+1)+1) := by
    have eps : (ω:O)^a=a := ep
    simp only [opow_add_one,eps]
  have J : (a*ω)*ω<b := term ▸ ((isNormal_opow one_lt_omega0).strictMono s2).trans_eq eb
  have A2 : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
    simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
  have high : doubleOmegaCopies 2 a+(a*ω)*ω<b := by
    rw [A2]
    exact principal (principal H H) J
  have lo : a≤doubleOmegaCopies 2 a+(a*ω)*ω := by
    rw [A2]
    exact (epsilon_lt_multipleSuccessorPower ep (by decide : 0<(2:ℕ)) 1).le.trans
      (le_self_add.trans le_self_add)
  exact (twoAnchorOmegaSquaredMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl lo high.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.finite_block_range_min_lt_omega_squared
#print axioms LogicUnity.CrossRepo.twoAnchorOmegaSquaredMinimum_le_of_iv6
