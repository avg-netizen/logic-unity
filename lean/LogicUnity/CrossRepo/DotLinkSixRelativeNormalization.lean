import LogicUnity.CrossRepo.DotLinkSixRelativeWall
import LogicUnity.CrossRepo.RelativeWallWitness

namespace LogicUnity.CrossRepo.DotLinkSixRelativeNormalization
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le)
open DotWilkenHeight RelativeKappaWallRecurrence DotRelativeCanonicalHost DotRelativeTripleWall
open RnKappaIndex (IsLh BoundedReach)
open RnCarlson2016Part1Sec2 (AddIndec)
open DotLinkSixRelativeWall RelativeWallWitness
open RnCarlsonRecurrence (exists_add_opow_last)

/-- The index of a first relative chain component is exceptional.
The chain supplies its own exact wall and all earlier boundedness. -/
theorem least_relative_chain_exceptional_index {ρ t : O} (hρ : AddIndec ρ) {d : ℕ}
    (first : IsLeast {z : O | RelativeChainTop ρ d z} t) :
    ∃ ξ : O, HasRelKappa ρ ξ ∧ relKappa ρ ξ=relRoot ρ t ∧ ρ*(ω:O)^ξ=ξ := by
  let c := relRoot ρ t
  have M := relRoot_minimal (b:=t) hρ.pos
  obtain ⟨ξ,_,I⟩ := exists_isKappaIndex_of_min1 M
  have K : HasRelKappa ρ ξ := ⟨c,I⟩
  have C := relKappa_eq_of_isKappaIndex I
  have W := (least_relative_chain_is_witnessed_wall hρ.pos first).1
  have W' : IsLh (rel1 ρ) (relKappa ρ ξ) t := C.symm ▸ W
  have tc : c<t := by
    obtain ⟨f,S,E,last⟩ := first.1
    exact (relRoot_le (last ▸ DotAnswerCoreWall.rel2_le_rel1
        (E _ _ (nativeChainFirst_le (nativeChainLast (n:=d)))))).trans_lt
      ((S (nativeChainFirst_lt_last d)).trans_eq last)
  have Abs := least_chain_target_absorbs_root hρ.pos first
  have bounded (i : O) (le : i≤ξ) : BoundedReach (rel1 ρ) (relKappa ρ i) := by
    rcases le.lt_or_eq with lt|rfl
    · exact boundedReach_of_lt_hasRelKappa K lt
    · exact ⟨t+1,(C.trans_lt tc).trans (lt_add_one t),fun z=> (lt_add_one t).not_ge (W'.2 z)⟩
  have D := recData_of_bounded hρ ξ (fun i le _ _=>bounded i le)
  have Host : CanonicalHost ρ c d :=
    ⟨M,⟨t,first.1,W.1⟩,fun z Z=>relative_root_mono ρ (first.2 Z)⟩
  obtain ⟨q,Q⟩ := canonical_host_quotient hρ Host
  have X : ξ=ρ*q := Ordinal.lift_inj.1 ((isKappaIndex_iff_relativeIndex.1 I).2.symm.trans Q)
  have ξp : 0<ξ := by
    by_contra! hz
    have zero : ξ=0 := nonpos_iff_eq_zero.1 hz
    rw [zero,relKappa_zero] at C
    have Z : rel1 ρ 0 t := C.symm ▸ W.1
    exact (C.trans_lt tc).ne' (RelativeMinShift.rel1_zero_eq hρ.pos Z)
  refine ⟨ξ,K,C,?_⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit q with rfl|⟨q0,rfl⟩|limit
  · rw [X,mul_zero] at ξp
    exact (lt_irrefl _ ξp).elim
  · have step : ρ*q0+ρ=ξ := by rw [X,Order.succ_eq_add_one,mul_add_one]
    have qp : ρ*q0<ξ := step ▸ lt_add_of_pos_right (ρ*q0) hρ.pos
    have F := relKappa_cell_endpoint hρ (hasRelKappa_of_lt K qp) (bounded _ qp.le)
    rw [step] at F
    have Eq : relLh ρ (relKappa ρ ξ)=relKappa ρ ξ := by
      rw [F.2.1]
      exact relLh_eq_of_isLh F.2.2.2.1
    exact (tc.ne ((relLh_eq_of_isLh W').symm.trans (Eq.trans C)).symm).elim
  · have q0 : 0<q := limit.pos
    obtain ⟨u,b,Qb,lower⟩ := exists_add_opow_last q q0
    have bp : 0<b := by
      by_contra! z
      have B : b=0 := nonpos_iff_eq_zero.1 z
      rw [B,Ordinal.opow_zero] at Qb
      have uq : u<q := Qb.symm ▸ lt_add_one u
      exact (limit.add_one_lt uq).ne Qb.symm
    have bi : b≤ξ := calc
      b ≤ (ω:O)^b := right_le_opow _ one_lt_omega0
      _ ≤ q := lower
      _ ≤ ρ*q := Ordinal.le_mul_right _ hρ.pos
      _ = ξ := X.symm
    have beq : b=ξ := by
      by_contra ne
      have small := bi.lt_of_ne ne
      have hrec := D.2.2.2.1 u b bp (X.trans (congrArg (ρ*·) Qb))
      rw [relLh_eq_of_isLh W',C] at hrec
      have tt : t=relLh ρ (relKappa ρ b) := add_left_cancel (Abs.trans hrec)
      exact (relLh_lt_relKappa_of_lt hρ.pos K small).not_ge (C.trans_le (tc.le.trans_eq tt))
    subst b
    have qle : q≤ξ := (Ordinal.le_mul_right _ hρ.pos).trans_eq X.symm
    have qge : ξ≤q := (right_le_opow _ one_lt_omega0).trans lower
    have pow : (ω:O)^ξ=ξ := (lower.trans qle).antisymm (right_le_opow _ one_lt_omega0)
    calc ρ*(ω:O)^ξ = ρ*q := by rw [pow,qle.antisymm qge]
      _ = ξ := X.symm

#print axioms least_relative_chain_exceptional_index
end LogicUnity.CrossRepo.DotLinkSixRelativeNormalization
