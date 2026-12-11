import LogicUnity.CrossRepo.DoubleOmegaAnchorOmegaTail

/-! Permit any small ordinal coefficient of the lower omega power
after the two anchors, then close at the movable coefficient a. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

private noncomputable abbrev base := twoAnchorSourcesRange 0

private theorem base_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(base i)=base i := (two_anchor_sources_endpoint hR 0).eps i

private theorem base_normal_eps (hR : presents (·≤1) true R) : EpsilonBase base :=
  ⟨(two_anchor_sources_endpoint hR 0).normal,epsilon_pos (base_eps hR 0),
    fun i h=>h ▸ base_eps hR i⟩

private theorem anchors_above {a : O} (ea : (ω:O)^a=a) : a<doubleOmegaCopies 2 a := by
  have A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
  have E : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
    simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
  rw [E]
  exact A.trans_le le_self_add

theorem two_anchor_poly_omega_tail (hR : presents (·≤1) true R) {N : ℕ}
    (p : OmegaPolynomial N) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ i, (ω:O)^(f i)=f i)
    (baseH : ∀ {a : O}, (ω:O)^a=a → p.floor<a →
      (R 1 a (doubleOmegaCopies 2 a+p.eval a) ↔ a∈Set.range f)) {a : O}
    (ea : (ω:O)^a=a) (pa : p.floor<a) :
    R 1 a (doubleOmegaCopies 2 a+p.eval a+a^ω) ↔ a∈Set.range (omegaCarryRange f) := by
  have eps (u i : O) : (ω:O)^(veblenWith f (0+u) i)=veblenWith f (0+u) i := by
    rw [zero_add]
    obtain rfl|up := eq_zero_or_pos u
    · rw [veblenWith_zero]
      exact fe i
    · have E := veblenWith_veblenWith_of_lt hf.normal up i
      rw [veblenWith_zero] at E
      exact hf.epsilon _ E
  have finite (d : ℕ) : R 1 a (doubleOmegaCopies 2 a+p.eval a+nestedPower a d) ↔ Sd d f a=a := by
    have K := PowerContext.twoAnchorPolyCarry hR p d (PowerContext.hole d) hf
      (Or.inl (show (0:O)=0 from rfl)) eps
      (fun {x} ex low=>by
        rw [veblenWith_zero]
        simpa [PowerContext.twoAnchorPolyTop,PowerContext.prefix] using baseH ex ((le_max_left _ _).trans_lt low))
      ea (by simpa [PowerContext.floor] using pa)
    simpa [PowerContext.twoAnchorPolyTop,PowerContext.prefix] using K
  have lo := (anchors_above ea).le.trans (le_self_add : doubleOmegaCopies 2 a≤doubleOmegaCopies 2 a+p.eval a)
  exact (higher_omega_tail_boundary_from_finite hR ea lo finite).trans (omegaCarryRange_iff hf a).symm

noncomputable def twoAnchorOmegaCoeffStages : O→O→O := successorCoeffStage base

private theorem coeff_limit_iff (hR : presents (·≤1) true R)
    {u a : O} (lim : IsSuccLimit u) :
    a∈Set.range (twoAnchorOmegaCoeffStages u) ↔ ∀ v<u,a∈Set.range (twoAnchorOmegaCoeffStages v) := by
  have hf := base_normal_eps hR
  have unbd : ¬ BddAbove {z | ∀ v<u,z∈Set.range (twoAnchorOmegaCoeffStages v)} := by
    rintro ⟨b,hb⟩
    let y := twoAnchorOmegaCoeffStages u (Order.succ b)
    have ge : Order.succ b≤y := (successorCoeffStage_normal hf u).strictMono.le_apply
    have mem : y∈{z | ∀ v<u,z∈Set.range (twoAnchorOmegaCoeffStages v)} := fun j hj=>
      ⟨y,(rangeHierarchy_stages omegaCarryStep_diagonal hf.normal hf.positive u).2.2 j hj (Order.succ b)⟩
    exact (Order.lt_succ b).not_ge (ge.trans (hb mem))
  rw [twoAnchorOmegaCoeffStages,successorCoeffStage,rangeHierarchy_limit _ _ lim]
  change a∈Set.range (enumOrd {z | ∀ v<u,z∈Set.range (twoAnchorOmegaCoeffStages v)}) ↔ _
  rw [range_enumOrd unbd]
  rfl

theorem two_anchor_omega_coefficients (hR : presents (·≤1) true R) (u a : O)
    (ea : (ω:O)^a=a) (ua : u≤a) :
    R 1 a (doubleOmegaCopies 2 a+a^ω*u) ↔ a∈Set.range (twoAnchorOmegaCoeffStages u) := by
  have hf := base_normal_eps hR
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [twoAnchorOmegaCoeffStages,successorCoeffStage,rangeHierarchy_zero,mul_zero,add_zero]
    simpa [doubleOmegaCopiesSource] using (two_anchor_sources_endpoint hR 0).base ea (epsilon_pos ea)
  | add_one u ih =>
    have uA : u<a := by
      rw [←Order.succ_eq_add_one] at ua
      exact (Order.lt_succ u).trans_le ua
    let p : OmegaPolynomial 1 := .cons u .empty
    have pFloor : p.floor=u := by simp [p,OmegaPolynomial.floor]
    have pEval (x : O) : p.eval x=x^ω*u := by
      simp [p,OmegaPolynomial.eval,higherOmegaPower]
    have tail := two_anchor_poly_omega_tail hR p (successorCoeffStage_epsilonBase hf (base_eps hR) u)
      (successorCoeffStage_epsilon hf (base_eps hR) u)
      (fun {x} ex fl=>by rw [pEval]; exact ih x ex ((pFloor ▸ fl : u<x).le))
      ea (pFloor.symm ▸ uA)
    rw [mul_add,mul_one,←add_assoc,twoAnchorOmegaCoeffStages,
      successorCoeffStage_succ hf (base_eps hR),←pEval]
    exact tail
  | limit u lu ih =>
    rw [coeff_limit_iff hR lu]
    have lo := anchors_above ea
    let M := (isNormal_add_right (doubleOmegaCopies 2 a)).comp
      (isNormal_mul_right (opow_pos _ (epsilon_pos ea) : 0<a^ω))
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

noncomputable def twoAnchorOmegaCoeffDiagonal (u : O) : O := twoAnchorOmegaCoeffStages u 0

theorem twoAnchorOmegaCoeffDiagonal_normal (hR : presents (·≤1) true R) :
    IsNormal twoAnchorOmegaCoeffDiagonal :=
  rangeHierarchy_diag_normal omegaCarryStep_diagonal (base_normal_eps hR).normal (base_normal_eps hR).positive

noncomputable def twoAnchorOmegaSuccessorRange : O→O := deriv twoAnchorOmegaCoeffDiagonal

theorem two_anchor_omega_successor_iff (hR : presents (·≤1) true R) {a : O}
    (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopies 2 a+a^(ω+1:O)) ↔ a∈Set.range twoAnchorOmegaSuccessorRange := by
  rw [opow_add_one,two_anchor_omega_coefficients hR a a ea le_rfl,twoAnchorOmegaSuccessorRange,
    mem_range_deriv (twoAnchorOmegaCoeffDiagonal_normal hR)]
  refine ⟨?_,fun h=>⟨0,h⟩⟩
  rintro ⟨i,ie⟩
  exact le_antisymm ((successorCoeffStage_normal (base_normal_eps hR) a).monotone
    (zero_le : (0:O) ≤ i) |>.trans_eq ie)
    (twoAnchorOmegaCoeffDiagonal_normal hR).strictMono.le_apply

noncomputable def twoAnchorOmegaSuccessorMinimum : O := twoAnchorOmegaSuccessorRange 0

theorem twoAnchorOmegaSuccessorMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (doubleOmegaCopies 2 a+a^(ω+1:O))}
      twoAnchorOmegaSuccessorMinimum := by
  let a := twoAnchorOmegaSuccessorMinimum
  have F : twoAnchorOmegaCoeffDiagonal a=a := deriv_fp (twoAnchorOmegaCoeffDiagonal_normal hR) 0
  have ea := successorCoeffStage_epsilon (base_normal_eps hR) (base_eps hR) a 0
  change (ω:O)^(twoAnchorOmegaCoeffDiagonal a)=twoAnchorOmegaCoeffDiagonal a at ea
  rw [F] at ea
  refine ⟨⟨ea,(two_anchor_omega_successor_iff hR ea).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro b ⟨eb,reach⟩
  obtain ⟨i,rfl⟩ := (two_anchor_omega_successor_iff hR eb).mp reach
  exact (isNormal_deriv _).monotone zero_le

theorem twoAnchorOmegaTailMinimum_lt_successor (hR : presents (·≤1) true R) :
    twoAnchorOmegaTailMinimum<twoAnchorOmegaSuccessorMinimum := by
  let a := twoAnchorOmegaSuccessorMinimum
  have ea := (twoAnchorOmegaSuccessorMinimum_least hR).1.1
  have H : twoAnchorOmegaCoeffDiagonal a=a := deriv_fp (twoAnchorOmegaCoeffDiagonal_normal hR) 0
  have E : twoAnchorOmegaCoeffDiagonal 1=twoAnchorOmegaTailMinimum := by
    unfold twoAnchorOmegaCoeffDiagonal twoAnchorOmegaCoeffStages
    rw [show (1:O)=0+1 by simp,successorCoeffStage_succ (base_normal_eps hR) (base_eps hR),
      successorCoeffStage,rangeHierarchy_zero]
    rfl
  have one := one_lt_omega0.trans (omega_lt_of_epsilon ea)
  exact E ▸ ((twoAnchorOmegaCoeffDiagonal_normal hR).strictMono one).trans_eq H

theorem twoAnchorOmegaSuccessorMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    twoAnchorOmegaSuccessorMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have A : doubleOmegaAnchor a<b :=
    (multipleSuccessorPower_lt_next ep 2 1).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  have H : a^(ω+1:O)<b := by
    simpa only [multipleSuccessorPower,Nat.cast_one,mul_one] using
      (multipleSuccessorPower_lt_next ep 1 1).trans (omegaMultiplePower_lt_epsilon ep eb ab 2)
  have E : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
    simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
  have high : doubleOmegaCopies 2 a+a^(ω+1:O)<b := by
    rw [E]
    exact principal (principal A A) H
  exact (twoAnchorOmegaSuccessorMinimum_least hR).2 ⟨ep,
    rowOne_between hR le_rfl ((anchors_above ep).le.trans le_self_add) high.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.two_anchor_omega_successor_iff

#print axioms LogicUnity.CrossRepo.twoAnchorOmegaTailMinimum_lt_successor
#print axioms LogicUnity.CrossRepo.twoAnchorOmegaSuccessorMinimum_le_of_iv6
