import LogicUnity.CrossRepo.CompoundOmegaCoefficientRange

/-! The first successor-power coefficient ladder is exact through
its diagonal coefficient. This identifies the original second
successor of the omega exponent. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def compoundCoeffDiagonal (f : O→O) (u : O) : O :=
  successorCoeffStage (omegaCarryRange f) u 0

theorem compoundCoeffDiagonal_normal {f : O→O} (hf : EpsilonBase f) :
    IsNormal (compoundCoeffDiagonal f) :=
  rangeHierarchy_diag_normal omegaCarryStep_diagonal
    (omegaCarryRange_epsilonBase hf).1.normal (omegaCarryRange_epsilonBase hf).1.positive

noncomputable def compoundOmegaStep (f : O→O) : O→O := deriv (compoundCoeffDiagonal f)

theorem compoundOmegaStep_epsilon {f : O→O} (hf : EpsilonBase f) (i : O) :
    (ω : O)^(compoundOmegaStep f i)=compoundOmegaStep f i := by
  have H := omegaCarryRange_epsilonBase hf
  have fixed := deriv_fp (compoundCoeffDiagonal_normal hf) i
  change successorCoeffStage (omegaCarryRange f) (compoundOmegaStep f i) 0=compoundOmegaStep f i at fixed
  exact fixed ▸ successorCoeffStage_epsilon H.1 H.2 (compoundOmegaStep f i) 0

theorem compoundOmegaStep_fixes {f : O→O} (hf : EpsilonBase f) (i : O) :
    f (compoundOmegaStep f i)=compoundOmegaStep f i := by
  let a := compoundOmegaStep f i
  have ep : (ω : O)^a=a := compoundOmegaStep_epsilon hf i
  have H := omegaCarryRange_epsilonBase hf
  have fix : successorCoeffStage (omegaCarryRange f) a 0=a :=
    deriv_fp (compoundCoeffDiagonal_normal hf) i
  have absorb := (rangeHierarchy_stages omegaCarryStep_diagonal H.1.normal H.1.positive a).2.2 0 (epsilon_pos ep) 0
  rw [rangeHierarchy_zero] at absorb
  have K : omegaCarryRange f a=a := fix ▸ absorb
  exact Sd_fixed_implies_base_fixed 0 hf ((omegaCarryRange_iff hf a).mp ⟨a,K⟩ 0)

theorem omegaSuccessor_coefficient_step (hR : presents (·≤1) true R)
    {b : O} (bp : 0<b) {f : O→O} (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → b<a →
      (R 1 a (higherOmegaPower a 1*b) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ba : b<a) :
    R 1 a (higherOmegaPower a 1*(b+1)) ↔ a∈Set.range (compoundOmegaStep f) := by
  have seed {x : O} (ex : (ω : O)^x=x) (bx : b<x) :
      R 1 x (higherOmegaPower x 1*b+higherOmegaPower x 0) ↔ x∈Set.range (omegaCarryRange f) := by
    simpa only [higherOmegaPower,Nat.cast_zero,add_zero] using
      original_higher_omega_coefficient_tail_limit hR (by decide : (1:ℕ)≠0) bp hf feps base ex bx
  have H := omegaCarryRange_epsilonBase hf
  have phase := original_compound_omega_coefficients hR bp H.1 H.2 seed a a ea ba le_rfl
  rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,←higherOmegaPower_step 0] at phase
  rw [mul_add,mul_one,compoundOmegaStep,mem_range_deriv (compoundCoeffDiagonal_normal hf)]
  refine phase.trans ⟨?_,fun h=>⟨0,h⟩⟩
  rintro ⟨i,r⟩
  have lo : a≤compoundCoeffDiagonal f a := (compoundCoeffDiagonal_normal hf).strictMono.le_apply
  exact le_antisymm (((successorCoeffStage_normal H.1 a).monotone zero_le).trans_eq r) lo

/-- On the stages in use the epsilon branch always applies.
The fallback accommodates the generic diagonal-step hypotheses. -/
noncomputable def compoundStepExt (f : O→O) : O→O :=
  if EpsilonBase f then compoundOmegaStep f else deriv f

theorem compoundStepExt_diagonal : DiagonalStep compoundStepExt := by
  constructor
  · intro f _ _
    by_cases hf : EpsilonBase f
    · rw [compoundStepExt,if_pos hf]; exact isNormal_deriv _
    · rw [compoundStepExt,if_neg hf]; exact isNormal_deriv _
  · intro f N _ i
    by_cases hf : EpsilonBase f
    · rw [compoundStepExt,if_pos hf]; exact compoundOmegaStep_fixes hf i
    · rw [compoundStepExt,if_neg hf]; exact deriv_fp N i

noncomputable def omegaSuccessorCoefficientRange (u : O) : O→O :=
  rangeHierarchy compoundStepExt omegaSuccessorPowerRange u

theorem omegaSuccessorCoeffRange_normal (hR : presents (·≤1) true R) (u : O) :
    IsNormal (omegaSuccessorCoefficientRange u) := by
  have hf := omegaSuccessorPowerRange_epsilonBase hR
  exact (rangeHierarchy_stages compoundStepExt_diagonal hf.normal hf.positive u).1

theorem omegaSuccessorCoeffRange_epsilon (hR : presents (·≤1) true R) (u i : O) :
    (ω : O)^(omegaSuccessorCoefficientRange u i)=omegaSuccessorCoefficientRange u i := by
  have hf := omegaSuccessorPowerRange_epsilonBase hR
  obtain rfl|up := eq_zero_or_pos u
  · rw [omegaSuccessorCoefficientRange,rangeHierarchy_zero]
    exact omegaSuccessorPowerRange_epsilon hR i
  · have H := (rangeHierarchy_stages compoundStepExt_diagonal hf.normal hf.positive u).2.2 0 up i
    rw [rangeHierarchy_zero] at H
    exact hf.epsilon _ H

theorem omegaSuccessorCoeffRange_epsilonBase (hR : presents (·≤1) true R) (u : O) :
    EpsilonBase (omegaSuccessorCoefficientRange u) :=
  ⟨omegaSuccessorCoeffRange_normal hR u,epsilon_pos (omegaSuccessorCoeffRange_epsilon hR u 0),
    fun a h=> h ▸ omegaSuccessorCoeffRange_epsilon hR u a⟩

private theorem omegaSuccessorCoeffRange_succ (hR : presents (·≤1) true R) (u : O) :
    omegaSuccessorCoefficientRange (u+1)=compoundOmegaStep (omegaSuccessorCoefficientRange u) := by
  simp only [omegaSuccessorCoefficientRange,rangeHierarchy_succ]
  exact if_pos (omegaSuccessorCoeffRange_epsilonBase hR u)

private theorem omegaSuccessorCoeffRange_limit (hR : presents (·≤1) true R)
    {u a : O} (lim : IsSuccLimit u) :
    a∈Set.range (omegaSuccessorCoefficientRange u) ↔ ∀ j<u, a∈Set.range (omegaSuccessorCoefficientRange j) := by
  have hf := omegaSuccessorPowerRange_epsilonBase hR
  have unbd : ¬ BddAbove {z | ∀ j<u, z∈Set.range (omegaSuccessorCoefficientRange j)} := by
    rintro ⟨b,hb⟩
    let y := omegaSuccessorCoefficientRange u (Order.succ b)
    have lo : Order.succ b≤y := (omegaSuccessorCoeffRange_normal hR u).strictMono.le_apply
    have in' : y∈{z | ∀ j<u, z∈Set.range (omegaSuccessorCoefficientRange j)} := by
      intro j hj
      exact ⟨y,(rangeHierarchy_stages compoundStepExt_diagonal hf.normal hf.positive u).2.2 j hj (Order.succ b)⟩
    exact (Order.lt_succ b).not_ge (lo.trans (hb in'))
  rw [omegaSuccessorCoefficientRange,rangeHierarchy_limit _ _ lim]
  change a∈Set.range (enumOrd {z | ∀ j<u, z∈Set.range (omegaSuccessorCoefficientRange j)}) ↔ _
  rw [range_enumOrd unbd]
  rfl

private theorem add_one_left_le_succ (u : O) : 1+u≤Order.succ u := by
  rw [Order.succ_eq_add_one]
  by_cases w : ω≤u
  · rw [one_add_of_omega0_le w]; exact le_self_add
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge w)
    exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

theorem original_omega_successor_ordinal_coefficients (hR : presents (·≤1) true R) :
    ∀ u a : O, (ω : O)^a=a → u≤a →
      (R 1 a (higherOmegaPower a 1*(1+u)) ↔ a∈Set.range (omegaSuccessorCoefficientRange u)) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih=>
    intro a ea ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · rw [add_zero,mul_one,omegaSuccessorCoefficientRange,rangeHierarchy_zero,higherOmegaPower,Nat.cast_one,
        omegaSuccessorPowerRange,mem_range_deriv (omegaCoefficientDiagonal_normal hR)]
      exact original_omega_successor_power_iff hR ea
    · have qA : q<a := (Order.lt_succ q).trans_le ua
      rw [Order.succ_eq_add_one,←add_assoc,omegaSuccessorCoeffRange_succ hR]
      let c : O := 1+q
      have cp : 0<c := zero_lt_one.trans_le le_self_add
      have ca : c<a := (add_one_left_le_succ q).trans_lt ((epsilon_is_limit ea).isSuccPrelimit.succ_lt qA)
      exact omegaSuccessor_coefficient_step hR cp (omegaSuccessorCoeffRange_epsilonBase hR q)
        (omegaSuccessorCoeffRange_epsilon hR q) (fun {x} ex cx=>
          ih q (Order.lt_succ _) x ex ((le_add_self : q≤1+q).trans cx.le)) ea ca
    · rw [omegaSuccessorCoeffRange_limit hR lim]
      let M := isNormal_mul_right ((epsilon_pos ea).trans (epsilon_lt_higherOmegaPower ea 1))
      rw [one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]
      constructor
      · intro reach j ju
        have J : 1+j<u := (add_one_left_le_succ j).trans_lt (lim.isSuccPrelimit.succ_lt ju)
        have lo : a≤higherOmegaPower a 1*(1+j) := (epsilon_lt_higherOmegaPower ea 1).le.trans (by
          simpa only [mul_one] using M.monotone (show (1:O)≤1+j from le_self_add))
        exact (ih j ju a ea (ju.le.trans ua)).mp
          (rowOne_between hR le_rfl lo (M.monotone J.le) reach)
      · intro stages
        have above : a<higherOmegaPower a 1*u := (epsilon_lt_higherOmegaPower ea 1).trans_le (by
          simpa only [mul_one] using M.monotone (Ordinal.one_lt_of_isSuccLimit lim).le)
        have L := M.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl above
          (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro x ax xu
        obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lim).mp xu
        exact rowOne_between hR le_rfl ax (xj.le.trans (M.monotone (le_add_self : j≤1+j)))
          ((ih j ju a ea (ju.le.trans ua)).mpr (stages j ju))

noncomputable def omegaSecondSuccessorDiagonal (u : O) : O := omegaSuccessorCoefficientRange u 0

theorem omegaSecondSuccessorDiagonal_normal (hR : presents (·≤1) true R) :
    IsNormal omegaSecondSuccessorDiagonal := by
  have hf := omegaSuccessorPowerRange_epsilonBase hR
  exact rangeHierarchy_diag_normal compoundStepExt_diagonal hf.normal hf.positive

theorem original_omega_second_successor_iff (hR : presents (·≤1) true R) {a : O}
    (ea : (ω : O)^a=a) : R 1 a (a^(ω+2)) ↔ omegaSecondSuccessorDiagonal a=a := by
  have E : a^(ω+2)=higherOmegaPower a 1*a := by
    simpa only [higherOmegaPower,Nat.cast_one,show ((1+1:ℕ):O)=2 from by norm_num] using higherOmegaPower_step (a:=a) 1
  rw [E]
  have phase := original_omega_successor_ordinal_coefficients hR a a ea le_rfl
  rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le] at phase
  refine phase.trans ⟨?_,fun h=>⟨0,h⟩⟩
  rintro ⟨i,h⟩
  have lo : a≤omegaSecondSuccessorDiagonal a := (omegaSecondSuccessorDiagonal_normal hR).strictMono.le_apply
  exact le_antisymm (((omegaSuccessorCoeffRange_normal hR a).monotone zero_le).trans_eq h) lo

noncomputable def omegaSecondSuccessorMinimum : O := nfp omegaSecondSuccessorDiagonal 0

theorem omegaSecondSuccessorMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω : O)^a=a ∧ R 1 a (a^(ω+2))} omegaSecondSuccessorMinimum := by
  have h : omegaSecondSuccessorDiagonal omegaSecondSuccessorMinimum=omegaSecondSuccessorMinimum :=
    nfp_fp (omegaSecondSuccessorDiagonal_normal hR) 0
  have ep : (ω : O)^omegaSecondSuccessorMinimum=omegaSecondSuccessorMinimum :=
    h ▸ omegaSuccessorCoeffRange_epsilon hR omegaSecondSuccessorMinimum 0
  refine ⟨⟨ep,(original_omega_second_successor_iff hR ep).mpr h⟩,?_⟩
  intro a ha
  exact nfp_le_fp (omegaSecondSuccessorDiagonal_normal hR).monotone zero_le
    ((original_omega_second_successor_iff hR ha.1).mp ha.2).le

theorem omegaSuccessorOmegaTailMinimum_lt_omegaSecondSuccessorMinimum
    (hR : presents (·≤1) true R) :
    omegaSuccessorOmegaTailMinimum<omegaSecondSuccessorMinimum := by
  let a := omegaSecondSuccessorMinimum
  have h : omegaSecondSuccessorDiagonal a=a :=
    nfp_fp (omegaSecondSuccessorDiagonal_normal hR) 0
  have ep := (omegaSecondSuccessorMinimum_least hR).1.1
  have hf := omegaSuccessorPowerRange_epsilonBase hR
  have absorb := (rangeHierarchy_stages compoundStepExt_diagonal hf.normal hf.positive a).2.2
    1 (one_lt_omega0.trans (omega_lt_of_epsilon ep)) 0
  change omegaSuccessorCoefficientRange 1 (omegaSecondSuccessorDiagonal a)=omegaSecondSuccessorDiagonal a at absorb
  rw [h,←zero_add (1:O),omegaSuccessorCoeffRange_succ hR] at absorb
  have reach : a∈Set.range (compoundOmegaStep (omegaSuccessorCoefficientRange 0)) := ⟨a,absorb⟩
  rw [omegaSuccessorCoefficientRange,rangeHierarchy_zero,compoundOmegaStep,
    mem_range_deriv (compoundCoeffDiagonal_normal hf)] at reach
  change successorCoeffStage (omegaCarryRange omegaSuccessorPowerRange) a 0=a at reach
  have H := omegaCarryRange_epsilonBase hf
  have K := (rangeHierarchy_stages omegaCarryStep_diagonal H.1.normal H.1.positive a).2.2
    0 (epsilon_pos ep) 0
  rw [rangeHierarchy_zero] at K
  have fix : omegaCarryRange omegaSuccessorPowerRange a=a := reach ▸ K
  exact (H.1.normal.strictMono (epsilon_pos ep)).trans_eq fix

theorem omegaSecondSuccessorMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    omegaSecondSuccessorMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω : O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have E : higherOmegaPower a 2=a^(ω+2) := by simp [higherOmegaPower]
  have hi : a^(ω+2)<b :=
    E ▸ (higherOmegaPower_inside hR ep 2).trans_le ((nextEpsLevel_isLeast hR a 0).2 ⟨eb,ab⟩)
  have lo : a≤a^(ω+2) := E ▸ (epsilon_lt_higherOmegaPower ep 2).le
  exact (omegaSecondSuccessorMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl lo hi.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_successor_ordinal_coefficients
#print axioms LogicUnity.CrossRepo.original_omega_second_successor_iff
#print axioms LogicUnity.CrossRepo.omegaSecondSuccessorMinimum_le_of_iv6

#print axioms LogicUnity.CrossRepo.omegaSuccessorOmegaTailMinimum_lt_omegaSecondSuccessorMinimum
