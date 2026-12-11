import LogicUnity.CrossRepo.HigherOmegaCoefficientChart

/-! All finite-power tails above a protected successor power and
their exact first omega-power carry. This does not identify the
next pure successor power. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem higher_omega_tail_boundary_from_finite (hR : presents (·≤1) true R)
    {a b : O} (ea : (ω : O)^a=a) (lo : a≤b) {P : ℕ→Prop}
    (lower : ∀ d : ℕ, R 1 a (b+nestedPower a d) ↔ P d) :
    R 1 a (b+a^ω) ↔ ∀ d, P d := by
  let M := (isNormal_add_right b).comp
    (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea)))
  constructor
  · intro reach d
    exact (lower d).mp (rowOne_between hR le_rfl (lo.trans le_self_add)
      (M.monotone (natCast_lt_omega0 (d+2)).le) reach)
  · intro all
    have L := M.map_isSuccLimit isSuccLimit_omega0
    have above : a<b+a^ω := lo.trans_lt (lt_add_of_pos_right _ (opow_pos _ (epsilon_pos ea)))
    apply rowOne_right_at_limit hR le_rfl above
      (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro x ax xu
    obtain ⟨v,vω,xv⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp xu
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp vω
    have le : b+a^(n:O)≤b+nestedPower a n :=
      M.monotone (by exact_mod_cast (show n≤n+2 by omega))
    exact rowOne_between hR le_rfl ax (xv.le.trans le) ((lower n).mpr (all n))

theorem original_higher_omega_coefficient_tail (hR : presents (·≤1) true R)
    {N : ℕ} (np : N≠0) {c : O} (cp : 0<c) {f : O→O}
    (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → c<a →
      (R 1 a (higherOmegaPower a N*c) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ca : c<a) (d : ℕ) :
    R 1 a (higherOmegaPower a N*c+nestedPower a d) ↔ Sd d f a=a := by
  let C := PowerContext.hole d
  have E (b : O) : C.higherCoeffTop N c b=higherOmegaPower b N*c := by
    simp [C,PowerContext.higherCoeffTop,PowerContext.prefix]
  have eps (v i : O) : (ω : O)^(veblenWith f (0+v) i)=veblenWith f (0+v) i := by
    rw [zero_add]
    obtain rfl|vp := eq_zero_or_pos v
    · rw [veblenWith_zero]; exact feps i
    · have H := veblenWith_veblenWith_of_lt hf.normal vp i
      rw [veblenWith_zero] at H
      exact hf.epsilon _ H
  have H := C.higherCoeffCarry hR np cp d hf
    (Or.inl (show (0:O)=0 from rfl)) (fun _ _=>rfl) eps
    (fun {b} eb cb=>by
      rw [E,veblenWith_zero]
      exact base eb ((le_max_left _ _).trans_lt cb))
    ea (by simpa [C,PowerContext.floor] using ca)
  simpa only [E] using H

theorem original_higher_omega_coefficient_tail_limit (hR : presents (·≤1) true R)
    {N : ℕ} (np : N≠0) {c : O} (cp : 0<c) {f : O→O}
    (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → c<a →
      (R 1 a (higherOmegaPower a N*c) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ca : c<a) :
    R 1 a (higherOmegaPower a N*c+a^ω) ↔ a∈Set.range (omegaCarryRange f) := by
  have lo : a≤higherOmegaPower a N*c := (epsilon_lt_higherOmegaPower ea N).le.trans (by
    simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (higherOmegaPower a N))
  exact (higher_omega_tail_boundary_from_finite hR ea lo
    (original_higher_omega_coefficient_tail hR np cp hf feps base ea ca)).trans (omegaCarryRange_iff hf a).symm

theorem original_omega_succ_plus_omega (hR : presents (·≤1) true R)
    {a : O} (ea : (ω : O)^a=a) :
    R 1 a (a^(ω+1)+a^ω) ↔ a∈Set.range (omegaCarryRange omegaSuccessorPowerRange) := by
  have base {b : O} (eb : (ω : O)^b=b) (_ : (1:O)<b) :
      R 1 b (higherOmegaPower b 1) ↔ b∈Set.range omegaSuccessorPowerRange := by
    rw [higherOmegaPower,Nat.cast_one,omegaSuccessorPowerRange,mem_range_deriv (omegaCoefficientDiagonal_normal hR)]
    exact original_omega_successor_power_iff hR eb
  simpa only [higherOmegaPower,Nat.cast_one,mul_one] using
    original_higher_omega_coefficient_tail_limit hR (by decide : (1:ℕ)≠0) (zero_lt_one : (0:O)<1)
      (omegaSuccessorPowerRange_epsilonBase hR) (omegaSuccessorPowerRange_epsilon hR)
      (fun {b} eb b1=>by simpa only [mul_one] using base eb b1)
      ea (one_lt_omega0.trans (omega_lt_of_epsilon ea))

noncomputable def omegaSuccessorOmegaTailMinimum : O := omegaCarryRange omegaSuccessorPowerRange 0

theorem omegaSuccessorOmegaTailMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω : O)^a=a ∧ R 1 a (a^(ω+1)+a^ω)} omegaSuccessorOmegaTailMinimum := by
  have hf := omegaSuccessorPowerRange_epsilonBase hR
  have fix := (omegaCarryRange_iff hf _).mp ⟨0,rfl⟩ 0
  have ep := hf.epsilon _ (Sd_fixed_implies_base_fixed 0 hf fix)
  refine ⟨⟨ep,(original_omega_succ_plus_omega hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  intro a ha
  obtain ⟨i,rfl⟩ := (original_omega_succ_plus_omega hR ha.1).mp ha.2
  exact (isNormal_derivFamily _).monotone zero_le

theorem omegaSuccessorSquareMinimum_lt_omegaSuccessorOmegaTailMinimum
    (hR : presents (·≤1) true R) :
    omegaSuccessorSquareMinimum<omegaSuccessorOmegaTailMinimum := by
  let a := omegaSuccessorOmegaTailMinimum
  let f := omegaSuccessorPowerRange
  have hf : EpsilonBase f := omegaSuccessorPowerRange_epsilonBase hR
  obtain ⟨ep,r⟩ := (omegaSuccessorOmegaTailMinimum_least hR).1
  have ae : (ω : O)^a=a := ep
  have w : ω*a=a := by
    calc ω*a=(ω : O)^1*ω^a := by rw [opow_one,ae]
      _ = (ω : O)^(1+a) := (opow_add ω 1 a).symm
      _ = a := by rw [one_add_of_omega0_le (omega_lt_of_epsilon ae).le,ae]
  have fp : Sd 1 f a=a := (omegaCarryRange_iff hf _).mp ((original_omega_succ_plus_omega hR ep).mp r) 1
  have diag : rangeHierarchy (higherDerivative 0) f a 0=a := by
    change Sd (0+1) f a=a at fp
    rwa [Sd_succ_eq_rangeHierarchy 0 hf,w] at fp
  have absorb := (rangeHierarchy_stages (higherDerivative_step 0) hf.normal hf.positive a).2.2
    1 (one_lt_omega0.trans (omega_lt_of_epsilon ae)) 0
  rw [diag,←zero_add (1:O),rangeHierarchy_succ,rangeHierarchy_zero] at absorb
  have D : deriv (diagonal f) a=a := absorb
  have L := (isNormal_deriv (diagonal f)).strictMono (epsilon_pos ae)
  rw [D,deriv_zero_right] at L
  exact L

theorem omegaSuccessorOmegaTailMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    omegaSuccessorOmegaTailMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω : O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have ap : a^(ω+1)<b := by
    have H := higherOmegaPower_inside hR ep 1
    simp only [higherOmegaPower,Nat.cast_one] at H
    exact H.trans_le ((nextEpsLevel_isLeast hR a 0).2 ⟨eb,ab⟩)
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have lo : a≤a^(ω+1)+a^ω := by
    have h := epsilon_lt_higherOmegaPower ep 1
    simp only [higherOmegaPower,Nat.cast_one] at h
    exact h.le.trans le_self_add
  exact (omegaSuccessorOmegaTailMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl lo
    (principal ap (epsilon_omega_power_lt_next_epsilon ep eb ab)).le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_succ_plus_omega
#print axioms LogicUnity.CrossRepo.omegaSuccessorOmegaTailMinimum_le_of_iv6
