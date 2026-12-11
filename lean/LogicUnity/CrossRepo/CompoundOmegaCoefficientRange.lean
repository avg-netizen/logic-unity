import LogicUnity.CrossRepo.CompoundOmegaTailChart

/-! Fill the entire omega-power coefficient range under a larger
protected successor power, and identify the next outer carry. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem omegaCarryRange_epsilonBase {f : O→O} (hf : EpsilonBase f) :
    EpsilonBase (omegaCarryRange f) ∧ ∀ i, (ω : O)^(omegaCarryRange f i)=omegaCarryRange f i := by
  have ep (i : O) : (ω : O)^(omegaCarryRange f i)=omegaCarryRange f i :=
    hf.epsilon _ (Sd_fixed_implies_base_fixed 0 hf ((omegaCarryRange_iff hf _).mp ⟨i,rfl⟩ 0))
  exact ⟨⟨isNormal_derivFamily _,epsilon_pos (ep 0),fun a eq=>eq ▸ ep a⟩,ep⟩

theorem compound_finite_tail (hR : presents (·≤1) true R)
    {b c : O} (bp : 0<b) (cp : 0<c) {f : O→O}
    (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → max b c<a →
      (R 1 a (higherOmegaPower a 1*b+higherOmegaPower a 0*c) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ca : max b c<a) (d : ℕ) :
    R 1 a (higherOmegaPower a 1*b+higherOmegaPower a 0*c+nestedPower a d) ↔ Sd d f a=a := by
  let C := PowerContext.hole d
  have E (x : O) : C.compoundOmegaTop b c x=higherOmegaPower x 1*b+higherOmegaPower x 0*c := by
    simp [C,PowerContext.compoundOmegaTop,PowerContext.prefix]
  have eps (v i : O) : (ω : O)^(veblenWith f (0+v) i)=veblenWith f (0+v) i := by
    rw [zero_add]
    obtain rfl|vp := eq_zero_or_pos v
    · rw [veblenWith_zero]; exact feps i
    · have H := veblenWith_veblenWith_of_lt hf.normal vp i
      rw [veblenWith_zero] at H
      exact hf.epsilon _ H
  have H := C.compoundOmegaCarry hR bp cp d hf
    (Or.inl (show (0:O)=0 from rfl)) eps
    (fun {x} ex cx=>by
      rw [E,veblenWith_zero]
      exact base ex ((le_max_left _ _).trans_lt cx))
    ea (by simpa [C,PowerContext.floor] using ca)
  simpa only [E] using H

theorem compound_omega_coeff_succ (hR : presents (·≤1) true R)
    {b c : O} (bp : 0<b) (cp : 0<c) {f : O→O}
    (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → max b c<a →
      (R 1 a (higherOmegaPower a 1*b+higherOmegaPower a 0*c) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ca : max b c<a) :
    R 1 a (higherOmegaPower a 1*b+higherOmegaPower a 0*(c+1)) ↔ a∈Set.range (omegaCarryRange f) := by
  have lo : a≤higherOmegaPower a 1*b+higherOmegaPower a 0*c := by
    have le : higherOmegaPower a 1≤higherOmegaPower a 1*b := by
      simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr bp) (higherOmegaPower a 1)
    exact (epsilon_lt_higherOmegaPower ea 1).le.trans (le.trans le_self_add)
  have E : higherOmegaPower a 1*b+higherOmegaPower a 0*(c+1)=
      (higherOmegaPower a 1*b+higherOmegaPower a 0*c)+a^ω := by
    rw [mul_add,mul_one,add_assoc]
    simp only [higherOmegaPower,Nat.cast_zero,add_zero]
  rw [E]
  exact (higher_omega_tail_boundary_from_finite hR ea lo
    (compound_finite_tail hR bp cp hf feps base ea ca)).trans (omegaCarryRange_iff hf a).symm

noncomputable def successorCoeffStage (f : O→O) (u : O) : O→O :=
  rangeHierarchy omegaCarryStep f u

theorem successorCoeffStage_normal {f : O→O} (hf : EpsilonBase f) (u : O) :
    IsNormal (successorCoeffStage f u) :=
  (rangeHierarchy_stages omegaCarryStep_diagonal hf.normal hf.positive u).1

theorem successorCoeffStage_epsilon {f : O→O} (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (u i : O) : (ω : O)^(successorCoeffStage f u i)=successorCoeffStage f u i := by
  rcases eq_zero_or_pos u with rfl|up
  · rw [successorCoeffStage,rangeHierarchy_zero]
    exact feps i
  · have H := (rangeHierarchy_stages omegaCarryStep_diagonal hf.normal hf.positive u).2.2 0 up i
    rw [rangeHierarchy_zero] at H
    exact hf.epsilon _ H

theorem successorCoeffStage_epsilonBase {f : O→O} (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (u : O) : EpsilonBase (successorCoeffStage f u) :=
  ⟨successorCoeffStage_normal hf u,epsilon_pos (successorCoeffStage_epsilon hf feps u 0),
    fun a h=>h ▸ successorCoeffStage_epsilon hf feps u a⟩

theorem successorCoeffStage_succ {f : O→O} (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i) (u : O) :
    successorCoeffStage f (u+1)=omegaCarryRange (successorCoeffStage f u) := by
  simp only [successorCoeffStage,rangeHierarchy_succ]
  exact omegaCarryStep_of_epsilonBase (successorCoeffStage_epsilonBase hf feps u)

private theorem successorCoeffStage_veblen {f : O→O} (hf : EpsilonBase f)
    (feps : ∀ i, (ω : O)^f i=f i) (u v i : O) :
    (ω : O)^(veblenWith (successorCoeffStage f u) v i)=veblenWith (successorCoeffStage f u) v i := by
  obtain rfl|vp := eq_zero_or_pos v
  · rw [veblenWith_zero]; exact successorCoeffStage_epsilon hf feps u i
  · have h := veblenWith_veblenWith_of_lt (successorCoeffStage_normal hf u) vp i
    rw [veblenWith_zero] at h
    exact (successorCoeffStage_epsilonBase hf feps u).epsilon _ h

private theorem add_one_left_le_succ (u : O) : 1+u≤Order.succ u := by
  rw [Order.succ_eq_add_one]
  by_cases w : ω≤u
  · rw [one_add_of_omega0_le w]; exact le_self_add
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge w)
    exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

private theorem successorCoeffStage_limit {f : O→O} (hf : EpsilonBase f) {u a : O} (lim : IsSuccLimit u) :
    a∈Set.range (successorCoeffStage f u) ↔ ∀ j<u, a∈Set.range (successorCoeffStage f j) := by
  have unbd : ¬ BddAbove {z | ∀ j<u, z∈Set.range (successorCoeffStage f j)} := by
    rintro ⟨b,hb⟩
    let y := successorCoeffStage f u (Order.succ b)
    have ge : Order.succ b≤y := (successorCoeffStage_normal hf u).strictMono.le_apply
    have inside : y∈{z | ∀ j<u, z∈Set.range (successorCoeffStage f j)} := by
      intro j hj
      exact ⟨y,(rangeHierarchy_stages omegaCarryStep_diagonal hf.normal hf.positive u).2.2 j hj (Order.succ b)⟩
    exact (Order.lt_succ b).not_ge (ge.trans (hb inside))
  rw [successorCoeffStage,rangeHierarchy_limit _ _ lim]
  change a∈Set.range (enumOrd {z | ∀ j<u, z∈Set.range (successorCoeffStage f j)}) ↔ _
  rw [range_enumOrd unbd]
  rfl


/-- Lift both the successor and limit coefficient clauses under
one larger protected coefficient, without identifying it with
the smaller omega-power. -/
theorem original_compound_omega_coefficients (hR : presents (·≤1) true R)
    {b : O} (bp : 0<b) {f : O→O} (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → b<a →
      (R 1 a (higherOmegaPower a 1*b+higherOmegaPower a 0) ↔ a∈Set.range f)) :
    ∀ u a : O, (ω : O)^a=a → b<a → u≤a →
      (R 1 a (higherOmegaPower a 1*b+higherOmegaPower a 0*(1+u)) ↔ a∈Set.range (successorCoeffStage f u)) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih=>
    intro a ea ba ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · rw [add_zero,mul_one,successorCoeffStage,rangeHierarchy_zero]
      exact base ea ba
    · have qA : q<a := (Order.lt_succ q).trans_le ua
      rw [Order.succ_eq_add_one,←add_assoc,successorCoeffStage_succ hf feps]
      let c : O := 1+q
      have cp : 0<c := zero_lt_one.trans_le le_self_add
      have ca : c<a := (add_one_left_le_succ q).trans_lt ((epsilon_is_limit ea).isSuccPrelimit.succ_lt qA)
      exact compound_omega_coeff_succ hR bp cp (successorCoeffStage_epsilonBase hf feps q)
        (successorCoeffStage_epsilon hf feps q) (fun {x} ex xa=>
          ih q (Order.lt_succ _) x ex ((le_max_left _ _).trans_lt xa)
            ((le_add_self : q≤1+q).trans ((le_max_right _ _).trans xa.le))) ea (max_lt ba ca)
    · rw [successorCoeffStage_limit hf lim]
      let M := (isNormal_add_right (higherOmegaPower a 1*b)).comp
        (isNormal_mul_right ((epsilon_pos ea).trans (epsilon_lt_higherOmegaPower ea 0)))
      rw [one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]
      have lb : a<higherOmegaPower a 1*b := (epsilon_lt_higherOmegaPower ea 1).trans_le (by
        simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr bp) (higherOmegaPower a 1))
      constructor
      · intro reach j ju
        have J : 1+j<u := (add_one_left_le_succ j).trans_lt (lim.isSuccPrelimit.succ_lt ju)
        exact (ih j ju a ea ba (ju.le.trans ua)).mp
          (rowOne_between hR le_rfl (lb.le.trans le_self_add) (M.monotone J.le) reach)
      · intro stages
        have above : a<higherOmegaPower a 1*b+higherOmegaPower a 0*u := lb.trans_le le_self_add
        have L := M.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl above
          (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro x ax xu
        obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lim).mp xu
        exact rowOne_between hR le_rfl ax (xj.le.trans (M.monotone (le_add_self : j≤1+j)))
          ((ih j ju a ea ba (ju.le.trans ua)).mpr (stages j ju))

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_compound_omega_coefficients
