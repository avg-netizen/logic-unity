import LogicUnity.CrossRepo.OmegaMultipleTowerCarry
import LogicUnity.CrossRepo.TripleOmegaLowerBand

/-! One fixed whole omega-multiple power admits all finite
double-omega successor powers, and their next limit. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem omega_multiple_add_lower_scalar (hR : presents (·≤1) true R)
    {i k : ℕ} (kp : 3≤k) {q c : O} (qp : 0<q) (cp : 0<c) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ r,(ω:O)^(f r)=f r)
    (base : ∀ {x : O}, (ω:O)^x=x → max q c<x →
      (R 1 x (omegaMultiplePower x k*q+nextExponentScalar (i+2) c x) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ca : max q c<a) :
    R 1 a (omegaMultiplePower a k*q+nextExponentScalar (i+2) (c+1) a) ↔
       a∈Set.range (successorTowerCarry i f) := by
  have E (x : O) : SuccessorTowerStack.eval i [c] x=nextExponentScalar (i+2) c x := by
    simp only [SuccessorTowerStack.eval,List.length_nil,Nat.add_zero,add_zero]
  have F : SuccessorTowerStack.floor [c]=c := by
    simp only [SuccessorTowerStack.floor,SuccessorTowerStack.floor_nil,max_eq_left zero_le]
  have H := omega_multiple_stack_carry hR kp qp i [c] (F.symm ▸ cp) hf fe
    (fun {x} ex fx=>by rw [E]; exact base ex (by rwa [F] at fx)) ea (by rwa [F])
  rw [E] at H
  simpa only [nextExponentScalar,mul_add,mul_one,add_assoc] using H

theorem omega_multiple_lower_stages (hR : presents (·≤1) true R)
    {i k : ℕ} (kp : 3≤k) {q : O} (qp : 0<q) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ k,(ω:O)^(f k)=f k)
    (base : ∀ {x : O}, (ω:O)^x=x → q<x →
      (R 1 x (omegaMultiplePower x k*q+multipleSuccessorPower x 2 (i+2)) ↔ x∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (qa : q<a) (ua : u≤a) :
    R 1 a (omegaMultiplePower a k*q+nextExponentScalar (i+2) (1+u) a) ↔
      a∈Set.range (rangeHierarchy (successorTowerCarry i) f u) := by
  have one_lt_at {u l : O} (L : IsSuccLimit l) (U : u<l) : 1+u<l := by
    by_cases W : ω≤u
    · rwa [one_add_of_omega0_le W]
    · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge W)
      have E : (1:O)+(n:O)=((n+1:ℕ):O) := by exact_mod_cast Nat.add_comm 1 n
      rw [E]
      exact (natCast_lt_omega0 (n+1)).trans_le (omega0_le_of_isSuccLimit L)
  have S := successorTowerCarry_diagonal i
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [add_zero,rangeHierarchy_zero]
    simpa only [nextExponentScalar,mul_one] using base ea qa
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    have cap := one_lt_at (epsilon_is_limit ea) U
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base S hf fe u
    rw [←add_assoc,rangeHierarchy_succ]
    exact omega_multiple_add_lower_scalar hR kp qp (zero_lt_one.trans_le le_self_add) hu eu
      (fun {x} ex cx=>ih x ex ((le_max_left _ _).trans_lt cx)
        ((le_add_self : u≤1+u).trans ((le_max_right _ _).trans cx.le))) ea (max_lt qa cap)
  | limit u lu ih =>
    rw [epsilon_range_stages_limit S hf lu,one_add_of_omega0_le (omega0_le_of_isSuccLimit lu)]
    have alo := (omegaMultiplePower_gt_source ea (by omega : 0<k)).trans_le (scale_multiple_base_le k qp)
    let M := (isNormal_add_right (omegaMultiplePower a k*q)).comp
      (isNormal_mul_right ((epsilon_pos ea).trans
        (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) (i+2))))
    constructor
    · intro H v vu
      exact (ih v vu a ea qa (vu.le.trans ua)).mp
        (rowOne_between hR le_rfl (alo.le.trans le_self_add) (M.monotone (one_lt_at lu vu).le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      apply rowOne_right_at_limit hR le_rfl (alo.trans_le le_self_add)
        (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
      intro x ax xu
      obtain ⟨v,vu,xv⟩ := (M.lt_iff_exists_lt lu).mp xu
      exact rowOne_between hR le_rfl ax (xv.le.trans (M.monotone le_add_self))
        ((ih v vu a ea qa (vu.le.trans ua)).mpr (H v vu))

theorem omega_multiple_lower_diagonal (hR : presents (·≤1) true R)
    {i k : ℕ} (kp : 3≤k) {q : O} (qp : 0<q) {f : O→O} (hf : EpsilonBase f) (fe : ∀ k,(ω:O)^(f k)=f k)
    (base : ∀ {x : O}, (ω:O)^x=x → q<x →
      (R 1 x (omegaMultiplePower x k*q+multipleSuccessorPower x 2 (i+2)) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (qa : q<a) :
    R 1 a (omegaMultiplePower a k*q+multipleSuccessorPower a 2 (i+3)) ↔
      a∈Set.range (stageDiagonalLift (successorTowerCarry i) f) := by
  have H := omega_multiple_lower_stages hR kp qp hf fe base a a ea qa le_rfl
  rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,nextExponentScalar_diagonal,
    show i+2+1=i+3 by omega] at H
  have S := successorTowerCarry_diagonal i
  have N := rangeHierarchy_diag_normal S hf.normal hf.positive
  rw [H,stageDiagonalLift,mem_range_deriv N]
  refine ⟨?_,fun E=>⟨0,E⟩⟩
  rintro ⟨k,E⟩
  have Q := (rangeHierarchy_stages S hf.normal hf.positive a).1
  exact le_antisymm ((Q.monotone (show (0:O) ≤ k from zero_le)).trans_eq E) N.strictMono.le_apply

theorem lowerOmegaLimitRange_base {f : O→O} (hf : EpsilonBase f) :
    EpsilonBase (lowerOmegaLimitRange f) ∧
      ∀ i,(ω:O)^(lowerOmegaLimitRange f i)=lowerOmegaLimitRange f i := by
  have ep (i : O) : (ω:O)^(lowerOmegaLimitRange f i)=lowerOmegaLimitRange f i := by
    obtain ⟨j,e⟩ := (lowerOmegaLimit_range hf _).mp
      (show lowerOmegaLimitRange f i∈Set.range (lowerOmegaLimitRange f) from ⟨i,rfl⟩) 0
    exact e ▸ lowerOmegaPowerRange_eps hf 0 j
  exact ⟨⟨isNormal_derivFamily _,epsilon_pos (ep 0),fun i h=>h ▸ ep i⟩,ep⟩

theorem lowerOmegaLimitRange_fixes {f : O→O} (hf : EpsilonBase f) (i : O) :
    f (lowerOmegaLimitRange f i)=lowerOmegaLimitRange f i := by
  obtain ⟨j,e⟩ := (lowerOmegaLimit_range hf _).mp
    (show lowerOmegaLimitRange f i∈Set.range (lowerOmegaLimitRange f) from ⟨i,rfl⟩) 0
  have h := (finiteOmegaCarry_diagonal 0).2 hf.normal hf.positive j
  change f (lowerOmegaPowerRange f 0 j)=lowerOmegaPowerRange f 0 j at h
  rwa [e] at h

theorem omega_multiple_plus_double_anchor (hR : presents (·≤1) true R)
    {k : ℕ} (kp : 3≤k) {q : O} (qp : 0<q) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (base : ∀ {x : O}, (ω:O)^x=x → q<x → (R 1 x (omegaMultiplePower x k*q) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (qa : q<a) :
    R 1 a (omegaMultiplePower a k*q+doubleOmegaAnchor a) ↔
      a∈Set.range (anchorCountCarry (lowerOmegaLimitRange f)) := by
  obtain ⟨B,E⟩ := lowerOmegaLimitRange_base hf
  have H := omega_multiple_tower_anchor_count hR kp qp [] 0 (s:=1) (Or.inr rfl)
    (Or.inr (Or.inr zero_lt_one)) B E
    (fun {x} ex fx=>by
      simpa only [omegaMultipleTowerBand,SuccessorTowerStack.eval_nil,doubleOmegaScalar,mul_zero,mul_one,add_zero,
        omegaMultiplePower,Nat.cast_two] using original_scaled_multiple_plus_lower_limit hR (by omega : 2≤k) qp hf fe base ex (by simpa only [SuccessorTowerStack.floor_nil,max_eq_left zero_le] using fx))
    ea (by simpa only [SuccessorTowerStack.floor_nil,max_eq_left zero_le] using qa)
  simpa only [SuccessorTowerStack.eval_nil,zero_add,mul_one,doubleOmegaScalar,add_zero] using H

theorem omega_multiple_plus_second_exponent (hR : presents (·≤1) true R)
    {k : ℕ} (kp : 3≤k) {q : O} (qp : 0<q) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (base : ∀ {x : O}, (ω:O)^x=x → q<x → (R 1 x (omegaMultiplePower x k*q) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (qa : q<a) :
    R 1 a (omegaMultiplePower a k*q+multipleSuccessorPower a 2 2) ↔
      a∈Set.range (heldScalarDiagonal (anchorCountCarry (lowerOmegaLimitRange f))) := by
  obtain ⟨B,E⟩ := lowerOmegaLimitRange_base hf
  have H := omega_multiple_tower_seed hR kp qp [] (s:=1) (Or.inr rfl)
    (fun u=>Or.inr (Or.inl (zero_lt_one.trans_le le_self_add)))
    (anchorCountCarry_base_of_base B E) (anchorCountCarry_eps_of_base B E)
    (fun {x} ex fx=>by
      simpa only [SuccessorTowerStack.eval_nil,add_zero,doubleOmegaScalar,mul_one] using
        omega_multiple_plus_double_anchor hR kp qp hf fe base ex ((le_max_left _ _).trans_lt fx))
    ea (by simpa only [SuccessorTowerStack.floor_nil,max_eq_left zero_le] using qa)
  simpa only [SuccessorTowerStack.eval_nil,add_zero] using H

noncomputable def omegaMultipleSuccessorTailRange (f : O→O) : ℕ→O→O
  | 0=>heldScalarDiagonal (anchorCountCarry (lowerOmegaLimitRange f))
  | i+1=>stageDiagonalLift (successorTowerCarry i) (omegaMultipleSuccessorTailRange f i)

theorem omegaMultipleSuccessorTailRange_base {f : O→O} (hf : EpsilonBase f) (i : ℕ) :
    EpsilonBase (omegaMultipleSuccessorTailRange f i) ∧
      ∀ j,(ω:O)^(omegaMultipleSuccessorTailRange f i j)=omegaMultipleSuccessorTailRange f i j := by
  induction i with
  | zero=>
    obtain ⟨B,E⟩ := lowerOmegaLimitRange_base hf
    exact ⟨heldScalarDiagonal_base (anchorCountCarry_base_of_base B E) (anchorCountCarry_eps_of_base B E),
      heldScalarDiagonal_eps (anchorCountCarry_base_of_base B E) (anchorCountCarry_eps_of_base B E)⟩
  | succ i ih=>
    exact ⟨stageDiagonalLift_base (successorTowerCarry_diagonal i) ih.1 ih.2,
      stageDiagonalLift_eps (successorTowerCarry_diagonal i) ih.1 ih.2⟩

theorem omegaMultipleSuccessorTailRange_next_fixes {f : O→O} (hf : EpsilonBase f) (i : ℕ) (j : O) :
    omegaMultipleSuccessorTailRange f i (omegaMultipleSuccessorTailRange f (i+1) j)=
      omegaMultipleSuccessorTailRange f (i+1) j :=
  (stageDiagonalLift_diagonal (successorTowerCarry_diagonal i)).2
    (omegaMultipleSuccessorTailRange_base hf i).1.normal (omegaMultipleSuccessorTailRange_base hf i).1.positive j

theorem omega_multiple_plus_successor_exponent (hR : presents (·≤1) true R)
    {k : ℕ} (kp : 3≤k) {q : O} (qp : 0<q) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^(f i)=f i)
    (base : ∀ {x : O}, (ω:O)^x=x → q<x → (R 1 x (omegaMultiplePower x k*q) ↔ x∈Set.range f))
    (i : ℕ) {a : O} (ea : (ω:O)^a=a) (qa : q<a) :
    R 1 a (omegaMultiplePower a k*q+multipleSuccessorPower a 2 (i+2)) ↔
      a∈Set.range (omegaMultipleSuccessorTailRange f i) := by
  induction i generalizing a with
  | zero=>exact omega_multiple_plus_second_exponent hR kp qp hf fe base ea qa
  | succ i ih=>
    have H := omegaMultipleSuccessorTailRange_base hf i
    simpa only [omegaMultipleSuccessorTailRange,show i+1+2=i+3 by omega] using
      omega_multiple_lower_diagonal hR kp qp H.1 H.2 (fun {x} ex qx=>ih ex qx) ea qa

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.omega_multiple_plus_double_anchor
#print axioms LogicUnity.CrossRepo.omega_multiple_plus_successor_exponent
