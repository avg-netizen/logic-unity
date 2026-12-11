import LogicUnity.CrossRepo.SuccessorTowerScalarBoundary

/-! With a positive lower scalar, a single held leading power
does not need a separate base buffer. This lifts an exact
single-power calibration to two copies, at every finite level. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem held_single_add_lower_scalar (hR : presents (·≤1) true R)
    {i j : ℕ} (ij : i+3≤j) {c : O} (cp : 0<c) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ k,(ω:O)^(f k)=f k)
    (base : ∀ {x : O}, (ω:O)^x=x → c<x →
      (R 1 x (multipleSuccessorPower x 2 j+nextExponentScalar (i+2) c x) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ca : c<a) :
    R 1 a (multipleSuccessorPower a 2 j+nextExponentScalar (i+2) (c+1) a) ↔
       a∈Set.range (successorTowerCarry i f) := by
  have size : i+([c] : List O).length+2≤j := by simp only [List.length_singleton]; omega
  have A : TowerFrontAdmits 1 [c] := .inr (by
    simpa only [SuccessorTowerStack.floor,SuccessorTowerStack.floor_nil,max_eq_left zero_le] using cp)
  have E (x : O) :
      nextExponentScalar j 1 x+SuccessorTowerStack.eval i [c] x=
        multipleSuccessorPower x 2 j+nextExponentScalar (i+2) c x := by
    simp only [nextExponentScalar,mul_one,SuccessorTowerStack.eval,List.length_nil,Nat.add_zero,add_zero]
  have floor : max (1:O) (SuccessorTowerStack.floor [c])=c := by
    simp only [SuccessorTowerStack.floor,SuccessorTowerStack.floor_nil,max_eq_left zero_le,
      max_eq_right (Order.one_le_iff_pos.mpr cp)]
  have H := successor_tower_stack_carry hR i (j:=j) zero_lt_one [c] size A hf fe
    (fun {x} ex fx=>by rw [E]; exact base ex (by rwa [floor] at fx))
    ea (by rwa [floor])
  rw [E] at H
  simpa only [nextExponentScalar,mul_add,mul_one,add_assoc] using H

theorem held_single_lower_stages (hR : presents (·≤1) true R)
    {i j : ℕ} (ij : i+3≤j) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ k,(ω:O)^(f k)=f k)
    (base : ∀ {x : O}, (ω:O)^x=x →
      (R 1 x (multipleSuccessorPower x 2 j+multipleSuccessorPower x 2 (i+2)) ↔ x∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (ua : u≤a) :
    R 1 a (multipleSuccessorPower a 2 j+nextExponentScalar (i+2) (1+u) a) ↔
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
    simpa only [nextExponentScalar,mul_one] using base ea
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    have cap := one_lt_at (epsilon_is_limit ea) U
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base S hf fe u
    rw [←add_assoc,rangeHierarchy_succ]
    exact held_single_add_lower_scalar hR ij (zero_lt_one.trans_le le_self_add) hu eu
      (fun {x} ex cx=>ih x ex ((le_add_self : u≤1+u).trans cx.le)) ea cap
  | limit u lu ih =>
    rw [epsilon_range_stages_limit S hf lu,one_add_of_omega0_le (omega0_le_of_isSuccLimit lu)]
    have alo := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j
    let M := (isNormal_add_right (multipleSuccessorPower a 2 j)).comp
      (isNormal_mul_right ((epsilon_pos ea).trans
        (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) (i+2))))
    constructor
    · intro H v vu
      exact (ih v vu a ea (vu.le.trans ua)).mp
        (rowOne_between hR le_rfl (alo.le.trans le_self_add) (M.monotone (one_lt_at lu vu).le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      apply rowOne_right_at_limit hR le_rfl (alo.trans_le le_self_add)
        (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
      intro x ax xu
      obtain ⟨v,vu,xv⟩ := (M.lt_iff_exists_lt lu).mp xu
      exact rowOne_between hR le_rfl ax (xv.le.trans (M.monotone le_add_self))
        ((ih v vu a ea (vu.le.trans ua)).mpr (H v vu))

theorem held_single_lower_diagonal (hR : presents (·≤1) true R)
    {i j : ℕ} (ij : i+3≤j) {f : O→O} (hf : EpsilonBase f) (fe : ∀ k,(ω:O)^(f k)=f k)
    (base : ∀ {x : O}, (ω:O)^x=x →
      (R 1 x (multipleSuccessorPower x 2 j+multipleSuccessorPower x 2 (i+2)) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 2 j+multipleSuccessorPower a 2 (i+3)) ↔
      a∈Set.range (stageDiagonalLift (successorTowerCarry i) f) := by
  have H := held_single_lower_stages hR ij hf fe base a a ea le_rfl
  rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,nextExponentScalar_diagonal,
    show i+2+1=i+3 by omega] at H
  have S := successorTowerCarry_diagonal i
  have N := rangeHierarchy_diag_normal S hf.normal hf.positive
  rw [H,stageDiagonalLift,mem_range_deriv N]
  refine ⟨?_,fun E=>⟨0,E⟩⟩
  rintro ⟨k,E⟩
  have Q := (rangeHierarchy_stages S hf.normal hf.positive a).1
  exact le_antisymm ((Q.monotone (show (0:O) ≤ k from zero_le)).trans_eq E) N.strictMono.le_apply

private theorem anchorCountCarry_eps_of_base {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ k,(ω:O)^(f k)=f k) (i : O) :
    (ω:O)^(anchorCountCarry f i)=anchorCountCarry f i := by
  have F := anchorCountCarry_diagonal.2 hf.normal hf.positive i
  simpa only [F] using fe (anchorCountCarry f i)

private theorem anchorCountCarry_base_of_base {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ k,(ω:O)^(f k)=f k) : EpsilonBase (anchorCountCarry f) :=
  ⟨isNormal_deriv _,epsilon_pos (anchorCountCarry_eps_of_base hf fe 0),
    fun a h=>h ▸ anchorCountCarry_eps_of_base hf fe a⟩

noncomputable def heldFiniteTowerRange (f : O→O) : ℕ→O→O
  | 0=>heldScalarDiagonal (anchorCountCarry f)
  | i+1=>stageDiagonalLift (successorTowerCarry i) (heldFiniteTowerRange f i)

theorem heldFiniteTowerRange_base {f : O→O} (hf : EpsilonBase f) (fe : ∀ k,(ω:O)^(f k)=f k) (i : ℕ) :
    EpsilonBase (heldFiniteTowerRange f i) ∧ ∀ k,(ω:O)^(heldFiniteTowerRange f i k)=heldFiniteTowerRange f i k := by
  induction i with
  | zero=>
    exact ⟨heldScalarDiagonal_base (anchorCountCarry_base_of_base hf fe) (anchorCountCarry_eps_of_base hf fe),
      heldScalarDiagonal_eps (anchorCountCarry_base_of_base hf fe) (anchorCountCarry_eps_of_base hf fe)⟩
  | succ i ih=>
    have S := successorTowerCarry_diagonal i
    exact ⟨stageDiagonalLift_base S ih.1 ih.2,stageDiagonalLift_eps S ih.1 ih.2⟩

theorem heldFiniteTowerRange_fixes_base {f : O→O} (hf : EpsilonBase f) (fe : ∀ k,(ω:O)^(f k)=f k)
    (i : ℕ) (k : O) : f (heldFiniteTowerRange f i k)=heldFiniteTowerRange f i k := by
  induction i generalizing k with
  | zero=>
    let y := heldFiniteTowerRange f 0 k
    have H : anchorCountCarry f y=y :=
      heldScalarDiagonal_diagonal.2 (anchorCountCarry_base_of_base hf fe).normal
        (anchorCountCarry_base_of_base hf fe).positive k
    have F := anchorCountCarry_diagonal.2 hf.normal hf.positive y
    simpa only [H] using F
  | succ i ih=>
    let y := heldFiniteTowerRange f (i+1) k
    obtain ⟨H,E⟩ := heldFiniteTowerRange_base hf fe i
    have F : heldFiniteTowerRange f i y=y :=
      (stageDiagonalLift_diagonal (successorTowerCarry_diagonal i)).2 H.normal H.positive k
    simpa only [F] using ih y

theorem held_finite_tower_iff (hR : presents (·≤1) true R) {j : ℕ}
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ k,(ω:O)^(f k)=f k)
    (base : ∀ {x : O}, (ω:O)^x=x →
      (R 1 x (multipleSuccessorPower x 2 j) ↔ x∈Set.range f))
    (i : ℕ) (ij : i+2≤j) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 2 j+multipleSuccessorPower a 2 (i+2)) ↔
      a∈Set.range (heldFiniteTowerRange f i) := by
  induction i generalizing a with
  | zero=>
    have next {x : O} (ex : (ω:O)^x=x) :
        R 1 x (multipleSuccessorPower x 2 j+doubleOmegaAnchor x) ↔ x∈Set.range (anchorCountCarry f) :=
      multiple_successor_held_anchor hR (by omega) hf fe base ex
    exact held_scalar_diagonal_iff hR (by omega)
      (anchorCountCarry_base_of_base hf fe) (anchorCountCarry_eps_of_base hf fe) next ea
  | succ i ih=>
    obtain ⟨B,E⟩ := heldFiniteTowerRange_base hf fe i
    exact held_single_lower_diagonal hR (by omega : i+3≤j) B E
      (fun ex=>ih (by omega) ex) ea

noncomputable def finiteSuccessorRanges : ℕ→O→O
  | 0=>anchorScalarDiagonal
  | i+1=>stageDiagonalLift (successorTowerCarry i) (heldFiniteTowerRange (finiteSuccessorRanges i) i)

theorem finiteSuccessorRanges_base (hR : presents (·≤1) true R) (i : ℕ) :
    EpsilonBase (finiteSuccessorRanges i) ∧ ∀ k,(ω:O)^(finiteSuccessorRanges i k)=finiteSuccessorRanges i k := by
  induction i with
  | zero=>exact ⟨anchorScalarDiagonal_base hR,anchorScalarDiagonal_eps hR⟩
  | succ i ih=>
    obtain ⟨B,E⟩ := heldFiniteTowerRange_base ih.1 ih.2 i
    have S := successorTowerCarry_diagonal i
    exact ⟨stageDiagonalLift_base S B E,stageDiagonalLift_eps S B E⟩

theorem finite_successor_ranges_next_fixes (hR : presents (·≤1) true R) (i : ℕ) (k : O) :
    finiteSuccessorRanges i (finiteSuccessorRanges (i+1) k)=finiteSuccessorRanges (i+1) k := by
  let y := finiteSuccessorRanges (i+1) k
  obtain ⟨B,E⟩ := finiteSuccessorRanges_base hR i
  obtain ⟨C,_⟩ := heldFiniteTowerRange_base B E i
  have F : heldFiniteTowerRange (finiteSuccessorRanges i) i y=y :=
    (stageDiagonalLift_diagonal (successorTowerCarry_diagonal i)).2 C.normal C.positive k
  simpa only [F] using heldFiniteTowerRange_fixes_base B E i y

theorem every_finite_successor_exponent_iff (hR : presents (·≤1) true R) (i : ℕ)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 2 (i+2)) ↔ a∈Set.range (finiteSuccessorRanges i) := by
  induction i generalizing a with
  | zero=>
    rw [←doubleOmegaAnchor_mul_source]
    exact double_omega_anchor_scalar_diagonal_iff hR ea
  | succ i ih=>
    obtain ⟨B,E⟩ := finiteSuccessorRanges_base hR i
    obtain ⟨C,F⟩ := heldFiniteTowerRange_base B E i
    have H := successor_tower_next_exponent_iff hR i C F
      (fun {x} ex=>held_finite_tower_iff hR B E (fun {y} ey=>ih ey) i le_rfl ex) ea
    simpa only [finiteSuccessorRanges,show i+1+2=i+3 by omega] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.every_finite_successor_exponent_iff
