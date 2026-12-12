import LogicUnity.CrossRepo.SuccessorTowerCarry
import LogicUnity.CrossRepo.ThirdExponentDoubleCopies

/-! From any exact double-copy calibration, the uniform stack
carry gives every proper later count and the entire next exponent.
The first new application of this reusable step is K_4. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem two_add_limit_absorb {u : O} (U : ω≤u) : 2+u=u := by
  rw [show (2:O)=1+1 by norm_num,add_assoc,one_add_of_omega0_le U,one_add_of_omega0_le U]

private theorem two_add_lt_limit_of_lt {u l : O} (L : IsSuccLimit l) (U : u<l) : 2+u<l := by
  by_cases W : ω≤u
  · rwa [two_add_limit_absorb W]
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge W)
    have E : (2:O)+(n:O)=((n+2:ℕ):O) := by exact_mod_cast Nat.add_comm 2 n
    rw [E]
    exact (natCast_lt_omega0 (n+2)).trans_le (omega0_le_of_isSuccLimit L)

theorem successor_tower_scalar_stages (hR : presents (·≤1) true R) (i : ℕ)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ k,(ω:O)^(f k)=f k)
    (B : ∀ {x : O}, (ω:O)^x=x →
      (R 1 x (multipleSuccessorPower x 2 (i+2)+multipleSuccessorPower x 2 (i+2)) ↔ x∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (U : u≤a) :
    R 1 a (nextExponentScalar (i+2) (2+u) a) ↔
      a∈Set.range (rangeHierarchy (successorTowerCarry i) f u) := by
  have DS := successorTowerCarry_diagonal i
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [rangeHierarchy_zero,add_zero,nextExponentScalar,
      show (2:O)=1+1 by norm_num,mul_add,mul_one]
    exact B ea
  | add_one u ih=>
    have U' : u<a := (lt_add_one u).trans_le U
    have qu : 2+u<a := two_add_lt_limit_of_lt (epsilon_is_limit ea) U'
    have Q : (1:O)<2+u := (show (1:O)<2 by norm_num).trans_le le_self_add
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base DS hf fe u
    rw [rangeHierarchy_succ,←add_assoc]
    exact successor_tower_scalar_carry hR i Q hu eu
      (fun {x} ex cx=>ih x ex ((le_add_self : u≤2+u).trans cx.le)) ea qu
  | limit u lu ih=>
    rw [epsilon_range_stages_limit DS hf lu,two_add_limit_absorb (omega0_le_of_isSuccLimit lu)]
    have A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) (i+2)
    let M := isNormal_mul_right ((epsilon_pos ea).trans A)
    have low (v : O) : a≤nextExponentScalar (i+2) (2+v) a :=
      (nextExponentScalar_low ea (zero_lt_two.trans_le le_self_add)).le
    constructor
    · intro H v vu
      exact (ih v vu a ea (vu.le.trans U)).mp
        (rowOne_between hR le_rfl (low v) (M.monotone (two_add_lt_limit_of_lt lu vu).le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      have ab := nextExponentScalar_low (j:=i+2) ea (omega0_pos.trans_le (omega0_le_of_isSuccLimit lu))
      apply rowOne_right_at_limit hR le_rfl ab (fun _ s=>L.isSuccPrelimit.lt_iff_exists_lt.mp s)
      intro x ax xu
      obtain ⟨v,vu,xv⟩ := (M.lt_iff_exists_lt lu).mp xu
      exact rowOne_between hR le_rfl ax (xv.le.trans (M.monotone le_add_self))
        ((ih v vu a ea (vu.le.trans U)).mpr (H v vu))

theorem successor_tower_next_exponent_iff (hR : presents (·≤1) true R) (i : ℕ)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ k,(ω:O)^(f k)=f k)
    (B : ∀ {x : O}, (ω:O)^x=x →
      (R 1 x (multipleSuccessorPower x 2 (i+2)+multipleSuccessorPower x 2 (i+2)) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 2 (i+3)) ↔ a∈Set.range (stageDiagonalLift (successorTowerCarry i) f) := by
  have H := successor_tower_scalar_stages hR i hf fe B a a ea le_rfl
  rw [two_add_limit_absorb (omega_lt_of_epsilon ea).le,nextExponentScalar_diagonal,
    show i+2+1=i+3 by omega] at H
  let S := successorTowerCarry i
  have N := rangeHierarchy_diag_normal (successorTowerCarry_diagonal i) hf.normal hf.positive
  rw [H,stageDiagonalLift,mem_range_deriv N]
  refine ⟨?_,fun E=>⟨0,E⟩⟩
  rintro ⟨k,E⟩
  have Q := (rangeHierarchy_stages (successorTowerCarry_diagonal i) hf.normal hf.positive a).1
  exact le_antisymm ((Q.monotone (show (0:O) ≤ k from zero_le)).trans_eq E) N.strictMono.le_apply

noncomputable def fourthExponentRange : O→O :=
  stageDiagonalLift (successorTowerCarry 1) thirdExponentDoubleRange

theorem fourth_exponent_iff (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 2 4) ↔ a∈Set.range fourthExponentRange :=
  successor_tower_next_exponent_iff hR 1 (thirdExponentDoubleRange_base hR)
    (thirdExponentDoubleRange_eps hR) (third_exponent_double_copies_iff hR) ea

theorem fourthExponentRange_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(fourthExponentRange i)=fourthExponentRange i :=
  stageDiagonalLift_eps (successorTowerCarry_diagonal 1) (thirdExponentDoubleRange_base hR)
    (thirdExponentDoubleRange_eps hR) i

theorem fourthExponentRange_base (hR : presents (·≤1) true R) : EpsilonBase fourthExponentRange :=
  stageDiagonalLift_base (successorTowerCarry_diagonal 1) (thirdExponentDoubleRange_base hR)
    (thirdExponentDoubleRange_eps hR)

noncomputable def fourthExponentMinimum : O := fourthExponentRange 0

theorem fourthExponentMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (multipleSuccessorPower a 2 4)} fourthExponentMinimum := by
  have ea := fourthExponentRange_eps hR 0
  refine ⟨⟨ea,(fourth_exponent_iff hR ea).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨ea,h⟩
  obtain ⟨i,rfl⟩ := (fourth_exponent_iff hR ea).mp h
  exact (fourthExponentRange_base hR).normal.monotone zero_le

theorem thirdExponentDouble_lt_fourth (hR : presents (·≤1) true R) :
    thirdExponentDoubleMinimum<fourthExponentMinimum := by
  have ep := fourthExponentRange_eps hR 0
  have F := (stageDiagonalLift_diagonal (successorTowerCarry_diagonal 1)).2
    (thirdExponentDoubleRange_base hR).normal (thirdExponentDoubleRange_base hR).positive 0
  exact ((thirdExponentDoubleRange_base hR).normal.strictMono (epsilon_pos ep)).trans_eq F

theorem fourthExponentMinimum_le_of_iv6 {a : O} (ha : iv6 a) : fourthExponentMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have H : multipleSuccessorPower a 2 4<b :=
    (multipleSuccessorPower_lt_next ep 2 4).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  exact (fourthExponentMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl
    (epsilon_lt_multipleSuccessorPower ep (by decide : 0<(2:ℕ)) 4).le H.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.successor_tower_next_exponent_iff
#print axioms LogicUnity.CrossRepo.fourth_exponent_iff
#print axioms LogicUnity.CrossRepo.fourthExponentMinimum_le_of_iv6
