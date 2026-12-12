import LogicUnity.CrossRepo.NextExponentScalarCarry

/-! The full scalar hierarchy of K_2 determines K_3, the third finite
successor of the double-omega exponent, in the original row. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable abbrev nextExponentScalarStages :=
  rangeHierarchy heldScalarDiagonal nextExponentDoubleCopies

theorem nextExponentDoubleCopies_base (hR : presents (·≤1) true R) : EpsilonBase nextExponentDoubleCopies :=
  heldScalarDiagonal_base (nextExponentAnchorRange_base hR) (nextExponentAnchorRange_eps hR)

theorem nextExponentDoubleCopies_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(nextExponentDoubleCopies i)=nextExponentDoubleCopies i :=
  heldScalarDiagonal_eps (nextExponentAnchorRange_base hR) (nextExponentAnchorRange_eps hR) i

private theorem next_two_add_eq {u : O} (U : ω≤u) : 2+u=u := by
  rw [show (2:O)=1+1 by norm_num,add_assoc,one_add_of_omega0_le U,one_add_of_omega0_le U]

private theorem next_two_add_lt {u l : O} (L : IsSuccLimit l) (U : u<l) : 2+u<l := by
  by_cases W : ω≤u
  · rwa [next_two_add_eq W]
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge W)
    have E : (2:O)+(n:O)=((n+2:ℕ):O) := by exact_mod_cast Nat.add_comm 2 n
    rw [E]
    exact (natCast_lt_omega0 (n+2)).trans_le (omega0_le_of_isSuccLimit L)

theorem next_exponent_scalar_iff (hR : presents (·≤1) true R)
    (u a : O) (ea : (ω:O)^a=a) (ua : u≤a) :
    R 1 a (nextExponentScalar 2 (2+u) a) ↔ a∈Set.range (nextExponentScalarStages u) := by
  have fB := nextExponentDoubleCopies_base hR
  have fe := nextExponentDoubleCopies_eps hR
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [nextExponentScalarStages,rangeHierarchy_zero,add_zero,
      nextExponentScalar,show (2:O)=1+1 by norm_num,mul_add,mul_one]
    exact next_exponent_double_copies_iff hR ea
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    have Q : 2+u<a := next_two_add_lt (epsilon_is_limit ea) U
    have T : (1:O)<2+u := (show (1:O)<2 by norm_num).trans_le le_self_add
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base heldScalarDiagonal_diagonal fB fe u
    rw [←add_assoc,nextExponentScalarStages,rangeHierarchy_succ]
    have H := next_outer_held_carry hR (by decide : 2≤(2:ℕ)) T hu eu
      (fun {x} ex cx=>ih x ex ((le_add_self : u≤2+u).trans cx.le)) ea Q
    simpa only [nextExponentScalar,mul_add,mul_one] using H
  | limit u lu ih =>
    rw [nextExponentScalarStages,epsilon_range_stages_limit heldScalarDiagonal_diagonal fB lu,
      next_two_add_eq (omega0_le_of_isSuccLimit lu)]
    have A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 2
    let M := isNormal_mul_right ((epsilon_pos ea).trans A)
    have floor (v : O) : a≤nextExponentScalar 2 (2+v) a :=
      (nextExponentScalar_low ea (zero_lt_two.trans_le le_self_add)).le
    constructor
    · intro H j ju
      exact (ih j ju a ea (ju.le.trans ua)).mp
        (rowOne_between hR le_rfl (floor j) (M.monotone (next_two_add_lt lu ju).le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      have ab := nextExponentScalar_low (j:=2) ea (omega0_pos.trans_le (omega0_le_of_isSuccLimit lu))
      apply rowOne_right_at_limit hR le_rfl ab (fun _ e=>L.isSuccPrelimit.lt_iff_exists_lt.mp e)
      intro x ax xu
      obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lu).mp xu
      exact rowOne_between hR le_rfl ax (xj.le.trans (M.monotone le_add_self))
        ((ih j ju a ea (ju.le.trans ua)).mpr (H j ju))

noncomputable def thirdExponentRange : O→O := deriv (fun u=>nextExponentScalarStages u 0)

theorem thirdExponentDiag_normal (hR : presents (·≤1) true R) :
    IsNormal (fun u=>nextExponentScalarStages u 0) :=
  rangeHierarchy_diag_normal heldScalarDiagonal_diagonal (nextExponentDoubleCopies_base hR).normal
    (nextExponentDoubleCopies_base hR).positive

theorem third_exponent_iff (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 2 3) ↔ a∈Set.range thirdExponentRange := by
  have H := next_exponent_scalar_iff hR a a ea le_rfl
  rw [next_two_add_eq (omega_lt_of_epsilon ea).le,nextExponentScalar_diagonal] at H
  rw [H,thirdExponentRange,mem_range_deriv (thirdExponentDiag_normal hR)]
  refine ⟨?_,fun E=>⟨0,E⟩⟩
  rintro ⟨i,E⟩
  have Q := (epsilon_range_stages_base heldScalarDiagonal_diagonal
    (nextExponentDoubleCopies_base hR) (nextExponentDoubleCopies_eps hR) a).1.normal
  exact le_antisymm ((Q.monotone (show (0:O) ≤ i from zero_le)).trans_eq E)
    (thirdExponentDiag_normal hR).strictMono.le_apply

theorem thirdExponentRange_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(thirdExponentRange i)=thirdExponentRange i := by
  let a := thirdExponentRange i
  have F : nextExponentScalarStages a 0=a := deriv_fp (thirdExponentDiag_normal hR) i
  simpa only [F] using (epsilon_range_stages_base heldScalarDiagonal_diagonal
    (nextExponentDoubleCopies_base hR) (nextExponentDoubleCopies_eps hR) a).2 0

theorem thirdExponentRange_base (hR : presents (·≤1) true R) : EpsilonBase thirdExponentRange :=
  ⟨isNormal_deriv _,epsilon_pos (thirdExponentRange_eps hR 0),
    fun x e=>e ▸ thirdExponentRange_eps hR x⟩

noncomputable def thirdExponentMinimum : O := thirdExponentRange 0

theorem thirdExponentMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (multipleSuccessorPower a 2 3)} thirdExponentMinimum := by
  have ea := thirdExponentRange_eps hR 0
  refine ⟨⟨ea,(third_exponent_iff hR ea).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨ea,h⟩
  obtain ⟨i,rfl⟩ := (third_exponent_iff hR ea).mp h
  exact (thirdExponentRange_base hR).normal.monotone zero_le

theorem nextExponentDoubleMinimum_lt_third (hR : presents (·≤1) true R) :
    nextExponentDoubleMinimum<thirdExponentMinimum := by
  let a := thirdExponentMinimum
  have ea := thirdExponentRange_eps hR 0
  have F : nextExponentScalarStages a 0=a := deriv_fp (thirdExponentDiag_normal hR) 0
  have G := (rangeHierarchy_stages heldScalarDiagonal_diagonal (nextExponentDoubleCopies_base hR).normal
    (nextExponentDoubleCopies_base hR).positive a).2.2 0 (epsilon_pos ea) 0
  change nextExponentScalarStages 0 (nextExponentScalarStages a 0)=nextExponentScalarStages a 0 at G
  have G0 : nextExponentScalarStages 0=nextExponentDoubleCopies := rangeHierarchy_zero _ _
  rw [G0,F] at G
  exact ((nextExponentDoubleCopies_base hR).normal.strictMono (epsilon_pos ea)).trans_eq G

theorem thirdExponentMinimum_le_of_iv6 {a : O} (ha : iv6 a) : thirdExponentMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have H : multipleSuccessorPower a 2 3<b :=
    (multipleSuccessorPower_lt_next ep 2 3).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  exact (thirdExponentMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl
    (epsilon_lt_multipleSuccessorPower ep (by decide : 0<(2:ℕ)) 3).le H.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.next_exponent_scalar_iff
#print axioms LogicUnity.CrossRepo.third_exponent_iff
#print axioms LogicUnity.CrossRepo.nextExponentDoubleMinimum_lt_third
#print axioms LogicUnity.CrossRepo.thirdExponentMinimum_le_of_iv6
