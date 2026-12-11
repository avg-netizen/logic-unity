import LogicUnity.CrossRepo.DoubleOmegaScalarAnchorCarry

/-! All anchor coefficients from two to the source and the resulting
exact next-exponent boundary for the original additive row. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable abbrev anchorScalarStages :=
  rangeHierarchy anchorCountCarry (finiteAnchorCounts 0)

private theorem two_add_eq_of_omega {x : O} (hx : ω≤x) : 2+x=x := by
  rw [show (2:O)=1+1 by norm_num,add_assoc,one_add_of_omega0_le hx,one_add_of_omega0_le hx]

private theorem nat_two_add (n : ℕ) : (2:O)+(n:O)=((n+2:ℕ):O) := by
  exact_mod_cast Nat.add_comm 2 n

private theorem two_add_lt_limit {l u : O} (lim : IsSuccLimit l) (ul : u<l) : 2+u<l := by
  by_cases uω : ω≤u
  · rwa [two_add_eq_of_omega uω]
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge uω)
    exact (nat_two_add n ▸ natCast_lt_omega0 (n+2) :
      (2:O)+(n:O)<ω).trans_le (omega0_le_of_isSuccLimit lim)

theorem anchorScalarStages_eps (hR : presents (·≤1) true R) (u : O) :
    EpsilonBase (anchorScalarStages u) ∧ ∀ i,(ω:O)^(anchorScalarStages u i)=anchorScalarStages u i :=
  epsilon_range_stages_base anchorCountCarry_diagonal (finiteAnchorCounts_base hR 0)
    (finiteAnchorCounts_eps hR 0) u

theorem double_omega_anchor_scalar_iff (hR : presents (·≤1) true R)
    (u a : O) (ea : (ω:O)^a=a) (ua : u≤a) :
    R 1 a (doubleOmegaScalar (2+u) a) ↔ a∈Set.range (anchorScalarStages u) := by
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [add_zero,anchorScalarStages,rangeHierarchy_zero]
    simpa only [doubleOmegaScalar,doubleOmegaCopies,Nat.zero_add,Nat.cast_two] using finite_anchor_count_iff hR 0 ea
  | add_one u ih =>
    have U : u<a := (lt_add_one u).trans_le ua
    have cap := two_add_lt_limit (epsilon_is_limit ea) U
    obtain ⟨hu,eu⟩ := anchorScalarStages_eps hR u
    rw [←add_assoc,anchorScalarStages,rangeHierarchy_succ]
    by_cases wide : ω≤u
    · exact infinite_anchor_count_carry_iff hR
        (by rwa [two_add_eq_of_omega wide]) hu eu
        (fun {b} eb cb=>ih b eb ((le_add_self : u≤2+u).trans cb.le)) ea cap
    · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge wide)
      have move : doubleOmegaScalar (2+(n:O)+1) a=doubleOmegaCopies (n+2+1) a := by
        simp only [nat_two_add,doubleOmegaScalar,doubleOmegaCopies,Nat.cast_succ]
      rw [move]
      apply anchor_count_carry_iff hR (by omega : 2≤n+2) hu eu _ ea
      intro b eb
      have hb : (n:O)≤b := (natCast_lt_omega0 n).le.trans (omega_lt_of_epsilon eb).le
      simpa only [nat_two_add,doubleOmegaScalar,doubleOmegaCopies] using ih b eb hb
  | limit u lu ih =>
    rw [anchorScalarStages,epsilon_range_stages_limit anchorCountCarry_diagonal
      (finiteAnchorCounts_base hR 0) lu,two_add_eq_of_omega (omega0_le_of_isSuccLimit lu)]
    let A := doubleOmegaAnchor a
    have alo : a<A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
    let M := isNormal_mul_right ((epsilon_pos ea).trans alo)
    have floor (v : O) : a≤doubleOmegaScalar (2+v) a := by
      have one : (1:O)≤2+v := (show (1:O)≤2 by norm_num).trans le_self_add
      exact alo.le.trans (by simpa only [doubleOmegaScalar,mul_one] using M.monotone one)
    constructor
    · intro H j ju
      exact (ih j ju a ea (ju.le.trans ua)).mp
        (rowOne_between hR le_rfl (floor j) (M.monotone (two_add_lt_limit lu ju).le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      have ab : a<doubleOmegaScalar u a := alo.trans_le (by
        simpa only [doubleOmegaScalar,mul_one] using M.monotone
          (one_lt_omega0.le.trans (omega0_le_of_isSuccLimit lu)))
      apply rowOne_right_at_limit hR le_rfl ab
        (fun _ s=>L.isSuccPrelimit.lt_iff_exists_lt.mp s)
      intro b h e
      obtain ⟨j,ju,bj⟩ := (M.lt_iff_exists_lt lu).mp e
      exact rowOne_between hR le_rfl h (bj.le.trans (M.monotone le_add_self))
        ((ih j ju a ea (ju.le.trans ua)).mpr (H j ju))

noncomputable def anchorScalarDiagonal : O→O := deriv (fun u=>anchorScalarStages u 0)

theorem anchorScalarDiagonal_normal (hR : presents (·≤1) true R) :
    IsNormal (fun u=>anchorScalarStages u 0) :=
  rangeHierarchy_diag_normal anchorCountCarry_diagonal (finiteAnchorCounts_normal hR 0)
    (finiteAnchorCounts_base hR 0).positive

theorem double_omega_anchor_scalar_diagonal_iff (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaAnchor a*a) ↔ a∈Set.range anchorScalarDiagonal := by
  have H := double_omega_anchor_scalar_iff hR a a ea le_rfl
  rw [two_add_eq_of_omega (omega_lt_of_epsilon ea).le,doubleOmegaScalar] at H
  rw [H,anchorScalarDiagonal,mem_range_deriv (anchorScalarDiagonal_normal hR)]
  refine ⟨?_,fun h=>⟨0,h⟩⟩
  rintro ⟨i,e⟩
  exact le_antisymm
    (((anchorScalarStages_eps hR a).1.normal.monotone (show (0:O) ≤ i from zero_le)).trans_eq e)
    (anchorScalarDiagonal_normal hR).strictMono.le_apply

theorem anchorScalarDiagonal_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(anchorScalarDiagonal i)=anchorScalarDiagonal i := by
  let a := anchorScalarDiagonal i
  have F : anchorScalarStages a 0=a := deriv_fp (anchorScalarDiagonal_normal hR) i
  simpa only [F] using (anchorScalarStages_eps hR a).2 0

noncomputable def anchorScalarMinimum : O := anchorScalarDiagonal 0

theorem anchorScalarMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (doubleOmegaAnchor a*a)} anchorScalarMinimum := by
  have ea := anchorScalarDiagonal_eps hR 0
  refine ⟨⟨ea,(double_omega_anchor_scalar_diagonal_iff hR ea).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro b ⟨eb,reach⟩
  obtain ⟨i,rfl⟩ := (double_omega_anchor_scalar_diagonal_iff hR eb).mp reach
  exact (isNormal_deriv _).monotone zero_le

theorem omegaAnchorCountsMinimum_lt_scalarMinimum (hR : presents (·≤1) true R) :
    omegaAnchorCountsMinimum<anchorScalarMinimum := by
  let a := anchorScalarMinimum
  have ea := anchorScalarDiagonal_eps hR 0
  have F : anchorScalarStages a 0=a := deriv_fp (anchorScalarDiagonal_normal hR) 0
  have sub := (rangeHierarchy_stages anchorCountCarry_diagonal (finiteAnchorCounts_normal hR 0)
    (finiteAnchorCounts_base hR 0).positive a).2.2 ω (omega_lt_of_epsilon ea) 0
  change anchorScalarStages ω (anchorScalarStages a 0)=anchorScalarStages a 0 at sub
  rw [F] at sub
  have K := (anchorScalarStages_eps hR ω).1.normal.strictMono (epsilon_pos ea)
  have H {x : O} (ex : (ω:O)^x=x) :
      R 1 x (doubleOmegaAnchor x*ω) ↔ x∈Set.range (anchorScalarStages ω) := by
    simpa only [two_add_eq_of_omega (show (ω:O) ≤ ω from le_rfl),doubleOmegaScalar] using
      double_omega_anchor_scalar_iff hR ω x ex (omega_lt_of_epsilon ex).le
  have emin := (anchorScalarStages_eps hR ω).2 0
  exact ((omegaAnchorCountsMinimum_least hR).2 ⟨emin,(H emin).mpr ⟨0,rfl⟩⟩).trans_lt (K.trans_eq sub)

theorem anchorScalarMinimum_le_of_iv6 {a : O} (ha : iv6 a) : anchorScalarMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have A : a<doubleOmegaAnchor a :=
    epsilon_lt_multipleSuccessorPower ep (by decide : 0<(2:ℕ)) 1
  have L : a≤doubleOmegaAnchor a*a := A.le.trans (by
    simpa only [mul_one] using mul_le_mul_right (one_lt_omega0.le.trans (omega_lt_of_epsilon ep).le)
      (doubleOmegaAnchor a))
  have H : doubleOmegaAnchor a*a<b := by
    rw [show doubleOmegaAnchor a*a=multipleSuccessorPower a 2 2 from (multipleSuccessorPower_step 2 1).symm]
    exact (multipleSuccessorPower_lt_next ep 2 2).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  exact (anchorScalarMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl L H.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.double_omega_anchor_scalar_iff
#print axioms LogicUnity.CrossRepo.double_omega_anchor_scalar_diagonal_iff
#print axioms LogicUnity.CrossRepo.omegaAnchorCountsMinimum_lt_scalarMinimum
#print axioms LogicUnity.CrossRepo.anchorScalarMinimum_le_of_iv6
