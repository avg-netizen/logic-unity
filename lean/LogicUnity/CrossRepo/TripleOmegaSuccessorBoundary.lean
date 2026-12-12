import LogicUnity.CrossRepo.TripleOmegaDoubleBoundary

/-! Once two full third-omega powers are calibrated, take the
ordinal scalar phase. Its diagonal reaches the next successor
exponent, not merely another finite number of copies. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem omegaMultipleTailLimitRange_base {f : O→O} (hf : EpsilonBase f) :
    EpsilonBase (omegaMultipleTailLimitRange f) ∧
      ∀ i,(ω:O)^(omegaMultipleTailLimitRange f i)=omegaMultipleTailLimitRange f i := by
  have ep (i : O) : (ω:O)^(omegaMultipleTailLimitRange f i)=omegaMultipleTailLimitRange f i := by
    obtain ⟨j,e⟩ := (omega_multiple_tail_limit_range hf).mp
      (show omegaMultipleTailLimitRange f i∈Set.range (omegaMultipleTailLimitRange f) from ⟨i,rfl⟩) 0
    exact e ▸ (omegaMultipleSuccessorTailRange_base hf 0).2 j
  exact ⟨⟨isNormal_derivFamily _,epsilon_pos (ep 0),fun i h=>h ▸ ep i⟩,ep⟩

theorem omegaMultipleTailLimitRange_diagonal : DiagonalStep omegaMultipleTailLimitRange := by
  refine ⟨fun {_} _ _=>isNormal_derivFamily _,?_⟩
  intro f N P i
  -- The lower-carry limit is a fixed point of the original base.
  -- The ordinal range constructions preserve positivity even without
  -- the epsilon-image assumption if all the base stages are applicable.
  let a := omegaMultipleTailLimitRange f i
  have e : IsNormal (omegaMultipleSuccessorTailRange f 0) := isNormal_deriv _
  have H := (mem_range_derivFamily (fun s=>by cases s <;> exact isNormal_deriv _)).mp
    (show a∈Set.range (derivFamily (omegaMultipleSuccessorTailRange f)) from ⟨i,rfl⟩) 0
  have nG : IsNormal (anchorCountCarry (lowerOmegaLimitRange f)) := isNormal_deriv _
  have nF : IsNormal (lowerOmegaLimitRange f) := isNormal_derivFamily _
  -- Positivity of these derivatives follows from their normal diagonal
  -- arguments, using the zeroth lower range to exclude the zero fixed point.
  have f0 : 0<lowerOmegaLimitRange f 0 := by
    by_contra! hz
    have Z : lowerOmegaLimitRange f 0=0 := le_antisymm hz zero_le
    have Q := (mem_range_derivFamily (fun s=>by cases s with
      | zero=>exact (finiteOmegaCarry_diagonal 0).1 N P
      | succ s=>exact isNormal_deriv _)).mp
      (show lowerOmegaLimitRange f 0∈Set.range (derivFamily (lowerOmegaPowerRange f)) from ⟨0,rfl⟩) 0
    rw [Z] at Q
    have E := (finiteOmegaCarry_diagonal 0).2 N P 0
    change f (lowerOmegaPowerRange f 0 0)=lowerOmegaPowerRange f 0 0 at E
    rw [Q] at E
    exact P.not_ge E.le
  have g0 : 0<anchorCountCarry (lowerOmegaLimitRange f) 0 := by
    by_contra! hz
    have Z : anchorCountCarry (lowerOmegaLimitRange f) 0=0 := le_antisymm hz zero_le
    have Q := anchorCountCarry_diagonal.2 nF f0 0
    rw [Z] at Q
    exact f0.not_ge Q.le
  have G := heldScalarDiagonal_diagonal.2 nG g0 a
  change anchorCountCarry (lowerOmegaLimitRange f) (omegaMultipleSuccessorTailRange f 0 a)=
    omegaMultipleSuccessorTailRange f 0 a at G
  rw [H] at G
  have J := anchorCountCarry_diagonal.2 nF f0 a
  rw [G] at J
  have allN (n : ℕ) : IsNormal (lowerOmegaPowerRange f n) := by
    cases n with
    | zero=>exact (finiteOmegaCarry_diagonal 0).1 N P
    | succ n=>exact isNormal_deriv _
  have K := (mem_range_derivFamily allN).mp
    (show a∈Set.range (derivFamily (lowerOmegaPowerRange f)) from ⟨a,J⟩) 0
  have fin := (finiteOmegaCarry_diagonal 0).2 N P a
  change f (lowerOmegaPowerRange f 0 a)=lowerOmegaPowerRange f 0 a at fin
  rwa [K] at fin

private theorem two_shift_absorb {u : O} (U : ω≤u) : 2+u=u := by
  rw [show (2:O)=1+1 by norm_num,add_assoc,one_add_of_omega0_le U,one_add_of_omega0_le U]

private theorem two_shift_lt {u l : O} (L : IsSuccLimit l) (U : u<l) : 2+u<l := by
  by_cases W : ω≤u
  · rwa [two_shift_absorb W]
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge W)
    have E : (2:O)+(n:O)=((n+2:ℕ):O) := by exact_mod_cast Nat.add_comm 2 n
    rw [E]
    exact (natCast_lt_omega0 (n+2)).trans_le (omega0_le_of_isSuccLimit L)

theorem triple_omega_scalar_stages (hR : presents (·≤1) true R)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ j,(ω:O)^(f j)=f j)
    (B : ∀ {x : O}, (ω:O)^x=x →
      (R 1 x (omegaMultiplePower x 3+omegaMultiplePower x 3) ↔ x∈Set.range f))
    (u a : O) (ea : (ω:O)^a=a) (U : u≤a) :
    R 1 a (omegaMultiplePower a 3*(2+u)) ↔
      a∈Set.range (rangeHierarchy omegaMultipleTailLimitRange f u) := by
  have DS := omegaMultipleTailLimitRange_diagonal
  induction u using Ordinal.limitRecOn generalizing a with
  | zero =>
    rw [rangeHierarchy_zero,add_zero,show (2:O)=1+1 by norm_num,mul_add,mul_one]
    exact B ea
  | add_one u ih=>
    have U' : u<a := (lt_add_one u).trans_le U
    have qu : 2+u<a := two_shift_lt (epsilon_is_limit ea) U'
    obtain ⟨hu,eu⟩ := epsilon_range_stages_base DS hf fe u
    rw [rangeHierarchy_succ,←add_assoc,mul_add,mul_one]
    exact omega_multiple_plus_triple hR (k:=3) (by decide)
      (zero_lt_two.trans_le le_self_add) hu eu
      (fun {x} ex cx=>ih x ex ((le_add_self : u≤2+u).trans cx.le)) ea qu
  | limit u lu ih=>
    rw [epsilon_range_stages_limit DS hf lu,two_shift_absorb (omega0_le_of_isSuccLimit lu)]
    have A := omegaMultiplePower_gt_source ea (by decide : 0<(3:ℕ))
    let M := isNormal_mul_right ((epsilon_pos ea).trans A)
    have low (v : O) : a<omegaMultiplePower a 3*(2+v) :=
      A.trans_le (scale_multiple_base_le 3 (zero_lt_two.trans_le le_self_add))
    constructor
    · intro H v vu
      exact (ih v vu a ea (vu.le.trans U)).mp
        (rowOne_between hR le_rfl (low v).le (M.monotone (two_shift_lt lu vu).le) H)
    · intro H
      have L := M.map_isSuccLimit lu
      have ab := A.trans_le (scale_multiple_base_le 3 (omega0_pos.trans_le (omega0_le_of_isSuccLimit lu)))
      apply rowOne_right_at_limit hR le_rfl ab (fun _ s=>L.isSuccPrelimit.lt_iff_exists_lt.mp s)
      intro x ax xu
      obtain ⟨v,vu,xv⟩ := (M.lt_iff_exists_lt lu).mp xu
      exact rowOne_between hR le_rfl ax (xv.le.trans (M.monotone le_add_self))
        ((ih v vu a ea (vu.le.trans U)).mpr (H v vu))

noncomputable def tripleOmegaSuccessorRange : O→O :=
  stageDiagonalLift omegaMultipleTailLimitRange tripleOmegaDoubleRange

theorem triple_omega_successor_iff (hR : presents (·≤1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 3 1) ↔ a∈Set.range tripleOmegaSuccessorRange := by
  obtain ⟨F,E⟩ := omegaMultipleTailLimitRange_base (tripleOmegaRange_base hR)
  have S := omegaMultipleTailLimitRange_diagonal
  have H := triple_omega_scalar_stages hR F E (triple_omega_double_iff hR) a a ea le_rfl
  rw [two_shift_absorb (omega_lt_of_epsilon ea).le,
    ←multipleSuccessorPower_zero a 3,multipleSuccessorPower_step 3 0 |> Eq.symm] at H
  have N := rangeHierarchy_diag_normal S F.normal F.positive
  rw [H,tripleOmegaSuccessorRange,stageDiagonalLift,tripleOmegaDoubleRange,mem_range_deriv N]
  refine ⟨?_,fun e=>⟨0,e⟩⟩
  rintro ⟨i,e⟩
  have Q := (rangeHierarchy_stages S F.normal F.positive a).1
  exact le_antisymm ((Q.monotone (show (0:O) ≤ i from zero_le)).trans_eq e) N.strictMono.le_apply

noncomputable def tripleOmegaSuccessorMinimum : O := tripleOmegaSuccessorRange 0

theorem tripleOmegaSuccessorRange_base (hR : presents (·≤1) true R) :
    EpsilonBase tripleOmegaSuccessorRange ∧ ∀ i,(ω:O)^(tripleOmegaSuccessorRange i)=tripleOmegaSuccessorRange i := by
  obtain ⟨F,E⟩ := omegaMultipleTailLimitRange_base (tripleOmegaRange_base hR)
  exact ⟨stageDiagonalLift_base omegaMultipleTailLimitRange_diagonal F E,
    stageDiagonalLift_eps omegaMultipleTailLimitRange_diagonal F E⟩

theorem tripleOmegaSuccessorMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (multipleSuccessorPower a 3 1)} tripleOmegaSuccessorMinimum := by
  have E := (tripleOmegaSuccessorRange_base hR).2 0
  refine ⟨⟨E,(triple_omega_successor_iff hR E).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨ea,r⟩
  obtain ⟨i,rfl⟩ := (triple_omega_successor_iff hR ea).mp r
  exact (tripleOmegaSuccessorRange_base hR).1.normal.monotone zero_le

theorem tripleOmegaDoubleMinimum_lt_successor (hR : presents (·≤1) true R) :
    tripleOmegaDoubleMinimum<tripleOmegaSuccessorMinimum := by
  obtain ⟨F,E⟩ := omegaMultipleTailLimitRange_base (tripleOmegaRange_base hR)
  have G := (stageDiagonalLift_diagonal omegaMultipleTailLimitRange_diagonal).2 F.normal F.positive 0
  exact (F.normal.strictMono (epsilon_pos ((tripleOmegaSuccessorRange_base hR).2 0))).trans_eq G

theorem tripleOmegaSuccessorMinimum_le_of_iv6 {a : O} (ha : iv6 a) : tripleOmegaSuccessorMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ea,b,nb,reach⟩ := h.1 1
  exact (tripleOmegaSuccessorMinimum_least hR).2 ⟨ea,
    rowOne_between hR le_rfl (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(3:ℕ)) 1).le
      ((multipleSuccessorPower_lt_next ea 3 1).trans
        (omegaMultiplePower_lt_epsilon ea nb.1.1 nb.1.2 4)).le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.triple_omega_successor_iff
#print axioms LogicUnity.CrossRepo.tripleOmegaDoubleMinimum_lt_successor
#print axioms LogicUnity.CrossRepo.tripleOmegaSuccessorMinimum_le_of_iv6
