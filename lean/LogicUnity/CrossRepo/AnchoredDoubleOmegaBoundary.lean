import LogicUnity.CrossRepo.AnchoredUpperBandCarry

/-! The next omega-multiple boundary while holding a calibrated
outer anchor fixed. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem finiteOmegaCarry_next_fixes {f : O→O} (hf : EpsilonBase f) (n : ℕ) (i : O) :
    finiteOmegaCarry n f (finiteOmegaCarry (n+1) f i)=finiteOmegaCarry (n+1) f i := by
  rw [finiteOmegaCarry,liftOmegaCarry,if_pos hf]
  -- Unfold the successor occurrence only (the preceding one has variable index).
  let S := finiteOmegaCarry n
  let a := deriv (higherCarryDiag S f) i
  have hs := finiteOmegaCarry_diagonal n
  have B := epsilonBase_step hs hf
  have N := higherCarryDiag_normal hs hf
  have fix : higherCarryDiag S f a=a := deriv_fp N i
  have pos0 : 0<higherCarryDiag S f 0 := by rw [higherCarryDiag,rangeHierarchy_zero]; exact B.positive
  have ap : 0<a := pos0.trans_le ((N.monotone zero_le).trans_eq fix)
  have H := (rangeHierarchy_stages hs B.normal B.positive a).2.2 0 ap 0
  rw [rangeHierarchy_zero] at H
  change rangeHierarchy S (S f) a 0=a at fix
  change S f a=a
  rwa [fix] at H

theorem anchored_finite_omega_power (hR : presents (·≤1) true R)
    {A : O→O} (lo : ∀ {a : O}, (ω:O)^a=a → a≤A a)
    (seed : HasAnchoredUpperCarry R A 0)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i, (ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → (R 1 a (A a) ↔ a∈Set.range f))
    (n : ℕ) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (A a+higherOmegaPower a n) ↔ a∈Set.range (finiteOmegaCarry n f) := by
  have H := anchored_upper_band_carry hR lo seed n [] hf fe
    (fun {b} eb _=>by simpa only [UpperBand.eval_nil,add_zero] using base eb)
    ea (epsilon_pos ea)
  simpa only [UpperBand.eval_nil,add_zero] using H

noncomputable def anchoredDoubleOmegaRange (f : O→O) : O→O :=
  derivFamily (fun n : ℕ=>finiteOmegaCarry n f)

theorem anchoredDoubleOmegaRange_iff {f : O→O} (hf : EpsilonBase f) (a : O) :
    a∈Set.range (anchoredDoubleOmegaRange f) ↔ ∀ n, a∈Set.range (finiteOmegaCarry n f) := by
  rw [anchoredDoubleOmegaRange,mem_range_derivFamily (fun n=>(finiteOmegaCarry_diagonal n).1 hf.normal hf.positive)]
  constructor
  · intro hs n
    exact ⟨a,hs n⟩
  · intro hs n
    obtain ⟨i,e⟩ := hs (n+1)
    exact e ▸ finiteOmegaCarry_next_fixes hf n i

theorem anchored_double_omega_power (hR : presents (·≤1) true R)
    {A : O→O} (lo : ∀ {a : O}, (ω:O)^a=a → a≤A a)
    (seed : HasAnchoredUpperCarry R A 0)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i, (ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → (R 1 a (A a) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (A a+a^(ω*2)) ↔ a∈Set.range (anchoredDoubleOmegaRange f) := by
  let M := (isNormal_add_right (A a)).comp
    ((isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).comp
      (isNormal_add_right (ω:O)))
  have eq : (ω:O)*2=ω+ω := by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
  rw [eq,anchoredDoubleOmegaRange_iff hf]
  have mon (n : ℕ) : A a+higherOmegaPower a n<A a+a^(ω+ω) := by
    have H := M.strictMono (natCast_lt_omega0 n)
    simpa only [higherOmegaPower,Function.comp_apply] using H
  constructor
  · intro reach n
    exact (anchored_finite_omega_power hR lo seed hf fe base n ea).mp
      (rowOne_between hR le_rfl ((lo ea).trans le_self_add) (mon n).le reach)
  · intro all
    have above : a<A a+a^(ω+ω) := ((lo ea).trans le_self_add).trans_lt (mon 0)
    have L := M.map_isSuccLimit isSuccLimit_omega0
    apply rowOne_right_at_limit hR le_rfl above (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro x ax xu
    obtain ⟨v,vω,xv⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp xu
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp vω
    exact rowOne_between hR le_rfl ax xv.le
      ((anchored_finite_omega_power hR lo seed hf fe base n ea).mpr (all n))

theorem original_omega_times_two_successor_plus_double_omega (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (a^(ω*2+1)+a^(ω*2)) ↔ a∈Set.range (anchoredDoubleOmegaRange omegaTimesTwoSuccRange) := by
  have H := anchored_double_omega_power hR
    (A:=fun a=>multipleSuccessorPower a 2 1)
    (fun ea=>(epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1).le)
    (multiple_successor_upper_band_carry hR (by decide) (by decide) 0)
    (omegaTimesTwoSuccRange_base hR) (omegaTimesTwoSuccRange_eps hR)
    (fun {b} eb=>by simpa only [multipleSuccessorPower,Nat.cast_two,Nat.cast_one]
      using original_omega_times_two_successor_iff hR eb) ea
  simpa only [multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using H

noncomputable def omegaTimesTwoSuccessorDoubleTailMinimum : O :=
  anchoredDoubleOmegaRange omegaTimesTwoSuccRange 0

theorem omegaTimesTwoSuccessorDoubleTail_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (a^(ω*2+1)+a^(ω*2))} omegaTimesTwoSuccessorDoubleTailMinimum := by
  let f := omegaTimesTwoSuccRange
  let a := omegaTimesTwoSuccessorDoubleTailMinimum
  have B := omegaTimesTwoSuccRange_base hR
  have F : ∀ n, finiteOmegaCarry n f a=a :=
    (mem_range_derivFamily (fun n=>(finiteOmegaCarry_diagonal n).1 B.normal B.positive)).mp ⟨0,rfl⟩
  have ep : (ω:O)^a=a := (epsilonBase_step (finiteOmegaCarry_diagonal 0) B).epsilon a (F 0)
  refine ⟨⟨ep,(original_omega_times_two_successor_plus_double_omega hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro b ⟨eb,rb⟩
  obtain ⟨i,rfl⟩ := (original_omega_times_two_successor_plus_double_omega hR eb).mp rb
  exact (isNormal_derivFamily _).monotone zero_le

theorem omegaTimesTwoSuccessorTailMinimum_lt_double_tail (hR : presents (·≤1) true R) :
    omegaTimesTwoSuccessorTailMinimum<omegaTimesTwoSuccessorDoubleTailMinimum := by
  let a := omegaTimesTwoSuccessorDoubleTailMinimum
  have ep := (omegaTimesTwoSuccessorDoubleTail_least hR).1.1
  have B := omegaTimesTwoSuccRange_base hR
  have F : ∀ n, finiteOmegaCarry n omegaTimesTwoSuccRange a=a :=
    (mem_range_derivFamily (fun n=>(finiteOmegaCarry_diagonal n).1 B.normal B.positive)).mp ⟨0,rfl⟩
  have H := ((finiteOmegaCarry_diagonal 0).1 B.normal B.positive).strictMono (epsilon_pos ep)
  rwa [F 0,finiteOmegaCarry,omegaCarryStep_of_epsilonBase B] at H

theorem omegaTimesTwoSuccessorDoubleTailMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    omegaTimesTwoSuccessorDoubleTailMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have H : a^(ω*2+1)<b := by
    have Q := (multipleSuccessorPower_lt_next ep 2 1).trans
      (omegaMultiplePower_lt_epsilon ep eb ab 3)
    simpa only [multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using Q
  have P : a^(ω*2)<b := by
    simpa only [omegaMultiplePower,Nat.cast_two] using omegaMultiplePower_lt_epsilon ep eb ab 2
  have lo : a≤a^(ω*2+1) := by
    simpa only [multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using
      (epsilon_lt_multipleSuccessorPower ep (k:=2) (by decide) 1).le
  exact (omegaTimesTwoSuccessorDoubleTail_least hR).2
    ⟨ep,rowOne_between hR le_rfl (lo.trans le_self_add) (principal H P).le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_times_two_successor_plus_double_omega
#print axioms LogicUnity.CrossRepo.omegaTimesTwoSuccessorDoubleTailMinimum_le_of_iv6
