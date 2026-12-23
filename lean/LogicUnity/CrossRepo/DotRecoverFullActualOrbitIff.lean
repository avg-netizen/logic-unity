import LogicUnity.CrossRepo.DotRecoverFullOrbitAdapter
import LogicUnity.CrossRepo.DotRecoverFullActualLowerAge
import LogicUnity.CrossRepo.DotRecoverFullIdentityAge
import LogicUnity.CrossRepo.DotRecoverFullOrdinalSeed
import LogicUnity.CrossRepo.JointPinsWellorderCoreTimes
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
namespace LogicUnity.CrossRepo.DotRecoverFullActualOrbitIff
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open DotRecoverFullOreAge DotRecoverFullGapQuotient DotRecoverFullLowerAction
open DotRecoverFullFiniteRoundupCore DotRecoverFullOrbitInvariant DotRecoverFullOrbitAgeIff
open DotRecoverFullOrdinalSeed DotRecoverFullPowers DotRecoverFullGrid
open scoped Classical
universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
variable (z : Self ho)
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => gamma Alg z
local notation "O" => Set.Iio o

noncomputable def closed : ClosedAction (Option Code) O :=
  DotRecoverFullWithIdentity.closed (DotRecoverFullActualLowerAge.closed z)

theorem gamma_omega (n : ℕ) : ω<(γ n).val := Strong.above_omega (num Alg z (2^n)).prop
theorem gamma_prelimit (n : ℕ) : IsSuccPrelimit (γ n).val := Strong.prelimit (num Alg z (2^n)).prop
theorem gamma_initial (n : ℕ) : IsInitial (γ n).val := crit_initial (num Alg z (2^n))

noncomputable def data : CutData (gamma Alg z) where
  cofinal := chart_cofinal z
  mono := (RealizeAbstractTables.strict Alg z).monotone
  omega := gamma_omega z
  prelimit := gamma_prelimit z
  plus n {a b} A B := (gamma_initial z n).isPrincipal_add (gamma_omega z n).le A B
  times n {a b} A B := (gamma_initial z n).isPrincipal_mul (gamma_omega z n).le A B

theorem arithmetic : Arithmetic (gamma Alg z) (closed z) (data z) where
  nat a n := by
    cases a with
    | none => rfl
    | some w =>
      exact (Alg).crit_fix (RealizeQiSource.eval Cmp z w) _
        ((natCast_lt_omega0 n).trans (Strong.above_omega (RealizeQiSource.eval Cmp z w).prop))
  omega a := by
    cases a with
    | none => rfl
    | some w =>
      exact (Alg).crit_fix (RealizeQiSource.eval Cmp z w) _
        (Strong.above_omega (RealizeQiSource.eval Cmp z w).prop)
  plus a x y := by
    cases a with
    | none => rfl
    | some w =>
      let g := RealizeQiSource.eval Cmp z w
      have E : (data z).addO x y=plus g x y := Subtype.ext rfl
      change Horizon.index g.val ((data z).addO x y)= (data z).addO (Horizon.index g.val x) (Horizon.index g.val y)
      rw [E,image_plus]
      exact Subtype.ext rfl
  times a x y := by
    cases a with
    | none => rfl
    | some w =>
      let g := RealizeQiSource.eval Cmp z w
      have E : (data z).mulO x y=times g x y := Subtype.ext rfl
      change Horizon.index g.val ((data z).mulO x y)= (data z).mulO (Horizon.index g.val x) (Horizon.index g.val y)
      rw [E,image_times]
      exact Subtype.ext rfl

noncomputable def actualCore : Core (Option Code) O :=
  DotRecoverFullOrbitAdapter.core (closed z) none rfl
    (data z).next (data z).next_iff (data z).rise (data z).next_mono
    (image_next (data z) (arithmetic z))

noncomputable def actualPair : Pairing (actualCore z) where
  pair := (DotRecoverFullOrdinalSeed.pairing (data z) (arithmetic z)).pair
  left := (DotRecoverFullOrdinalSeed.pairing (data z) (arithmetic z)).left
  right := (DotRecoverFullOrdinalSeed.pairing (data z) (arithmetic z)).right
  image := (DotRecoverFullOrdinalSeed.pairing (data z) (arithmetic z)).image

noncomputable def indexAction (H : AppDyadicCritical.Leveled) : Option Code → ℕ → ℕ
  | none => id
  | some w => DotRecoverFullOreActual.indexAction H w

theorem named_action (H : AppDyadicCritical.Leveled) (a : Option Code) (n : ℕ) :
    (actualCore z).act a (γ n)=γ (indexAction H a n) := by
  cases a with
  | none => rfl
  | some w => exact RealizeQiUniversality.action H z (universeLaws ho) w n

theorem fixed_low : ∃ y : O,(∀ a,(actualCore z).act a y=y)∧∀ n,y<γ n :=
  ⟨(data z).natO 0,fun a=>(arithmetic z).nat a 0,fun n=>(natCast_lt_omega0 0).trans (gamma_omega z n)⟩

theorem critical_floor (w : Code) :
    (Alg).crit z≤(Alg).crit (RealizeQiSource.eval Cmp z w) := by
  rw [RealizeQiUniversality.critical (levelled z) z (universeLaws ho)]
  exact (RealizeAbstractTables.strict Alg z).monotone (Nat.zero_le _)

/-- All points are either common fixed points or have a
cofinal forward orbit, already under composition powers. -/
theorem actual_dichotomy (x : O) :
    (∀ a,(actualCore z).act a x=x)∨∀ c : O,∃ a,c≤(actualCore z).act a x := by
  rcases lt_or_ge x ((Alg).crit z) with L|L
  · left
    intro a
    cases a with
    | none => rfl
    | some w => exact (Alg).crit_fix _ _ (L.trans_le (critical_floor z w))
  · right
    intro c
    obtain ⟨n,N⟩:=orbit_cofinal z c
    let w := power n
    have E := DotRecoverFullActualLowerAge.power_at_crit z n
    have H : c<kappa Alg z (n+1) := N.trans_le ((kappa_strictMono Alg z).monotone (Nat.le_succ n))
    refine ⟨some w,H.le.trans ?_⟩
    rw [←E]
    exact ((Alg).act_strictMono _).monotone L

/-- Exact lower → original finite age inclusion. It follows
from the high-left-factor reflection argument, not from
successor encoding alone. -/
theorem original_lower : DotRecoverFullGraphComparison.GraphAgeTransfer
    (DotRecoverFullActualLowerAge.closed z).lower.act.act
    (DotRecoverFullActualLowerAge.closed z).act.act := by
  classical
  intro I _ W x
  let V := {w : Code | w∈W}
  have F : V.Finite := List.finite_toSet W
  let P : Pattern I := ⟨fun i j=>x i<x j,fun w i j=>lowerImage (DotRecoverFullOreActual.actual z) w (x i)=x j⟩
  have H : DotRecoverFullActualLowerAge.LowerObserves z V P :=
    ⟨x,fun _ _=>Iff.rfl,fun _ _ _ _=>Iff.rfl⟩
  obtain ⟨y,Y⟩:=(DotRecoverFullActualLowerAge.lower_observes_iff z F P).mp H
  exact ⟨y,fun i j=>(Y.1 i j).symm,fun w wW i j=>(Y.2 w wW i j).symm⟩

theorem lower_age_lift : GraphAgeTransfer (actualCore z).lower (actualCore z).act :=
  DotRecoverFullIdentityAge.extend_age (DotRecoverFullActualLowerAge.closed z)
    (DotRecoverFullActualLowerAge.closed z) (original_lower z)

/-- Exact criterion for full finite graph-age inclusion,
between any two actual movers and ranks. The remaining
invariant is a finite list of comparisons of forward codes
at a SINGLE point, with no names or arbitrary extra points. -/
theorem actual_orbit_iff (z' : Self ho') :
    GraphAgeTransfer (actualCore z).act (actualCore z').act↔
      OrbitAgreement (actualCore z) (actualCore z') := by
  let H := levelled z
  exact orbit_age_iff (actualCore z) (actualCore z') rfl rfl rfl
    (gamma Alg z) (gamma (universeAlgebra ho') z') (indexAction H)
    (named_action z H) (named_action z' H)
    (RealizeAbstractTables.strict Alg z) (RealizeAbstractTables.strict (universeAlgebra ho') z')
    (chart_cofinal z) (actual_dichotomy z) (fixed_low z') (lower_age_lift z') (actualPair z')

/-- Adjoining the identity leaves the unlabelled observation
age unchanged, as its graph is just equality of points. -/
theorem observes_of_graph (z' : Self ho')
    (H : GraphAgeTransfer (actualCore z).act (actualCore z').act)
    {I : Type} [Finite I] {W : Set Code} (F : W.Finite) {P : Pattern I}
    (X : Observes Cmp z W P) : Observes (universeComp ho') z' W P := by
  classical
  obtain ⟨x,X⟩:=X
  let V := F.toFinset.toList
  obtain ⟨y,Ord,G⟩:=H I (V.map some) x
  refine ⟨y,fun i j=>(Ord i j).symm.trans (X.1 i j),?_⟩
  intro w M i j
  have U : some w∈V.map some := List.mem_map_of_mem (by simpa [V] using M)
  exact (G (some w) U i j).symm.trans (X.2 w M i j)

theorem graph_of_observes (z' : Self ho')
    (H : ∀ (I : Type) [Finite I] (W : Set Code),W.Finite → ∀ P : Pattern I,
      Observes Cmp z W P → Observes (universeComp ho') z' W P) :
    GraphAgeTransfer (actualCore z).act (actualCore z').act := by
  classical
  intro I _ W x
  let V := {w : Code | some w∈W}
  have F : V.Finite := (List.finite_toSet W).preimage (fun _ _ _ _ h=>Option.some.inj h)
  let P : Pattern I := ⟨fun i j=>x i<x j,fun w i j=>(actualCore z).act (some w) (x i)=x j⟩
  obtain ⟨y,Y⟩:=H I V F P ⟨x,fun _ _=>Iff.rfl,fun _ _ _ _=>Iff.rfl⟩
  refine ⟨y,fun i j=>(Y.1 i j).symm,?_⟩
  intro w M i j
  cases w with
  | some a => exact (Y.2 a M i j).symm
  | none =>
    change x i=x j↔y i=y j
    have A := Y.1 i j
    have B := Y.1 j i
    change y i<y j↔x i<x j at A
    change y j<y i↔x j<x i at B
    exact (le_antisymm_iff.trans (and_congr (not_lt.symm.trans ((not_congr B.symm).trans not_lt))
      (not_lt.symm.trans ((not_congr A.symm).trans not_lt)))).trans le_antisymm_iff.symm

theorem recover_iff (z' : Self ho') :
    (∀ (I : Type) [Finite I] (W : Set Code),W.Finite → ∀ P : Pattern I,
      Observes Cmp z W P → Observes (universeComp ho') z' W P) ↔
    OrbitAgreement (actualCore z) (actualCore z') := by
  constructor
  · intro H
    exact (actual_orbit_iff z z').mp (graph_of_observes z z' H)
  · intro H I _ W F P X
    exact observes_of_graph z z' ((actual_orbit_iff z z').mpr H) F X

#print axioms actualCore
#print axioms actual_dichotomy
#print axioms lower_age_lift
#print axioms recover_iff
end LogicUnity.CrossRepo.DotRecoverFullActualOrbitIff
