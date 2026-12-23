import LogicUnity.CrossRepo.DotRecoverFullBoundedAge
import LogicUnity.CrossRepo.JointPinsRankReindexPrograms
import LogicUnity.CrossRepo.JointPinsRankContinuity
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
namespace LogicUnity.CrossRepo.DotRecoverFullClosureAge
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical RoadRecover
open DotRecoverFullBoundedAge
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o
variable (z u : Self ho)

def Approx : Prop :=
  ∀ d : O,∃ c : Code,EqualBelow d u (RealizeQiSource.eval Cmp z c)

/-- Literal bounded agreement on the generator's action,
propagated through finitely many compiler codes, preserves
the bounded observation class at each named cut. Together
with generated_named, this closes the entire age under
arbitrary bounded-rank approximations by generated movers. -/
theorem approx_named (H : Approx z u) {I : Type} [Finite I] {W : Set Code}
    (F : W.Finite) (P : Pattern I) (n : ℕ) :
    SeenBelow u (gamma Alg u n) W P↔SeenBelow z (gamma Alg z n) W P := by
  classical
  let d := gamma Alg u n
  let cs := RealizeQiComparison.numeral n :: F.toFinset.toList
  obtain ⟨b,B⟩:=finite_bound u cs d
  obtain ⟨c,C⟩:=H b
  let v := RealizeQiSource.eval Cmp z c
  have Bound (w : Code) (M : w∈W) :
      EqualBelow d (RealizeQiSource.eval Cmp u w) (RealizeQiSource.eval Cmp v w) :=
    (B v C w (List.mem_cons_of_mem _ (by simpa using M))).1
  have E : d=gamma Alg v n := by
    have Q := (B v C (RealizeQiComparison.numeral n) (by simp [cs])).2
    have Qu := RealizeQiUniversality.critical (levelled u) u (universeLaws ho) (RealizeQiComparison.numeral n)
    have Qv := RealizeQiUniversality.critical (levelled u) v (universeLaws ho) (RealizeQiComparison.numeral n)
    rw [RealizeQiComparison.index_numeral] at Qu Qv
    exact Qu.symm.trans (Q.trans Qv)
  have Same : SeenBelow u d W P↔SeenBelow v d W P := by
    constructor <;> rintro ⟨x,X,S⟩
    · exact ⟨x,X,S.1,fun w M i j=>by rw [←(Bound w M).act (X i)];exact S.2 w M i j⟩
    · exact ⟨x,X,S.1,fun w M i j=>by rw [(Bound w M).act (X i)];exact S.2 w M i j⟩
  exact Same.trans (E.symm ▸ generated_named z F P c n)

/-- Equality holds for the entire finite signed age of every
mover in the bounded-rank closure of the generated family. -/
theorem approx_age (H : Approx z u) {I : Type} [Finite I] {W : Set Code}
    (F : W.Finite) (P : Pattern I) :
    Observes Cmp u W P↔Observes Cmp z W P := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  constructor
  · rintro ⟨x,X⟩
    choose n B using fun i=>chart_cofinal u (x i)
    let k := Finset.univ.sup n
    have L (i : I) : x i<gamma Alg u k :=
      (B i).trans_le ((RealizeAbstractTables.strict Alg u).monotone (Finset.le_sup (f:=n) (Finset.mem_univ i)))
    obtain ⟨y,_,Y⟩:=(approx_named z u H F P k).mp ⟨x,L,X⟩
    exact ⟨y,Y⟩
  · rintro ⟨x,X⟩
    choose n B using fun i=>chart_cofinal z (x i)
    let k := Finset.univ.sup n
    have L (i : I) : x i<gamma Alg z k :=
      (B i).trans_le ((RealizeAbstractTables.strict Alg z).monotone (Finset.le_sup (f:=n) (Finset.mem_univ i)))
    obtain ⟨y,_,Y⟩:=(approx_named z u H F P k).mpr ⟨x,L,X⟩
    exact ⟨y,Y⟩

/-- The actual reindex closure, including non-eventually
translating infinite lifts, is covered by the approximation
theorem. The approximating list is nonempty because the
cut is chosen above u's own critical point. -/
theorem reindex_approx (H : Reindex.Approximated z u) : Approx z u := by
  intro d
  obtain ⟨k,K⟩:=orbit_cofinal z (max d ((Alg).crit u))
  obtain ⟨l,R⟩:=H k
  have C : (Alg).crit u<kappa Alg z k := (le_max_right ..).trans_lt K
  have ne : l≠[] := by
    intro E
    subst l
    have F := R (levels o ((Alg).crit u)) (level_lt.mpr C)
    change u.val.val ((horizon ho).point ((Alg).crit u))=(horizon ho).point ((Alg).crit u) at F
    rw [←point_index u.val] at F
    exact ((Alg).crit_lt u).ne ((horizon ho).point.injective F).symm
  obtain ⟨c,Q⟩:=Reindex.as_program z ne
  refine ⟨c,?_⟩
  intro x X
  exact (R x ((horizon ho).increasing ((le_max_left ..).trans K.le) X)).trans ((congrFun Q x).symm)

theorem reindex_age (H : Reindex.Approximated z u) {I : Type} [Finite I] {W : Set Code}
    (F : W.Finite) (P : Pattern I) :
    Observes Cmp u W P↔Observes Cmp z W P :=
  approx_age z u (reindex_approx z u H) F P

theorem lifted_age (H : Reindex.Lifted z u) {I : Type} [Finite I] {W : Set Code}
    (F : W.Finite) (P : Pattern I) :
    Observes Cmp u W P↔Observes Cmp z W P :=
  reindex_age z u ((Reindex.closure z u).mp H) F P

#print axioms approx_named
#print axioms approx_age
#print axioms reindex_approx
#print axioms lifted_age
end LogicUnity.CrossRepo.DotRecoverFullClosureAge
