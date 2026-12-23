import LogicUnity.CrossRepo.DotRecoverFullIdentityAge
import LogicUnity.CrossRepo.DotRecoverFullOrdinalSeed
namespace LogicUnity.CrossRepo.DotRecoverFullProfileCriterion
open Function DotRecoverFullOreAge DotRecoverFullGapQuotient DotRecoverFullLowerAction
open DotRecoverFullOnePointReduction DotRecoverFullStrictSuperposition DotRecoverFullComparisonAge
open DotRecoverFullGraphComparison DotRecoverFullWithIdentity DotRecoverFullIdentityAge
variable {K : Type} {α β : Type*} [LinearOrder α] [LinearOrder β] [WellFoundedLT α] [WellFoundedLT β]
variable (S : ClosedAction K α) (T : ClosedAction K β)
variable (N : ℕ→α) (M : ℕ→β) (index : Option K→ℕ→ℕ)


/-- General theorem: original forward one-point profiles,
with named bounds, suffice for full finite signed graph age
under the explicitly stated seed, arithmetic and reflection
interfaces. The latter are independent of the source mover. -/
theorem profile_suffices [Countable (Option K)]
    (C : S.comp=T.comp) (App : S.act.app=T.act.app)
    (E : SeedEncoding (closed S) N) (F : SeedEncoding (closed T) M)
    (Agree : PointAgreement (closed S) (closed T) N M)
    (SN : ∀ a n,(closed S).act.act a (N n)=N (index a n))
    (TN : ∀ a n,(closed T).act.act a (M n)=M (index a n))
    (MN : StrictMono M)
    (Ncofinal : ∀ x,∃ n,x<N n) (Nmono : Monotone N)
    (Lower : GraphAgeTransfer T.lower.act.act T.act.act)
    (Pair : Pairing (closed T).act.act)
    (Fixed : ∃ t,∀ a,(closed T).act.act a t=t) :
    GraphAgeTransfer S.act.act T.act.act := by
  classical
  intro I FI W x
  letI : Fintype I := Fintype.ofFinite I
  let Q : List (Comparison (Option K) I) :=
    (Finset.univ.toList.flatMap fun i=>Finset.univ.toList.map fun j=>⟨.id,i,.id,j⟩)++
    (W.flatMap fun w=>Finset.univ.toList.flatMap fun i=>Finset.univ.toList.map fun j=>⟨.act (some w),i,.id,j⟩)
  let V := weakList (closed S).act.act x Q
  let L := strictList (closed S).act.act x Q
  have FL : GraphAgeTransfer (closed T).lower.act.act (closed T).act.act := extend_age T T Lower
  obtain ⟨t,Fix⟩:=Fixed
  have Base : ∃ y : I→β,∀ w∈V,Weak (closed T).act.act y w := by
    refine ⟨fun _=>t,?_⟩
    have R (r : Ref (Option K)) : r.run (closed T).act.act t=t := by
      cases r with | id => rfl | act a => exact Fix a
    intro w _
    unfold Weak
    rw [R,R]
  have Bound : ∃ n,∀ i,x i<N n := by
    choose n H using fun i=>Ncofinal (x i)
    exact ⟨Finset.univ.sup n,fun i=>(H i).trans_le (Nmono (Finset.le_sup (f:=n) (Finset.mem_univ i)))⟩
  obtain ⟨y,Y,Z⟩:=full_transfer (closed S) (closed T) none rfl rfl
    (congrArg (DotRecoverFullWithIdentity.comp) C) (congrArg (DotRecoverFullWithIdentity.app) App)
    N M index E F V L (strict_subset (closed S).act.act x Q) x
    (weak_holds (closed S).act.act x Q) (strict_holds (closed S).act.act x Q) Bound Agree SN TN MN
    (fun e=>DotRecoverFullGraphComparison.weak_strict_transfer _ _ FL V e) Pair Base
  have All := comparison_of_constraints (closed S).act.act (closed T).act.act x y Q Y Z
  refine ⟨y,?_ ,?_⟩
  · intro i j
    have H : (⟨.id,i,.id,j⟩ : Comparison (Option K) I)∈Q := by
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩
    exact All.2 _ H
  · intro w wW i j
    have H : (⟨.act (some w),i,.id,j⟩ : Comparison (Option K) I)∈Q := by
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨w,wW,List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩⟩
    have A := All.1 _ H
    have B := All.2 _ H
    change S.act.act w (x i)≤x j↔T.act.act w (y i)≤y j at A
    change S.act.act w (x i)<x j↔T.act.act w (y i)<y j at B
    constructor
    · intro E
      exact le_antisymm (A.mp E.le) (le_of_not_gt (fun H=> (B.mpr H).ne E))
    · intro E
      exact le_antisymm (A.mpr E.le) (le_of_not_gt (fun H=> (B.mp H).ne E))

#print axioms profile_suffices
end LogicUnity.CrossRepo.DotRecoverFullProfileCriterion
