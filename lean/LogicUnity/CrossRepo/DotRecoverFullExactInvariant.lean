import LogicUnity.CrossRepo.DotRecoverFullExactColumn
namespace LogicUnity.CrossRepo.DotRecoverFullExactInvariant
open Function DotRecoverFullOreAge DotRecoverFullGapQuotient DotRecoverFullLowerAction
open DotRecoverFullOneSeedPaths DotRecoverFullOnePointReduction DotRecoverFullExactColumn
open DotRecoverFullStrictSuperposition DotRecoverFullWeakComparisonTransfer
open DotRecoverFullGraphComparison DotRecoverFullComparisonAge
variable {K I : Type} [FI : Finite I] {α β : Type*}
variable [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
variable (S : ClosedAction K α) (one : K) (Id : S.act.act one=id)
variable (N : ℕ→α) (index : K→ℕ→ℕ) (E : SeedEncoding S N)

def Success (W : List (Comparison K I)) (e : Comparison K I) : Prop :=
  Test S one N index (spec one W) e.i e.j (toCode one e.left) (toCode one e.right)

include FI Id E in
theorem success_iff [Countable K]
    (Names : ∀ a n,S.act.act a (N n)=N (index a n)) (NM : StrictMono N)
    (Cofinal : ∀ x,∃ n,x<N n)
    (Lower : GraphAgeTransfer S.lower.act.act S.act.act)
    (W : List (Comparison K I)) (e : Comparison K I) :
    Success S one N index W e↔
      ∃ x : I→α,(∀ w∈W,Weak S.act.act x w)∧Strict S.act.act x e := by
  classical
  constructor
  · intro H
    apply DotRecoverFullGraphComparison.weak_strict_transfer _ _ Lower W e
    obtain ⟨y,Y,L⟩:=lower_of_test S one Id N index E (spec one W) Names NM H
    refine ⟨y,(graph_weak one S Id W y).mp Y,?_⟩
    unfold Strict
    rw [run_code one S Id,run_code one S Id]
    exact L
  · rintro ⟨x,X,L⟩
    letI := Fintype.ofFinite I
    choose n H using fun i=>Cofinal (x i)
    have B : ∃ k,∀ i,x i<N k :=
      ⟨Finset.univ.sup n,fun i=>(H i).trans_le (NM.monotone (Finset.le_sup (f:=n) (Finset.mem_univ i)))⟩
    exact test_of_original S one Id N index E Names W e x X L B

variable (T : ClosedAction K β) (IdT : T.act.act one=id)
variable (M : ℕ→β) (F : SeedEncoding T M)

/-- The entire single-point test-success inclusion, on finite
syntactic networks. The tests themselves refer only to a
regular path language, forward code comparisons and named
ordinal bounds. -/
def InvariantIncl : Prop :=
  ∀ (J : Type) [Finite J] (W : List (Comparison K J)) (e : Comparison K J),
    Success S one N index W e→Success T one M index W e

include Id IdT E F in
/-- An exact iff for full graph-age inclusion. No need to
assume matching entire profiles, only the success of the
specific compiler-path tests. This is a one-point invariant
of the entire finite observation class, not a selected family.
Its evaluation remains a substantive problem. -/
theorem invariant_iff [Countable K]
    (SN : ∀ a n,S.act.act a (N n)=N (index a n)) (TN : ∀ a n,T.act.act a (M n)=M (index a n))
    (NMono : StrictMono N) (MMono : StrictMono M)
    (NCof : ∀ x,∃ n,x<N n) (MCof : ∀ x,∃ n,x<M n)
    (SL : GraphAgeTransfer S.lower.act.act S.act.act)
    (TL : GraphAgeTransfer T.lower.act.act T.act.act)
    (Pair : Pairing T.act.act)
    (Fixed : ∃ t,∀ a,T.act.act a t=t) :
    GraphAgeTransfer S.act.act T.act.act↔InvariantIncl S one N index T M := by
  classical
  constructor
  · intro H J _ W e R
    apply (success_iff T one IdT M index F TN MMono MCof TL W e).mpr
    exact DotRecoverFullGraphComparison.weak_strict_transfer _ _ H W e
      ((success_iff S one Id N index E SN NMono NCof SL W e).mp R)
  · intro Inv J JF W x
    letI : Fintype J := Fintype.ofFinite J
    let Q : List (Comparison K J) :=
      (Finset.univ.toList.flatMap fun i=>Finset.univ.toList.map fun j=>⟨.id,i,.id,j⟩)++
      (W.flatMap fun w=>Finset.univ.toList.flatMap fun i=>Finset.univ.toList.map fun j=>⟨.act w,i,.id,j⟩)
    let V := weakList S.act.act x Q
    let L := strictList S.act.act x Q
    obtain ⟨t,Fix⟩:=Fixed
    have Base : ∃ y : J→β,∀ w∈V,Weak T.act.act y w := by
      refine ⟨fun _=>t,?_⟩
      have R (r : Ref K) : r.run T.act.act t=t := by
        cases r with | id => rfl | act a => exact Fix a
      intro w _
      unfold Weak
      rw [R,R]
    have Witness (e : Comparison K J) (H : e∈L) :
        ∃ y : J→β,(∀ w∈V,Weak T.act.act y w)∧Strict T.act.act y e := by
      apply (success_iff T one IdT M index F TN MMono MCof TL V e).mp
      apply Inv
      apply (success_iff S one Id N index E SN NMono NCof SL V e).mpr
      exact ⟨x,weak_holds S.act.act x Q,strict_holds S.act.act x Q e H⟩
    obtain ⟨y,Y,Z⟩:=Pair.superpose V L (strict_subset S.act.act x Q) Base Witness
    have All := comparison_of_constraints S.act.act T.act.act x y Q Y Z
    refine ⟨y,?_ ,?_⟩
    · intro i j
      have H : (⟨.id,i,.id,j⟩ : Comparison K J)∈Q := by
        apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩
      exact All.2 _ H
    · intro w wW i j
      have H : (⟨.act w,i,.id,j⟩ : Comparison K J)∈Q := by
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

#print axioms success_iff
#print axioms invariant_iff
end LogicUnity.CrossRepo.DotRecoverFullExactInvariant
