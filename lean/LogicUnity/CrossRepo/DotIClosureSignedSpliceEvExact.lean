
import LogicUnity.CrossRepo.DotIClosureSignedSpliceArrays
import LogicUnity.CrossRepo.DotIClosureShiftNativeReflect

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {b c q : Ω} {F : Finset Ω} {U : Ultrafilter (Ω→Ω)}

def EvExact (c q : Ω) (U : Ultrafilter (Ω→Ω)) : Prop :=
  ∀ zs n,(∀ z∈zs,z<q)→
    ∀ᶠ f in U.toFilter,Fact zs n ↔ Fact (zs.map (spliceAt c id f)) n

def EvDefectAt (c q : Ω) (U : Ultrafilter (Ω→Ω)) : Prop :=
  ∃ xs l,∀ᶠ f in U.toFilter,Changed c (xs++[q]) l id f

theorem splice_mono_event (u : BlockSplit reg b c U)
    (v : SignedLimit b S U) (F : Finset Ω) :
    ∀ᶠ f in U.toFilter, ∀ x∈F,∀ y∈F,x<y→spliceAt c id f x<spliceAt c id f y := by
  refine ((v F).and (u.event_high reg F)).mono ?_
  intro f ⟨K,M⟩ x hx y hy xy
  unfold spliceAt
  split <;> split
  · exact xy
  · next xc cy => exact xc.trans_le (M _ hy (le_of_not_gt cy))
  · next xc yc => exact (xc (xy.trans yc)).elim
  · exact K.1.1 _ hx _ hy xy

/-- At a least eventual native defect, the entire signed lower
finite diagram, not just a bounded family of tests, is eventually
exact on any particular finite support. -/
theorem EvExact.copy_event (E : EvExact c q U)
    (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (lo : ∀ x∈F,x<q) :
    ∀ᶠ f in U.toFilter,Copy c F (spliceAt c id f) := by
  classical
  let A := (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1)
  have tests : ∀ᶠ f in U.toFilter,∀ i∈A,Fact i.1 i.2 ↔ Fact (i.1.map (spliceAt c id f)) i.2 := by
    apply (eventually_all_finset A).mpr
    intro i hi
    have h := (Finset.mem_product.mp hi).1
    have sub := (List.mem_sublists.mp (List.mem_toFinset.mp h)).subset
    exact E i.1 i.2 (fun z hz=>lo _ ((Finset.mem_sort _).mp (sub hz)))
  refine ((splice_mono_event reg u v F).and tests).mono ?_
  intro f ⟨M,T⟩
  refine ⟨M,fun x hx xc=>if_pos xc,?_⟩
  intro zs n sub
  have sh := shape_map_iff_of_strictMonoOn M sub (l:=n)
  by_cases H : ShapedFacts.Shape zs n
  · have sorted := sorted_test H.1 sub
    have card := (List.mem_sublists.mp (List.mem_toFinset.mp sorted)).length_le
    rw [Finset.length_sort] at card
    exact T (zs,n) (Finset.mem_product.mpr ⟨sorted,Finset.mem_range.mpr (by have := H.2.2;omega)⟩)
  exact iff_of_false (fun x=>H (fact_shape x)) (fun x=>H (sh.mpr (fact_shape x)))

/-- The least source roof is selected over eventual discrepancies
of the actual signed-limit splice, not over an invented globally
strict map. All lower source roofs are exact eventually. -/
theorem least_eventual_defect (H : ∃ q,EvDefectAt c q U) :
    ∃ q,EvDefectAt c q U ∧ EvExact c q U := by
  classical
  let A : Set Ω := {q|EvDefectAt c q U}
  have ne : A.Nonempty := H
  let q := wellFounded_lt.min A ne
  have Q : q∈A := wellFounded_lt.min_mem A ne
  refine ⟨q,Q,?_⟩
  intro zs n lo
  by_cases empty : zs=[]
  · subst zs
    exact Eventually.of_forall fun _=>by simp
  let z := zs.getLast empty
  have zq := lo _ (List.getLast_mem empty)
  have N : ¬EvDefectAt c z U := fun J=>wellFounded_lt.not_lt_min A J zq
  have K : ¬(∀ᶠ f in U.toFilter,Changed c (zs.dropLast++[z]) n id f) :=
    fun C=>N ⟨_,_,C⟩
  have E := (U.em (fun f=>Changed c (zs.dropLast++[z]) n id f)).resolve_left K
  have E' := E.mono (fun f h=>not_not.mp h)
  change ∀ᶠ f in U.toFilter, Fact (zs.dropLast++[z]) n ↔
    Fact ((zs.dropLast++[z]).map (spliceAt c id f)) n at E'
  have eq : zs.dropLast++[z]=zs := List.dropLast_append_getLast empty
  rwa [eq] at E'

#print axioms splice_mono_event
#print axioms EvExact.copy_event
#print axioms least_eventual_defect
end LogicUnity.CrossRepo.DotIClosureSignedSplice
