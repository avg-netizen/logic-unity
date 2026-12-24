
import LogicUnity.CrossRepo.DotIClosureSignedSpliceDownCores

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {b c q r : Ω} {xs : List Ω} {l : ℕ}
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {U : Ultrafilter (Ω→Ω)}

/-- At any positive core (not merely the least one), all
nonsuitable terminal facts with proper labels below it have a
constant sign at every roof at or above it. -/
theorem nonsuitable_terminal_constant (B : PosCoreI b)
    (lo : ∀ z∈xs,z<b) (bq : b≤q) (br : b≤r)
    (ns : ¬Suitable (xs++[b]) l) :
    Fact (xs++[q]) l ↔ Fact (xs++[r]) l := by
  have down (t : Ω) (bt : b≤t) (T : Fact (xs++[t]) l) : Fact (xs++[b]) l := by
    have N : ¬Suitable (xs++[t]) l := by simpa [Suitable] using ns
    have V := fact_truncate_to_posCoreI B T N (by simpa only [List.dropLast_concat] using lo)
      (by simp) (by simpa using bt)
    simpa only [List.dropLast_concat] using V
  have up (t : Ω) (bt : b≤t) : Fact (xs++[b]) l→Fact (xs++[t]) l :=
    lift_fact ⟨bt,Local.of_covers B⟩
  exact ⟨fun T=>up r br (down q bq T),fun T=>up q bq (down r br T)⟩

/-- No downward last-cut mixed reversal at a positive-core
parameter can involve only a high terminal roof of a nonsuitable
row. The proof retains the actual signed limit and uses an outer
signed copy of the *failed splice*, rather than discarding it. -/
theorem down_terminal_no_failure (u : BlockSplit reg b c U)
    (v : SignedLimit b S U) (down : ∀ z<c,∀ᶠ f in U.toFilter,f z<b)
    (B : PosCoreI b) (proper : ∀ z∈xs,z<c) (cq : c≤q)
    (ns : ¬Suitable (xs++[q]) l) :
    ¬(∀ᶠ f in U.toFilter,Changed c (xs++[q]) l id f) := by
  classical
  intro N
  obtain ⟨f,C,high⟩:=(N.and (u.high q cq)).exists
  have lo : ∀ᶠ g in U.toFilter,∀ z∈xs,g z<b := by
    have A : ∀ᶠ g in U.toFilter,∀ z∈xs.toFinset,g z<b :=
      (eventually_all_finset _).mpr fun z hz=>down z (proper _ (List.mem_toFinset.mp hz))
    exact A.mono fun _ j _ hz=>j _ (List.mem_toFinset.mpr hz)
  obtain ⟨g,N',J,lo,hq,hfq⟩:=
    ((v.change_after reg C).and ((v (xs++[q]).toFinset).and
      (lo.and ((u.high q cq).and (u.high (f q) high))))).exists
  have low' : ∀ z∈xs.map g,z<b := by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
    exact lo _ hx
  have eq : (xs++[q]).map (spliceAt c (g∘id) (g∘f))=xs.map g++[g (f q)] := by
    rw [List.map_append,List.map_singleton]
    congr 1
    · exact List.map_congr_left fun z hz=>if_pos (proper _ hz)
    · simp [spliceAt,not_lt.mpr cq]
  have diag : Fact (xs++[q]) l ↔ Fact (xs.map g++[g q]) l := by
    simpa only [List.map_append,List.map_singleton] using J.1.2.2 (xs++[q]) l
      (fun _ j=>List.mem_toFinset.mpr j)
  have N'' : ¬Suitable (xs.map g++[b]) l := by simpa [Suitable] using ns
  have T := nonsuitable_terminal_constant B low' (u.lt.le.trans hq) (u.lt.le.trans hfq) N''
  exact N' (eq.symm ▸ (diag.trans T))

#print axioms nonsuitable_terminal_constant
#print axioms down_terminal_no_failure
end LogicUnity.CrossRepo.DotIClosureSignedSplice
