
import LogicUnity.CrossRepo.DotIClosureEdgeLifetimeMinHead
import LogicUnity.CrossRepo.ImageCoreCofinalLiftWidths

namespace LogicUnity.CrossRepo.DotIClosureEdgeLifetime
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b p c : Ω}
variable (reg : Reg Ω)

/-- The minimal linked counterexample to transfer from a cut cannot
have any width-two pair, anywhere, not only at its chosen bad edge.
Width-two incoming gives a smaller pinned head of width one, whose
triple cannot transfer to the sparse cut. -/
theorem EarlierTransfer.no_width_two (C : Cut a) (P : Pin a b)
    (E : EarlierTransfer a b) (p : Ω) : ¬Width reg 2 b p := by
  intro W
  obtain ⟨r,rb,m,V⟩:=W.incoming {a} (by simp [P.lt])
  have ar := m _ (Finset.mem_singleton_self a)
  have Pa := P.tree V.pin ar
  have T := E _ rb Pa _ _ V.row
  have cov := (Cut.sparse C).triple_covBy T
  exact cov.2 (run_cov reg b 0).1 (run_cov reg b 1).1

theorem EarlierTransfer.roof_cap (C : Cut a) (P : Pin a b)
    (E : EarlierTransfer a b) (T : Fact [b,p,c] 1) :
    c≤run reg p 2 := le_of_not_gt fun h=>E.no_width_two reg C P p ⟨_,h,T⟩

/-- The actual failed triple at a least pinned head must have
exactly one intermediate point after its pivot. -/
theorem EarlierTransfer.bad_roof (C : Cut a) (P : Pin a b)
    (E : EarlierTransfer a b) (T : Fact [b,p,c] 1)
    (N : ¬Fact [a,p,c] 1) : c=run reg p 2 := by
  have pc := (triple_shape T).2
  have Q := P.trans (show Pin b p from ⟨_,T⟩)
  have J : ¬p⋖c := fun h=>N (Q.at_succ h)
  have s := run_cov reg p 0
  have t := run_cov reg p 1
  have low : run reg p 1≤c := le_of_not_gt fun h=>s.2 pc h
  have lt : run reg p 1<c := low.lt_of_ne (fun h=>J (h ▸ s))
  exact (E.roof_cap reg C P T).antisymm (le_of_not_gt fun h=>t.2 lt h)

theorem least_bad_head_exact (C : Cut a) (P : Pin a b)
    (T : Fact [b,p,c] 1) (N : ¬Fact [a,p,c] 1) :
    ∃ r≤b, Pin a r ∧ EarlierTransfer a r ∧
      (∀ q,¬Width reg 2 r q) ∧
      ∃ y,Fact [r,y,run reg y 2] 1 ∧ ¬Fact [a,y,run reg y 2] 1 := by
  obtain ⟨r,rb,Q,E,y,z,V,L,_⟩:=least_bad_head P T N
  have eq := E.bad_roof reg C Q V L
  exact ⟨r,rb,Q,E,fun q=>E.no_width_two reg C Q q,y,eq ▸ V,eq ▸ L⟩

#print axioms EarlierTransfer.no_width_two
#print axioms EarlierTransfer.roof_cap
#print axioms EarlierTransfer.bad_roof
#print axioms least_bad_head_exact
end LogicUnity.CrossRepo.DotIClosureEdgeLifetime
