import LogicUnity.CrossRepo.DotIClosurePositiveRepairEscapePool

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open ImageCoreEscapeDichotomy
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {p q r a b x y z d:Ω} {P Q:List (Ω×Ω)}
variable {l n:ℕ} {W:List Ω}

/-- BOTH internal halves of a genuine width-two escape must
be wide native pinned pairs. Its left request is itself a
genuine terminal roof beyond the last left crest, not an
arbitrary order insertion. -/
theorem width_two_escape_double_wide {u v:Ω×Ω}
    (E:SingleEscape d p (pairedProper [u,v] []) 2 x) :
    Wide reg u.1 v.1 ∧ Wide reg u.2 v.2 ∧
    Fact [u.1,v.1,x] 1 ∧ crest reg v.1≤x := by
  obtain ⟨W,T⟩:=width_two_escape_wide_pointer reg E.often E.asks E.no
  have far:crest reg v.1≤x:=E.far reg (show 1<2 by omega)
    (by simp [pairedProper])
  exact ⟨Wide.some reg T far,W,T,far⟩

/-- New improvement to the existing failed-pointer successor
floor: the failed roof must lie strictly BEYOND THE CREST OF
THE LAST RIGHT POINT, not merely the first right pivot.
Every finite successor of the last right point, and its
first crest itself, is a true pointer roof. -/
theorem width_two_failed_pointer_last_crest {u v:Ω×Ω}
    (E:SingleEscape d p (pairedProper [u,v] []) 2 x)
    (B:b⋖y) (ptr:¬Fact [u.2,v.2,y] 1) (vy:v.2<y) :
    crest reg v.2≤b ∧ crest reg v.2<y := by
  have W:Wide reg u.2 v.2:=(width_two_escape_double_wide reg E).2.1
  have high:crest reg v.2<y:=lt_of_not_ge fun low=>by
    rcases low.eq_or_lt with eq|lt
    · exact ptr (eq.symm ▸ wide_iff.mp W)
    obtain ⟨n,L⟩:=before_crest lt
    obtain ⟨i,_,e⟩:=run_index vy L
    exact ptr (e ▸ (W i).row)
  exact ⟨le_of_not_gt (fun J=>B.2 J high),high⟩

include reg in
/-- A width-two escape's right head is necessarily non-sparse.
If it is noncore, its whole right crest lies strictly inside
the original noncore reach interval. This is stronger than
a lower bound involving only the first pivot. -/
theorem width_two_pointer_native_bounds {u v:Ω×Ω}
    (E:SingleEscape d p (pairedProper [u,v] []) 2 x) :
    ¬Sparse u.2 ∧ Reach p (crest reg v.2) ∧
      (¬PosCoreI p→crest reg v.2<reachBound reg p) := by
  have W:Wide reg u.2 v.2:=(width_two_escape_double_wide reg E).2.1
  obtain ⟨q,_,T⟩:=E.often.first
  have hd:(pairedProper [u,v] []++[q]).head?=some p:=by
    have h:=E.head
    simp [pairedProper] at h ⊢
    exact h
  have R:Reach p u.2:=fact_head_reach T (by simp [pairedProper]) hd
    (by simp [pairedProper])
  have all:Reach p (crest reg v.2):=R.trans W.reach
  exact ⟨W.not_sparse,all,fun N=>((global_reach_iff reg N).mp all).2⟩

#print axioms width_two_escape_double_wide
#print axioms width_two_failed_pointer_last_crest
#print axioms width_two_pointer_native_bounds
end LogicUnity.CrossRepo.DotIClosurePositiveRepair