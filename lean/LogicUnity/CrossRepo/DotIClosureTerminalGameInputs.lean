import LogicUnity.CrossRepo.DotIClosureTerminalGameLeaves
import LogicUnity.CrossRepo.DotIClosureTerminalGamePath

namespace LogicUnity.CrossRepo.DotIClosureTerminalGame
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut
open DotIClosureSignedSplice DotIClosureRelativeReach DotIClosureShiftNative
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {p q r B : Ω} {W : List Ω} {l : ℕ}

/-- A failed native reflection test at q has an actual finite
support, and any smaller roof at which reflection succeeds must
omit at least one of that support's inputs. -/
def FailedTest (q : Ω) (W : List Ω) (l : ℕ) (F : Finset Ω) : Prop :=
  (∀ z∈F,z<q) ∧ ∀ h,¬Test (BelowR Fact q) W l F h

theorem refl_failure (N:¬Refl (BelowR Fact q) W q l) :
    ∃ F,FailedTest q W l F := by
  classical
  unfold Refl at N
  push Not at N
  simpa [FailedTest,Test] using N

theorem failed_test_escapes (F:Finset Ω) (J:FailedTest q W l F)
    (rq:r≤q) (R:Refl (BelowR Fact r) W r l) :
    ∃ z∈F,r≤z := by
  classical
  by_contra! H
  obtain ⟨h,M,fix,pin,RF⟩:=R F H
  apply J.2 h
  refine ⟨M,fix,pin,?_⟩
  intro zs k V incl
  have V':BelowR Fact r zs k:=
    ⟨V.1,fun z hz=>H _ (incl _ (List.mem_of_getLast? hz))⟩
  have T:=RF zs k V' incl
  exact ⟨T.1,fun z hz=>(T.2 _ hz).trans_le rq⟩

/-- A Basic drop with the same proper row at two roofs (and every
proper label below the earlier roof) is a real reflected-input
obstruction. It is either ordinary or the native extra pointer,
and its failed test has an input at or above the earlier roof. -/
theorem basic_drop_input (rq:r≤q) (lo:∀ z∈W,z<r)
    (T:Basic (BelowR Fact r) r (W++[r]) l)
    (N:¬Basic (BelowR Fact q) q (W++[q]) l) :
    ∃ F,(FailedTest q W l F ∨
      (l=3 ∧ W.length=5 ∧ FailedTest q (W.drop 3) 1 F)) ∧ ∃ z∈F,r≤z ∧ z<q := by
  classical
  have sh:ShapedFacts.Shape (W++[q]) l:=shape_smaller T.1 (fun z hz=>(lo _ hz).trans_le rq)
  by_cases J:Refl (BelowR Fact q) W q l
  · have K:¬(l=3→(W++[q]).length=6→
        ShapedFacts.Shape ((W++[q]).drop 3) 1 ∧ Refl (BelowR Fact q) ((W++[q]).drop 3).dropLast q 1):=
      fun K=>N ⟨sh,by simpa using J,K⟩
    obtain ⟨hl,K⟩:=_root_.not_imp.mp K
    obtain ⟨len,K⟩:=_root_.not_imp.mp K
    have wl:W.length=5:=by simp at len;omega
    have T':=T.2.2 hl (by simp [wl])
    rw [List.drop_append_of_le_length (by omega)] at T'
    rw [List.drop_append_of_le_length (by omega),List.dropLast_concat] at K
    have P:ShapedFacts.Shape (W.drop 3++[q]) 1:=shape_smaller T'.1
      (fun z hz=>(lo _ (List.mem_of_mem_drop hz)).trans_le rq)
    obtain ⟨F,FH⟩:=refl_failure (fun R=>K ⟨P,R⟩)
    obtain ⟨z,zm,rz⟩:=failed_test_escapes F FH rq (by simpa using T'.2)
    exact ⟨F,.inr ⟨hl,wl,FH⟩,z,zm,rz,FH.1 _ zm⟩
  obtain ⟨F,FH⟩:=refl_failure J
  obtain ⟨z,zm,rz⟩:=failed_test_escapes F FH rq (by simpa using T.2.1)
  exact ⟨F,.inl FH,z,zm,rz,FH.1 _ zm⟩

/-- At a successor roof the new predecessor is genuinely required
by a failing Basic test on the common game. No escaped receiver
or arbitrary deeper width is necessary for this localization. -/
theorem terminal_successor_drop (N:¬PosCoreI p) (Br:reachBound reg p≤r)
    (step:r⋖q) (H:BoundedRow p (reachBound reg p) W l)
    (T:Fact (W++[r]) l) (V:¬Fact (W++[q]) l) :
    ∃ e F, Relation.ReflTransGen (LiveEdge p (reachBound reg p) r) (W,l) e ∧
      (FailedTest q e.1 e.2 F ∨
        (e.2=3 ∧ e.1.length=5 ∧ FailedTest q (e.1.drop 3) 1 F)) ∧ r∈F := by
  obtain ⟨e,P,H',T',J⟩:=terminal_basic_path reg N Br (Br.trans step.1.le) H T V
  obtain ⟨F,L,z,zF,rz,zq⟩:=basic_drop_input step.1.le
    (fun z hz=>(H'.2.2 z hz).trans_le Br) (fact_unfold (by simp) T').1 J
  have eq:r=z:=rz.eq_or_lt.resolve_right (fun K=>step.2 K zq)
  exact ⟨e,F,P,L,eq.symm ▸ zF⟩

/-- At a cofinal terminal loss, each fixed negative certificate
has genuine failed native finite tests whose inputs reach
arbitrarily close to the limit roof. This is stronger than
pointwise Basic discontinuity: their witnesses are all from the
same certificate's Basic leaves. -/
theorem cofinal_truth_forces_failed_inputs (N:¬PosCoreI p)
    (Bq:reachBound reg p<q) (H:BoundedRow p (reachBound reg p) W l)
    (T:GameBad (reachBound reg p) q W l)
    (C:∀ t<q,∃ y,t<y ∧ y<q ∧ Fact (W++[y]) l) :
    ∀ t<q,∃ e F z,e∈T.leaves ∧
      (FailedTest q e.1 e.2 F ∨
        (e.2=3 ∧ e.1.length=5 ∧ FailedTest q (e.1.drop 3) 1 F)) ∧
      z∈F ∧ t<z ∧ z<q := by
  intro t tq
  obtain ⟨y,e,ty,yq,By,E,J,K⟩:=cofinal_truth_forces_leaf_escape reg N Bq H T C t tq
  have HB:=(leaves_spec H T e E).1
  obtain ⟨F,L,z,zF,yz,zq⟩:=basic_drop_input yq.le
    (fun z hz=>(HB.2.2 z hz).trans By) J K
  exact ⟨e,F,z,E,L,zF,ty.trans_le yz,zq⟩

#print axioms refl_failure
#print axioms failed_test_escapes
#print axioms basic_drop_input
#print axioms terminal_successor_drop
#print axioms cofinal_truth_forces_failed_inputs
end LogicUnity.CrossRepo.DotIClosureTerminalGame
