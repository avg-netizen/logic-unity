
import LogicUnity.CrossRepo.DotIClosureEdgeLifetimeFirstHeads

namespace LogicUnity.CrossRepo.DotIClosureEdgeLifetime
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a : Ω}
variable (reg : Reg Ω)
local notation "S" => stageOneI reg

def LinkedResidual (a : Ω) : Prop :=
  ∃ b<S, Pin a b ∧ EarlierTransfer a b ∧
    (∀ q,¬Width reg 2 b q) ∧
    ∃ y,Fact [b,y,run reg y 2] 1 ∧ ¬Fact [a,y,run reg y 2] 1

def FirstResidual (a : Ω) : Prop :=
  (∀ t<S,∃ r,t<r ∧ r<S ∧ First r) ∨
  (∃ r,a<r ∧ r<S ∧ First r ∧ Reach r S ∧
    ∀ y, r≤y → y≤S → ¬Pin a y)

/-- Apply the head descent and the cofinal first-head alternative to
the actual last-cut arrays, not an abstract proposed array. For a
nonlinked internal roof the new first root reaches S; if the roof
equals S, cofinal first heads or a single such root are forced. -/
theorem edge_arrays_structural (C : Cut a) (H : EdgeArrays reg a) :
    LinkedResidual reg a ∨ FirstResidual reg a := by
  classical
  obtain ⟨d,y,z,link,ad,ds,R,_,P,cov,_,arrays⟩:=H
  have column (t : Ω) (td : t<d) :
      ∃ f,EdgeColumn reg link a y z d t f := by
    obtain ⟨W,K,_⟩:=arrays t td ∅ 1
    exact ⟨W 0,(K 0 (by decide)).1⟩
  cases link with
  | true =>
    left
    obtain ⟨f,C'⟩:=column a ad
    obtain ⟨r,rb,Q,E,W,v,T,N⟩:=least_bad_head_exact reg C (C'.pinned.mpr rfl) C'.edge C'.miss
    exact ⟨r,rb.trans_lt (C'.low.trans_le ds),Q,E,W,v,T,N⟩
  | false =>
    right
    have first (t : Ω) (td : t<d) :
        ∃ r b,a<r ∧ First r ∧ b<d ∧ t<b ∧ Reach r b ∧
          (d<S → Reach b S) := by
      obtain ⟨f,C'⟩:=column t td
      have N : ¬Pin a (f a) := fun P=>Bool.false_ne_true (C'.pinned.mp P)
      obtain ⟨r,ar,rb,F,Q,R⟩:=nonlinked_first C C'.above ⟨_,C'.edge⟩ N
      exact ⟨r,f a,ar,F,C'.low,C'.tall,R,C'.path⟩
    by_cases low : d<S
    · obtain ⟨r,b,ar,F,bd,tb,R,G⟩:=first a ad
      have rs := R.1.trans_lt (bd.trans low)
      have reach := R.trans (G low)
      exact .inr ⟨r,ar,rs,F,reach,fun y ry ys=>first_reach_nopin F reach ar ry ys⟩
    have eq := ds.antisymm (le_of_not_gt low)
    subst d
    obtain Co|⟨r,ar,rs,F,R⟩:=first_head_dichotomy (a:=a) ad
      (fun t ts=>by
        obtain ⟨r,b,ar,F,bs,tb,R,_⟩:=first t ts
        exact ⟨r,b,ar,F,bs,tb,R⟩)
    · exact .inl Co
    exact .inr ⟨r,ar,rs,F,R,fun y ry ys=>first_reach_nopin F R ar ry ys⟩

theorem LastCut.first_step_structural (H : LastCut a S)
    (N : ¬Covers (stepUp reg a) S) :
    LinkedResidual reg a ∨ FirstResidual reg a :=
  edge_arrays_structural reg H.cut (H.edge_arrays reg N)

#print axioms edge_arrays_structural
#print axioms LastCut.first_step_structural
end LogicUnity.CrossRepo.DotIClosureEdgeLifetime
