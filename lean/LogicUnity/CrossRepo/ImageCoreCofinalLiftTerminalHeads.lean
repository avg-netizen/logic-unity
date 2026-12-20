import LogicUnity.CrossRepo.ImageCoreCofinalLiftStrictHoles

/-!
# Common head restrictions for both signs

The heads relevant to failures of either sign have a true terminal
triple at the positive core. Moreover they reach far enough to
place them above every finite iterate of the first-limit operation
from the appropriate stopped root.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


open ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
local notation "R" => reachRoot reg

def TerminalHead (reg : Reg Ω) (q a : Ω) :=
  q ≤ reachMax reg a ∧ ∃ b, Fact [a,b,leastPosCoreI reg] 1

theorem recurring_pivot (r : Recurs d xs l) (hd : xs.head? = some a)
    (v : xs[l]? = some b) : Fact [a,b,d] 1 := by
  have h : Recurs d [a,b] 1 := by
    intro F low
    obtain ⟨y,e,w,t⟩ := r F low
    exact ⟨y,e,w,pivot_at t hd v⟩
  exact h.nonsuitable (fun t => by have := t.2;omega)

theorem escape_terminal (v : EscapeAt D a) : TerminalHead reg J a := by
  refine ⟨escape_end ?_ v,?_⟩
  · obtain ⟨_,_,_,i,r,_⟩ := v
    exact r.below _ (List.mem_of_head? i)
  obtain ⟨xs,l,_,i,r,s,_⟩ := v
  have h := s.2
  have n : xs.length = 2*l := by simpa using s.1
  exact ⟨_,recurring_pivot r i (List.getElem?_eq_getElem (by omega : l < xs.length))⟩

theorem Holes.terminal (v : Holes D xs l) (i : xs.head? = some a) :
    TerminalHead reg (stepUp reg (crest reg J)) a := by
  have w := v.strict reg i
  exact ⟨le_of_not_gt (fun h => (cov_step reg _).2 w h),_,(v.beyond reg i).2.1⟩

theorem Nest.low (t : Nest reg n a) (ad : a < D) (s : q ≤ E a) :
    (crest reg)^[n] (R q) ≤ a := by
  induction n generalizing a with
  | zero =>
    rcases le_total q a with h|h
    · exact (reachRoot_le reg _).trans h
    exact reachRoot_le_of_reach reg ((reach_reachMax reg ad).trim h s)
  | succ n ih =>
    obtain ⟨r,h,_,e,u,k⟩ := t ∅ (by simp)
    rw [Function.iterate_succ_apply']
    exact (crest_mono reg (ih k (h.trans ad) (s.trans_eq e.symm))).trans u.le

theorem TerminalHead.low (t : TerminalHead reg q a) (n : ℕ) :
    (crest reg)^[n] (R q) < a := by
  obtain ⟨s,b,h⟩ := t
  have ad := (triple_shape h).1.trans (triple_shape h).2
  have k := Nest.low reg (terminal_nest (reg:=reg) h (n+1)) ad s
  rw [Function.iterate_succ_apply'] at k
  exact (lt_crest reg _).trans_le k

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.escape_terminal
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Holes.terminal
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Nest.low
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.TerminalHead.low
