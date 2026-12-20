import LogicUnity.CrossRepo.ImageCoreCofinalLiftSecondLimit

/-!
# Mixed obstructions only require the labels of varying positive rows

Starting with a finite obstruction, keep any subset of the low
parameters containing all proper labels in the positive rows that
fail in every earlier tail. One extra point, chosen sufficiently
late and independently of the high set, compensates for every
removed parameter.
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

theorem holes_support (low : ∀ x ∈ F, x < D) (sub : H ⊆ F)
    (keep : ∀ xs l, (∀ x ∈ xs, x ∈ F) → Holes D xs l → ∀ x ∈ xs, x ∈ H)
    (pd : p < D) :
    ∃ b < D, p ≤ b ∧ ∀ G, HighLoss D F G → HighLoss D (insert b H) G := by
  obtain ⟨q,t,k,s⟩ := ((least_blocks reg).stopped reg).screen pd low
  obtain ⟨b,j,w,h⟩ := holes_tail F t
  refine ⟨_,j,k.trans w,?_⟩
  intro G v
  by_contra no
  have small (x) (i : x ∈ insert b H) := (Finset.mem_insert.mp i).elim
    (fun e => e.trans_lt j) (fun z => low _ (sub z))
  obtain ⟨f,u,m⟩ := posTerminal_copy_of_not_highLoss reg small v.2.1 no
  have bound (y) (i : y ∈ G) := (m _ i).1 b (Finset.mem_insert_self _ _)
  apply not_highLoss_of_posTerminal_copy reg s t v.2.1 u
    (fun _ i => ⟨w.trans_lt (bound _ i),(m _ i).2.1⟩) _ v
  intro y i
  apply (h _ (bound _ i) (m _ i).2.1).mp
  intro xs l a r
  exact ((m _ i).2.2 _ _ ⟨fun _ k => Finset.mem_insert_of_mem (keep _ _ a r _ k),r.1⟩).2

def PositiveSupport (d : Ω) (F : Finset Ω) (x : Ω) :=
  ∃ xs l, (∀ y ∈ xs, y ∈ F) ∧ Holes d xs l ∧ x ∈ xs

theorem positive_support (low : ∀ x ∈ F, x < D) (pd : p < D) :
    ∃ H ⊆ F, (∀ x, x ∈ H ↔ PositiveSupport D F x) ∧
      ∃ b < D, p ≤ b ∧ ∀ G, HighLoss D F G → HighLoss D (insert b H) G := by
  classical
  let H := F.filter (PositiveSupport D F)
  have sub : H ⊆ F := Finset.filter_subset _ _
  refine ⟨H,sub,?_,holes_support reg low sub ?_ pd⟩
  · intro x
    refine ⟨fun i => (Finset.mem_filter.mp i).2,fun i => Finset.mem_filter.mpr ⟨?_,i⟩⟩
    obtain ⟨_,_,k,_,j⟩ := i
    exact k _ j
  exact fun _ _ k v _ i => Finset.mem_filter.mpr ⟨k _ i,_,_,k,v,i⟩

theorem PositiveSupport.interval (v : PositiveSupport D F x) :
    ∃ a ∈ F, TerminalHead reg (stepUp reg (crest reg J)) a ∧ a ≤ x ∧ x < E a := by
  obtain ⟨xs,l,all,h,i⟩ := v
  have ne := List.ne_nil_of_mem i
  have hd := List.head?_eq_some_head ne
  exact ⟨_,all _ (List.head_mem ne),h.terminal reg hd,
    Varies.interval reg (.inl h) hd i⟩

theorem PositiveSupport.low (v : PositiveSupport D F x) (n : ℕ) :
    (crest reg)^[n] (R (stepUp reg (crest reg J))) < x := by
  obtain ⟨_,_,s,t,_⟩ := v.interval reg
  exact (s.low reg n).trans_le t

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.holes_support
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.positive_support
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.PositiveSupport.interval
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.PositiveSupport.low

