import LogicUnity.CrossRepo.ImageCoreCofinalLiftEarlyStages

/-!
# A fixed terminal obstruction on the actual low parameters

If signed placements of the high set exist in every tail,
high loss over a low set forces a single true row supported
on that same low set to fail in every tail. One of its proper
labels lies strictly beyond the jump threshold.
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


open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen

theorem no_holes_tail (pd : p < d) (u : ∀ xs l, (∀ x ∈ xs, x ∈ F) → ¬Holes d xs l) :
    ∃ b < d, p ≤ b ∧ ∀ y, b < y → y < d → Tests F d y := by
  classical
  let T := (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1)
  let P (i : List Ω × ℕ) (y : Ω) := TerminalType F d i.1 i.2 → TerminalType F y i.1 i.2
  have stable (i : List Ω × ℕ) (_ : i ∈ T) : ∃ b < d, ∀ y, b < y → y < d → P i y := by
    by_cases h : TerminalType F d i.1 i.2
    · have n : ¬∀ b < d, ∃ y < d, b < y ∧ ¬Fact (i.1 ++ [y]) i.2 :=
        fun k => u _ _ h.1 ⟨h.2,k⟩
      push Not at n
      obtain ⟨b,x,v⟩ := n
      exact ⟨b,x,fun _ l j _ => ⟨h.1,v _ j l⟩⟩
    exact ⟨_,pd,fun _ _ _ k => (h k).elim⟩
  obtain ⟨b,t,r,k⟩ := finite_tail T pd P stable
  refine ⟨_,t,r,?_⟩
  intro y j e xs l h
  have sh := fact_shape h.2
  have sel := sorted_test (List.pairwise_append.mp sh.1).1 h.1
  have z := (List.mem_sublists.mp (List.mem_toFinset.mp sel)).length_le
  rw [Finset.length_sort] at z
  have ln : l < F.card+1 := by
    have r := sh.2.2
    simp only [List.length_append,List.length_singleton] at r
    omega
  exact k _ j e (xs,l) (Finset.mem_product.mpr ⟨sel,Finset.mem_range.mpr ln⟩) h

variable {reg : Reg Ω}
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
local notation "R" => reachRoot reg

theorem holes_of_loss (v : HighLoss D F G)
    (u : ∀ b < D, ¬ NoSignedCopyIn reg b D G) :
    ∃ xs l, (∀ x ∈ xs, x ∈ F) ∧ Holes D xs l := by
  by_contra! t
  obtain ⟨b,j,_,s⟩ := ((least_blocks reg).stopped reg).screen (botI_lt_leastPosCoreI reg) v.1
  obtain ⟨q,k,w,h⟩ := no_holes_tail j t
  apply u _ k
  intro f c m
  have r (x) (i : x ∈ G) := m _ i
  have e := posCopy_splice_of_screen reg s j v.2.1 c
    (fun _ i => ⟨w.trans_lt (r _ i).1,(r _ i).2⟩)
    (fun _ i => h _ (r _ i).1 (r _ i).2)
  exact e.2.2 (v.2.2 _ e.1 e.2.1)

theorem cofinal_holes (u : CofinalSignedCopy reg D) (v : HighLoss D F G) :
    ∃ xs l, (∀ x ∈ xs, x ∈ F) ∧ Holes D xs l := by
  apply holes_of_loss v
  intro b t m
  obtain ⟨f,c,i⟩ := u G v.2.1 _ t
  exact m _ c i

theorem cofinal_loss_past_jump (u : CofinalSignedCopy reg D) (v : HighLoss D F G) :
    ∃ y ∈ F, J < y := by
  obtain ⟨_,_,k,h⟩ := cofinal_holes u v
  obtain ⟨y,i,t⟩ := h.past_jump reg
  exact ⟨_,k _ i,t⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.no_holes_tail
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.holes_of_loss
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cofinal_holes
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cofinal_loss_past_jump

