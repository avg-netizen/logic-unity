import LogicUnity.CrossRepo.ImageCoreCofinalLiftSegmentLoss

/-!
# Small witnesses for the residual segment configurations

At most seven actual labels exhibit a residual configuration.
This is a locality bound for the three configurations themselves.
The missing signed copy may require a larger set.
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


variable {reg : Reg Ω}

theorem SegmentObstacle.mono (t : SegmentObstacle reg H) (s : H ⊆ G) :
    SegmentObstacle reg G := by
  rcases t with k|⟨x,j,y,l,z,m,h,p,u,w⟩|⟨x,j,r,l,y,m,z,o,k,q,e,v,a,b,c,d,p,i,n,u,f,g,h⟩
  · exact .inl (fun h => k (fun _ j _ l _ m => h _ (s j) _ (s l) _ (s m)))
  · exact .inr (.inl ⟨x,s j,y,s l,z,s m,h,p,s u,w⟩)
  exact .inr (.inr ⟨x,s j,r,s l,y,s m,z,s o,k,q,e,v,s a,b,c,d,p,s i,n,u,f,s g,h⟩)

theorem SegmentObstacle.seven (t : SegmentObstacle reg G) :
    ∃ H ⊆ G, H.card ≤ 7 ∧ SegmentObstacle reg H := by
  rcases t with k|⟨x,j,y,l,z,m,h,p,u,w⟩|⟨x,j,r,l,y,m,z,o,k,q,e,v,a,b,c,d,p,i,n,u,f,g,h⟩
  · unfold FiniteDiagram at k
    push Not at k
    obtain ⟨x,j,y,l,z,m,s,v⟩ := k
    refine ⟨{x,y,z},by simp [Finset.insert_subset_iff,j,l,m],
      Finset.card_le_three.trans (by decide),.inl ?_⟩
    exact fun h => v.not_gt (h x (by simp) y (by simp) z (by simp) s)
  · exact ⟨{x,y,z,p},by simp [Finset.insert_subset_iff,j,l,m,u],
      Finset.card_le_four.trans (by decide),.inr (.inl
        ⟨x,by simp,y,by simp,z,by simp,h,p,by simp,w⟩)⟩
  refine ⟨{x,r,y,z,stepUp reg y,p,f},by simp [Finset.insert_subset_iff,j,l,m,o,a,i,g],
    ?_,.inr (.inr ⟨x,by simp,r,by simp,y,by simp,z,by simp,k,q,e,v,by simp,
      b,c,d,p,by simp,n,u,f,by simp,h⟩)⟩
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_six)

theorem SegmentObstacle.iff_seven : SegmentObstacle reg G ↔
    ∃ H ⊆ G, H.card ≤ 7 ∧ SegmentObstacle reg H :=
  ⟨fun t => t.seven,fun ⟨_,s,_,v⟩ => v.mono s⟩

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem generated_seven (k : HighLoss D F G) (t : Generated reg D H) (s : G ⊆ H) :
    ∃ L ⊆ H, L.card ≤ 7 ∧ SegmentObstacle reg L :=
  (generated_segment_loss reg k t s).seven

theorem seven_extension (k : HighLoss D F G) :
    ∃ H, Generated reg D H ∧ G ⊆ H ∧ ∃ L ⊆ H, L.card ≤ 7 ∧ SegmentObstacle reg L := by
  obtain ⟨H,j,s⟩ := generated_above reg k.2.1
  exact ⟨H,j,s,generated_seven reg k j s⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SegmentObstacle.iff_seven
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.generated_seven
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.seven_extension
