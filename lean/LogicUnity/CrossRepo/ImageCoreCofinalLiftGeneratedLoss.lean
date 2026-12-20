import LogicUnity.CrossRepo.ImageCoreCofinalLiftGenerated

/-!
# Generated obstructions

It suffices to test generated diagrams. When D has no contact every
generated diagram of immediate edges is an exact forest. In any
counterexample a first head with a longer edge is pinned by D, as
is its pivot. In particular the longer edge already lies on the
initial tree.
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

open ImageCoreEscapeBandAndSignedLimit
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

theorem generated_above (high : ∀ x ∈ G, D ≤ x) :
    ∃ H, Generated reg D H ∧ G ⊆ H := by
  have ne : (insert D G).Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  let p := (insert D G).max' ne
  have dp : D ≤ p := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have up (x) (i : x ∈ G) : x < stepUp reg p :=
    (Finset.le_max' _ _ (Finset.mem_insert_of_mem i)).trans_lt (cov_step reg _).1
  obtain ⟨H,j,s,_⟩ := generated_hull reg high (dp.trans (cov_step reg p).1.le)
    (fun _ i => (up _ i).le) (fun _ i => .inl (up _ i))
  exact ⟨H,j,s⟩

theorem generated_iff_cofinal : CofinalSignedCopy reg D ↔
    ∀ G : Finset Ω, Generated reg D G → ∀ b < D,
      ∃ f, Copy O G f ∧ ∀ x ∈ G, b < f x ∧ f x < D := by
  refine ⟨fun h _ t => h _ t.high,?_⟩
  intro k G high b l
  obtain ⟨H,v,s⟩ := generated_above reg high
  obtain ⟨f,u,m⟩ := k H v b l
  exact ⟨f,copy_mono_subset u s,fun _ i => m _ (s i)⟩

theorem Generated.short (t : Generated reg D G) (w : ¬Contact D) (v : ShortEdges G) :
    ForestDiagram G Desc := by
  apply BlankPivots.diagram (separates_D reg) t.high v
  apply (blank_iff_low_heads reg w t.high).mpr
  intro x i y j z k h
  rcases (t.high _ i).eq_or_lt with e|l
  · exact .inl e.symm
  rcases t.step _ i l with r|⟨a,u,b,m,n⟩
  · exact .inr r.1
  exact (no_triple_succ (v _ u _ m _ i n) _ _ h).elim

def BroadHead (G : Finset Ω) (x : Ω) : Prop :=
  x ∈ G ∧ ∃ y ∈ G, ∃ z ∈ G, Fact [x,y,z] 1 ∧ ¬ y ⋖ z

theorem Generated.first_broad (t : Generated reg D G) (n : ¬ShortEdges G) :
    ∃ x ∈ G, ∃ y ∈ G, ∃ z ∈ G, Fact [x,y,z] 1 ∧ ¬ y ⋖ z ∧ Pin D x ∧ Pin D y ∧
      Fact [D,x,stepUp reg x] 1 ∧ stepUp reg x ∈ G ∧
      ∀ u < x, ¬BroadHead G u := by
  classical
  unfold ShortEdges at n
  push Not at n
  let A := {x | BroadHead G x}
  have e : A.Nonempty := by
    obtain ⟨x,i,k⟩ := n
    exact ⟨x,i,k⟩
  let x := wellFounded_lt.min A e
  obtain ⟨i,y,j,z,k,h,w⟩ := (show BroadHead G x from wellFounded_lt.min_mem A e)
  have least (u) (v : u < x) (q : BroadHead G u) : False := wellFounded_lt.not_lt_min A q v
  have dx := (t.high _ i).lt_of_ne fun p => w
    ((sparse_of_stopped ((least_blocks reg).stopped reg)).triple_covBy (p.symm ▸ h))
  rcases t.step _ i dx with m|⟨a,u,b,v,r⟩
  · exact ⟨x,i,y,j,z,k,h,w,m.1,m.1.trans ⟨_,h⟩,m.1.at_succ (cov_step reg _),m.2.1,least⟩
  have ax := (triple_shape r).1.trans (triple_shape r).2
  exact (least _ ax ⟨u,_,v,_,i,r,fun l => no_triple_succ l _ _ h⟩).elim

theorem generated_obstruction (w : ¬Contact D) (k : HighLoss D F G) :
    ∃ H, Generated reg D H ∧ G ⊆ H ∧ ¬ShortEdges H ∧ ¬ClearLift D H := by
  obtain ⟨H,t,s⟩ := generated_above reg k.2.1
  have bad : ¬ClearLift D H := by
    intro v
    obtain ⟨f,u,m,b⟩ := v.lift F k.1 _ ((botI_lt_posStageOneI reg).trans_le
      (posStageOneI_le_leastPosCoreI reg))
    have cp := copy_mono_subset m s
    apply (no_add_iff (posCopy_of_copy cp)).mpr cp
    have a := Finset.union_subset_union (Finset.Subset.refl F) s
    apply k.2.2 f (posCopy_mono_subset u a)
    intro x i
    rcases Finset.mem_union.mp i with j|j
    · exact (u.2.1 _ (a i) (k.1 _ j)).trans_lt (k.1 _ j)
    exact (b _ (s j)).2
  exact ⟨H,t,s,fun n => bad ((t.short reg w n).clearLift reg t.high),bad⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.generated_iff_cofinal
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.short
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.first_broad
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.generated_obstruction
