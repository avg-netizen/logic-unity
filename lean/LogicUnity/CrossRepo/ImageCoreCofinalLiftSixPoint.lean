import LogicUnity.CrossRepo.ImageCoreCofinalLiftRecognition

/-!
# A six-point test for the forest condition

Checking all subdiagrams of size at most six suffices. Every loss
therefore contains a subdiagram on at most six points that fails this
structural test. The loss itself need not be inherited by a subset.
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


theorem Fires.mono (v : Fires H x y) (s : H ⊆ G) : Fires G x y := by
  obtain ⟨_,i,t⟩ := v
  exact ⟨_,s i,t⟩

theorem Edge.mono (v : Edge H x y) (s : H ⊆ G) : Edge G x y := by
  obtain ⟨_,i,t⟩ := v
  exact ⟨_,s i,t⟩

theorem Span.mono (v : Span H x y) (s : H ⊆ G) : Span G x y := by
  obtain ⟨u,_,i,t,w⟩ := v
  exact ⟨u,_,s i,t,w.mono s⟩

theorem RegularEdges.subset (t : RegularEdges G) (s : H ⊆ G) : RegularEdges H := by
  have free (x) (u : Free G x) : Free H x := fun _ i v => u _ (s i) (v.mono s)
  refine ⟨fun _ i _ j _ k v _ m => t.near _ (s i) _ (s j) _ (s k) v _ (s m),
    fun _ i _ j h => (t.first _ (s i) _ (s j) (h.mono s)).imp (free _) (free _),
    fun _ i _ j _ k h e => t.fill _ (s i) _ (s j) _ (s k) (h.mono s) (e.mono s),?_⟩
  intro x i y j z k h v
  obtain ⟨w,u,g⟩ := t.extend _ (s i) _ (s j) _ (s k) (h.mono s) (v.mono s)
  obtain ⟨p,m,e⟩ := v
  have eq := (t.near _ (s i) _ (s k) _ u g _ (s m) (triple_shape e).2).antisymm
    (t.near _ (s j) _ (s k) _ (s m) e _ u (triple_shape g).2)
  exact ⟨p,m,eq ▸ g⟩

theorem regular_of_six (t : ∀ H ⊆ G, H.card ≤ 6 → RegularEdges H) : RegularEdges G := by
  constructor
  · intro x i y j z k h p m l
    have w : RegularEdges {x,y,z,p} :=
      t _ (by simp [Finset.insert_subset_iff,i,j,k,m]) (Finset.card_le_four.trans (by decide))
    exact w.near _ (by simp) _ (by simp) _ (by simp) h p (by simp) l
  · rintro x i y j ⟨z,k,h⟩
    have clear (a) (v : a = x ∨ a = y) : Free G a := by
      rintro p u ⟨q,m,e⟩
      have w : RegularEdges {x,y,z,p,q} :=
        t _ (by simp [Finset.insert_subset_iff,i,j,k,u,m]) (Finset.card_le_five.trans (by decide))
      have f := w.first x (by simp) y (by simp) ⟨z,by simp,h⟩
      have r : Free {x,y,z,p,q} a := by
        rcases v with rfl|rfl
        exacts [f.1,f.2]
      exact r p (by simp) ⟨q,by simp,e⟩
    exact ⟨clear _ (.inl rfl),clear _ (.inr rfl)⟩
  · rintro x i y j z k ⟨l,p,u,w,q,m,h⟩ ⟨r,n,v⟩
    have e : RegularEdges {x,y,z,p,q,r} :=
      t _ (by simp [Finset.insert_subset_iff,i,j,k,u,m,n]) Finset.card_le_six
    exact e.fill x (by simp) y (by simp) z (by simp) ⟨l,p,by simp,w,q,by simp,h⟩ ⟨r,by simp,v⟩
  rintro x i y j z k ⟨l,p,u,w,q,m,h⟩ ⟨r,n,v⟩
  have s : ({x,y,z,p,q,r} : Finset Ω) ⊆ G := by simp [Finset.insert_subset_iff,i,j,k,u,m,n]
  exact ((t _ s Finset.card_le_six).extend x (by simp) y (by simp) z (by simp)
    ⟨l,p,by simp,w,q,by simp,h⟩ ⟨r,by simp,v⟩).mono s

theorem forest_iff_six :
    (∃ P, ForestDiagram G P) ↔ ∀ H ⊆ G, H.card ≤ 6 → ∃ P, ForestDiagram H P := by
  simp only [← regular_iff_forest]
  exact ⟨fun h _ s _ => h.subset s,regular_of_six⟩

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem six_failure (k : HighLoss D F G) :
    ∃ H ⊆ G, H.card ≤ 6 ∧ ∀ P, ¬ForestDiagram H P := by
  by_contra! no
  obtain ⟨_,v⟩ := forest_iff_six.mpr no
  exact v.no_loss reg k

theorem six_forcing (k : Marked reg d) :
    ∃ b < D, ∃ G : Finset Ω, d ∈ G ∧ (∀ x ∈ G, D ≤ x) ∧
      (∀ f, Copy (botI reg) G f → (∀ x ∈ G, b < f x) → D ≤ f d) ∧
      ∃ H ⊆ G, H.card ≤ 6 ∧ ∀ P, ¬ForestDiagram H P := by
  obtain ⟨b,l,G,j,u,t⟩ := k
  refine ⟨b,l,G,j,u,t,?_⟩
  by_contra! no
  obtain ⟨_,v⟩ := forest_iff_six.mpr no
  obtain ⟨f,e,m⟩ := v.signed reg u l
  exact (m _ j).2.not_ge (t _ e (fun _ i => (m _ i).1))

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.forest_iff_six
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.six_failure
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.six_forcing

