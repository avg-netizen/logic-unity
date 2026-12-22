import LogicUnity.CrossRepo.DotWilkenLeadingWordFirst

namespace LogicUnity.CrossRepo.DotWilkenLeadingWordPattern
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open RnCarlsonIncompressible
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord
open DotWilkenCompositeCoefficientWord DotWilkenSuccessorOuterWide
open DotWilkenBridgeMixedCapGeometry
open DotWilkenBridgeWideTailGeometry
open DotWilkenCompositeCoefficientSupport (cover_mono_le cover_compose_seed cover_restrict)
noncomputable section
set_option maxHeartbeats 8000000

def LeadingRead (R : Rows) (x : O) : List Tag→O→O→O→Prop
  | [],s,t,q => s ≤ q ∧ t ≤ s
  | u::w,s,t,q => ∃ p j v e,s < p ∧ p < j ∧ j < v ∧ v ≤ e ∧ e ≤ q ∧
      R 2 x p ∧ R 2 x j ∧ R 2 x v ∧ R 1 p e ∧
      (∃ f : O→O,SeedMap R u.2 f ∧ ∀ y∈u.2,v < f y ∧ f y ≤ e) ∧
      ((w=[] ∧ t=v) ∨ (w≠[] ∧ LeadingRead R x w e t q))

theorem leading_read_bounds {R : Rows} {x s t q : O} {w : List Tag}
    (N : w≠[]) (P : LeadingRead R x w s t q) :
    s < t ∧ t ≤ q ∧ R 2 x t := by
  induction w generalizing s with
  | nil => exact (N rfl).elim
  | cons u w IH =>
    obtain ⟨p,j,v,e,SP,PJ,JV,VE,EQ,RP,RJ,RV,RE,_,T⟩ := P
    rcases T with ⟨_,rfl⟩|⟨WN,T⟩
    · exact ⟨SP.trans (PJ.trans JV),VE.trans EQ,RV⟩
    · obtain ⟨ET,TQ,RT⟩ := IH WN T
      exact ⟨(SP.trans (PJ.trans JV)).trans (VE.trans_lt ET),TQ,RT⟩

theorem leading_read_support {R : Rows} {x s t q : O} {w : List Tag}
    (XS : x ≤ s) (XT : x ≤ t) (P : LeadingRead R x w s t q) :
    ∃ D : Finset O,x∈D ∧ s∈D ∧ t∈D ∧ q∈D ∧ (∀ u∈D,x ≤ u ∧ u ≤ q) ∧
      ∀ f : O→O,IsCovering R D f→LeadingRead R (f x) w (f s) (f t) (f q) := by
  classical
  induction w generalizing s with
  | nil =>
    obtain ⟨L,T⟩ := P
    let D : Finset O := {x,s,t,q}
    have X : x∈D := by simp [D]
    have S : s∈D := by simp [D]
    have M : t∈D := by simp [D]
    have Q : q∈D := by simp [D]
    refine ⟨D,X,S,M,Q,?_,fun f C=>⟨cover_mono_le C S Q L,cover_mono_le C M S T⟩⟩
    intro u U
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at U
    rcases U with rfl|rfl|rfl|rfl
    exacts [⟨le_rfl,XS.trans L⟩,⟨XS,L⟩,⟨XT,T.trans L⟩,⟨XS.trans L,le_rfl⟩]
  | cons u w IH =>
    obtain ⟨p,j,v,e,SP,PJ,JV,VE,EQ,RP,RJ,RV,RE,⟨g,G,B⟩,Rest⟩ := P
    have XP := XS.trans SP.le
    have XJ := XP.trans PJ.le
    have XV := XJ.trans JV.le
    have Tail : LeadingRead R x w e t q := by
      rcases Rest with ⟨rfl,rfl⟩|⟨_,H⟩
      · exact ⟨EQ,VE⟩
      · exact H
    obtain ⟨D,DX,DE,DT,DQ,DB,Map⟩ := IH (XV.trans VE) Tail
    let U := insert s (insert p (insert j (insert v D))) ∪ u.2.image g
    have In {y : O} (Y : y∈insert s (insert p (insert j (insert v D)))) : y∈U :=
      Finset.mem_union_left _ Y
    have I {y : O} (Y : y∈D) : y∈U :=
      In (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem Y))))
    have SS : s∈U := In (by simp)
    have PP : p∈U := In (by simp)
    have TT : j∈U := In (by simp)
    have VV : v∈U := In (by simp)
    have GP (z) (J : z∈u.2) : g z∈U := Finset.mem_union_right _ (Finset.mem_image_of_mem _ J)
    refine ⟨U,I DX,SS,I DT,I DQ,?_,?_⟩
    · intro y Y
      rcases Finset.mem_union.1 Y with Y|Y
      · simp only [Finset.mem_insert] at Y
        rcases Y with rfl|rfl|rfl|rfl|Y
        · exact ⟨XS,(SP.trans (PJ.trans JV)).le.trans (VE.trans EQ)⟩
        · exact ⟨XP,(PJ.trans JV).le.trans (VE.trans EQ)⟩
        · exact ⟨XJ,JV.le.trans (VE.trans EQ)⟩
        · exact ⟨XV,VE.trans EQ⟩
        · exact DB y Y
      · obtain ⟨j,JJ,Eq⟩ := Finset.mem_image.1 Y
        rw [←Eq]
        exact ⟨XV.trans (B _ JJ).1.le,(B _ JJ).2.trans EQ⟩
    · intro f F
      refine ⟨f p,f j,f v,f e,F.1 _ SS _ PP SP,F.1 _ PP _ TT PJ,F.1 _ TT _ VV JV,
        cover_mono_le F VV (I DE) VE,cover_mono_le F (I DE) (I DQ) EQ,
        F.2.2 _ (I DX) _ PP RP,F.2.2 _ (I DX) _ TT RJ,F.2.2 _ (I DX) _ VV RV,F.2.1 _ PP _ (I DE) RE,
        ⟨f∘g,cover_compose_seed F G GP,
          fun y J=>⟨F.1 _ VV _ (GP _ J) (B _ J).1,cover_mono_le F (GP _ J) (I DE) (B _ J).2⟩⟩,
        ?_⟩
      rcases Rest with ⟨WN,J⟩ | ⟨WN,_⟩
      · exact Or.inl ⟨WN,congrArg f J⟩
      · exact Or.inr ⟨WN,Map f (cover_restrict F (fun _ J=>I J))⟩

#print axioms leading_read_support
end
end LogicUnity.CrossRepo.DotWilkenLeadingWordPattern
