import LogicUnity.CrossRepo.DotWilkenShiftedDegreeCell

namespace LogicUnity.CrossRepo.DotWilkenShiftedDegreeWord
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open RnCarlsonIncompressible
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord
open DotWilkenCompositeCoefficientWord DotWilkenCompositeCoefficientSupport
open DotWilkenLimitInnerFan (InnerFan inner_fan_rows inner_fan_support)
noncomputable section
set_option maxHeartbeats 9000000

def ShiftRead (R : Rows) (d : ℕ) (x : O) : List Tag→O→O→O→Prop
  | [],s,j,q => s ≤ q ∧ j ≤ s
  | t::w,s,j,q => ∃ p u e : O,s < p ∧ R 2 x p ∧ InnerFan R x p d u ∧
      u ≤ e ∧ e ≤ q ∧ R 1 p e ∧
      (∃ f : O→O,SeedMap R t.2 f ∧ ∀ y∈t.2,u < f y ∧ f y ≤ e) ∧
      ((w=[] ∧ j=u) ∨ (w≠[] ∧ ShiftRead R d x w e j q))

theorem shift_read_bounds {R : Rows} {d : ℕ} {x s t q : O} {w : List Tag}
    (N : w≠[]) (P : ShiftRead R d x w s t q) :
    s < t ∧ t ≤ q ∧ R 2 x t := by
  induction w generalizing s with
  | nil => exact (N rfl).elim
  | cons b w IH =>
    obtain ⟨p,u,e,SP,RP,F,UE,EQ,RE,Seeds,T⟩ := P
    obtain ⟨PU,RU⟩ := inner_fan_rows F
    rcases T with ⟨_,rfl⟩|⟨WN,T⟩
    · exact ⟨SP.trans_le PU,UE.trans EQ,RU⟩
    · obtain ⟨ET,TQ,RT⟩ := IH WN T
      exact ⟨SP.trans_le (PU.trans (UE.trans ET.le)),TQ,RT⟩

theorem shift_read_extend {R : Rows} {d : ℕ} {x s j t z : O} {w : List Tag}
    (P : ShiftRead R d x w s j t) (L : t ≤ z) : ShiftRead R d x w s j z := by
  induction w generalizing s with
  | nil => exact ⟨P.1.trans L,P.2⟩
  | cons b w IH =>
    obtain ⟨p,u,e,SP,RP,F,UE,ET,RE,Seeds,T⟩ := P
    exact ⟨p,u,e,SP,RP,F,UE,ET.trans L,RE,Seeds,T.imp id (fun ⟨N,H⟩=>⟨N,IH H⟩)⟩

theorem shift_read_support {R : Rows} {d : ℕ} {x s t q : O} {w : List Tag}
    (XS : x ≤ s) (XT : x ≤ t) (P : ShiftRead R d x w s t q) :
    ∃ D : Finset O,x∈D ∧ s∈D ∧ t∈D ∧ q∈D ∧ (∀ u∈D,x ≤ u ∧ u ≤ q) ∧
      ∀ f : O→O,IsCovering R D f→ShiftRead R d (f x) w (f s) (f t) (f q) := by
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
  | cons b w IH =>
    obtain ⟨p,u,e,SP,RP,F,UE,EQ,RE,⟨g,G,B⟩,Rest⟩ := P
    have XP := XS.trans SP.le
    have PU := (inner_fan_rows F).1
    have XU := XP.trans PU
    have Tail : ShiftRead R d x w e t q := by
      rcases Rest with ⟨rfl,rfl⟩|⟨_,H⟩
      · exact ⟨EQ,UE⟩
      · exact H
    obtain ⟨D,DX,DE,DT,DQ,DB,Map⟩ := IH (XU.trans UE) Tail
    obtain ⟨V,VX,VP,VU,VB,FM⟩ := inner_fan_support XP F
    let W := insert s ((D∪V)∪b.2.image g)
    have I {y} (Y : y∈D) : y∈W := Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ Y))
    have K {y} (Y : y∈V) : y∈W := Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ Y))
    have S : s∈W := Finset.mem_insert_self _ _
    have Seed (z) (J : z∈b.2) : g z∈W := Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ J))
    refine ⟨W,I DX,S,I DT,I DQ,?_,?_⟩
    · intro y Y
      rcases Finset.mem_insert.1 Y with rfl|Y
      · exact ⟨XS,SP.le.trans (PU.trans (UE.trans EQ))⟩
      rcases Finset.mem_union.1 Y with Y|Y
      · rcases Finset.mem_union.1 Y with Y|Y
        · exact DB _ Y
        · exact ⟨(VB _ Y).1,(VB _ Y).2.trans (UE.trans EQ)⟩
      · obtain ⟨z,J,rfl⟩ := Finset.mem_image.1 Y
        exact ⟨XU.trans (B _ J).1.le,(B _ J).2.trans EQ⟩
    · intro f H
      refine ⟨f p,f u,f e,H.1 _ S _ (K VP) SP,H.2.2 _ (I DX) _ (K VP) RP,
        FM f (cover_restrict H (fun _ Y=>K Y)),cover_mono_le H (K VU) (I DE) UE,
        cover_mono_le H (I DE) (I DQ) EQ,H.2.1 _ (K VP) _ (I DE) RE,
        ⟨f∘g,cover_compose_seed H G Seed,fun y J=>
          ⟨H.1 _ (K VU) _ (Seed _ J) (B _ J).1,cover_mono_le H (Seed _ J) (I DE) (B _ J).2⟩⟩,?_⟩
      rcases Rest with ⟨N,J⟩|⟨N,_⟩
      · exact Or.inl ⟨N,congrArg f J⟩
      · exact Or.inr ⟨N,Map f (cover_restrict H (fun _ Y=>I Y))⟩

#print axioms shift_read_support
end
end LogicUnity.CrossRepo.DotWilkenShiftedDegreeWord
