
import LogicUnity.CrossRepo.DotIClosureEdgeLifetimeBase

namespace LogicUnity.CrossRepo.DotIClosureEdgeLifetime
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b p c : Ω}

/-- Full transfer of triples from every smaller head pinned by a. -/
def EarlierTransfer (a b : Ω) : Prop :=
  ∀ r<b, Pin a r → ∀ y z,Fact [r,y,z] 1 → Fact [a,y,z] 1

def CofinalRoofs (b p c : Ω) : Prop :=
  ∀ x<c, ∃ t,x<t ∧ t<c ∧ Fact [b,p,t] 1

/-- A well-founded head descent, not a finite-array bound. With
transfer established at all smaller pinned heads, a true diagonal
triple whose true roofs are cofinal below its roof transfers to a.
Reflect a true earlier roof above the whole test, then use the
smaller reflected head and compose the two actual reflections. -/
theorem transfer_cofinal (P : Pin a b) (T : Fact [b,p,c] 1)
    (E : EarlierTransfer a b) (R : CofinalRoofs b p c) :
    Fact [a,p,c] 1 := by
  classical
  obtain ⟨bp,pc⟩:=triple_shape T
  refine (triple_iff (P.lt.trans bp) pc).mpr ?_
  intro F hp lo
  have ne : F.Nonempty := ⟨p,hp⟩
  obtain ⟨t,mt,tc,T'⟩:=R _ (lo _ (F.max'_mem ne))
  let G := insert a (insert b (insert t F))
  have sub : F⊆G := fun x hx=>by simp [G,hx]
  have ma : a∈G := by simp [G]
  have mb : b∈G := by simp [G]
  have mm : t∈G := by simp [G]
  have mp : p∈G := sub hp
  have low (x) (hx : x∈G) : x<c := by
    simp only [G,Finset.mem_insert] at hx
    rcases hx with rfl|rfl|rfl|hx
    exacts [P.lt.trans (bp.trans pc),bp.trans pc,tc,lo _ hx]
  obtain ⟨h,Q,hp',B⟩:=(triple_iff bp pc).mp T G mp low
  have ab' : a<h b := (Q.2.1 _ ma P.lt).symm.trans_lt (Q.1 _ ma _ mb P.lt)
  have hb : h b<b := (Q.1 _ mb _ mp bp).trans_eq hp'
  have im : Fact [h b,b,h t] 1 := by
    have V := Q.2.2 [b,p,t] 1 (by simp [mb,mp,mm]) T'
    simpa only [List.map_cons,List.map_nil,hp'] using V
  have R' : Pin (h b) b := ⟨_,im⟩
  have Pa := P.tree R' ab'
  have T'' := E _ hb Pa _ _ im
  obtain ⟨ab,bt⟩:=triple_shape T''
  have onF (x) (hx : x∈F) : h x∈F.image h := Finset.mem_image_of_mem _ hx
  have L (x) (hx : x∈F.image h) : x<h t := by
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    exact Q.1 _ (sub hy) _ mm ((F.le_max' _ hy).trans_lt mt)
  have H : b∈F.image h := hp' ▸ onF _ hp
  obtain ⟨g,J,gb,C⟩:=(triple_iff ab bt).mp T'' (F.image h) H L
  exact ⟨g∘h,posCopy_comp P.lt.le (posCopy_mono_subset Q sub) onF J,
    by simp [hp',gb],fun x hx=>(C _ (onF _ hx)).trans (B _ mm)⟩

/-- Any linked failure has a least head at which the failure is
truly roof-isolated. The obstruction cannot be a diagonal triple
with cofinally many true smaller roofs. -/
theorem least_bad_head (P : Pin a b) (T : Fact [b,p,c] 1)
    (N : ¬Fact [a,p,c] 1) :
    ∃ r≤b, Pin a r ∧ EarlierTransfer a r ∧ ∃ y z,Fact [r,y,z] 1 ∧
      ¬Fact [a,y,z] 1 ∧ ∃ t<z,∀ w,t<w→w<z→¬Fact [r,y,w] 1 := by
  classical
  let X : Set Ω := {r|Pin a r ∧ ∃ y z,Fact [r,y,z] 1 ∧ ¬Fact [a,y,z] 1}
  have ne : X.Nonempty := ⟨b,P,p,c,T,N⟩
  let r := wellFounded_lt.min X ne
  have M := wellFounded_lt.min_mem X ne
  have E : EarlierTransfer a r := by
    intro s sr Q y z V
    by_contra L
    exact wellFounded_lt.not_lt_min X ⟨Q,y,z,V,L⟩ sr
  obtain ⟨Q,y,z,V,L⟩:=M
  refine ⟨r,wellFounded_lt.min_le (s:=X) ⟨P,p,c,T,N⟩,Q,E,y,z,V,L,?_⟩
  have n : ¬CofinalRoofs r y z := fun C=>L (transfer_cofinal Q V E C)
  unfold CofinalRoofs at n
  push Not at n
  exact n

#print axioms transfer_cofinal
#print axioms least_bad_head
end LogicUnity.CrossRepo.DotIClosureEdgeLifetime
