import LogicUnity.CrossRepo.ImageCoreCofinalLiftHoles

/-!
# A separating cut above D already contains the high positive language

Take the least head x above D carrying a permanent pair through d.
Any positive copy fixing the points below x and sending the pivot
to x must send all sufficiently tested points strictly below d.
Otherwise there is a smaller permanent head, namely the image of x.
The permanent triple supplies such copies of arbitrary finite sets.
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
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

structure FirstPermanent (d x y : Ω) : Prop where
  high : leastPosCoreI reg < x
  pair : Permanent d x y
  first : ∀ r, leastPosCoreI reg < r → r < x → ¬ Permanent d r x

theorem Separates.first_permanent (s : Separates d Set.univ) (e : D < d) :
    ∃ x y, FirstPermanent reg d x y := by
  let A := {x | D < x ∧ ∃ y, Permanent d x y}
  obtain ⟨x,y,k,t⟩ := s.permanent reg e
  have ne : A.Nonempty := ⟨x,k,y,t⟩
  have v : wellFounded_lt.min A ne ∈ A := wellFounded_lt.min_mem A _
  obtain ⟨z,m⟩ := v.2
  exact ⟨_,z,v.1,m,fun r u l h => wellFounded_lt.not_lt_min A
    (show r ∈ A from ⟨u,_,h⟩) l⟩

theorem FirstPermanent.clamp (u : FirstPermanent reg d x y) (s : Separates d Set.univ)
    (k : PosCopy x F f) (i : D ∈ F) (j : x ∈ F) (m : y ∈ F) (p : d ∈ F)
    (a : f y = x) : ∀ z ∈ F, f z < d := by
  have xy := (triple_shape (u.pair.2 _ le_rfl)).1
  have h := (k.1 _ j _ m xy).trans_eq a
  have w := (k.2.1 _ i u.high).symm.trans_lt (k.1 _ i _ j u.high)
  have xd := xy.trans u.pair.1
  have bound (z) (l : z ∈ F) (e : d ≤ z) : f z < d := by
    by_contra! t
    have r := k.2.2 [x,y,z] 1 (by simp [j,m,l]) (u.pair.2 z e)
    simp only [List.map_cons,List.map_nil,a] at r
    apply u.first _ w h
    exact ⟨xd,fun q v =>
      (s.terminal (xs:=[f x,x]) (by simp [h.trans xd,xd]) t trivial v trivial).mp r⟩
  intro z l
  rcases lt_or_ge z d with e|e
  · exact (k.1 _ l _ p e).trans (bound _ p le_rfl)
  exact bound _ l e

theorem FirstPermanent.copy (u : FirstPermanent reg d x y) (s : Separates d Set.univ)
    (F : Finset Ω) : ∃ f, PosCopy x F f ∧ f y = x ∧ ∀ z ∈ F, f z < d := by
  let G := insert D (insert x (insert y (insert d F)))
  have i : D ∈ G := by simp [G]
  have j : x ∈ G := by simp [G]
  have m : y ∈ G := by simp [G]
  have p : d ∈ G := by simp [G]
  have sub : F ⊆ G := fun _ a => by simp [G,a]
  obtain ⟨z,t⟩ := reg G G.countable_toSet
  have h := u.pair.2 z (t _ p).le
  obtain ⟨f,k,v,_⟩ := (triple_iff (triple_shape h).1 (t _ m)).mp h G m t
  exact ⟨f,posCopy_mono_subset k sub,v,fun _ l => u.clamp reg s k i j m p v _ (sub l)⟩

theorem Separates.positive_cover (s : Separates d Set.univ) (e : D < d) :
    ∃ x y, FirstPermanent reg d x y ∧ PosCovers x d := by
  obtain ⟨x,y,u⟩ := s.first_permanent reg e
  refine ⟨x,y,u,?_⟩
  intro F
  obtain ⟨f,k,_,m⟩ := u.copy reg s F
  exact ⟨f,k,m⟩

theorem Separates.positive_tail (s : Separates d Set.univ) (e : D < d)
    (high : ∀ x ∈ H, D ≤ x) : Earlier reg D d H := by
  obtain ⟨x,y,u⟩ := s.first_permanent reg e
  obtain ⟨f,k,_,m⟩ := u.copy reg s (insert D H)
  have sub := Finset.subset_insert D H
  have i := Finset.mem_insert_self D H
  have w := posCopy_mono_subset k sub
  have eq := k.2.1 _ i u.high
  refine ⟨f,⟨w.1,fun _ _ t => ((botI_le reg _).not_gt t).elim,w.2.2⟩,?_⟩
  intro r j
  refine ⟨?_,m _ (sub j)⟩
  rcases (high _ j).lt_or_eq with t|t
  · exact (eq.symm.trans_lt (k.1 _ i _ (sub j) t)).le
  rw [←t,eq]

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstPermanent.clamp
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Separates.positive_cover
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Separates.positive_tail

