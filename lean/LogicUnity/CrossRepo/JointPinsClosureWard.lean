import LogicUnity.CrossRepo.JointPinsClosureWitness

/-!
# Guarding an arbitrary cut without reach

Suppose no pair of a row crosses the cut. When a proper pair lies
above the cut, a finite test can ensure that the response sends the
whole high part back above the cut. If there is a least top between
the cut and the roof, it can be used in place of the proper pair.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


theorem ward_age {z : Ω} (D : NoCross a) (e : E n x y)
    (T : Age z a t) (ty : t < y n)
    (H : Level t ∨ ∃ s < n, a ≤ x s ∧ y s = t)
    {F : Finset Ω} (l : ∀ r ∈ F, r < y n) :
    ∃ f, Response n x y E E F f ∧ ∀ r ∈ F, a ≤ r → a ≤ f r := by
  classical
  obtain ⟨A,b,k⟩ : ∃ A : Finset Ω, (∀ r ∈ A, r < y n) ∧
      ∀ (G : Finset Ω), A ⊆ G → t ∈ G → ∀ f, Response n x y E E G f → a ≤ f t := by
    rcases H with h|⟨s,j,u,rfl⟩
    · obtain ⟨W,_,L,c⟩ := h.test (z:=x 0) (x n)
      exact ⟨W,fun _ m => (L _ m).trans_lt ty,fun _ d _ f v =>
        T.le.trans (c _ d f ⟨v.mono,v.fix,v.bound,v.keep⟩)⟩
    exact ⟨∅,by simp,fun _ _ m _ v => u.trans_eq (v.pin s j.le m).symm⟩
  let G := insert z (insert a (insert t (F ∪ A)))
  have i : z ∈ G := by simp [G]
  have j : a ∈ G := by simp [G]
  have m : t ∈ G := by simp [G]
  have d : A ⊆ G := fun r h => by simp [G,h]
  have u : F ⊆ G := fun r h => by simp [G,h]
  obtain ⟨f,v⟩ := e.respond G (by
    intro p h
    simp only [G,Finset.mem_insert,Finset.mem_union] at h
    rcases h with rfl|rfl|rfl|h|h
    exacts [(T.lo.trans_le T.le).trans ty,T.le.trans_lt ty,ty,l _ h,b _ h])
  have V : PosCopy (x n) (x 0) G f := ⟨v.mono,v.fix,v.bound,v.keep⟩
  have a1 : a ≤ f a := le_of_not_gt fun h =>
    (k _ d m f v).not_gt (D _ _ _ (T.map V i j m) 1 le_rfl h)
  have W := V.restrict u
  refine ⟨f,⟨W.mono,W.fix,fun _ r q => v.pin _ r (u q),W.bound,W.keep⟩,?_⟩
  intro r h g
  rcases g.eq_or_lt with rfl|g
  · exact a1
  exact a1.trans (v.mono _ j _ (u h) g).le

include hreg in
theorem ward_cut (D : NoCross a) (e : E n x y)
    (H : (∃ s < n, a ≤ x s) ∨ (∃ t, a ≤ t ∧ t < y n ∧ Level t))
    {F : Finset Ω} (l : ∀ r ∈ F, r < y n) :
    ∃ f, Response n x y E E F f ∧ ∀ r ∈ F, a ≤ r → a ≤ f r := by
  rcases (botElem_le hreg a).eq_or_lt with h|h
  · obtain ⟨f,v⟩ := e.respond F l
    exact ⟨f,v,fun _ _ _ => h.ge.trans (botElem_le hreg _)⟩
  by_cases K : ∃ t, a ≤ t ∧ t < y n ∧ Level t
  · obtain ⟨t,⟨b,j,A⟩,q⟩ := (@wellFounded_lt Ω _ _).has_min
      {t | a ≤ t ∧ t < y n ∧ Level t} K
    have u : Age (o) a t := (age_iff hreg h b).mpr (fun _ v w =>
      le_of_not_gt fun g => q _ ⟨w,g.trans j,v⟩ g)
    exact ward_age D e u j (.inl A) l
  obtain ⟨s,j,g⟩ := H.resolve_right K
  have r := e.shape.right _ _ j le_rfl
  have u : Age (o) a (y s) := (age_iff hreg h (g.trans (e.shape.le _ j.le))).mpr
    (fun _ v w => le_of_not_gt fun d => K ⟨_,w,d.trans r,v⟩)
  exact ward_age D e u r (.inr ⟨s,j,g,rfl⟩) l

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ward_cut
