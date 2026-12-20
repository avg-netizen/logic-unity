import LogicUnity.CrossRepo.JointPinsClosurePathCover
import LogicUnity.CrossRepo.JointPinsClosureStuckLimit
import LogicUnity.CrossRepo.JointPinsClosureLeastBound

/-!
# The first failed passage between rigid starts under a strict gap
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

theorem MinimalMixed.first_path (K : MinimalMixed t δ) (T : Region q t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ d, QuietObstruction q d t δ ∧ d < x i ∧ QuietRegions q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ := by
  classical
  let B := {d | q ≤ d ∧ d < x i ∧ Reach d t ∧ PathRigid (o) d ∧ ¬PathSuccess (o) q d t δ}
  have H : B.Nonempty := by
    obtain ⟨b,a,w,g',D,G,R,_,Z,L,V⟩ := K.path_interval hreg T e h v j g l u
    refine ⟨b,g',L,D.start,D.root,?_⟩
    rintro ⟨c,z,P⟩
    have X := K.above_quiet hreg T e h v j g l u P.quiet P.region.top.1
    exact D.no_middle hreg G R Z (P.block.last.lower.trans_lt P.gap)
      (X.trans (l.trans V)) P.region.top.1 (P.rigid hreg)
  obtain ⟨d,⟨G,b,R,I,N⟩,M⟩ := (@wellFounded_lt Ω _ _).has_min B H
  have A : PriorPaths (o) q d t δ := by
    intro z s p W J
    exact Classical.byContradiction fun F => M _ ⟨s,p.trans b,W,J,F⟩ p
  have Y : ¬(Region d t δ ∧ QuietRoof q d) :=
    fun W => N (PathSuccess.of_restart hreg I W.2 K W.1.restart e h v j b l u)
  have L := G.lt_of_ne fun E => Y ⟨E ▸ T,fun _ _ _ f r _ s k =>
    ((k.trans (f.shape.le _ s.le)).not_gt
      (((f.shape.right _ _ s le_rfl).trans_eq r).trans_eq E.symm)).elim⟩
  have D := A.cover hreg T I R L Y
  have k := b.trans (l.trans_le u)
  have Q : QuietRoof q d := by
    intro n x y f r i s p
    exact D.hold hreg T K k.le f r.ge (r.trans_lt (k.trans T.bound)) s p
      (((f.shape.le _ s.le).trans_lt (f.shape.right _ _ s le_rfl)).trans_eq r)
  obtain ⟨s, _⟩ := K.local_lower hreg T e h v j g l u
  have Z := D.limit.no_finite hreg k T.bound e j b.le l s (h.trans_le (e.shape.le _ le_rfl))
  refine ⟨d,⟨⟨T,D.limit,k,?_⟩,K,fun J => l.ne (J _ _ _ e h v i j b (l.le.trans u)),
    fun _ W => N (PathSuccess.of_restart hreg I Q K W e h v j b l u),
    fun F => Z (F.down (l.le.trans u))⟩,b,D,A,N⟩
  exact fun _ _ _ f r v _ s p z => D.hold hreg T K k.le f r v s p z

theorem first_path_in_gap (gap : S < C) :
    ∃ q d t δ, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      QuietRegions q d t δ ∧ PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ := by
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := V.mixed.witness
  obtain ⟨d,U,_,D,A,N⟩ := V.minimal.first_path hreg V.base e s v j g l u
  exact ⟨_,_,_,_,h,J,U,D,A,N⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.first_path
#print axioms LogicUnity.CrossRepo.JointPinsClosure.first_path_in_gap
