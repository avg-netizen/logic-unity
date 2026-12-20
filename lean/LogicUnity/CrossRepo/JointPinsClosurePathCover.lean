import LogicUnity.CrossRepo.JointPinsClosurePathSuccess

/-!
# At the first unsuccessful rigid start, earlier regions are cofinal and quiet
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


variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

def PriorPaths (z q d t δ : Ω) :=
  ∀ b, q ≤ b → b < d → Reach b t → PathRigid z b → PathSuccess z q b t δ

def QuietRegions (q d t δ : Ω) :=
  q < d ∧ ∀ z < d, ∃ b, z < b ∧ b < d ∧ q ≤ b ∧ Region b t δ ∧ QuietRoof q b

theorem QuietRegions.limit (H : QuietRegions q d t δ) : RegionLimit q d t δ := by
  refine ⟨H.1,?_⟩
  intro z p
  obtain ⟨b,s,l,g,B,_⟩ := H.2 _ p
  exact ⟨_,s,l,g,B⟩

include hreg in
theorem QuietRegions.hold (H : QuietRegions q d t δ)
    (T : Region q t δ) (K : MinimalMixed t δ) (D : d ≤ t)
    (e : E n x y) (L : d ≤ y n) (V : y n < δ) (s : i < n) (G : q ≤ x i) (X : x i < d) :
    x i = y i := by
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
  obtain ⟨b,h,l,g,B,Q⟩ := H.2 _ X
  have Y := T.proper _ _ _ e V _ s G (X.le.trans D)
  have P := T.over e V s (G.trans_lt m) Y
  have U : y i < d := lt_of_not_ge fun r => X.not_ge (H.limit.floor e V s r Y)
  rcases le_or_gt (y n) t with r|r
  · obtain ⟨b,h,l,_,B,Q⟩ := H.2 _ U
    have N := descend hreg e (Reach.lower B.top.1 (l.le.trans L) r) s h m
    exact m.ne (Q _ _ _ N.2 rfl 1 (by decide) G)
  have A : t < x n := by
    by_contra! J
    obtain ⟨_,_,F⟩ := T.out
    have M := F _ _ _ e V (G.trans_lt (e.shape.left _ _ s le_rfl)) J r
    exact (G.trans_lt m).not_ge (M.2.1 _ s).le
  exact h.not_gt (K.above_quiet hreg T e A V s P m Y Q B.top.1)

theorem PriorPaths.cover (H : PriorPaths (o) q d t δ) (T : Region q t δ)
    (I : PathRigid (o) d) (R : Reach d t) (g : q < d)
    (N : ¬(Region d t δ ∧ QuietRoof q d)) : QuietRegions q d t δ := by
  refine ⟨g,?_⟩
  intro z p
  obtain ⟨b,l,⟨v,W,B⟩,G⟩ := greatest_path_rigid hreg (show Reach q t from T.top.1)
    (T.rigid_input hreg).path (le_max_left q z) ((max_lt g p).le.trans (reach_le R))
  obtain ⟨a,w,Y⟩ := H _ l (v.trans_lt (max_lt g p)) W B
  have X := Y.next hreg R (v.trans_lt (max_lt g p)) I
  have U := X.lt_of_ne fun e => N (e ▸ (show Region w t δ ∧ QuietRoof q w
    from ⟨Y.region,Y.quiet⟩))
  have J : max q z < w := lt_of_not_ge fun k =>
    (Y.block.last.lower.trans_lt Y.gap).not_ge
      (G (show w ∈ {z' | z' ≤ max q z ∧ Reach z' t ∧ PathRigid (o) z'}
        from ⟨k,Y.region.top.1,Y.rigid hreg⟩))
  exact ⟨_,(le_max_right _ _).trans_lt J,U,(le_max_left _ _).trans J.le,Y.region,Y.quiet⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.QuietRegions.limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.QuietRegions.hold
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PriorPaths.cover
