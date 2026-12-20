import LogicUnity.CrossRepo.JointPinsClosureOverlapReflection
import LogicUnity.CrossRepo.JointPinsClosureTopChain

/-!
# Cofinal top passages below the first failure with a middle start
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

open JointPinsClosureTopChain

include hreg in
theorem quiet_region_of_boundary (U : JointPinsClosureStuckLimit.QuietBoundary q d t δ)
    (A : Region j t δ) (g : q ≤ j) (k : j < d) : QuietRegion q t δ j := by
  classical
  refine ⟨g,A.lt,A,?_⟩
  intro n x y i e h V s X Y
  rcases le_or_gt d (y n) with l|l
  · exact U.quiet _ _ _ e l V _ s X (Y.trans k)
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right ?_
  intro m
  have b := e.shape.right _ _ s le_rfl
  have W := l.trans U.lt
  have L : y i < j := by
    by_contra! z
    have F := A.fixed _ _ _ e V _ s z (b.trans W).le
    rcases z.eq_or_lt with r|r
    · exact m.ne (F.lock e s Y.le)
    exact Y.not_gt (A.over e V s r (b.trans W).le)
  have M := descend hreg e (Reach.lower A.top.1 h W.le) s L m
  exact M.1.ne ((U.at_start.lower hreg (Reach.lower A.top.1 k.le U.lt.le))
    _ _ _ M.2 rfl 1 (by decide) X)

theorem Overlap.earlier
    (D : Overlap hreg q d a p c t δ u w v l) (J : LeastObstructionBound δ)
    (N : ¬Doubled d t δ) (h : j < d) :
    ∃ q' d' a' p' b' r' u' w' z, j < q' ∧ q' < d' ∧ w' < z ∧ z < d ∧
      QuietRegion q t δ q' ∧ QuietRegion q t δ z ∧
      PriorPassages (fun _ _ => True) q' d' t δ ∧ ¬Passable (fun _ _ => True) d' t δ ∧
      ShieldedInterval hreg q' d' a' p' t t δ b' r' u' w' t ∧ TopPassage d' a' u' w' t δ := by
  have U := D.stuck
  obtain ⟨q',g,K,Q,T⟩ := U.limit.2 _ h
  have L := (U.limit.reach hreg U.lt.le).2
  have X := U.moving
  unfold FixedBetween at X
  push Not at X
  obtain ⟨n,x,y,e,H,V,i,s,G,k,Z⟩ := X
  have m := (e.shape.le _ s.le).lt_of_ne Z
  have Y := T.proper _ _ _ e V _ s (K.trans G).le k
  obtain ⟨d',U',b,B,E⟩ := U.minimal.first_unpassed hreg T (fun _ _ => True)
    e H V s (K.trans G) m Y
  have M : d' < d := by
    rcases lt_trichotomy d' d with r|r|r
    · exact r
    · subst d'
      exact (D.band.separate hreg U' B D.first ⟨_,D.high⟩ D.inside
        ⟨_,D.low⟩ D.lt D.age).elim
    obtain ⟨_,_,_,P,_⟩ := B _ K.le r L
    exact (N ⟨_,_,P.double⟩).elim
  obtain ⟨a',p',c',W,R⟩ := U'.proper_band hreg
  obtain ⟨eq,b',r',u',w',S'⟩ := W.only_top hreg U' R J B E
  subst c'
  have P : DoublePassage d' u' w' t δ :=
    ⟨S'.motion.1.le,(S'.end_passage hreg rfl).restart,by
      intro z i k R
      obtain rfl := S'.end_gap hreg rfl i k R
      exact ⟨S'.end_passage hreg rfl,S'.step,fun _ s => S'.no_age hreg s⟩,
      fun _ _ _ e h v _ s => S'.quiet_end hreg rfl e h v s⟩
  obtain ⟨z,A,B',_⟩ := P.advance hreg U.minimal e H V s b.le m Y
  have f := P.before hreg A B' L M N
  have qz := Q.trans (U'.limit.1.trans (S'.motion.1.trans A.low)).le
  exact ⟨_,_,_,_,_,_,_,_,_,g,U'.limit.1,A.past,f,
    quiet_region_of_boundary hreg U.toQuietBoundary T Q K,
    quiet_region_of_boundary hreg U.toQuietBoundary B' qz f,B,E,S',S'.top_passage hreg rfl⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.quiet_region_of_boundary
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.earlier
