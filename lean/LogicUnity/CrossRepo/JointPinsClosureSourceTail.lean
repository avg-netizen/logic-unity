import LogicUnity.CrossRepo.JointPinsClosureSource

/-!
# Cofinal ordinary children among arbitrarily nested finite pins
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

/-- Starting from a pinned predecessor, take the first later
predecessor that is free of that particular origin. -/
theorem PinClosed.after (N : PinClosed (o) d j)
    (G : ClearLimits (o) d j) (Q : ReachCofinal j j) (M : AnyMotion (o) d j)
    (P : PinnedFrom d b u) (K : u < j) (R : Reach u j) :
    ∃ v, u < v ∧ v < j ∧ Reach v j ∧ ¬IncomingPin d v ∧ ¬ReachCofinal v v := by
  have g := P.low.trans P.lt
  have B := reach_trans P.reach R
  have Y := (ChainActive.before hreg (.inr M) B P.low.le).resolve_left P.low.ne'
  have X := N _ (P.lt.trans K) Y
  obtain ⟨r,a,l,F⟩ := (X _ le_rfl).bound_before P K
  obtain ⟨w,h,k,T⟩ := Q _ l
  obtain ⟨v,⟨m,L,V,A⟩,S'⟩ := (@wellFounded_lt Ω _ _).has_min
    {v | u < v ∧ v < j ∧ Reach v j ∧ ¬PinnedFrom d b v}
    ⟨w,a.trans_lt h,k,T,F _ h k⟩
  have Z : ¬ReachCofinal v v := by
    intro D
    obtain ⟨p,c,s,W⟩ := (X _ L.le).bound_before P m
    obtain ⟨q,y,b',T'⟩ := D _ s
    exact S' _ ⟨c.trans_lt y,b'.trans L,reach_trans T' V,W _ y b'⟩ b'
  refine ⟨_,m,L,V,?_,Z⟩
  rintro ⟨c,C'⟩
  have H := reach_trans C'.reach V
  have I := (ChainActive.before hreg (.inr M) H C'.low.le).resolve_left C'.low.ne'
  have D := G _ (C'.lt.trans L) I C'.cofinal
  rcases lt_or_ge u c with e|e
  · exact S' _ ⟨e,C'.lt.trans L,H,fun P' => D ⟨_,P'⟩⟩ C'.lt
  rcases e.eq_or_lt with rfl|e
  · exact D ⟨_,P⟩
  have Y' := (ChainActive.before hreg (.inr M) R g.le).resolve_left g.ne'
  have W := C'.trim hreg e (R.lower m.le L.le)
  obtain rfl := G.unique hreg K.le Y' P W
  exact A C'

theorem PinClosed.tail (N : PinClosed (o) d j)
    (G : ClearLimits (o) d j) (T : PlainChildren (o) d j t δ)
    (B : j ≤ t) (Q : ReachCofinal j j) (M : AnyMotion (o) d j) :
    GuardTail d j t δ := by
  refine ⟨M.choose_spec.1,B,?_⟩
  intro z h
  obtain ⟨p,g,k,R⟩ := Q _ (max_lt M.choose_spec.1 h)
  have L := (le_max_left _ _).trans_lt g
  have H := (le_max_right _ _).trans_lt g
  obtain ⟨u,A,Y,K⟩ := Q.next_parent R k
  by_cases X : IncomingPin d u
  · obtain ⟨_,P⟩ := X
    obtain ⟨v,a,b,W,F,D⟩ := N.after hreg G Q M P K Y
    obtain ⟨c,E,J⟩ := reach_parent_of_gap hreg (Y.lower a.le b.le) a D
    have I := ChainActive.before hreg (.inr M) (reach_trans J.reach W)
      ((L.trans A.lt).le.trans E)
    exact ⟨_,(H.trans A.lt).trans a,b,W,T _ b (no_step_of_reach W b) _ I J F⟩
  have I := ChainActive.before hreg (.inr M) R L.le
  exact ⟨_,H.trans A.lt,K,Y,T _ K (no_step_of_reach Y K) _ I A X⟩

theorem PinInitial.limits (N : PinInitial (o) d j)
    (U : QuietObstruction q d t δ) (T : PlainChildren (o) d j t δ)
    (B : j ≤ t) : GoodLimits (o) d j t δ := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro k M Q
    have G : GoodLimits (o) d v t δ := fun _ h => ih _ h (h.trans k)
    have I := N.lower k
    exact I.tail hreg (G.clear hreg U) (fun _ h => T _ (h.trans k)) (k.le.trans B) Q M

#print axioms PinClosed.after
#print axioms PinClosed.tail
#print axioms PinInitial.limits

end LogicUnity.CrossRepo.JointPinsClosure
