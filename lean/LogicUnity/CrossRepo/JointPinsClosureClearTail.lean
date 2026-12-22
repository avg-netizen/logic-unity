import LogicUnity.CrossRepo.JointPinsClosureInputTest

/-!
# Ordinary predecessors with no finiteness hypothesis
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

theorem InputLimit.at_active (U : QuietObstruction q d t δ) (T : InputLimit b j)
    (L : d < b) (B : j ≤ t) (M : AnyMotion (o) d j) : PinnedFrom d b j := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder j
  have H := U.limit.flat B U.base.bound (U.quiet_at hreg M.choose_spec B)
  exact ⟨L,T.lt,k,T.pin (fun _ _ _ e X Y _ i g => H _ _ _ e X Y _ i (L.le.trans g)) K⟩

theorem no_input_bound (U : QuietObstruction q d t δ) (P : PinnedFrom d b u)
    (K : u < j) (B : j ≤ t) (M : AnyMotion (o) d j) (N : ¬IncomingPin d j) :
    ∃ r, u ≤ r ∧ r < j ∧ ∀ v, r < v → v < j → ¬PinnedFrom d b v := by
  by_contra! X
  have T : InputLimit b j := by
    refine ⟨P.lt.trans K,?_⟩
    intro a h
    obtain ⟨v,g,s,H⟩ := X _ (le_max_left _ _) (max_lt K h)
    exact ⟨v,_,(le_max_right _ _).trans_lt g,s,H.lt,H.pin.choose_spec⟩
  exact N ⟨_,T.at_active hreg U P.low B M⟩

theorem ClearLimits.after (U : QuietObstruction q d t δ) (D₀ : j ≤ t)
    (N : ¬IncomingPin d j)
    (G : ClearLimits (o) d j) (Q : ReachCofinal j j) (M : AnyMotion (o) d j)
    (P : PinnedFrom d b u) (K : u < j) (R : Reach u j) :
    ∃ v, u < v ∧ v < j ∧ Reach v j ∧ ¬IncomingPin d v ∧ ¬ReachCofinal v v := by
  have g := P.low.trans P.lt
  obtain ⟨r,a,l,F⟩ := no_input_bound hreg U P K D₀ M N
  obtain ⟨w,h,k,T⟩ := Q _ l
  obtain ⟨v,⟨m,L,V,A⟩,S'⟩ := (@wellFounded_lt Ω _ _).has_min
    {v | u < v ∧ v < j ∧ Reach v j ∧ ¬PinnedFrom d b v}
    ⟨w,a.trans_lt h,k,T,F _ h k⟩
  have Z : ¬ReachCofinal v v := by
    intro D
    have H := (ChainActive.before hreg (.inr M) V (g.trans m).le).resolve_left (g.trans m).ne'
    obtain ⟨p,c,s,W⟩ := no_input_bound hreg U P m (L.le.trans D₀) H (G _ L H D)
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

theorem ClearLimits.tail (U : QuietObstruction q d t δ) (N : ¬IncomingPin d j)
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
    obtain ⟨v,a,b,W,F,D⟩ := G.after hreg U B N Q M P K Y
    obtain ⟨c,E,J⟩ := reach_parent_of_gap hreg (Y.lower a.le b.le) a D
    have I := ChainActive.before hreg (.inr M) (reach_trans J.reach W)
      ((L.trans A.lt).le.trans E)
    exact ⟨_,(H.trans A.lt).trans a,b,W,T _ b (no_step_of_reach W b) _ I J F⟩
  have I := ChainActive.before hreg (.inr M) R L.le
  exact ⟨_,H.trans A.lt,K,Y,T _ K (no_step_of_reach Y K) _ I A X⟩

theorem ClearLimits.lower (G : ClearLimits z' d j) (H : v ≤ j) : ClearLimits z' d v :=
  fun _ h => G _ (h.trans_le H)

theorem ClearLimits.limits (G : ClearLimits (o) d j)
    (U : QuietObstruction q d t δ) (T : PlainChildren (o) d j t δ)
    (B : j ≤ t) : GoodLimits (o) d j t δ := by
  intro v k M Q
  exact (G.lower k.le).tail hreg U (G _ k M Q)
    (fun _ h => T _ (h.trans k)) (k.le.trans B) Q M

#print axioms InputLimit.at_active
#print axioms no_input_bound
#print axioms ClearLimits.after
#print axioms ClearLimits.limits

end LogicUnity.CrossRepo.JointPinsClosure
