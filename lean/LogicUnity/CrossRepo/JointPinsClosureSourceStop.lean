import LogicUnity.CrossRepo.JointPinsClosureSourceTail

/-!
# One nested test controls the image of the lower start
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

/-- A rising image of d which is itself active must send a
suitable tested point through the cut. -/
theorem ClearLimits.test (G : ClearLimits (o) d j) (U : QuietObstruction q d t δ)
    (B : j ≤ t) (K : j ≤ c) (N : j < c ∨ ¬Step j)
    (g : d < v) (k : v < j) (M : AnyMotion (o) d v) :
    ∃ A : Finset Ω, (∀ z ∈ A, z < c) ∧ ∀ ⦃F s b f⦄, A ⊆ F → PosCopy s b F f →
      AnyMotion (o) d (f d) → ∃ u ∈ A, Reach (f d) (f u) ∧ j ≤ f u := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have room (w a) (h : w < j) (W : w ⋖ a) : a < c := by
    rcases (le_of_not_gt (W.2 h)).eq_or_lt with e|u
    · exact e.trans_lt (N.resolve_right fun r => r ⟨_,e ▸ W⟩)
    exact u.trans_le K
  have pin (w) (l : w < j) (X : AnyMotion (o) d w) (a) (W : w ⋖ a) :=
    QuietObstruction.direct hreg U (X.choose_spec.trim W) ((le_of_not_gt (W.2 l)).trans B)
  by_cases T : ∃ p w, w < j ∧ AnyMotion (o) d p ∧ PinnedFrom d p w
  · obtain ⟨p,w,h,X,Y⟩ := T
    obtain ⟨a,A⟩ := exists_covBy_of_noMaxOrder p
    obtain ⟨l,L⟩ := exists_covBy_of_noMaxOrder w
    have r := Y.lt.trans h
    have Z := pin _ r X _ A
    have Q := Y.pin.choose_spec.pull (reach_refl _) Y.lt L
    refine ⟨{d,p,a,w,l},?_,?_⟩
    · intro z i
      simp only [Finset.mem_insert,Finset.mem_singleton] at i
      rcases i with rfl|rfl|rfl|rfl|rfl
      exacts [(g.trans k).trans_le K,r.trans_le K,room _ _ r A,h.trans_le K,room _ _ h L]
    intro F s b f I P H
    have D : d ∈ F := I (by simp)
    have W : p ∈ F := I (by simp)
    have W' : w ∈ F := I (by simp)
    have V := Z.map P D W (I (by simp))
    have R := Q.map P W W' (I (by simp))
    have J := P.mono _ D _ W Y.low
    refine ⟨p,by simp,V.reach,le_of_not_gt fun z => ?_⟩
    exact G _ z (V.active hreg H J) (R.cofinal (P.mono _ W _ W' Y.lt))
      ⟨_,H.choose_spec.1,J,_,V⟩
  obtain ⟨a,A⟩ := exists_covBy_of_noMaxOrder v
  have Z := pin _ k M _ A
  refine ⟨{d,v,a},?_,?_⟩
  · intro z i
    simp only [Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with rfl|rfl|rfl
    exacts [(g.trans k).trans_le K,k.trans_le K,room _ _ k A]
  intro F s b f I P H
  have D : d ∈ F := I (by simp)
  have W : v ∈ F := I (by simp)
  have V := Z.map P D W (I (by simp))
  exact ⟨v,by simp,V.reach,le_of_not_gt fun l => T
    ⟨_,_,l,H,H.choose_spec.1,P.mono _ D _ W g,_,V⟩⟩

theorem ClearLimits.stop_active (G : ClearLimits (o) d j)
    (U : QuietObstruction q d t δ) (B : j ≤ t) (A : ReachParent p j) (L : d ≤ p)
    (M : AnyMotion (o) d v) (g : p < v) (X : v < j) (W : j ≤ c)
    (Z : j < c ∨ ¬Step j) : ChainStop d p v c := by
  obtain ⟨F,H,R⟩ := G.test hreg U B W Z (L.trans_lt g) X M
  refine ⟨F,H,?_⟩
  intro K s f I P T
  apply le_of_not_gt
  intro b
  have Y := (ChainActive.before hreg (.inr M) T (L.trans b.le)).resolve_left (L.trans_lt b).ne'
  obtain ⟨u,_,V,h⟩ := R I P Y
  have l := (reach_le T).trans_lt X
  exact A.gap _ b l (V.lower l.le h)

theorem ClearLimits.spine_stop (G : ClearLimits (o) d j)
    (U : QuietObstruction q d t δ) (B : j ≤ t) (M : AnyMotion (o) d j)
    (Q : ReachCofinal j j) : SpineStop d j := by
  obtain ⟨v,g,k,T⟩ := Q _ M.choose_spec.1
  have Y := (ChainActive.before hreg (.inr M) T g.le).resolve_left g.ne'
  obtain ⟨F,H,R⟩ := G.test hreg U B le_rfl (.inr Q.no_step) g k Y
  refine ⟨F,H,?_⟩
  intro K s b f I P X _ S'
  apply le_of_not_gt
  intro h
  obtain ⟨u,a,_,L⟩ := R I P ((ChainActive.before hreg (.inr M) S' h.le).resolve_left h.ne')
  exact (X _ a).not_ge L

#print axioms ClearLimits.test
#print axioms ClearLimits.stop_active
#print axioms ClearLimits.spine_stop

end LogicUnity.CrossRepo.JointPinsClosure
