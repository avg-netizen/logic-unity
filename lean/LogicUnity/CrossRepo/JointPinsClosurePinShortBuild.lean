import LogicUnity.CrossRepo.JointPinsClosurePinSingleChild

/-!
# Building the chain when a pin can be followed by successors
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
open JointPinsClosureClusterSite (EarlierEnds)
variable (U : QuietObstruction q d t δ) (D : ShortWindow (botElem hreg) d p j t δ)
include U D hreg

omit U D hreg in
def FreeNonstep (z d p j : Ω) := ∀ v, p < v → v < j → ¬Step v → AnyMotion z d p →
  ∀ k, ¬DirectPin p v k

omit U in
theorem ShortWindow.free (N : ¬Step j) : FreeNonstep (o) d p j := by
  intro v g h _ M k T
  exact N (D.ends _ D.parent.lt M T g D.parent.reach h)

theorem ShortWindow.anchor (E : FreeNonstep (o) d p j) (G : p ≤ v) (K : v < j)
    (M : ChainActive (o) d v) (N : ¬Step v) : AnchoredBefore d p v j := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases G.eq_or_lt with rfl|g
    · exact ⟨_,K,AnchorTest.base _ _⟩
    have X := M.resolve_left (D.active.low.trans_lt g).ne'
    have R := D.parent.reach.lower g.le K.le
    have aux (u) (G : p < u) (L : u ≤ v) (Z : AnyMotion (o) d u)
        (W : ReachCofinal u u) : GuardLimit d u t δ ∧ ClusterTests d p u j := by
      have k := L.trans_lt K
      have H := D.earlier.rows hreg U D.ends D.bound
      have E' : EarlierShortRows (o) d u t δ := fun _ h => H _ (h.trans k)
      refine ⟨E'.unrestricted hreg U (k.le.trans D.bound) Z W,D.active.low,
        G,D.parent.reach.lower G.le k.le,?_,?_⟩
      · intro w r
        exact lt_of_not_ge fun h => D.parent.gap _ G k (r.lower k.le h)
      intro b f h r
      exact ih _ (h.trans_le L) f.le (h.trans k)
        (ChainActive.before hreg (.inr Z) r (D.active.low.trans f.le))
        (no_step_of_reach r h)
    by_cases Q : ReachCofinal v v
    · obtain ⟨H,T⟩ := aux v g le_rfl X Q
      exact T.unrestricted hreg U H X
    obtain ⟨u,h,A⟩ := reach_parent_of_gap hreg R g Q
    have Y := M.before hreg A.reach (D.active.low.trans h)
    obtain ⟨l,B,V⟩ := D.node hreg N K Y A h
    rcases B.test with F|⟨Z,k,P,W⟩
    · exact (ih _ A.lt h (A.lt.trans K) Y (no_step_of_reach A.reach A.lt)).trans F h V
    have G := h.lt_of_ne (by
      intro x
      subst u
      exact E _ g K N Z _ P)
    obtain ⟨H,T⟩ := aux u G A.lt.le Z (P.cofinal A.lt)
    exact T.single_child hreg U H Z (D.ends.singles hreg _ (A.lt.trans K) Z) P A.lt W

theorem ShortWindow.stop (G : p ≤ v) (K : v < j) (W : j ≤ c) (Z : j < c ∨ ¬Step j) :
    ChainStop d p v c := by
  rcases D.split hreg U G K with M|⟨u,b,g,L,A,R,N⟩
  · exact D.stop_active hreg U G K M W Z
  have H := (reach_le R).trans_lt K
  have T := D.stop_active hreg U g (A.lt.trans H) L W Z
  by_cases X : Step b
  · have E := (reach_le R).eq_or_lt.resolve_right fun h => no_step_of_reach R h X
    subst v
    exact T.step hreg U L.low A X K D.bound W Z
  obtain ⟨l,B,V⟩ := D.node hreg X H L A g
  have B := B.ordinary hreg L.low N
  have Y := B.relative hreg U L.low N
  exact T.branch hreg U L.low A R B.top V D.bound W Z
    (.of_relative (L.low.trans_lt A.lt) B.longer.le Y)

theorem ShortWindow.cover (E : FreeNonstep (o) d p j) (J : LeastObstructionBound δ) (G : p ≤ v) (K : v < j) :
    ChainCover d p v j δ := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases G.eq_or_lt with rfl|g
    · exact .self ⟨_,K,AnchorTest.base _ _⟩ K
    by_cases X : Step v
    · obtain ⟨b,W⟩ := X
      have L := W.le_of_lt g
      exact (ih _ W.lt L (W.lt.trans K)).next W K L
    rcases D.split hreg U G K with M|⟨u,b,h,L,A,R,N⟩
    · exact .self (D.anchor hreg U E G K M X) K
    have H := (reach_le R).trans_lt K
    have F := (reach_le R).eq_or_lt.elim (fun e => e.symm ▸ X) (no_step_of_reach R)
    obtain ⟨l,B,V⟩ := D.node hreg F H L A h
    have B := B.ordinary hreg L.low N
    have M := D.anchor hreg U E h (A.lt.trans H) L (no_step_of_reach A.reach A.lt)
    have T := M.trans B.test h V
    have W := (B.relative hreg U L.low N).anchor d
    refine ⟨l,B.top.2 R,V,T.trans W (h.trans A.lt.le) V,?_⟩
    intro n x y i e r s b' w k
    exact B.row.quiet hreg U J (L.low.trans_lt A.lt) N B.top (V.trans_le D.bound)
      e r s ((reach_le R).trans b') w k

theorem ShortWindow.before (E : FreeNonstep (o) d p j) (J : LeastObstructionBound δ) : ChainBefore d p j δ :=
  ⟨fun _ => D.cover hreg U E J,fun _ g k _ => D.stop hreg U g k⟩

theorem ShortWindow.finish (J : LeastObstructionBound δ) (N : ¬Step j) : ∃ l, ShortChild (o) d p j t δ l :=
  (D.before hreg U (D.free hreg N) J).short_child hreg U D.parent D.bound (D.parent_row hreg U) D.active N

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShortWindow.free
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShortWindow.anchor
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShortWindow.before
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShortWindow.finish
