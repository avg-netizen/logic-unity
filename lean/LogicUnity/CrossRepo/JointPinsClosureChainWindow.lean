import LogicUnity.CrossRepo.JointPinsClosureChainStop

/-!
# Intervals between a moving parent and its next start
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

def ChainActive (z d p : Ω) := p = d ∨ AnyMotion z d p

theorem ChainActive.low (L : ChainActive z' d p) : d ≤ p :=
  L.elim Eq.ge (fun M => M.choose_spec.1.le)

theorem ChainActive.before (L : ChainActive (o) d j)
    (R : Reach p j) (G : d ≤ p) : ChainActive (o) d p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases G.eq_or_lt with rfl|g
  · exact Or.inl rfl
  have E := L.resolve_left (g.trans_le (reach_le R)).ne'
  obtain ⟨_,K⟩ := exists_covBy_of_noMaxOrder p
  exact Or.inr ⟨_,pull_reach hreg E.choose_spec R g K⟩

theorem ChainActive.quiet (L : ChainActive (o) d p)
    (U : QuietObstruction q d t δ) (V : p ≤ t) : QuietRoof q p := by
  rcases L with rfl|M
  · exact U.at_start
  exact U.quiet_at hreg M.choose_spec V

def NoMovingCluster (z d j : Ω) :=
  ∀ v < j, AnyMotion z d v → ¬ReachCofinal v v

def EarlierNodes (z d j t δ : Ω) :=
  ∀ v < j, ¬Step v → ∀ u, ChainActive z d u → ReachParent u v →
    ∃ l, ChainNode d u v t δ l

structure ChainWindow (z d p j t δ : Ω) : Prop where
  active : ChainActive z d p
  parent : ReachParent p j
  bound : j ≤ t
  no_cluster : NoMovingCluster z d j
  earlier : EarlierNodes z d j t δ

variable (D : ChainWindow (botElem hreg) d p j t δ)
include D

theorem ChainWindow.parent_row (U : QuietObstruction q d t δ) : RowGuard d p t δ := by
  rcases D.active with rfl|M
  · exact RowGuard.base U
  have A := D.parent
  have H := (U.limit.reach hreg U.lt.le).2.lower M.choose_spec.1.le (A.lt.le.trans D.bound)
  obtain ⟨w,g,R⟩ := reach_parent_of_gap hreg H M.choose_spec.1 (D.no_cluster _ A.lt M)
  obtain ⟨_,T⟩ := D.earlier _ A.lt (no_step_of_reach A.reach A.lt)
    _ (D.active.before hreg R.reach g) R
  exact T.row

theorem ChainWindow.node (N : ¬Step v) (K : v < j)
    (L : ChainActive (o) d u) (A : ReachParent u v) (G : p ≤ u) :
    ∃ l, ChainNode d u v t δ l ∧ l < j := by
  obtain ⟨l,T⟩ := D.earlier _ K N _ L A
  exact ⟨l,T,lt_of_not_ge fun h => D.parent.gap _ (G.trans_lt A.lt) K
    (Reach.lower T.top.1 K.le h)⟩

theorem ChainWindow.predecessor (g : p < v) (k : v < j) (M : AnyMotion (o) d v) :
    ∃ u, p ≤ u ∧ ChainActive (o) d u ∧ ReachParent u v := by
  obtain ⟨u,G,A⟩ := reach_parent_of_gap hreg (D.parent.reach.lower g.le k.le)
    g (D.no_cluster _ k M)
  exact ⟨u,G,ChainActive.before hreg (Or.inr M) A.reach (D.active.low.trans G),A⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainActive.before
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainWindow.parent_row
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainWindow.node
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainWindow.predecessor
