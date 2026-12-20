import LogicUnity.CrossRepo.JointPinsClosureFreeRoots
import LogicUnity.CrossRepo.JointPinsClosureWindowCut

/-!
# Restarting at a last moving input with no cofinal interior point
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

theorem ShieldedWindow.step_exit (D : ShieldedWindow hreg q d a p c t δ b r u w v)
    (A : RootsBelow hreg q d a p c t δ b r u w v j) (B : NoCluster u j)
    (M : Motion (o) k d j) (G : u < j) (V : j ≤ v) (S' : Step j)
    (J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ j) :
    ShieldedExit hreg q d a p c t δ b r u w v j k := by
  have L := D.stuck.immediate hreg M
  have U := V.trans D.inside
  have Z (z) (g : u < z) (h : z < j) (R : Reach z j) : False :=
    g.ne' (D.unique ⟨_,M⟩ U (D.start hreg) G ((D.reach hreg).lower G.le V)
      ((D.start hreg).trans g) h R)
  have T (z) (g : u ≤ z) (h : z < j) := (A.blocks hreg D B Z V g h).through
  obtain ⟨s,Y⟩ := S'
  have P := (T _ (Y.le_of_lt G) Y.lt).next Y le_rfl
  have Q := D.band.pre_guard hreg
    (D.band.pair_guard hreg D.first D.unique M (D.start hreg) G U
      ((D.reach hreg).lower G.le V))
    (D.start hreg) G.le U M.hi.le
  refine D.exit_from_blocks G.le M V (fun H => J _ H) ((P.level D.motion.1 G.le).next L)
    ?_ ?_ ?_ le_rfl (.inl ⟨rfl,fun g => T _ g⟩)
  · intro z g h
    rcases (L.le_of_lt h).eq_or_lt with rfl|p
    · exact P.enlarge L.le
    exact (T _ g p).enlarge L.le
  · intro z _
    obtain ⟨F,W,I⟩ := Q
    exact ⟨F,W,fun _ H _ _ R m => I _ H _ _ R (m.trans (min_le_right _ _))⟩
  intro l' F f P'
  refine D.avoids_of_inner hreg ?_ P'
  intro z g h N
  rcases (L.le_of_lt h).eq_or_lt with rfl|r
  · exact (N ⟨_,Y⟩).elim
  exact A.split hreg B g r N

theorem MovingBase.interval_exit (D : MovingBase hreg q d a p c t δ b r u w v j)
    (A : RootsBelow hreg q d a p c t δ b r u w v j)
    (M : Motion (o) k d j) (J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ j)
    (Q : NoCluster u l) (g : j < l) (R : IsGreatest {z | Reach j z} l) :
    ShieldedExit hreg q d a p c t δ b r u w v j l k := by
  have V := D.capped hreg (show Reach j l from R.1)
  have K := le_of_not_gt ((D.stuck.immediate hreg M).2 g)
  have U := A.lifts hreg D.toShieldedWindow D.within
  have G := D.roof.lt
  have T (z) (h : u ≤ z) (p : z ≤ l) : BlockThrough d u z l := by
    rcases lt_or_ge z j with m|m
    · exact (D.tested _ h m).enlarge g.le
    exact D.inner_block hreg U g R m p (Q.sub G.le p)
  have Y := (T _ (G.le.trans g.le) le_rfl).level D.motion.1 (G.le.trans g.le)
  have E := D.within.trans D.inside
  have L := D.band.pre_guard hreg
    (D.band.pair_guard hreg D.first D.unique M (D.start hreg) G E (D.reached hreg))
    (D.start hreg) G.le E M.hi.le
  refine D.exit_from_blocks G.le M D.within (fun H => J _ H) Y (fun h v => T _ h v.le)
    ?_ ?_ K (.inr V)
  · intro z _
    obtain ⟨F,W,I⟩ := L
    exact ⟨F,fun _ m => (W _ m).trans K,fun _ H _ _ P m =>
      I _ H _ _ P (m.trans (min_le_right _ _))⟩
  intro l' F f P'
  refine D.avoids_of_inner hreg ?_ P'
  intro z b h N
  rcases lt_trichotomy z j with m|rfl|m
  · exact A.split hreg (Q.sub le_rfl g.le) b m N
  · exact .inl D.active
  exact .inr ⟨j,D.inner hreg m (Reach.lower R.1 m.le h.le) (Q.sub G.le h.le)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.step_exit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingBase.interval_exit
