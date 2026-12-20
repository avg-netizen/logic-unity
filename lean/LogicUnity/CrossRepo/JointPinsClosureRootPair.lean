import LogicUnity.CrossRepo.JointPinsClosureRootGreatest
import LogicUnity.CrossRepo.JointPinsClosureWindowCut

/-!
# Exiting at a greatest moving input with a predecessor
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

theorem CoveredTo.pair (H : CoveredTo d u k l) (V : l ≤ j) : PairTest d u k j :=
  ⟨_,H.1,V,H.2.1.enlarge V,fun {_ _ _ _} e s X Y W =>
    H.2.2 e s X.ge Y (V.trans_lt W)⟩

theorem StopsAt.pass (H : StopsAt hreg d a p u w l k) :
    ExitPass hreg d a p u w v δ j l k := by
  obtain ⟨F,B,T⟩ := H
  exact .inl ⟨F,B,fun {_ _ _} I P O X A Y U W _ m g R =>
    (T I P O X A Y U W m g R).elim⟩

variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

theorem ShieldedWindow.past_step (M : Motion (o) k d j) (Z : FreeStart u j)
    (H : j ≤ l) : ExitPass hreg d a p u w v δ k l s' := by
  refine .inl ⟨∅,by simp,?_⟩
  intro n F f _ P O X A _ U W m _ t R
  have L := (D.skips hreg P O X A U W m t).1
  have g : j ≤ f d := le_of_not_gt fun h => Z _ L h (R.lower h.le H)
  have K := g.lt_of_ne fun e => D.skip_mover hreg P O X A U W m t (e ▸ ⟨_,M⟩)
  exact le_of_not_gt ((D.stuck.immediate hreg M).2 K)

theorem ShieldedWindow.step_last (A : EarlierRoots hreg q d a p c t δ b r u w v j)
    (M : Motion (o) k d j) (G : u < j) (V : j ≤ v) (S' : Step j)
    (J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ j) :
    ShieldedExit hreg q d a p c t δ b r u w v j k := by
  have L := D.stuck.immediate hreg M
  have U := V.trans D.inside
  have Z := D.free hreg ⟨_,M⟩ G V
  obtain ⟨s,Y⟩ := S'
  obtain ⟨l,B,T⟩ := A.cover hreg D Z V (Y.le_of_lt G) Y.lt
  have e := T.1.eq_or_lt.resolve_right fun r => Y.2 r B
  subst l
  have P := (T.2.1.enlarge Y.le).next Y le_rfl
  have Q := D.band.pre_guard hreg
    (D.band.pair_guard hreg D.first D.unique M (D.start hreg) G U
      ((D.reach hreg).lower G.le V))
    (D.start hreg) G.le U M.hi.le
  refine ⟨D,G.le,M,V,fun H => J _ H,(P.level D.motion.1 G.le).next L,
    ?_,?_,?_,le_rfl,.inl ⟨rfl,?_⟩⟩
  · intro z g h
    rcases (L.le_of_lt h).eq_or_lt with rfl|p
    · exact (P.enlarge L.le).pair L.le
    obtain ⟨_,b,T⟩ := A.cover hreg D Z V g p
    exact T.pair (b.le.trans L.le)
  · intro z _
    obtain ⟨F,W,I⟩ := Q
    exact ⟨F,W,fun _ H _ _ R m => I _ H _ _ R (m.trans (min_le_right _ _))⟩
  · intro z h g m
    rcases lt_or_ge z j with r|r
    · exact (A.stop hreg D Z V g r (L.lt.trans m).le (.inl (L.lt.trans m))).pass hreg
    exact D.past_step hreg M Z r
  intro z g h
  obtain ⟨_,b,T⟩ := A.cover hreg D Z V g h
  exact T.pair b.le

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.CoveredTo.pair
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StopsAt.pass
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.past_step
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.step_last
