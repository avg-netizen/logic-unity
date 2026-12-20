import LogicUnity.CrossRepo.JointPinsClosureShieldedFar

/-!
# Propagation through the next level and all its finite successors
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
variable {u' w' edge : Ω}
variable (D : ShieldedExit hreg q d a p c t δ b r u w v u' w' edge)
include D

theorem ShieldedExit.tail_level (L : FiniteLayer v j) : PrefixLevel a j := by
  obtain ⟨n,N⟩ := L
  induction n generalizing j with
  | zero =>
    obtain rfl := iterSucc_zero.mp N
    exact D.level
  | succ n ih =>
    obtain ⟨_,s,h⟩ := N
    exact (ih s).next h

theorem ShieldedExit.tail_shield (z : v < t) (S' : FiniteLayer v j) (J : w' ≤ j)
    (h : j ≤ t) (wide : ∀ x < j, x ≤ c) : ShieldedLevel d a δ j := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l,H⟩ := exists_covBy_of_noMaxOrder v
  refine ⟨D.tail_level hreg S',?_⟩
  intro n x y i e k V s g b M
  have Q := S'.le.trans_lt k
  have W := J.trans_lt k
  rcases lt_or_ge (x i) u with p|p
  · exact D.low_touch hreg e V ((D.cut hreg).le.trans W.le) s g p M
  have T : FixThrough d n x y := by
    rcases lt_or_ge l (y n) with L|L
    · exact D.far_fixed hreg e V H.lt L (le_of_not_gt (H.2 z)) S' wide s p b
        (D.stuck.base.proper _ _ _ e V _ s (D.stuck.limit.1.le.trans g) (b.trans h)) M
    exact D.near_fixed hreg e V W (fun _ i => H.le_of_lt (i.trans_le L)) s p
  refine ⟨?_,T⟩
  rcases le_or_gt (x i) c with X|X
  · have Y := T.pin_level e s D.band.level X
    have P := D.band.guarded_promote hreg D.stuck (D.guard S').anchor (D.cut hreg).le
      e V W s ((D.start hreg).le.trans p)
      (.inl ⟨p.trans (e.shape.le _ s.le),le_min b X⟩) Y T
    refine (e.shape.le _ s.le).eq_or_lt.resolve_right ?_
    intro G
    have N := P.relative_motion e s ((D.start hreg).trans_le p) G
    rcases le_or_gt (x i) v with J|J
    · exact D.no_cross hreg z N J Q V
    exact G.not_ge ((D.tail_level hreg (S'.lower J.le b)).blocks (age_motion N) le_rfl)
  have R : c ⋖ j := ⟨X.trans_le b,fun _ h g => h.not_ge (wide _ g)⟩
  have p := le_antisymm b (le_of_not_gt (R.2 X))
  exact le_antisymm (e.shape.le _ s.le) ((T.pin_level e s (D.band.level.next R) b).trans_eq p.symm)

theorem ShieldedExit.shield (z : v < t) (k : w' ≤ v) : ShieldedLevel d a δ v :=
  D.tail_shield hreg z (FiniteLayer.base _) k z.le (fun _ x => x.le.trans D.inside)

theorem ShieldedExit.below (z : v < t) (k : w' ≤ v) : v < c := by
  refine D.inside.lt_of_ne ?_
  intro e
  have G := (D.start hreg).trans (D.up hreg)
  have S' := D.shield hreg z k
  exact G.asymm (D.band.first.upper _ ⟨D.first.1.trans G,z.le,e.symm ▸ D.band.level,
    fun M => ((D.last_lt hreg).trans_le k).not_ge (D.last M le_rfl),fun _ _ _ E k V _ i => S'.hold E k V i⟩)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.tail_level
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.tail_shield
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.shield
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.below
