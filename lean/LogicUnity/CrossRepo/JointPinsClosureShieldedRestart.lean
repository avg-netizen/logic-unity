import LogicUnity.CrossRepo.JointPinsClosureShieldedLocal

/-!
# A local restart without restrictions on the lengths of motions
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

theorem ShieldedExit.local_d (e : E n x y) (V : y n < δ)
    (h : w' < y n) (W : ∀ z < y n, z ≤ v) (s : i < n) (X : d ≤ x i) :
    FixThrough d n x y := by
  rcases lt_or_ge (x i) u with z|z
  · exact (D.touch hreg e V h W s X (z.le.trans (D.cut hreg).le)).2
  exact D.near_fixed hreg e V h W s z

theorem ShieldedExit.quiet (B : l ≤ δ) (L : ∀ z < l, ∀ h < z, h ≤ v) :
    FixedBetween u w' l := by
  intro n x y e h k i s z m
  exact (D.touch hreg e (k.trans_le B) (h.trans_le (e.shape.le _ le_rfl))
    (L _ k) s (D.motion.1.trans z).le m).1

theorem ShieldedExit.out (g : w' < v) (B : l ≤ δ) (L : ∀ z < l, ∀ h < z, h ≤ v) :
    ∃ A, Exterior u v l A := by
  classical
  obtain ⟨A,J⟩ := D.stuck.base.out
  let Z := insert a (insert d (insert q A))
  have e' := D.motion.1
  have k := D.stuck.limit.1.trans e'
  refine ⟨Z,?_,?_⟩
  · intro z m
    simp only [Z,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|m
    exacts [(D.start hreg).le,e'.le,k.le,(J.1 _ m).trans k.le]
  intro n x y e V X Y W
  have t' := V.trans_le B
  rcases lt_or_ge t (y n) with s|s
  · obtain ⟨n',f,T⟩ := J.2 _ _ _ e t' (k.trans X) (Y.trans (D.upper hreg)) s
    refine ⟨n',fun _ j => (f _ j).trans k,?_⟩
    intro F u' f Z' m H _ _ j
    have Q := Z' (by simp [Z] : q ∈ Z)
    exact T _ _ _ (fun _ z => Z' (by simp [Z,z])) m
      ⟨H.mono,fun _ p h => H.fix _ p (h.trans k),H.bound,H.keep⟩ Q (H.fix _ Q k) j
  have h := g.trans W
  have a' := (D.start hreg).trans (X.trans_le Y)
  rcases D.inside.eq_or_lt with p'|p'
  · have R := (D.stuck.limit.reach hreg D.stuck.lt.le).2.lower
      ((e'.trans X).le.trans (Y.trans W.le)) s
    refine outside_lower e (by simp [Z] : d ∈ Z) e' X Y W R
      (show PrefixLevel d v from p'.symm ▸ D.band.level) ?_
    intro i j z
    have U := L _ V _ (e.shape.right _ _ j le_rfl)
    have X' := D.stuck.limit.floor e t' j z (U.trans (D.upper hreg))
    exact D.local_d hreg e t' h (L _ V) j X'
  have H := le_of_not_gt fun z => p'.not_ge (L _ V _ z)
  refine outside_lower e (by simp [Z] : a ∈ Z) (D.start hreg) X Y W
    (Reach.lower D.band.top.1 (a'.trans W).le H) D.level ?_
  intro i j z
  have U := L _ V _ (e.shape.right _ _ j le_rfl)
  have X' := D.stuck.limit.floor e t' j (D.first.1.le.trans z) (U.trans (D.upper hreg))
  have Z' : a ≤ x i := le_of_not_gt fun f => f.not_ge (z.trans_eq
    (D.touch hreg e t' h (L _ V) j X' ((f.trans (D.start hreg)).le.trans (D.cut hreg).le)).1.symm)
  have J : v ⋖ y n := ⟨W,fun _ m r => m.not_ge (L _ V _ r)⟩
  have G := D.guard ((FiniteLayer.base _).next J)
  exact D.band.guarded_promote hreg D.stuck G.anchor (D.cut hreg).le
    e t' h j Z' (.inr (le_min le_rfl H)) (U.trans D.inside)
    (D.local_d hreg e t' h (L _ V) j X')

theorem ShieldedExit.restart (g : w' < v) (k : v < l) (B : l ≤ δ)
    (L : ∀ z < l, ∀ h < z, h ≤ v) : RestartRegion u w' v l :=
  ⟨(D.cut hreg).trans g,(D.cut hreg).le,g,D.gate,
    D.quiet hreg B L,k,D.top hreg ((D.wide hreg).trans_lt g),
    fun _ _ _ e V _ j _ _ => L _ V _ (e.shape.right _ _ j le_rfl),
    fun _ _ _ e V _ j h _ y => D.fixed hreg e (V.trans_le B) y (L _ V) j h,
    D.out hreg g B L⟩

theorem ShieldedExit.local_restart (g : w' < v) (H : v ⋖ k) (J : k ⋖ l) :
    RestartRegion u w' v l :=
  D.restart hreg g (H.lt.trans J.lt) (le_of_not_gt (J.2 (D.stuck.room (D.upper hreg) H)))
    (fun _ h _ j => H.le_of_lt (j.trans_le (J.le_of_lt h)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.local_d
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.quiet
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.out
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.restart
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.local_restart
