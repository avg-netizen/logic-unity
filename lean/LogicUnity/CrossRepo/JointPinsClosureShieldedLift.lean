import LogicUnity.CrossRepo.JointPinsClosureShieldedPropagation

/-!
# Lifting over an arbitrary limit with cofinal fixed levels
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

theorem ShieldsBelow.clear (S' : ShieldsBelow hreg d a δ j) (l : k < j) (A : Age a k j) :
    False := by
  obtain ⟨_,h,_,u,L,_⟩ := S' _ l
  exact u.not_ge (L.level.blocks A h)

theorem ProperBand.shielded_lift (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (J : UniqueInputs hreg d a c)
    (M' : Motion (o) p d a) (N : Motion (o) r d b) (L' : LayerEnd a b)
    (K : r < j) (k : j ≤ c)
    (Z : ∀ z < j, ∃ x, z < x ∧ x < j) (S' : ShieldsBelow hreg d a δ j) :
    LiftableRoof a j := by
  have X := L'.lt.trans (N.hi.trans K)
  have t' := k.trans B.high
  have b' := t'.trans_lt U.base.bound
  refine ⟨X,?_,fun _ h v R => S'.clear hreg v (R.param h)⟩
  intro n x y e Y i s g
  have V := Y.trans_lt b'
  have L (i) (s : i < n) := (e.shape.right _ _ s le_rfl).trans_eq Y
  have F (i) (s : i < n) (g : d ≤ y i) :=
    U.limit.floor e V s g ((L _ s).le.trans t')
  have W := M'.1.le.trans g
  have A := row_system hreg e s M'.lo ((U.limit.reach hreg U.lt.le).2.lower
    (F _ s W) ((e.shape.le _ s.le).trans ((L _ s).le.trans t')))
  obtain ⟨_,l',p'⟩ := Z _ (L _ s)
  have M := A.interior hreg (U.limit.rigid hreg U.lt U.base.bound) l' (p'.trans_eq Y.symm)
  have R (i) (h : i < n) (m : d ≤ y i) : x i = y i ∧ FixThrough d n x y := by
    obtain ⟨_,q,_,z,T,_⟩ := S' _ ((e.shape.le _ h.le).trans_lt (L _ h))
    exact T.hold e (z.trans_eq Y.symm) V h (F _ h m) q M
  intro h m
  rcases m.eq_or_lt with rfl|m
  · refine (e.shape.le _ le_rfl).eq_or_lt.resolve_right ?_
    intro P
    obtain ⟨y',Q⟩ := R _ s W
    have w := g.trans_eq y'.symm
    obtain ⟨_,l,_,z,_,U'⟩ := S' _ ((e.shape.le _ s.le).trans_lt (L _ s))
    have H := B.promote_unique hreg U J M' N L' e V (Y.le.trans k) s w l (z.trans_eq Y.symm)
      U' M Q
    have E := H.age e (w.trans_lt (e.shape.left _ _ s le_rfl))
    exact S'.clear hreg (P.trans_eq Y) (Y ▸ E)
  rcases lt_or_ge (y h) d with b'|b'
  · have j' : h < i := by
      by_contra! u
      rcases u.eq_or_lt with rfl|u
      exacts [b'.not_ge W,b'.not_ge (W.trans (e.shape.right _ _ u m.le).le)]
    exact U.limit.prior e V s W ((L _ s).le.trans t') j' b'
  exact (R _ m b').1

theorem ProperBand.shielded_sup (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : UniqueInputs hreg d a c)
    (J : LeastObstructionBound δ) (M : Motion (o) p d a)
    (L : LayerEnd a b) (N : Motion (o) r d b) (h : r < j) (k : j ≤ c)
    (Z : ∀ z < j, ∃ x, z < x ∧ x < j ∧ AnyMotion (o) d x)
    (S' : ShieldsBelow hreg d a δ j) :
    ∃ w, ShieldedInput hreg q d a p c t δ b r j w := by
  have E (z) (g : z < j) : ∃ x, z < x ∧ x < j := by
    obtain ⟨_,s,y,_⟩ := Z _ g
    exact ⟨_,s,y⟩
  have V := B.shielded_lift hreg U K M N L h k E S'
  obtain ⟨w,T⟩ := V.flat.motion hreg (Reach.lower B.top.1 V.lt.le k) M.lo M.1.le V.lt Z
  refine ⟨w,B,U,K,J,M,L,N,(N.hi.trans h).le,k,U.immediate hreg T,T,?_,S'⟩
  rintro ⟨z,Y⟩
  obtain ⟨_,l,g⟩ := E _ Y.lt
  exact Y.2 l g

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldsBelow.clear
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.shielded_lift
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.shielded_sup
