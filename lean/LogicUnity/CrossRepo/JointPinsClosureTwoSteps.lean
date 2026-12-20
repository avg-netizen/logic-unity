import LogicUnity.CrossRepo.JointPinsClosureFirstOnly

/-!
# The pair of successor steps after the first limiting start

The unique motion out of the limiting start d uses both successors
d+1 and d+2. Above d+2 every proper pair with a finite source over
d is fixed. Every proper input beyond this pair, up to the common
reach, forces the image of d at or above d.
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


open JointPinsFiniteGapRigidity
variable {i : ℕ}

structure TwoSteps (q d p b t c : Ω) : Prop extends FirstLimit q d t c where
  one : d ⋖ p
  two : p ⋖ b
  far : ¬NearLayer d t

theorem TwoSteps.long (L : TwoSteps q d p b t S) : LongRigid (o) d :=
  L.limit.finite hreg L.far L.base.bound

theorem TwoSteps.band (L : TwoSteps q d p b t S) : FiniteLayer d b :=
  ((FiniteLayer.base d).next L.one).next L.two

theorem TwoSteps.bound (L : TwoSteps q d p b t S) : b < t :=
  NearLayer.apart (.inr (L.band hreg)) L.far

theorem TwoSteps.hold (L : TwoSteps q d p b t S) (e : E n x y)
    (k : y n < S) (s : b < y n)
    (j : i < n) (v : FiniteLayer d (x i)) : x i = y i := by
  obtain ⟨m,U⟩ := v
  refine (e.shape.le _ j.le).eq_or_lt.resolve_right ?_
  intro h
  have W := L.long hreg
  obtain ⟨w,N,_⟩ := finite_motion hreg e j h W.1 (W.2 _ ⟨m,U⟩) U
  have x' := L.base.proper _ _ _ e k _ j (L.limit.1.le.trans (iterSucc_le U))
    (NearLayer.apart (.inr ⟨m,U⟩) L.far).le
  have z := L.toFirstLimit.only hreg L.one N x'
  rw [z] at w
  exact w.2 L.two.lt s

theorem TwoSteps.above (L : TwoSteps q d p b t S) (e : E n x y)
    (k : y n < S) (j : i < n) (s : b < y i) (u : y i ≤ t) : b < x i := by
  have R := (L.high hreg).lower ((L.band hreg).le.trans s.le) u
  have a : d ≤ x i := by
    rcases (e.shape.le _ j.le).eq_or_lt with h|h
    · exact (L.band hreg).le.trans (s.le.trans_eq h.symm)
    exact incoming_floor hreg (L.rigid hreg) R
      (descend hreg e (JointPinsCoreHardWalls.reach_refl _) j (e.shape.right _ _ j le_rfl) h)
  exact lt_of_not_ge fun m => s.not_ge
    ((L.hold hreg e k (s.trans (e.shape.right _ _ j le_rfl)) j
      ((L.band hreg).lower a m)).ge.trans m)

theorem TwoSteps.mark (L : TwoSteps q d p b t S) (e : E n x y)
    (k : y n < S) (j : i < n) (s : b < y i) (u : y i ≤ t) :
    Marked (Response n x y E E) (y n) d d := by
  have v := (L.band hreg).le.trans (L.above hreg e k j s u).le
  have R := (L.high hreg).lower v ((e.shape.le _ j.le).trans u)
  have z := (botElem_le hreg _).trans_lt L.limit.1
  refine ((row_system hreg e j z R).dichotomy hreg (L.rigid hreg)).resolve_right ?_
  rintro ⟨_,N⟩
  exact (L.two.lt.trans s).ne (L.toFirstLimit.only hreg L.one N u).symm

theorem first_limit_in_gap (gap : S < C) :
    ∃ q d p b t, TwoSteps q d p b t S ∧ MinimalMixed t S ∧ ¬FixedBetween b t S := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q,t,M,K⟩ := least_mixed hreg gap
  obtain ⟨n,x,y,i,e,h,v,j,g,l,u⟩ := M.witness
  obtain ⟨d,L,Y⟩ := K.first_limit hreg M.1 e h v j g l u
  obtain ⟨r,_⟩ := K.lower hreg M.1 e h v j g l u
  have B := L.limit.no_finite hreg L.lt L.base.bound e j Y l r
    (h.trans_le (e.shape.le _ le_rfl))
  have D : ¬NearLayer d t := fun f => B (f.down (l.le.trans u))
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder d
  obtain ⟨b,s⟩ := exists_covBy_of_noMaxOrder p
  have W : TwoSteps q d p b t S := ⟨L,w,s,D⟩
  exact ⟨q,d,p,b,t,W,K,fun T => l.ne (T _ _ _ e h v i j
    (NearLayer.apart (.inr (W.band hreg)) B) (l.le.trans u))⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.first_limit_in_gap
