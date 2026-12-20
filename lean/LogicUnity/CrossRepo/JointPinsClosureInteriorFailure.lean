import LogicUnity.CrossRepo.JointPinsClosureCappedAdvance

/-!
# The first failure of the interior criterion still passes

The only anchored action left in the passage occurs exactly
two roofs below its threshold. Every activated roof is a level.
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

theorem ProperBand.first_limit_input (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorPassages P q d t δ)
    (N : ¬Passable P d t δ)
    (good : ∀ z, MotionFree a z → P a z) :
    ∃ b r z, LayerEnd a b ∧ b ≤ c ∧ b ⋖ r ∧ AnyMotion (o) d b ∧
      b < z ∧ z ≤ c ∧ AnyMotion (o) d z := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Y : ¬NearLayer a c :=
    fun V => B.infinite hreg U (V.resolve_left (B.step.le.trans B.low).not_gt)
  obtain ⟨b,v,L⟩ := layer_end Y
  obtain ⟨r,w⟩ := exists_covBy_of_noMaxOrder b
  have X : ∃ z, b < z ∧ z ≤ c ∧ AnyMotion (o) d z := by
    by_contra! X
    have T (z) (H : AnyMotion (o) d z) (l : z ≤ c) := le_of_not_gt fun g => X z g l H
    rcases B.bounded_last hreg U M L v T with ⟨z,r,D⟩|⟨_,H⟩
    · obtain rfl := D.eq_top hreg (finite_end_bound hreg U J).1
      exact N ⟨_,_,D.passage hreg J,.inr (good _ (D.layer_top hreg).free)⟩
    have D : TestedEndBand hreg q d a p c t δ b r :=
      ⟨B,U,⟨_,K⟩,M,L.lt,fun _ => L.all_tests w (B.limit_recurrent hreg U L v),
        w,v,H.trim w,T⟩
    obtain rfl := D.eq_top hreg (finite_end_bound hreg U J).1
    exact N ⟨_,_,D.passage hreg J,.inr (good _ (L.free w))⟩
  obtain ⟨z,h,k,y,V⟩ := X
  have A := (B.limit_liftable hreg U L v).terminal
    (Reach.lower B.top.1 (L.lt.trans h).le k) h.le
  have H := A.pull_motion hreg h.le V (B.first.lt.trans L.lt)
  exact ⟨b,r,z,L,v,w,H,h,k,y,V⟩

theorem ProperBand.capped_band (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorPassages P q d t δ)
    (N : ¬Passable P d t δ)
    (good : ∀ z, MotionFree a z → P a z)
    (greatest : ∀ b, LayerEnd a b → AnyMotion (o) d b → b ≤ c →
      ∃ u, b ≤ u ∧ u ≤ c ∧ AnyMotion (o) d u ∧
        ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ u) :
    ∃ b r u w, CappedBand hreg q d a p c t δ b r u w := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,r,z,L,v,w,H,h,k,y,V⟩ := B.first_limit_input hreg U M J K N good
  obtain ⟨u,_,l,⟨_,R⟩,T⟩ := greatest _ L H v
  obtain ⟨w',s⟩ := exists_covBy_of_noMaxOrder u
  obtain ⟨_,Q⟩ := H
  have p' := le_of_not_gt (w.2 (h.trans_le (T _ ⟨_,V⟩ k)))
  have t' := p'.lt_of_ne (fun e => Q.1.ne
    (U.quiet_at hreg R (l.trans B.high) _ _ _ (Q.trim w).2 e 1 (by decide) U.limit.1.le))
  exact ⟨_,_,_,_,B,U,K.forget,J,M,L,Q.trim w,t',l,s,R.trim s,T⟩

theorem ProperBand.interior_failure (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorPassages InteriorFree q d t δ)
    (N : ¬Passable InteriorFree d t δ) :
    ∃ b r u w y v x, CappedEnd hreg q d a p c t δ b r u w w ∧
      c = t ∧ Passage d a w t δ ∧ LevelActions a w ∧
      Motion a v x y ∧ y ⋖ v ∧ v ⋖ u ∧ PrefixLevel a v ∧ InteriorFree a v := by
  classical
  obtain ⟨b,r,u,w,D⟩ := B.capped_band hreg U M J K N
    (fun _ F _ _ _ M l => F _ _ _ M l.le)
    (fun _ L H v => B.interior_greatest_before hreg U K M L H v le_rfl)
  obtain ⟨s,Y,T⟩ := D.interior_cap hreg K
  have R := Y.total hreg
  have F : ¬InteriorFree a w := by
    intro H
    obtain ⟨v,A,V,G,Q,L⟩ := D.roof hreg
    have J := H.transport A
    have I := J.level_actions L
    have C' : CappedEnd hreg q d a p c t δ b r u w v :=
      ⟨D,A.le,V,G,Q,L,I.short,I.no_over hreg L⟩
    exact N ⟨_,_,(C'.total hreg).2,.inr J⟩
  unfold InteriorFree at F
  push Not at F
  obtain ⟨v,x,y,X,g,_⟩ := F
  have l := X.1.trans_le (D.step.le_of_lt (X.hi.trans g))
  obtain ⟨p',e,L,Q⟩ := B.prior_exception hreg U K M D.layer D.next ⟨_,D.motion⟩ D.low X l
  have Z := (L.next e).next D.step
  have T' : LevelActions a w := fun _ _ _ M l => T _ _ _ M (l.trans Y.low)
  have V := Y.low.trans Y.upper
  have C' : CappedEnd hreg q d a p c t δ b r u w w :=
    ⟨D,le_rfl,V,fun _ l => (D.step.le_of_lt l).trans D.low,
      fun z => ⟨le_antisymm D.low (D.step.le_of_lt z),rfl⟩,Z,T'.short,T'.no_over hreg Z⟩
  exact ⟨_,_,_,_,_,_,_,C',R.1,(C'.total hreg).2,T',X,p',e,L,Q⟩

theorem interior_failure_in_gap (gap : S < C) :
    ∃ q d a p t δ b r u w y v x, δ ≤ S ∧ PriorPassages InteriorFree q d t δ ∧
      CappedEnd hreg q d a p t t δ b r u w w ∧
      Passage d a w t δ ∧ LevelActions a w ∧
      Motion a v x y ∧ y ⋖ v ∧ v ⋖ u ∧ PrefixLevel a v ∧ InteriorFree a v := by
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := X.witness
  obtain ⟨d,U,_,K,N⟩ := V.minimal.first_unpassed hreg V.base InteriorFree e s v j g l u
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨b,r,u,w,y,v,x,D,rfl,R⟩ := B.interior_failure hreg U M J K N
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h,K,D,R⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.first_limit_input
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.capped_band
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.interior_failure
#print axioms LogicUnity.CrossRepo.JointPinsClosure.interior_failure_in_gap
