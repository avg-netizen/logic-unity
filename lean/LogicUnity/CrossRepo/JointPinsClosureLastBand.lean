import LogicUnity.CrossRepo.JointPinsClosureCoverMotion

/-!
# A greatest descent without any cofinality hypothesis

At the first failure to pass with an internally motion-free
threshold, all the moving inputs in the proper band have a
greatest member. Before this member there is no anchored motion
at any roof, and no lower relative age reaches it.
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


variable {u w : Ω}

structure LastBand (q d a p c t δ b r u w : Ω) : Prop where
  band : ProperBand (o) d a p c t δ
  stuck : QuietObstruction q d t δ
  prior : PriorPassages MotionFree q d t δ
  fails : ¬Passable MotionFree d t δ
  least : LeastObstructionBound δ
  first : Motion (o) p d a
  layer : LayerEnd a b
  next : Motion (o) r d b
  past : r < u
  low : u ≤ c
  step : u ⋖ w
  motion : Motion (o) w d u
  last : ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ u

theorem LastBand.free (D : LastBand hreg q d a p c t δ b r u w) : MotionFree a w :=
  D.band.before_free hreg D.stuck D.prior D.first D.layer D.next
    ⟨_,D.motion⟩ D.low D.step

theorem LastBand.clear (D : LastBand hreg q d a p c t δ b r u w) {z : Ω}
    (l : z < u) : ¬Age a z u :=
  D.band.no_age_prior hreg D.stuck D.prior D.first D.layer D.next
    ⟨_,D.motion⟩ D.low l

theorem ProperBand.last_band (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorPassages MotionFree q d t δ)
    (N : ¬Passable MotionFree d t δ) :
    ∃ b r u w, LastBand hreg q d a p c t δ b r u w := by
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
      exact N ⟨_,_,D.passage hreg J,.inr (D.layer_top hreg).free⟩
    have D : TestedEndBand hreg q d a p c t δ b r :=
      ⟨B,U,⟨_,K⟩,M,L.lt,fun _ => L.all_tests w (B.limit_recurrent hreg U L v),
        w,v,H.trim w,T⟩
    obtain rfl := D.eq_top hreg (finite_end_bound hreg U J).1
    exact N ⟨_,_,D.passage hreg J,.inr (L.free w)⟩
  obtain ⟨z,h,k,y,V⟩ := X
  have A := (B.limit_liftable hreg U L v).terminal
    (Reach.lower B.top.1 (L.lt.trans h).le k) h.le
  have H := A.pull_motion hreg h.le V (B.first.lt.trans L.lt)
  obtain ⟨u,_,l,⟨_,R⟩,T⟩ := B.greatest_motion hreg U K M L H v
  obtain ⟨w',s⟩ := exists_covBy_of_noMaxOrder u
  obtain ⟨_,Q⟩ := H
  have p' := le_of_not_gt (w.2 (h.trans_le (T _ ⟨_,V⟩ k)))
  have t' := p'.lt_of_ne (fun e => Q.1.ne
    (U.quiet_at hreg R (l.trans B.high) _ _ _ (Q.trim w).2 e 1 (by decide) U.limit.1.le))
  exact ⟨_,_,_,_,B,U,K,N,J,M,L,Q.trim w,t',l,s,R.trim s,T⟩

theorem last_band_in_gap (gap : S < C) :
    ∃ q d a p c t δ b r u w, δ ≤ S ∧ LastBand hreg q d a p c t δ b r u w := by
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := X.witness
  obtain ⟨d,U,_,K,N⟩ := V.minimal.first_unpassed hreg V.base MotionFree e s v j g l u
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨b,r,u,w,D⟩ := B.last_band hreg U M J K N
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,h,D⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LastBand.free
#print axioms LogicUnity.CrossRepo.JointPinsClosure.LastBand.clear
#print axioms LogicUnity.CrossRepo.JointPinsClosure.last_band_in_gap
