import LogicUnity.CrossRepo.DotJointPinsReachLimitOriginStop

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitLocalOriginCap
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanFixed
open DotJointPinsReachLimitOriginStop DotJointPinsReachLimitOriginStopGeometry
open DotJointPinsReachLimitNonstepStopRepair
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d p q t δ j v c b r : Ω} {n i : ℕ} {x y : ℕ → Ω}

def LocalMarker (d r : Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∃ A : Finset Ω, (∀ a ∈ A, a < y n) ∧
    ∀ ⦃G f⦄, Response n x y E E G f → PosCopy (x n) d G f → A ⊆ G → r ≤ f r

theorem ordinary_mark_implies_local
    (H : Marked (Response n x y E E) (y n) r r) : LocalMarker d r n x y := by
  obtain ⟨A,L,T⟩ := H
  exact ⟨A,L,fun {_ _} R _ => T _ _ R⟩

theorem stops_at_every_earlier_output (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (P : p ≤ v) (V : v < j) (C : j ≤ c) (N : j < c ∨ ¬Step j) :
    ChainStop d p v c := by
  classical
  by_contra Fail
  obtain ⟨v,⟨pv,V,Fail⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {v | p ≤ v ∧ v < j ∧ ¬ChainStop d p v c} ⟨v,P,V,Fail⟩
  have pv' := pv.lt_of_ne fun e => Fail (e ▸ ChainStop.base d p c)
  have Stops (a) (L : a < v) (H : p ≤ a) : ChainStop d p a c :=
    of_not_not fun F => Min _ ⟨H,L.trans V,F⟩ L
  obtain ⟨L,_,_,Room⟩ := A.room pv' V
  obtain ⟨l,T⟩ := bounded_reach_top (Room v pv' le_rfl)
  exact no_first_failed_stop_of_nonstep_rows hreg U A D pv' V B C N Earlier Rows Fail Stops T

theorem compatible_control_mark
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (PJ : p < j) (G : Compatible d r p) (Act : AnyMotion (o) d r)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach p (y i)) (Y : y i ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mark : SourceMark d p n x y) :
    Marked (Response n x y E E) (y n) r r := by
  rcases G.le.eq_or_lt with rfl|L
  · exact Mark.here
  exact control_marked hreg G (Rows _ (L.trans PJ) (no_step_of_reach G.reach L) Act)
    e V s Y R Md Mark

theorem local_origin_cap (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (BP : b ≤ p) (Pr : p ≤ r) (Rx : r ≤ x i) (Xj : x i < j) (Pin : PinnedFrom d b r)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach p (y i)) (Y : y i ≤ t)
    (C : j ≤ y n) (N : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mark : SourceMark d p n x y) :
    ∃ A : Finset Ω, (∀ z ∈ A, z < y n) ∧
      ∀ ⦃G f⦄, Response n x y E E G f → PosCopy (x n) d G f → A ⊆ G →
        f r < r → f d ≤ p ∧ f b ≤ p := by
  classical
  have dr := Pin.low.trans Pin.lt
  have Yhigh := e.shape.right _ _ s le_rfl
  have Ρ := Pr.trans (Rx.trans (e.shape.le _ s.le))
  obtain ⟨A',AL,AT⟩ := origin_stops_from_nonstep_rows hreg U A D B C N Earlier Rows Pr
    (Rx.trans_lt Xj) BP Pin
  obtain ⟨S,SL,ST⟩ := stops_at_every_earlier_output hreg U A D B Earlier Rows
    (Pr.trans Rx) Xj C N
  let Cont := A'.filter (fun z => Compatible d z p ∧ AnyMotion (o) d z)
  have TM (z) (m : z ∈ Cont) : Marked (Response n x y E E) (y n) z z :=
    compatible_control_mark hreg Rows A.lt ((Finset.mem_filter.mp m).2.1)
      ((Finset.mem_filter.mp m).2.2) e V s R Y Md Mark
  obtain ⟨J,JL,JT⟩ := simultaneous_mark_support Cont TM
  obtain ⟨D₀,DL,DT⟩ := Md
  obtain ⟨P₀,PL,PT⟩ := Mark.here
  let G₀ := {d,b,r,y i} ∪ (A' ∪ (J ∪ (S ∪ (D₀ ∪ P₀))))
  refine ⟨G₀,?_,?_⟩
  · intro z m
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m|m|m|m|m
    exacts [dr.trans ((Rx.trans (e.shape.le _ s.le)).trans_lt Yhigh),
      (Pin.lt.trans_le (Rx.trans (e.shape.le _ s.le))).trans Yhigh,(Rx.trans (e.shape.le _ s.le)).trans_lt Yhigh,Yhigh,AL _ m,JL _ m,SL _ m,DL _ m,PL _ m]
  intro G f Resp Pos Sub Small
  have dG : d ∈ G := Sub (by simp [G₀])
  have bG : b ∈ G := Sub (by simp [G₀])
  have yG : y i ∈ G := Sub (by simp [G₀])
  have FY := Resp.pin _ s.le yG
  have dY := dr.le.trans (Rx.trans (e.shape.le _ s.le))
  have FD : Reach (f d) (x i) := FY ▸ Pos.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower dY Y) (fun _ _ => ⟨dG,yG⟩)
  have Dp := ST (fun _ m => Sub (by simp [G₀,m])) Pos FD
  have RB := reach_trans (Pin.reach.lower BP Pr) R
  have RB' : Reach (f b) (x i) := FY ▸ Pos.keep _ _ _ RB (fun _ _ => ⟨bG,yG⟩)
  have rB : f b ≤ r := ((Pos.mono _ bG _ (Sub (by simp [G₀])) Pin.lt).trans Small).le
  exact ⟨Dp,AT ⟨fun _ m => Sub (by simp [G₀,m]),Pos,
    DT _ _ Resp (fun _ m => Sub (by simp [G₀,m])),Dp,
    PT _ _ Resp (fun _ m => Sub (by simp [G₀,m])),
    fun z m C A => JT _ _ Resp (fun _ m => Sub (by simp [G₀,m])) z
      (Finset.mem_filter.mpr ⟨m,C,A⟩)⟩ (RB'.lower rB Rx)⟩

#print axioms ordinary_mark_implies_local
#print axioms stops_at_every_earlier_output
#print axioms compatible_control_mark
#print axioms local_origin_cap
end LogicUnity.CrossRepo.DotJointPinsReachLimitLocalOriginCap
