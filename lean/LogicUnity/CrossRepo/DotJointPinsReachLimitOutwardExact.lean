import LogicUnity.CrossRepo.DotJointPinsReachLimitOutwardShape

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitOutwardExact
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAllOriginFloor DotJointPinsReachLimitNonstepFrontier
open DotJointPinsReachLimitNonstepCofinal DotJointPinsReachLimitCofinalDirect DotJointPinsReachLimitMark
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ a k w u : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
/-- Exact paired images can be forced for an arbitrarily prescribed
finite test, not just for one point between the two outputs. -/
theorem outward_successor_response
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (K : a ⋖ k) (KT : k ≤ t)
    (e : E n x y) (s : i < n) (X : x i = k) (Y : y i ≤ t)
    (AW : a < w) (WI : w ≤ y i) (W : w ⋖ u) (UR : u < y n)
    (Pin : DirectPin a w u)
    (Md : Marked (Response n x y E E) (y n) d d)
    (MW : Marked (Response n x y E E) (y n) a w)
    (N : ¬Marked (Response n x y E E) (y n) a a)
    (G : Finset Ω) (LowG : ∀ z ∈ G, z < y n) :
    ∃ F f, Response n x y E E F f ∧ G ⊆ F ∧ f w = a ∧ f (y i) = k := by
  classical
  let Extra := ({d,a,w,u,y i} : Finset Ω) ∪ G
  obtain ⟨D,DL,DT⟩ := Md
  obtain ⟨T,TL,TT⟩ := MW
  let B := Extra ∪ (D ∪ T)
  have BL (b) (m : b ∈ B) : b < y n := by
    rcases Finset.mem_union.mp m with m|m
    · rcases Finset.mem_union.mp m with m|m
      · simp only [Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with rfl|rfl|rfl|rfl|rfl
        exacts [M.choose_spec.1.trans (AW.trans (W.lt.trans UR)),AW.trans (W.lt.trans UR),
          W.lt.trans UR,UR,e.shape.right _ _ s le_rfl]
      exact LowG _ m
    exact (Finset.mem_union.mp m).elim (DL _) (TL _)
  have N' := N
  unfold Marked at N'
  push Not at N'
  obtain ⟨F,f,B',I,Bad⟩ := N' B BL
  have Sub : Extra ⊆ F := Finset.subset_union_left.trans I
  have fD := DT _ _ B' (fun _ m => I (by simp [B,m]))
  have fW := TT _ _ B' (fun _ m => I (by simp [B,m]))
  have Pos : PosCopy (x n) (x 0) F f := ⟨B'.mono,B'.fix,B'.bound,B'.keep⟩
  have aF : a ∈ F := Sub (by simp [Extra])
  have dF : d ∈ F := Sub (by simp [Extra])
  have wF : w ∈ F := Sub (by simp [Extra])
  have iF : y i ∈ F := Sub (by simp [Extra])
  have FY := (B'.pin _ s.le iF).trans X
  have FWk : f w ≤ k := (WI.eq_or_lt.elim (fun e => (congrArg f e).le)
    (fun e => (Pos.mono _ wF _ iF e).le)).trans_eq FY
  have Map := Pin.map Pos aF wF (Sub (by simp [Extra]))
  have FA := fD.trans_lt (Pos.mono _ dF _ aF M.choose_spec.1)
  have Ra := Map.reach.lower Bad.le fW
  have Ma := (ChainActive.before hreg (.inr M) Ra FA.le).resolve_left FA.ne'
  have Move := Map.active hreg Ma (Pos.mono _ aF _ wF AW)
  have Safe := QuietObstruction.safe_succ hreg U M K KT
  have FWA := fW.antisymm' (K.le_of_lt (FWk.lt_of_ne fun e => Safe (e ▸ Move)))
  exact ⟨F,f,B',Finset.subset_union_right.trans Sub,FWA,FY⟩


include hreg in
/-- A successor escape already supplies a long bottom-anchored
motion of the primary input at exactly the same roof. -/
theorem successor_escape_supplies_primary_motion
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (K : a ⋖ k) (KT : k ≤ t)
    (e : E n x y) (s : i < n) (X : x i = k) (Y : y i ≤ t)
    (AW : a < w) (WI : w ≤ y i) (W : w ⋖ u) (UR : u < y n)
    (Pin : DirectPin a w u)
    (Md : Marked (Response n x y E E) (y n) d d)
    (MW : Marked (Response n x y E E) (y n) a w)
    (N : ¬Marked (Response n x y E E) (y n) a a)
    (BO : o < a) : Motion (o) (y n) a w := by
  classical
  have AR : a < y n := AW.trans (W.lt.trans UR)
  have WR : w < y n := W.lt.trans UR
  have Ny : 0 < n := Nat.zero_lt_of_lt s
  refine ⟨AW,unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro i j h r
    have I : i ≤ 2 := h.le.trans r
    interval_cases i <;> interval_cases j
    exacts [BO,BO.trans AR,AR]
  · intro i j h r
    have I : i ≤ 2 := h.le.trans r
    interval_cases i <;> interval_cases j
    exacts [BO.trans AW,BO.trans AR,WR]
  · intro j h
    interval_cases j
    exacts [le_rfl,AW.le,le_rfl]
  intro F FL
  let G := ({o,y 0} : Finset Ω) ∪ F
  have LowG (z) (m : z ∈ G) : z < y n := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m
    exacts [BO.trans AR,e.shape.right _ _ Ny le_rfl,FL _ m]
  obtain ⟨B,f,P,H,FW,_⟩ := outward_successor_response hreg U M K KT e s X Y
    AW WI W UR Pin Md MW N G LowG
  have S : F ⊆ B := Finset.subset_union_right.trans H
  have Fo : f o = o := by
    rcases (botElem_le hreg (x 0)).eq_or_lt with EO|EO
    · have a := P.pin 0 (Nat.zero_le _) (H (by simp [G]))
      have Z : y 0 = o := (botElem_le hreg _).eq_or_lt.elim Eq.symm (fun Z =>
        ((botElem_le hreg (f o)).trans_lt
          (P.mono _ (H (by simp [G])) _ (H (by simp [G])) Z)).ne (a.trans EO.symm).symm |>.elim)
      exact (congrArg f Z).symm.trans (a.trans EO.symm)
    exact P.fix _ (H (by simp [G])) EO
  refine ⟨f,fun _ m _ b => P.mono _ (S m) _ (S b),?_,?_,
    fun z m => (P.bound z (S m)).trans_le (e.shape.le _ le_rfl),?_⟩
  · exact fun z _ H => ((botElem_le hreg z).not_gt H).elim
  · intro j r m
    interval_cases j
    · exact Fo
    · exact FW
    exact (lt_irrefl _ (FL _ m)).elim
  · intro n x y E On
    exact P.keep _ _ _ E (fun j b => ⟨S (On _ b).1,S (On _ b).2⟩)

#print axioms outward_successor_response
#print axioms successor_escape_supplies_primary_motion
end LogicUnity.CrossRepo.DotJointPinsReachLimitOutwardExact
