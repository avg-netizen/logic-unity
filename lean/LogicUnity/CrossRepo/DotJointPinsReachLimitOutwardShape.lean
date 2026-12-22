import LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepFrontier
import LogicUnity.CrossRepo.DotJointPinsReachLimitOutgoingHorizon

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitOutwardShape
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
/-- If the safe successor escapes outward, a failing response at the
input must move the first marked point and its successor as a pair.
The first marked point is a genuine pin and cannot be sent to the
inactive successor. -/
theorem outward_successor_is_paired
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (K : a ⋖ k) (KT : k ≤ t)
    (e : E n x y) (s : i < n) (X : x i = k) (Y : y i ≤ t)
    (AW : a < w) (WI : w ≤ y i) (W : w ⋖ u) (UR : u < y n)
    (Pin : DirectPin a w u)
    (Md : Marked (Response n x y E E) (y n) d d)
    (MW : Marked (Response n x y E E) (y n) a w)
    (N : ¬Marked (Response n x y E E) (y n) a a) :
    w ⋖ y i := by
  classical
  let Extra (z : Ω) := {d,a,w,u,y i} ∪ ({z} : Finset Ω)
  have E (z) (Z : z < y n) :
      ∃ F f, Response n x y E E F f ∧ Extra z ⊆ F ∧ f w = a ∧ f (y i) = k := by
    obtain ⟨D,DL,DT⟩ := Md
    obtain ⟨T,TL,TT⟩ := MW
    let B := Extra z ∪ (D ∪ T)
    have BL (b) (m : b ∈ B) : b < y n := by
      rcases Finset.mem_union.mp m with m|m
      · rcases Finset.mem_union.mp m with m|m
        · simp only [Finset.mem_insert,Finset.mem_singleton] at m
          rcases m with rfl|rfl|rfl|rfl|rfl
          exacts [M.choose_spec.1.trans (AW.trans (W.lt.trans UR)),AW.trans (W.lt.trans UR),
            W.lt.trans UR,UR,e.shape.right _ _ s le_rfl]
        exact (Finset.mem_singleton.mp m).trans_lt Z
      exact (Finset.mem_union.mp m).elim (DL _) (TL _)
    have N' := N
    unfold Marked at N'
    push Not at N'
    obtain ⟨F,f,B',I,Bad⟩ := N' B BL
    have Sub : Extra z ⊆ F := Finset.subset_union_left.trans I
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
    exact ⟨F,f,B',Sub,FWA,FY⟩
  have WY : w < y i := WI.lt_of_ne (by
    intro E'
    obtain ⟨F,f,_,_,Fw,Fy⟩ := E w (W.lt.trans UR)
    exact K.lt.ne (Fw.symm.trans ((congrArg f E').trans Fy)))
  refine ⟨WY,?_⟩
  intro z wz zy
  obtain ⟨F,f,P,I,Fw,Fy⟩ := E z (zy.trans (e.shape.right _ _ s le_rfl))
  have left := (P.mono _ (I (by simp [Extra])) _ (I (by simp [Extra])) wz)
  have right := (P.mono _ (I (by simp [Extra])) _ (I (by simp [Extra])) zy)
  exact K.2 (Fw.symm.trans_lt left) (right.trans_eq Fy)

include hreg in
theorem outward_input_has_genuine_pin
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Cof : ∀ b < a, ∃ z, b < z ∧ PinnedFrom d z a)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (Rows : ∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (B : y i ≤ t)
    (X : x i = a) (A : a < y i)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ b, PinnedFrom d b a → Marked (Response n x y E E) (y n) b b) :
    ∀ k, (y i) ⋖ k → DirectPin a (y i) k := by
  classical
  intro k K
  have Wm : Marked (Response n x y E E) (y n) a (y i) :=
    ⟨{y i},by simpa using e.shape.right _ _ s le_rfl,
      fun _ _ P I => (P.pin _ s.le (I (Finset.mem_singleton_self _)) |>.trans X).ge⟩
  have N (z) (az : a ≤ z) (Z : z < y i) : ¬Marked (Response n x y E E) (y n) a z := by
    rintro ⟨F,L,T⟩
    let G := {z,y i} ∪ F
    obtain ⟨f,P⟩ := e.respond G (by
      intro p m
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl)|m
      exacts [Z.trans (e.shape.right _ _ s le_rfl),e.shape.right _ _ s le_rfl,L _ m])
    have Z' := T _ _ P Finset.subset_union_right
    exact ((Z'.trans_lt (P.mono _ (by simp [G]) _ (by simp [G]) Z)).trans_eq
      ((P.pin _ s.le (by simp [G])).trans X)).false
  exact cofinal_origins_outgoing_at_first_mark_nonstep hreg M Cof Q U Earlier Rows e V s R B A le_rfl K Md Marks Wm N

#print axioms outward_successor_is_paired
#print axioms outward_input_has_genuine_pin
end LogicUnity.CrossRepo.DotJointPinsReachLimitOutwardShape
