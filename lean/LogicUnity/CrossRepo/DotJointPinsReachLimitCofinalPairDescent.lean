import LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalPairTransport

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalPairDescent
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitImageSpectrum DotJointPinsReachLimitCofinalPairTransport
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a β c d q t δ w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
/-- The literal limit pair does not just repeat pointwise.
The entire pair, including its successor and the new proper
origin of a, can be moved together below a and above any
prescribed earlier point. -/
theorem interior_limit_pair_repeats_cofinally_below_source
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Y : y i ≤ t)
    (AW : a < w) (WY : w ≤ y i) (K : w ⋖ k) (KY : k < y n)
    (P : DirectPin a w k) (AB : a < β) (BC : β ⋖ c) (CW : c < w)
    (LimitPair : DirectPin a β c)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Origins : ∀ z < a, ∃ u, z < u ∧ PinnedFrom d u a)
    {A : Ω → Prop} (Img : UniformImage a w n x y A) :
    ∀ z < a, ∃ u b k, z < u ∧ u < b ∧ b ⋖ k ∧ k < a ∧
      PinnedFrom d u a ∧ DirectPin u b k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro z Z
  obtain ⟨u,ZU,Pu⟩ := Origins _ Z
  obtain ⟨G,GL',GT⟩ := Marks _ Pu
  obtain ⟨h,H⟩ := exists_covBy_of_noMaxOrder a
  let F := {d,u,a,β,c,w,k,y i} ∪ G
  have FL (z) (m : z ∈ F) : z < y n := by
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [M.choose_spec.1.trans (AW.trans (K.lt.trans KY)),Pu.lt.trans (AW.trans (K.lt.trans KY)),
      AW.trans (K.lt.trans KY),BC.lt.trans (CW.trans (K.lt.trans KY)),CW.trans (K.lt.trans KY),
      K.lt.trans KY,KY,e.shape.right _ _ s le_rfl,GL' _ m]
  obtain ⟨F',f,Resp,I,FA,_,Small⟩ := Img F FL
  have Pos : PosCopy (x n) (x 0) F' f := ⟨Resp.mono,Resp.fix,Resp.bound,Resp.keep⟩
  have dF : d ∈ F' := I (by simp [F])
  have aF : a ∈ F' := I (by simp [F])
  have wF : w ∈ F' := I (by simp [F])
  have kF : k ∈ F' := I (by simp [F])
  have bF : β ∈ F' := I (by simp [F])
  have cF : c ∈ F' := I (by simp [F])
  have Iu := GT _ _ Resp (fun _ m => I (by simp [F,m]))
  have Zf := (ZU.trans_le Iu).trans (Pos.mono _ (I (by simp [F])) _ aF Pu.lt)
  have Da := (Pu.low.trans_le Iu).trans (Pos.mono _ (I (by simp [F])) _ aF Pu.lt)
  have AFL := Small a (by simp [F]) AW
  have Full := P.map Pos aF wF kF
  have RA := Full.reach.lower AFL.le FA
  have Ma := (ChainActive.before hreg (.inr M) RA Da.le).resolve_left Da.ne'
  have yiF : y i ∈ F' := I (by simp [F])
  have FY := Resp.pin _ s.le yiF
  have FY' := (WY.eq_or_lt.elim (fun E => (congrArg f E).le)
    (fun E => (Pos.mono _ wF _ yiF E).le)).trans_eq FY
  have Pin : PinnedFrom d (f a) a := ⟨Da,AFL,h,Full.pull (R.lower FA (FY'.trans (e.shape.le _ s.le))) AFL H⟩
  have Next := LimitPair.map Pos aF bF cF
  have CF := Small c (by simp [F]) CW
  have AB' := Pos.mono _ aF _ bF AB
  have Move := Next.motion Da AB'
  have Md' : Marked (Response 2 (triple d (f a) (f c)) (triple d (f β) (f c)) E E) (f c) d d :=
    ⟨{d},by simpa using Da.trans (AB'.trans Move.hi),
      fun _ _ P I => (P.pin 0 (by decide) (I (Finset.mem_singleton_self _))).ge⟩
  rcases Rows _ AFL (no_step_of_reach RA AFL) Ma Move.2
    ((Pos.bound _ cF).trans_le (e.shape.le _ le_rfl) |>.trans V) (i:=1) (by decide)
    AB'.le ((Pos.mono _ bF _ cF BC.lt).le.trans (CF.le.trans (AW.le.trans (WY.trans Y))))
    Next.reach Md' with ⟨_,E⟩|Escape
  · exact (AB'.ne (E 1 (by decide) le_rfl)).elim
  exact ⟨f a,f β,f c,Zf,AB',Escape.step,CF,Pin,Next⟩

#print axioms interior_limit_pair_repeats_cofinally_below_source
end LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalPairDescent
