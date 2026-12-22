import LogicUnity.CrossRepo.DotJointPinsReachLimitSuccessorClip
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyInteriorExact
import LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorExact

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlySuccessorClip
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitInteriorExact DotJointPinsReachLimitOutgoingHorizon
open DotJointPinsReachLimitSuccessorClip
open DotJointPinsReachLimitRowsOnlyInteriorExact
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a c d q t δ l w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
/-- Even an exactly terminal horizon can be clipped at its
successor. Normalization is only needed below that successor;
the earlier image of the new roof is taken by an unmodified
response, whose lower anchor still marks d. -/
theorem no_exact_interior_below_horizon_successor_from_rows
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Yt : y i ≤ t)
    (AW : a < w) (K : w ⋖ k) (P : DirectPin a w k) (KL : k ≤ l)
    (C : l ⋖ c) (CY : c < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w) :
    ¬ExactDrop a w n x y := by
  classical
  intro Exact
  have da := M.choose_spec.1
  have WL := K.lt.trans_le KL
  have W := WL.trans C.lt
  have Lower (F : Finset Ω) (LF : ∀ z ∈ F, z ≤ l) :=
    normalized_lowering_at_exact_interior_from_rows hreg U M Q Top Lt Rows e V s R Yt
      AW.le WL.le (C.lt.trans CY) Md Marks Wm Exact F LF
  have Move : Motion d c a w := by
    refine ⟨AW,unfold_E.mpr ⟨trip_shape da AW.le W,?_⟩⟩
    intro F LF
    let G := insert l F
    have S : F ⊆ G := Finset.subset_insert _ _
    have lg : l ∈ G := Finset.mem_insert_self _ _
    obtain ⟨f,P,Fd,_,Fw,Fl⟩ := Lower G (by
      intro z m
      exact (Finset.mem_insert.mp m).elim Eq.le (fun H => C.le_of_lt (LF _ H)))
    refine ⟨f,fun _ m _ p => P.mono _ (S m) _ (S p),fun _ m => P.fix _ (S m),?_,?_,?_⟩
    · intro j s m
      interval_cases j
      exacts [Fd,Fw,(lt_irrefl _ (LF _ m)).elim]
    · intro z m
      rcases (C.le_of_lt (LF _ m)).eq_or_lt with E|E
      · exact ((congrArg f E).trans Fl).trans_lt C.lt
      exact ((P.mono _ (S m) _ lg E).trans_eq Fl).trans C.lt
    intro n x y E On
    exact P.keep _ _ _ E (fun j m => ⟨S (On _ m).1,S (On _ m).2⟩)
  obtain ⟨A,AL,AT⟩ := Md
  let F := ({d,a,w,k,c} : Finset Ω) ∪ A
  have LF (z) (m : z ∈ F) : z < y n := by
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [(da.trans (AW.trans W)).trans CY,(AW.trans W).trans CY,W.trans CY,
      (KL.trans_lt C.lt).trans CY,CY,AL _ m]
  obtain ⟨G,f,Resp,I,Fa,Fw⟩ := Exact F LF
  have dG : d ∈ G := I (by simp [F])
  have aG : a ∈ G := I (by simp [F])
  have wG : w ∈ G := I (by simp [F])
  have kG : k ∈ G := I (by simp [F])
  have cG : c ∈ G := I (by simp [F])
  have Pos : PosCopy (x n) (x 0) G f := ⟨Resp.mono,Resp.fix,Resp.bound,Resp.keep⟩
  have Fd := AT _ _ Resp (Finset.subset_union_right.trans I)
  have Motion' : Motion (f d) (f c) (f a) a := Fw ▸ Move.map Pos dG aG wG cG
  have RP : Reach (f a) a := Fw ▸ (P.map Pos aG wG kG).reach
  have DA := Fd.trans_lt (Pos.mono _ dG _ aG da)
  have Act := (ChainActive.before hreg (.inr M) RP DA.le).resolve_left DA.ne'
  have Bound : f c < δ := (Pos.bound _ cG).trans ((e.shape.le _ le_rfl).trans_lt V)
  have DC : d < f c := DA.trans (Fa.trans Motion'.hi)
  have Md' : Marked (Response 2 (triple (f d) (f a) (f c)) (triple (f d) a (f c)) E E) (f c) d d :=
    ⟨{d},by simpa using DC,fun G g S I => by
      have DG := I (Finset.mem_singleton_self _)
      rcases Fd.eq_or_lt with E|E
      · exact ((congrArg g E).trans ((S.pin 0 (by decide) (E ▸ DG)).trans E.symm)).ge
      exact (S.fix _ DG E).ge⟩
  rcases Rows _ Fa (no_step_of_reach RP Fa) Act Motion'.2 Bound (i:=1) (by decide)
    Fa.le (AW.le.trans (WL.le.trans Lt)) RP Md' with ⟨_,Agree⟩|Escape
  · exact Fa.ne (Agree 1 (by decide) le_rfl)
  have AK := Fw.symm.trans_lt (Pos.mono _ wG _ kG K.lt)
  have KC := Pos.mono _ kG _ cG (KL.trans_lt C.lt)
  exact Escape.step.2 AK KC

include hreg in
/-- With exact lowering and a reached horizon strictly below
the row roof, the latter is forced to be precisely the next
point at both ends. The pin already ends at the horizon. -/
theorem exact_interior_beyond_horizon_is_one_step_from_rows
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Yt : y i ≤ t)
    (AW : a < w) (K : w ⋖ k) (P : DirectPin a w k) (L : l < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w) (Exact : ExactDrop a w n x y) :
    l = k ∧ l ⋖ y n ∧ x n = y n := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have KL := Top.2 (quiet_outgoing_roof_reached hreg U Q M ((reach_le Top.1).trans Lt) P AW K)
  have LK := le_of_not_gt (fun H => no_exact_interior_pin_with_room_below_roof_from_rows hreg U M Q Top Lt
    Rows e V s R Yt AW K P H L Md Marks Wm Exact)
  obtain ⟨c,C⟩ := exists_covBy_of_noMaxOrder l
  have CY := le_of_not_gt (C.2 L)
  have YC := le_of_not_gt (fun H => no_exact_interior_below_horizon_successor_from_rows hreg U M Q Top Lt
    Rows e V s R Yt AW K P KL C H Md Marks Wm Exact)
  have I := CY.antisymm YC
  have LC : l ⋖ y n := I ▸ C
  obtain ⟨f,Pos,_,_,_,Fl⟩ := normalized_lowering_at_exact_interior_from_rows hreg U M Q Top Lt
    Rows e V s R Yt AW.le (K.lt.le.trans KL) L Md Marks Wm Exact {l}
    (by simp)
  exact ⟨LK.antisymm KL,LC,(e.shape.le _ le_rfl).antisymm
    (le_of_not_gt (LC.2 (Fl.symm.trans_lt (Pos.bound _ (by simp)))))⟩

#print axioms no_exact_interior_below_horizon_successor_from_rows
#print axioms exact_interior_beyond_horizon_is_one_step_from_rows
end LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlySuccessorClip
