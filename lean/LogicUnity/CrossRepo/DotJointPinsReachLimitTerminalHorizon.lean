import LogicUnity.CrossRepo.DotJointPinsReachLimitSuccessorClip
import LogicUnity.CrossRepo.DotJointPinsReachLimitBoundedInteriorClip
import LogicUnity.CrossRepo.JointPinsClosureLeastBound

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitTerminalHorizon
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitInteriorExact DotJointPinsReachLimitSuccessorClip
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a c d q t δ l w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

/-- The high exact interior branch, if it survives, occupies
the last active output w directly under t, with both row roofs
at t's successor. This is not merely a tall-roof approximation. -/
theorem high_exact_interior_uses_terminal_horizon
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Yt : y i ≤ t)
    (High : t < x n) (AW : a < w) (K : w ⋖ k) (P : DirectPin a w k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w) (Exact : ExactDrop a w n x y) :
    l = t ∧ k = t ∧ w ⋖ t ∧ t ⋖ y n ∧ x n = y n := by
  have LY := Lt.trans_lt (High.trans_le (e.shape.le _ le_rfl))
  obtain ⟨LK,C,XY⟩ := exact_interior_beyond_horizon_is_one_step hreg U M Q Top Lt
    Earlier Rows e V s R Yt AW K P LY Md Marks Wm Exact
  have LT : l = t := Lt.antisymm ((C.le_of_lt (High.trans_le (e.shape.le _ le_rfl))))
  exact ⟨LT,LK.symm.trans LT,(LK.symm.trans LT) ▸ K,LT ▸ C,XY⟩

/-- This is a one-point completion criterion for the particular
moving row at the successor roof, not a general completion axiom. -/
def MotionCompletion (d a w l c : Ω) :=
  ∀ ⦃F f p⦄, ({d,a,w,l} : Finset Ω) ⊆ F → PosCopy p d F f →
    f d = d → f l = l → f a < a → f w = a →
    Motion d c a w → Motion d c (f a) a

include hreg in
theorem terminal_horizon_exact_drop_requires_completion_failure
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Yt : y i ≤ t)
    (AW : a < w) (K : w ⋖ l) (P : DirectPin a w l) (C : l ⋖ y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w) (Exact : ExactDrop a w n x y) :
    ¬MotionCompletion d a w l (y n) := by
  classical
  intro Complete
  have da := M.choose_spec.1
  have W := K.lt.trans C.lt
  have Lower (F : Finset Ω) (LF : ∀ z ∈ F, z ≤ l) :=
    normalized_lowering_at_exact_interior hreg U M Q Top Lt Earlier Rows e V s R Yt
      AW.le K.le C.lt Md Marks Wm Exact F LF
  have Move : Motion d (y n) a w := by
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
  let F : Finset Ω := {d,a,w,l}
  obtain ⟨f,Pos,Fd,Fa,Fw,Fl⟩ := Lower F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [(da.trans (AW.trans K.lt)).le,(AW.trans K.lt).le,K.le,le_rfl])
  have aG : a ∈ F := by simp [F]
  have wG : w ∈ F := by simp [F]
  have lG : l ∈ F := by simp [F]
  have Motion' := Complete (Finset.Subset.refl F) Pos Fd Fl Fa Fw Move
  have Ra : Reach (f a) a := Fw ▸ (P.map Pos aG wG lG).reach
  have DFA := Fd.symm.trans_lt (Pos.mono _ (by simp [F]) _ aG da)
  have Ma := (ChainActive.before hreg (.inr M) Ra DFA.le).resolve_left DFA.ne'
  have D' : Marked (Response 2 (triple d (f a) (y n)) (triple d a (y n)) E E) (y n) d d :=
    ⟨{d},by simpa using da.trans (AW.trans W),
      fun _ _ P G => (P.pin 0 (by decide) (G (Finset.mem_singleton_self _))).ge⟩
  rcases Rows _ Fa (no_step_of_reach Ra Fa) Ma Motion'.2 V (i:=1) (by decide)
    Fa.le (AW.le.trans (K.le.trans Lt)) Ra D' with ⟨_,Agree⟩|Escape
  · exact Fa.ne (Agree 1 (by decide) le_rfl)
  exact Escape.step.2 (AW.trans K.lt) C.lt

#print axioms high_exact_interior_uses_terminal_horizon
#print axioms terminal_horizon_exact_drop_requires_completion_failure
end LogicUnity.CrossRepo.DotJointPinsReachLimitTerminalHorizon
