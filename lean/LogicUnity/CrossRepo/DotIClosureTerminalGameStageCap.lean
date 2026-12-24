import LogicUnity.CrossRepo.DotIClosureTerminalGameJoint

namespace LogicUnity.CrossRepo.DotIClosureTerminalGame
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut
open DotIClosureSignedSplice DotIClosureRelativeReach Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {p q r c b : Ω} {W : List Ω} {l : ℕ} {U:Ultrafilter (Ω→Ω)}

/-- A terminal profile for arbitrary bounded noncore head p
stabilizes already at posNext(reachBound p), not just at the
next positive CORE. That earlier bound is uniform in arity
and every completion continuation. -/
theorem terminal_positive_stage_cap (N:¬PosCoreI p)
    (small:(Set.Iio (reachBound reg p)).Countable)
    (hd:W.head?=some p) (len:l+1≤W.length)
    (Q:posNext (reachBound reg p)≤q) (R:posNext (reachBound reg p)≤r) :
    Fact (W++[q]) l ↔ Fact (W++[r]) l := by
  let B:=reachBound reg p
  have P:PosCovers B (posNext B):=(posNext_spec reg small).2.1
  have Cq:=posCovers_mono_right Q P
  have Cr:=posCovers_mono_right R P
  have safe:Safe p B:=safe_of_stop (reachBound_global_mem reg N).1.le
    (reachBound_global_mem reg N).2
  constructor
  · intro J
    exact ImageCoreBlocks.change Cr Cq safe hd (true_bounded reg N hd len J).2.2 J
  · intro J
    exact ImageCoreBlocks.change Cq Cr safe hd (true_bounded reg N hd len J).2.2 J

/-- Every genuine cofinal terminal loss at a countable bounded
head occurs no later than its single positive parameter stage. -/
theorem cofinal_loss_stage_bound (N:¬PosCoreI p)
    (small:(Set.Iio (reachBound reg p)).Countable)
    (hd:W.head?=some p) (len:l+1≤W.length)
    (V:¬Fact (W++[q]) l)
    (C:∀ t<q,∃ y,t<y ∧ y<q ∧ Fact (W++[y]) l) :
    q≤posNext (reachBound reg p) := by
  by_contra! L
  obtain ⟨y,J,Y,T⟩:=C _ L
  exact V ((terminal_positive_stage_cap reg N small hd len J.le L.le).mp T)

/-- In the actual natural-component terminal branch an exterior
source roof can change sign ONLY if the single positive stage of
its head's reach boundary reaches or exceeds S. No later positive
core is needed for this exclusion. -/
theorem external_terminal_stage_obstruction (v:SignedLimit b S U) (N:¬PosCoreI p)
    (small:(Set.Iio (reachBound reg p)).Countable)
    (hd:W.head?=some p) (len:l+1≤W.length) (qs:S≤q)
    (C:∀ᶠ f in U.toFilter,¬(Fact (W++[q]) l↔Fact (W++[f q]) l)) :
    S≤posNext (reachBound reg p) := by
  by_contra! L
  obtain ⟨f,J,K⟩:=(C.and (v.external reg L qs)).exists
  exact J (terminal_positive_stage_cap reg N small hd len (L.le.trans qs) K.le)

#print axioms terminal_positive_stage_cap
#print axioms cofinal_loss_stage_bound
#print axioms external_terminal_stage_obstruction
end LogicUnity.CrossRepo.DotIClosureTerminalGame
