import LogicUnity.CrossRepo.ImageCoreCrossingHeight

/-!
# A height barrier for all crossings and both signed comparisons
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

open scoped Ordinal

include reg in
theorem Cut.clean_iff (c : Cut d) : NoCrossingW d ↔ ∀ a b, ¬Fact [a,b,d] 1 := by
  constructor
  · intro k a b h
    obtain ⟨ab,bd⟩ := triple_shape h
    rcases k _ _ h (by simp) with s|s
    · exact lt_irrefl d (s _ (by simp))
    exact bd.not_ge (s _ (by simp))
  intro t zs n h l
  by_cases a : ∃ x ∈ zs, x < d
  · left
    have ne : zs ≠ [] := List.ne_nil_of_length_pos (by omega)
    let z := zs.getLast ne
    have k := c h l a
    have zd : z < d := by
      by_contra! u
      have m : Fact (zs.dropLast ++ [z]) n := by unfold z; rwa [List.dropLast_append_getLast]
      exact t _ _ (pivot_triple (Cut.descend reg c le_rfl u k m)
        (by simp [List.length_dropLast];omega) List.getLast?_concat)
    intro x i
    rw [← List.dropLast_append_getLast ne] at i
    exact (List.mem_append.mp i).elim (k _) (fun j => (List.mem_singleton.mp j).trans_lt zd)
  right
  exact fun x i => le_of_not_gt fun u => a ⟨x,i,u⟩

/-- The order type of the remaining positive least maxima yields a
numerical test which rules out every possible crossing. -/
def ShortHeads (d : Ω) : Prop :=
  ∀ a < d, O < a → ∃ p < a, position a < position p + ω ^ lossType reg a d

theorem triple_above_bot (h : Fact [a,b,z] 1) : O < a := by
  obtain ⟨ab,bz⟩ := triple_shape h
  obtain ⟨f,k,e,_⟩ := (triple_iff ab bz).mp h {a,b} (by simp) (by simp [ab.trans bz,bz])
  exact (botI_le reg _).trans_lt ((k.1 _ (by simp) _ (by simp) ab).trans_eq e)

theorem ShortHeads.clean (s : ShortHeads reg d) (c : Cut d) : NoCrossingW d := by
  apply (Cut.clean_iff reg c).mpr
  intro a b h
  obtain ⟨ab,bd⟩ := triple_shape h
  obtain ⟨p,j,k⟩ := s a (ab.trans bd) (triple_above_bot reg h)
  exact k.not_ge (head_height reg h j)

theorem escape_height (e : EscapeAt D a) :
    O < a ∧ a < D ∧ ∀ p < a, position p + ω ^ lossType reg a D ≤ position a := by
  obtain ⟨_,b,h⟩ := escape_terminal reg e
  exact ⟨triple_above_bot reg h,(triple_shape h).1.trans (triple_shape h).2,fun _ j =>
    head_height reg h j⟩

theorem signed_of_short (s : ShortHeads reg D) :
    D = K ↔ CofinalSignedCopy reg D := by
  rw [signed_exact reg]
  refine and_iff_left ?_
  intro a l e
  obtain ⟨b,_,h⟩ := escape_height reg e
  obtain ⟨p,i,k⟩ := s a l b
  exact k.not_ge (h p i)

theorem signed_stage_of_short (s : ShortHeads reg D) (e : S = D) : S = K := by
  rw [e,signed_of_short reg s,← e]
  exact signed_stage_cofinal reg

#print axioms Cut.clean_iff
#print axioms ShortHeads.clean
#print axioms escape_height
#print axioms signed_of_short
#print axioms signed_stage_of_short

end LogicUnity.CrossRepo.ImageCoreCofinalLift
