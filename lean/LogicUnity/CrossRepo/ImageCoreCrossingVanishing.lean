import LogicUnity.CrossRepo.ImageCoreCrossingReplyMinimum

/-!
# Where a recurring sign first disappears beyond a cut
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

/-- A fact holds from q until just before z. -/
structure Vanishes (q z : Ω) (xs : List Ω) (l : ℕ) : Prop where
  past : q < z
  inside : ∀ x ∈ xs, x < q
  holds : ∀ y, q ≤ y → y < z → Fact (xs ++ [y]) l
  fails : ¬Fact (xs ++ [z]) l

include reg in
theorem first_vanish (c : Cut q) (k : ∀ x ∈ xs, x < q) (qy : q ≤ y) (yz : y ≤ z)
    (h : Fact (xs ++ [y]) l) (t : ¬Fact (xs ++ [z]) l) :
    ∃ w, y < w ∧ w ≤ z ∧ Vanishes q w xs l := by
  let V := {u | q ≤ u ∧ ¬Fact (xs ++ [u]) l}
  have i : z ∈ V := ⟨qy.trans yz,t⟩
  let w := wellFounded_lt.min V ⟨_,i⟩
  have m : w ∈ V := wellFounded_lt.min_mem _ _
  have yw : y < w := lt_of_not_ge (fun a => m.2 (Cut.descend reg c m.1 a k h))
  exact ⟨w,yw,wellFounded_lt.min_le i,qy.trans_lt yw,k,fun _ r s => by
    by_contra e
    exact wellFounded_lt.not_lt_min V (show _ ∈ V from ⟨r,e⟩) s,m.2⟩

namespace Vanishes
variable (v₀ : Vanishes q z xs l)
include v₀

theorem limit (k : ∀ t, ¬t ⋖ z) : Recurs z xs l := by
  intro F u
  let G := insert q F
  have n : G.Nonempty := Finset.insert_nonempty _ _
  have g : G.max' n < z := (Finset.mem_insert.mp (G.max'_mem n)).elim
    (fun e => e.trans_lt v₀.past) (u _)
  have e : ∃ t, G.max' n < t ∧ t < z := by
    by_contra! e
    exact k _ ⟨g,fun {_} h j => j.not_ge (e _ h)⟩
  obtain ⟨t,a,b⟩ := e
  exact ⟨t,b,fun _ i => (G.le_max' _ (Finset.mem_insert_of_mem i)).trans_lt a,
    v₀.holds _ ((G.le_max' _ (Finset.mem_insert_self _ _)).trans a.le) b⟩

theorem escape (hd : xs.head? = some p) (k : ∀ t, ¬t ⋖ z) : EscapeAt z p := by
  apply escape_of_nonclosed ((v₀.inside _ (List.mem_of_head? hd)).trans v₀.past)
  exact fun u => v₀.fails (u _ _ hd (v₀.limit k))

include reg in
theorem at_step (hd : xs.head? = some p) (c : Cut q) (e : t ⋖ z) :
    q ≤ t ∧ UnitLoss reg q t ∧ Cut t ∧ Cut z := by
  have qt := le_of_not_gt (fun h => e.2 h v₀.past)
  have u : UnitLoss reg q t := by
    intro m
    have e' : z ≤ stepUp reg t := le_of_not_gt (e.2 (cov_step reg t).1)
    apply v₀.fails
    exact Local.change v₀.past.le qt (Local.of_le e.1.le) (m.mono le_rfl le_rfl e')
      (c.safe (v₀.inside _ (List.mem_of_head? hd))) hd v₀.inside (v₀.holds _ qt e.1)
  have j := le_antisymm (le_of_not_gt (e.2 (cov_step reg t).1))
    (le_of_not_gt ((cov_step reg t).2 e.1))
  exact ⟨qt,u,Cut.unit_after reg c u qt,
    j.symm ▸ Cut.unit_after reg c (u.step reg) (qt.trans (cov_step reg t).1.le)⟩

theorem cases (hd : xs.head? = some p) (c : Cut q) :
    (EscapeAt z p ∧ Recurs z xs l ∧ CutLimit z) ∨
    ∃ t, t ⋖ z ∧ q ≤ t ∧ UnitLoss reg q t ∧ Cut t ∧ Cut z := by
  by_cases h : ∃ t, t ⋖ z
  · obtain ⟨t,k⟩ := h
    exact .inr ⟨_,k,v₀.at_step reg hd c k⟩
  have u := v₀.escape hd (fun _ i => h ⟨_,i⟩)
  exact .inl ⟨u,v₀.limit (fun _ i => h ⟨_,i⟩),
    escape_forces_cut_limit reg u c (v₀.inside _ (List.mem_of_head? hd)) v₀.past⟩

end Vanishes

#print axioms first_vanish
#print axioms Vanishes.limit
#print axioms Vanishes.escape
#print axioms Vanishes.at_step
#print axioms Vanishes.cases

end LogicUnity.CrossRepo.ImageCoreCofinalLift
