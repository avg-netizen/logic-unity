import LogicUnity.CrossRepo.RoadWilkenSvo
namespace AuditWilken
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo LogicUnity.CrossRepo.Wilken2021
open Wilken2021W82CountableBlockKappaDepth Wilken2021W84CorrectedGlobalKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W26PrincipalComponents (kappaPrincipal)
open private body_principal from LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
abbrev O := Ordinal.{0}

theorem seg_zero {x : O} (h : x < upsilon 1) : upsilonSeg x = (0,0) :=
  upsilonSeg_unique (m := 0) (Or.inl rfl) (by simp [upsilon_zero]) (by simpa using h)

/-- In the first block (limit 0, width 0) the patch `first` changes nothing. -/
theorem patch_idle {C : Block} (L : C.limit = 0) (W : C.width = 0)
    (below : (y : O) → y < C.floor → O) (s : State C) (f : (t : State C) → Smaller t s → Pair) :
    repairedBody below s f = body below s f := by
  unfold repairedBody
  refine Prod.ext ?_ rfl
  change first s (body below s f).1 = _
  unfold first
  split_ifs with h
  · rw [body_principal below s f h.2, principalκ, if_pos h.1]
    unfold paperGlobalPrincipal kappaPrincipal
    by_cases r : s.x ∈ range upsilon
    · rw [if_pos r, if_pos r]
    · have U : s.stack = .unit := by
        cases q : s.stack with
        | unit => rfl
        | push r a => have := h.1; rw [q] at this; simp [Stack.fullRefs, Stack.refs] at this
      have B : s.x < upsilon 1 := by
        have := s.inside
        rw [U] at this
        change s.x < infOp (max (upsilon (C.limit + (C.width : O))) 1) at this
        rw [L, W] at this
        simpa [upsilon_zero, upsilon_one] using this
      rw [if_neg r, if_neg r]
      simp [seg_zero B]
  · rfl

theorem local_idle {C : Block} (L : C.limit = 0) (W : C.width = 0)
    (below : (y : O) → y < C.floor → O) (s : State C) : localFix below s = kappaDepth below s := by
  induction s using (wfCalls (C := C)).induction with
  | h s ih =>
    rw [localFix_unfold, kappaDepth_unfold, patch_idle L W]
    unfold body
    cases selectPlan below s with
    | constant => rfl
    | sum g d => simp only [ih _ g.smaller, ih _ d.smaller]
    | copyDepth k p => simp only [ih _ p.smaller]
    | logDepth k p => simp only [ih _ p.smaller]
    | epsilonDepth k n p => simp only [ih _ p.smaller]

/-- Below `1^∞` the patched recursion is the unpatched one: κ and dp of Definitions 3.37, 3.43. -/
theorem global_idle {x : O} (h : x < upsilon 1) (b : x < ω₁) : globalFix x b = countableGlobal x b := by
  by_cases z : x = 0
  · rw [globalFix.eq_def, dif_pos z, countableGlobal.eq_def, dif_pos z]
  have E := seg_zero h
  have L : (blockOf x b).limit = 0 := congrArg Prod.fst E
  have W : (blockOf x b).width = 0 := congrArg Prod.snd E
  rw [globalFix_unfold b z, global_unfold z, localCountableFix, local_idle L W]
  congr 1
  funext y hy
  have fl : (blockOf x b).floor = 1 := by simp [Block.floor, L, W, upsilon_zero]
  have y0 : y = 0 := Order.lt_one_iff.1 (fl ▸ hy)
  subst y0
  rw [globalFix.eq_def, dif_pos rfl, countableGlobal.eq_def, dif_pos rfl]
#print axioms global_idle

theorem BHO_lt : DotWilkenHeight.nativeChainIndex 1 < upsilon 1 := by
  rw [upsilon_one, HeightChainUpper.host]
  exact DotWilkenBridgeEpsilonGridIdentity.eps_first_sector_bho_inf le_rfl

-- the statement of the lane with the unpatched recursion
theorem svo_unpatched {R : OriginalProblems.Patterns.Rows}
    (hR : OriginalProblems.Patterns.presents (· ≤ 2) false R) :
    ∀ x < LogicUnity.Lanes.AstraA6.smallVeblenOrdinal, ∃ b : x < ω₁,
      RnKappaRecursion.kappaVal R x = (countableGlobal x b).1 ∧
      RnKappaRecursion.lhVal x = (countableGlobal x b).total := by
  intro x hx
  obtain ⟨h1, h2, _⟩ := RoadWilkenSvo.below_svo_unfolded hR x hx
  have t : LogicUnity.Lanes.AstraA6.smallVeblenOrdinal ≤ upsilon 1 :=
    (RoadWilkenSvo.svo_lt_chain.trans (BHO_lt)).le
  have u : x < upsilon 1 := hx.trans_le t
  have b : x < ω₁ := u.trans (upsilon_one ▸ infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  have e : trackingPair [] x = countableGlobal x b := by
    simp only [trackingPair, if_true, dif_pos b, global_idle u b]
  refine ⟨b, ?_, ?_⟩
  · rw [h1, ← e]; rfl
  · rw [h2, e]
#print axioms svo_unpatched
end AuditWilken
