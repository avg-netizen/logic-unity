import LogicUnity.CrossRepo.RelativeEdgeStopsMu
import LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus
import LogicUnity.CrossRepo.HeightChainIndexMuDichotomy
import LogicUnity.CrossRepo.HeightStopsKappaOrbits

/-! The pure rows: the wall of the component at the next epsilon number, and `chainValue 3`
below `nativeChainIndex 2`.

`RelativeEdgeStops.wall_lt_nextEps` at base `ρ = 1`, transferred to a presentation `R` of pure
`R₂`.  Below `coreBound` the base-one relative rows are the pure rows
(`DotWilkenHeightPure.native_pure`), so `relKappa 1 ξ = kappaVal R ξ` for `ξ < A`
(`relKappa_one_eq`), the exceptional reaches are bounded (`boundedExceptions_one`), and
`lhVal ξ ≤ relLh 1 (relKappa 1 ξ)`.

* `lhVal_nextEps_lt`: for `α < A`, if `kappaVal R (nextEps α) < nextEps (nextEps α)` then
  `lhVal (nextEps α) < nextEps (nextEps α)`.
* `lhVal_alpha1Plus_lt`: `lhVal α₁⁺ < α₁⁺⁺` for `α₁ = nativeChainIndex 1` — the case the HEIGHT
  memos left open.
* `chainValue_three_lt_nativeChainIndex_two`: the wall of the least 3-chain is below the index of
  the component of the least 4-chain.  This is the case `d = 1` of
  `chainValue (d+2) ≤ nativeChainIndex (d+1)`, the form to which A = C is reduced. -/

namespace LogicUnity.CrossRepo.RelativeEdgeStops

open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A rel1 rel2 admissible_epsilon)
open RnKappaIndex (Min1 IsLh BoundedReach IsKappaIndex)
open RnCarlson2016Part1Sec2 (AddIndec)
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.DotWilkenHeight
open RelativeKappaWallRecurrence
open RelativeWallWitness (BoundedExceptions)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps lt_nextEps nextEps_isEps
  nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.NativeMuFirstLevel (nextEps_spec)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)
open LogicUnity.CrossRepo.AnswerCoreChainFixed (nativeChainIndex_strictMono)

theorem addIndec_one : AddIndec (1 : O) :=
  ⟨zero_lt_one, fun a b ha hb => by
    rw [Order.lt_one_iff] at ha hb
    rw [ha, hb, add_zero]
    exact zero_lt_one⟩

/-- Below `A`, the pure minima are the base-one relative minima, with the same indices. -/
theorem isKappaIndex_one {R : Rows} (hR : presents (· ≤ 2) false R) {ξ : O} (hξ : ξ < A) :
    IsKappaIndex (rel1 1) (kappaVal R ξ) ξ := by
  have kc : kappaVal R ξ < coreBound := kappaVal_lt_coreBound hR hξ
  have minEq (x : O) (hx : x ≤ kappaVal R ξ) : Min1 (rel1 1) x ↔ Min1 (R 1) x := by
    constructor <;> intro M y yx r
    · exact M y yx ((DotWilkenHeightPure.native_pure hR (by decide) le_rfl
        (lt_trans yx (lt_of_le_of_lt hx kc)) (hx.trans_lt kc)).1.2 r)
    · exact M y yx ((DotWilkenHeightPure.native_pure hR (by decide) le_rfl
        (lt_trans yx (lt_of_le_of_lt hx kc)) (hx.trans_lt kc)).1.1 r)
  obtain ⟨N, ⟨e⟩⟩ := (kappaVal_spec hR hξ).2.2
  let m : {x : O // Min1 (rel1 1) x ∧ x < kappaVal R ξ} ≃o
          {x : O // Min1 (R 1) x ∧ x < kappaVal R ξ} :=
    { toEquiv :=
        { toFun := fun x => ⟨x.val, (minEq _ x.2.2.le).1 x.2.1, x.2.2⟩
          invFun := fun x => ⟨x.val, (minEq _ x.2.2.le).2 x.2.1, x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  exact ⟨(minEq _ le_rfl).2 N, ⟨m.trans e⟩⟩

theorem relKappa_one_eq {R : Rows} (hR : presents (· ≤ 2) false R) {ξ : O} (hξ : ξ < A) :
    relKappa 1 ξ = kappaVal R ξ :=
  relKappa_eq_of_isKappaIndex (isKappaIndex_one hR hξ)

theorem boundedReach_one {R : Rows} (hR : presents (· ≤ 2) false R) {ξ : O} (hξ : ξ < A) :
    BoundedReach (rel1 1) (relKappa 1 ξ) :=
  boundedReach_of_lt_hasRelKappa
    ⟨_, isKappaIndex_one hR (HeightStopsKappaOrbits.answer_isSuccLimit.add_one_lt hξ)⟩
    (lt_add_one ξ)

/-- The exceptional reaches of the base-one relative rows are bounded below `A`. -/
theorem boundedExceptions_one {R : Rows} (hR : presents (· ≤ 2) false R) {ξ : O} (hξ : ξ < A) :
    BoundedExceptions 1 ξ :=
  fun _ hn _ _ => boundedReach_one hR (hn.trans_lt hξ)

theorem lhVal_le_relLh_one {R : Rows} (hR : presents (· ≤ 2) false R) {ξ : O} (hξ : ξ < A) :
    lhVal ξ ≤ relLh 1 (relKappa 1 ξ) := by
  have bd := boundedReach_one hR hξ
  have L := (kappaVal_spec hR hξ).2.1
  have r : rel1 1 (kappaVal R ξ) (lhVal ξ) :=
    (DotWilkenHeightPure.native_pure hR (by decide) le_rfl (kappaVal_lt_coreBound hR hξ)
      (lhVal_lt_coreBound hξ)).1.2 L.1
  rw [← relKappa_one_eq hR hξ] at r
  exact (relLh_spec zero_lt_one bd).2 r

/-- **The wall of the component at the next epsilon number** (pure `R₂`): if its minimum is below
the following epsilon number, so is its wall. -/
theorem lhVal_nextEps_lt {R : Rows} (hR : presents (· ≤ 2) false R) {α : O} (hα : α < A)
    (hκ : kappaVal R (nextEps α) < nextEps (nextEps α)) :
    lhVal (nextEps α) < nextEps (nextEps α) := by
  have iA : nextEps α < A := HeightStopsExactKappaAlpha1Plus.nextEps_lt_A hR hα
  have one_lt : (1 : O) < nextEps α := (admissible_epsilon (nextEps_isEps α)).1
  have top : ∀ η < nextEps α, (1 : O) * (ω : O) ^ η = η → η ≤ α := by
    intro η hη fx
    rw [one_mul] at fx
    by_contra gt
    exact (nextEps_spec α).2.2 η (not_le.1 gt) hη fx
  have W := wall_lt_nextEps addIndec_one one_lt (nextEps_isEps α) (boundedExceptions_one hR iA)
    (lt_nextEps α) top (by rw [relKappa_one_eq hR iA]; exact hκ)
  exact (lhVal_le_relLh_one hR iA).trans_lt W

/-- **`lhVal α₁⁺ < α₁⁺⁺`** for `α₁ = nativeChainIndex 1`. -/
theorem lhVal_alpha1Plus_lt {R : Rows} (hR : presents (· ≤ 2) false R) :
    lhVal (nextEps (nativeChainIndex 1)) < nextEps (nextEps (nativeChainIndex 1)) := by
  have H := HeightStopsExactKappaAlpha1Plus.exact_kappa_and_stops_alpha1Plus hR
  dsimp only at H
  obtain ⟨-, kap, -, lt2, -⟩ := H
  exact lhVal_nextEps_lt hR (nativeChainIndex_lt_A 1) (by rw [kap]; exact lt2)

/-- **The wall of the least 3-chain is below the index of the component of the least 4-chain.** -/
theorem chainValue_three_lt_nativeChainIndex_two {R : Rows} (hR : presents (· ≤ 2) false R) :
    chainValue 3 < nativeChainIndex 2 := by
  have lh := lhVal_alpha1Plus_lt hR
  have ep2 : (ω : O) ^ nativeChainIndex 2 = nativeChainIndex 2 :=
    HeightChainIndexMuDichotomy.nativeChainIndex_succ_isEps hR 1
  have le : nextEps (nativeChainIndex 1) ≤ nativeChainIndex 2 :=
    nextEps_le_of_lt_eps (nativeChainIndex_strictMono (by decide : 1 < 2)) ep2
  have ne : nextEps (nativeChainIndex 1) ≠ nativeChainIndex 2 := by
    intro e
    have h : nextEps (nativeChainIndex 2) ≤ lhVal (nativeChainIndex 2) :=
      HeightChainIndexMuDichotomy.nextEps_le_lhVal_nativeChainIndex_succ hR 1
    rw [← e] at h
    exact h.not_gt lh
  have ge : nextEps (nextEps (nativeChainIndex 1)) ≤ nativeChainIndex 2 :=
    nextEps_le_of_lt_eps (lt_of_le_of_ne le ne) ep2
  have H := HeightStopsExactKappaAlpha1Plus.exact_kappa_and_stops_alpha1Plus hR
  dsimp only at H
  obtain ⟨-, -, c3, lt2, -⟩ := H
  exact (c3.trans lt2).trans_le ge

end LogicUnity.CrossRepo.RelativeEdgeStops

#print axioms LogicUnity.CrossRepo.RelativeEdgeStops.lhVal_nextEps_lt
#print axioms LogicUnity.CrossRepo.RelativeEdgeStops.lhVal_alpha1Plus_lt
#print axioms LogicUnity.CrossRepo.RelativeEdgeStops.chainValue_three_lt_nativeChainIndex_two
