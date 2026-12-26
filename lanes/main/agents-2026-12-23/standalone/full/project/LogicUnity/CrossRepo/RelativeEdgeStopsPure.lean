-- Origin: logic-unity, module LogicUnity.CrossRepo.RelativeEdgeStopsPure; 46 of 142 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.DotWilkenHeightPureAgreement
import LogicUnity.CrossRepo.HeightStopsKappaOrbits
import LogicUnity.CrossRepo.RelativeWallWitness

/-! # RelativeEdgeStopsPure

6 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RelativeEdgeStops:
`addIndec_one`, `isKappaIndex_one`, `relKappa_one_eq`, `boundedReach_one`, `boundedExceptions_one`,
`lhVal_le_relLh_one`.
-/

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

end LogicUnity.CrossRepo.RelativeEdgeStops
