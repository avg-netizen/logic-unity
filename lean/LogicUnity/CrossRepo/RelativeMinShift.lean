import LogicUnity.CrossRepo.DotWilkenHeightRelativeRestart

/-! Relative `≤₁`-minimal points: first laws toward translation at a relative minimum.

`rel1 ρ`, `rel2 ρ` are Carlson's relative rows (`DotAnswerCoreWallRelative`).  Dot's restart law
(`relative_grid_restart`) translates both rows at a divisible relative *hard wall*.  The pure
theory also translates at every `≤₁`-minimal point (`RnCarlsonRecurrence.min1_shift_iff`), and
that is what gives the length of a component.  This module starts the relative version.

* `rel2_eq_of_min1`: a relative `≤₁`-minimal point has no proper outgoing relative row-two edge.
* `no_rel1_across_min1`, `no_rel2_across_min1`: no relative edge crosses a relative minimum
  from strictly below.
* `min1_dvd_of_reach`: a relative minimum with a proper reach is divisible by `ρ`. -/

namespace LogicUnity.CrossRepo.RelativeMinShift

open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le rel2_le_rel1 rel1_refl
  proper_rel1_dvd)
open LogicUnity.CrossRepo.DotWilkenHeight (relative_first_between)
open RnKappaIndex (Min1)
open RnCarlson2016Part1Sec2
open LogicUnity.CrossRepo.DotWilkenHeight (relative_fOp_shift_grid relative_fOp_below_grid)

/-- **A relative `≤₁`-minimal point has no proper outgoing relative row-two edge.** -/
theorem rel2_eq_of_min1 {ρ a b : O} (p : 0 < ρ) (m : Min1 (rel1 ρ) a) (r : rel2 ρ a b) :
    a = b := by
  obtain ⟨ab, -, pull⟩ := rel2_spec.1 r
  rcases ab.lt_or_eq with lt | e
  · exfalso
    have dv : ρ ∣ a := proper_rel1_dvd p lt (rel2_le_rel1 r)
    have cl : IsRhoClosed ρ (↑((∅ : Finset O) ∪ {a}) : Set O) := by
      refine (lemma_2_2_3_f0 p).2 fun x hx => ?_
      have xa : x = a := by simpa using hx
      rw [xa, (fOp_zero_eq_self_iff_dvd p).2 dv]
      simp
    obtain ⟨h, -, -, below, side⟩ := pull ∅ {a} (by simp) (by simpa using lt) cl
    have ha : h a < a := below a (by simp)
    exact m (h a) ha (side a (by simp) (rel2_le_rel1 r))
  · exact e

/-- No relative row-one edge crosses a relative minimum from strictly below. -/
theorem no_rel1_across_min1 {ρ u a y : O} (m : Min1 (rel1 ρ) a) (ua : u < a) (ay : a ≤ y) :
    ¬ rel1 ρ u y := fun r => m u ua (relative_first_between ua.le ay r)

/-- No relative row-two edge crosses a relative minimum from strictly below. -/
theorem no_rel2_across_min1 {ρ u a y : O} (m : Min1 (rel1 ρ) a) (ua : u < a) (ay : a ≤ y) :
    ¬ rel2 ρ u y := fun r => no_rel1_across_min1 m ua ay (rel2_le_rel1 r)

/-- A relative minimum with a proper reach is divisible by `ρ`. -/
theorem min1_dvd_of_reach {ρ a b : O} (p : 0 < ρ) (ab : a < b) (r : rel1 ρ a b) : ρ ∣ a :=
  proper_rel1_dvd p ab r

/-- **Padding a tail cover at a relative minimum.**  A covering of a set translated above the
divisible relative minimum `d`, extended by the identity on a closed set below `d`, is a
covering.  This is Dot's `relative_grid_wall_pad_cover` with "hard wall" weakened to
"`≤₁`-minimal": the only relations between the two parts would cross `d` from strictly below. -/
theorem min1_pad_cover {ρ d : O} (p : 0 < ρ) (D : ρ∣d)
    (M : Min1 (rel1 ρ) d) {X Y : Set O} (low : X⊆Set.Iio d)
    (XL : IsRhoClosed ρ X) {g : O→O}
    (G : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) ((fun x=>d+x) '' Y) g)
    (B : ∀ x∈Y, d≤g (d+x)) (fixed : 0∈Y → g d=d) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (X ∪ (fun x=>d+x) '' Y)
      (fun x=>if x<d then x else g x) := by
  classical
  let H := (fun x : O=>d+x) '' Y
  let f (x : O) := if x<d then x else g x
  have Hlow (x : O) (hx : x∈H) : d≤x := by
    obtain ⟨z,_,rfl⟩ := hx
    exact le_self_add
  have Hgrow (x : O) (hx : x∈H) : d≤g x := by
    obtain ⟨z,zm,rfl⟩ := hx
    exact B _ zm
  have F0 (x : O) (hx : x∈X) : f x=x := if_pos (low hx)
  have F1 (x : O) (hx : x∈H) : f x=g x := if_neg (Hlow x hx).not_gt
  change IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (X∪H) f
  refine ⟨lemma_2_2_4_union XL G.1,⟨?_,?_⟩,?_⟩
  · intro x hx y hy xy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · rwa [F0 x hx,F0 y hy]
    · rw [F0 x hx,F1 y hy]
      exact (low hx).trans_le (Hgrow y hy)
    · exact False.elim ((low hy).not_ge ((Hlow x hx).trans xy.le))
    · rw [F1 x hx,F1 y hy]
      exact G.2.1.1 hx hy xy
  · intro x hx y hy i ip
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · rw [F0 x hx,F0 y hy]
    · rw [F0 x hx,F1 y hy]
      have L := relative_fOp_below_grid p D ip (low hx)
      exact iff_of_false (L.trans_le (Hlow y hy)).ne (L.trans_le (Hgrow y hy)).ne
    · rw [F1 x hx,F0 y hy]
      have above (z : O) (hz : d≤z) : d≤fOp ρ i z := by
        rw [←Ordinal.add_sub_cancel_of_le hz,relative_fOp_shift_grid p D]
        exact le_self_add
      exact iff_of_false (((low hy).trans_le (above x (Hlow x hx))).ne.symm)
        (((low hy).trans_le (above _ (Hgrow x hx))).ne.symm)
    · rw [F1 x hx,F1 y hy]
      exact G.2.1.2 x hx y hy i ip
  · intro x hx y hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · rw [F0 x hx,F0 y hy]; exact ⟨id,id⟩
    · rw [F0 x hx,F1 y hy]
      rcases (Hlow y hy).lt_or_eq with more|e
      · exact ⟨fun R=>(no_rel1_across_min1 M (low hx) more.le R).elim,
          fun R=>(no_rel2_across_min1 M (low hx) more.le R).elim⟩
      · obtain ⟨z,hz,ez⟩ := hy
        have zz : z=0 := add_left_cancel ((ez.trans e.symm).trans (add_zero d).symm)
        rw [←e,fixed (zz ▸ hz)]
        exact ⟨id,id⟩
    · rw [F1 x hx,F0 y hy]
      exact ⟨fun R=>((low hy).not_ge ((Hlow x hx).trans (rel1_le R))).elim,
        fun R=>((low hy).not_ge ((Hlow x hx).trans (rel2_le R))).elim⟩
    · rw [F1 x hx,F1 y hy]
      exact G.2.2 x hx y hy

end LogicUnity.CrossRepo.RelativeMinShift

#print axioms LogicUnity.CrossRepo.RelativeMinShift.rel2_eq_of_min1
#print axioms LogicUnity.CrossRepo.RelativeMinShift.no_rel2_across_min1
#print axioms LogicUnity.CrossRepo.RelativeMinShift.min1_pad_cover
