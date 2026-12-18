import LogicUnity.CrossRepo.RelativeRowTwoSmallIntervals
namespace LogicUnity.CrossRepo.DotRelativePartialReach
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_spec)
open RnCarlson2016Part1Sec2
open DotWilkenHeight RelativeRowTwoLaws RelativeRowTwoSkeleton RelativeRowTwoReach
theorem reach_up_to_any_endpoint {ρ κ L ν : O} (p : 0 < ρ) (rk : ρ ∣ κ)
    (R : rel1 ρ κ L) (kL : κ < L) (T : RelSmallIntervals ρ κ)
    (κν : κ ≤ ν) (νL : ν ≤ L) (kν : κ ∣ ν) (m : Min2 ρ ν) : rel1 ρ ν L := by
  classical
  have kp : 0 < κ := strict_rel1_pos p kL R
  have νp : 0 < ν := kp.trans_le κν
  have νd : ρ ∣ ν := dvd_trans rk kν
  have main : ∀ ξ, ν ≤ ξ → ξ ≤ L → rel1 ρ ν ξ := by
    intro ξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      intro νξ ξL
      refine rel1_spec.2 ⟨νξ, ?_⟩
      intro X Y xν yI cl
      have hκξ : rel1 ρ κ ξ := relative_first_between (κν.trans νξ) ξL R
      have fl (z : O) (hz : z ∈ (↑(X ∪ Y) : Set O)) : fOp ρ 0 z ∈ (↑(X ∪ Y) : Set O) :=
        (lemma_2_2_3_f0 p).1 cl z hz
      have Ycl : IsRhoClosed ρ (↑Y : Set O) := by
        apply (lemma_2_2_3_f0 p).2
        intro y hy
        have hy' : y ∈ Y := hy
        have ge : ν ≤ fOp ρ 0 y := by
          rcases (yI y hy').1.lt_or_eq with lt | e
          · exact rel_divisibles_le_floor p νd lt
          · rw [← e]; exact ((fOp_zero_eq_self_iff_dvd p).2 νd).ge
        have mem := fl y (by simp [hy'])
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at mem
        rcases mem with mx | my
        · exact ((xν _ mx).not_ge ge).elim
        · exact my
      have Xcl : IsRhoClosed ρ (↑X : Set O) := by
        apply (lemma_2_2_3_f0 p).2
        intro x hx
        have hx' : x ∈ X := hx
        have mem := fl x (by simp [hx'])
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at mem
        rcases mem with mx | my
        · exact mx
        · exact (((fOp_zero_le ρ x).trans_lt (xν x hx')).not_ge (yI _ my).1).elim
      have mlt : X.sup id < ν := (Finset.sup_lt_iff νp).2 xν
      obtain ⟨s, ms, sν, sd⟩ := dvd_cofinal_below p rk kL R kν mlt
      obtain ⟨g, G, gb⟩ := cofinal_cover_below p rk T kp kν hκξ Ycl
        (fun y hy => ⟨κν.trans (yI y hy).1, (yI y hy).2⟩) sν
      have Xs : ∀ x ∈ X, x < s := fun x hx => (Finset.le_sup (f := id) hx).trans_lt ms
      have no2 : ∀ x ∈ (↑X : Set O), ∀ y ∈ (↑Y : Set O), ¬ rel2 ρ x y := by
        intro x hx y hy
        have hx' : x ∈ X := hx
        have hy' : y ∈ Y := hy
        exact no_rel2_into_reach_of_min2 p m (xν x hx')
          (ih y (yI y hy').2 (yI y hy').1 ((yI y hy').2.le.trans ξL))
      have P := pad_cover p sd (X := ↑X) (Y := ↑Y) Xs (fun y hy => (yI y hy).1) sν.le Xcl G
        (fun y hy => (gb y hy).1.le) (fun y hy => (gb y hy).2) no2
      refine ⟨fun z => if z < ν then z else g z, ⟨?_, ?_⟩, ?_, ?_, fun _ _ => trivial⟩
      · rw [Finset.coe_union]; exact P
      · intro x hx; exact if_pos (xν x hx)
      · intro x hx y hy
        change x < (if y < ν then y else g y)
        rw [if_neg (not_lt.2 (yI y hy).1)]
        exact (Xs x hx).trans (gb y hy).1
      · intro y hy
        change (if y < ν then y else g y) < ν
        rw [if_neg (not_lt.2 (yI y hy).1)]
        exact (gb y hy).2
  exact main L νL le_rfl

#print axioms reach_up_to_any_endpoint
end LogicUnity.CrossRepo.DotRelativePartialReach
