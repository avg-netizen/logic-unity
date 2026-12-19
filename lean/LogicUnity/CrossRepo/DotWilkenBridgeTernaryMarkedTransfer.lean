import LogicUnity.CrossRepo.DotWilkenBridgeMarkedRebase
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryClosure

namespace LogicUnity.CrossRepo.DotWilkenBridgeTernaryMarkedTransfer
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnTernaryVeblen (phiOmega00 phiOmega00_eq_iSup sec sec_lt_phiOmega00 omega0_opow_phiOmega00
  phiOmega00_lt_canonicalAnswer)
open DotWilkenBridgeTernaryFinite (α finite_ternary_fixed native_finite_ternary_bracket)
open DotWilkenBridgeTernaryLimit (native_ternary_limit_bounds)
open DotWilkenBridgeTernaryClosure (all_caps_closed_below_ternary_limit)
open DotWilkenBridgeMarkedRebase
noncomputable section
set_option maxHeartbeats 1050000

local notation "τ" => phiOmega00

private theorem donors {R : Rows} (hR : presents (·≤2) false R) (z : O) (zτ : z<τ) :
    ∃ b, z<b ∧ b<τ ∧ (ω:O)^b=b ∧ b<muVal R b := by
  have Z : z<⨆ n : ℕ, sec n 0 := phiOmega00_eq_iSup ▸ zτ
  obtain ⟨n,N⟩ := Ordinal.lt_iSup_iff.1 Z
  obtain ⟨n,L⟩ : ∃ n : ℕ, z<α n := by
    cases n with
    | zero =>
      rw [RnTernaryVeblen.sec_zero_eq,RnTernaryVeblen.F,opow_zero] at N
      exact ⟨0, N.trans (admissible_epsilon (finite_ternary_fixed 0)).1⟩
    | succ n => exact ⟨n,N⟩
  have E := finite_ternary_fixed n
  have p := (admissible_epsilon E).1.pos
  refine ⟨α n,L,sec_lt_phiOmega00 (n+1),E,?_⟩
  have Q : α n<α n*ω := by
    simpa only [mul_one] using (mul_lt_mul_of_pos_left one_lt_omega0 p)
  exact Q.trans_le (native_finite_ternary_bracket hR n).1

/-- Unconditionally, any finite pattern from the entire closed
first crossing at the first ternary limit has signed copies
cofinally below that limit. -/
theorem ternary_closed_crossing_cofinal_copy {R : Rows} (hR : presents (·≤2) false R)
    (Y : Finset O) (Yb : ∀ y∈Y, nuVal R τ τ≤y ∧ y≤nuVal R τ (τ+1))
    (z : O) (zτ : z<τ) :
    ∃ f : O→O, IsIsoOn R Y f ∧ ∀ y∈Y, z<f y ∧ f y<τ := by
  have E := omega0_opow_phiOmega00
  have p := (admissible_epsilon E).1.pos
  have Q : τ<τ*ω := by simpa only [mul_one] using (mul_lt_mul_of_pos_left one_lt_omega0 p)
  have H : τ<muVal R τ := Q.trans_le (native_ternary_limit_bounds hR).1
  let v := nuVal R τ τ
  let U := Y.image (fun y=>y-v)
  have UB (u : O) (uU : u∈U) : u≤kappaVal R τ*(τ+1) := by
    obtain ⟨y,yY,rfl⟩ := Finset.mem_image.1 uU
    apply (add_le_add_iff_left v).1
    rw [Ordinal.add_sub_cancel_of_le (Yb y yY).1,first_window_endpoint hR phiOmega00_lt_canonicalAnswer E H]
    exact (Yb y yY).2
  obtain ⟨b,zb,bτ,eb,bH,g,gb,G⟩ :=
    finite_closed_first_crossing_transfer hR phiOmega00_lt_canonicalAnswer E H (donors hR) U UB z zτ
  let w := nuVal R b b
  let f := fun y=>w+g (y-v)
  have u (y : O) (yY : y∈Y) : y-v∈U := Finset.mem_image_of_mem _ yY
  have e (y : O) (yY : y∈Y) : v+(y-v)=y := Ordinal.add_sub_cancel_of_le (Yb y yY).1
  have ord (x y : O) (xY : x∈Y) (yY : y∈Y) (xy : x<y) : x-v<y-v := by
    apply (add_lt_add_iff_left v).1
    rwa [e x xY,e y yY]
  have bA := bτ.trans phiOmega00_lt_canonicalAnswer
  obtain ⟨b1,bi⟩ := admissible_epsilon eb
  have bwn := nuVal_mem_nuSet hR b1 bA bi bH.le
  have zw : z<w := zb.trans_le ((le_kappaVal hR bA).trans bwn.1.1)
  have upper (y : O) (yY : y∈Y) : f y<τ := by
    have Q : f y≤w+kappaVal R b*(b+1) := (add_le_add_iff_left _).2 (gb _ (u _ yY))
    rw [first_window_endpoint hR bA eb bH] at Q
    exact (Q.trans (nuVal_mem_nuSet hR b1 bA bi (Order.add_one_le_of_lt bH)).1.2).trans_lt
      (all_caps_closed_below_ternary_limit hR eb bτ).2.2.2
  refine ⟨f,⟨?_,?_,?_⟩,fun y hy=>⟨zw.trans_le le_self_add,upper y hy⟩⟩
  · intro x xY y yY xy
    exact (add_lt_add_iff_left _).2 (G _ (u _ xY) _ (u _ yY) (ord x y xY yY xy)).1
  · intro x xY y yY
    rcases lt_trichotomy x y with L|rfl|L
    · have Q := (G _ (u _ xY) _ (u _ yY) (ord x y xY yY L)).2.1
      rwa [e x xY,e y yY] at Q
    · exact iff_of_true ((RnKappaIndex.laws hR).refl _) ((RnKappaIndex.laws hR).refl _)
    · have r := (add_lt_add_iff_left w).2 (G _ (u _ yY) _ (u _ xY) (ord y x yY xY L)).1
      exact iff_of_false (fun X=>L.not_ge ((RnKappaIndex.laws hR).le X))
        (fun X=>r.not_ge ((RnKappaIndex.laws hR).le X))
  · intro x xY y yY
    rcases lt_trichotomy x y with L|rfl|L
    · have Q := (G _ (u _ xY) _ (u _ yY) (ord x y xY yY L)).2.2
      rwa [e x xY,e y yY] at Q
    · exact iff_of_true (RnSerialCalibration.rows_refl hR (by decide) (by decide) _)
        (RnSerialCalibration.rows_refl hR (by decide) (by decide) _)
    · have r := (add_lt_add_iff_left w).2 (G _ (u _ yY) _ (u _ xY) (ord y x yY xY L)).1
      exact iff_of_false (fun X=>L.not_ge (RnSerialCalibration.rows_le hR (by decide) X))
        (fun X=>r.not_ge (RnSerialCalibration.rows_le hR (by decide) X))

#print axioms ternary_closed_crossing_cofinal_copy
end
end LogicUnity.CrossRepo.DotWilkenBridgeTernaryMarkedTransfer
