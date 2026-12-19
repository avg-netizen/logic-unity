import LogicUnity.CrossRepo.DotWilkenBridgeFirstPhaseBar

namespace LogicUnity.CrossRepo.DotWilkenBridgeDonorSelection
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeFirstPhaseBar DotWilkenBridgeMarkedRebase DotWilkenBridgeBarAssembly
open RnSerialCalibration (rows2_rows1 rows_refl)
noncomputable section
set_option maxHeartbeats 1350000

theorem cofinal_first_phase_transfer_where {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ea : (ω:O)^a=a) (Ha : a*ω≤muVal R a)
    (P : O→Prop) (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ b*ω≤muVal R b ∧ P b)
    (Y : Finset O) (Yb : ∀ y∈Y,kappaVal R a≤y ∧ y<nuVal R a (a*ω)) (z : O) (za : z<a) :
    ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ b*ω≤muVal R b ∧ P b ∧
      ∃ f : O→O, RnCarlsonIncompressible.IsIsoOn R Y f ∧
        (∀ y∈Y, kappaVal R b≤f y ∧ f y<nuVal R b (b*ω)) ∧
        (∀ y∈Y, R 1 y (nuVal R a (a*ω)) ↔ R 1 (f y) (nuVal R b (b*ω))) ∧
        (∀ y∈Y, ∀ u : O, nuVal R a (a*ω)≤u → ¬R 2 y u) ∧
        (∀ y∈Y, ∀ u : O, nuVal R b (b*ω)≤u → ¬R 2 (f y) u) := by
  classical
  let default : Datum := ⟨⟨0,0⟩,⟨.small 0,0⟩⟩
  have Rep (y : O) (yY : y∈Y) := phase_datum_repr hR aA ea Ha (Yb y yY).1 (Yb y yY).2
  let d := fun y : O=>if P : y∈Y then (Rep y P).choose else default
  have C (y : O) (yY : y∈Y) : rawOK R a (d y) ∧ inBar R a (d y) ∧ point R a (d y)=y := by
    simp only [d,dif_pos yY]; exact (Rep y yY).choose_spec
  let inner (y : O) : O := match (d y).x.j with | .small q=>q | _=>0
  let J := fun y=>max (d y).u.t (max (inner y) (kIndex (d y).x.r))
  have p := (admissible_epsilon ea).1.pos
  have JA (y : O) (yY : y∈Y) : J y<a := by
    have A := (C y yY).1
    refine max_lt A.1 (max_lt ?_ ((lt_kappaVal_iff_kIndex_lt hR aA).1 A.2.2.1))
    have G := A.2.1
    unfold inner
    cases e : (d y).x.j with
    | small q => simpa only [e,slotOK] using G
    | moving => exact p
    | endpoint => exact p
  let U := Y.image J
  let m := if N : U.Nonempty then U.max' N else 0
  have ma : m<a := by
    unfold m
    split_ifs with N
    · obtain ⟨y,yY,T⟩ := Finset.mem_image.1 (Finset.max'_mem U N)
      rw [←T]; exact JA y yY
    · exact p
  obtain ⟨b,L,ba,eb,Hb,Pb⟩ := D (max z m) (max_lt za ma)
  have bA := ba.trans aA
  have Jb (y : O) (yY : y∈Y) : J y<b := by
    have e : J y∈U := Finset.mem_image_of_mem _ yY
    have le : J y≤m := by
      unfold m
      split_ifs with N
      · exact Finset.le_max' U _ e
      · exact (N ⟨_,e⟩).elim
    exact le.trans_lt ((le_max_right z m).trans_lt L)
  have B (y : O) (yY : y∈Y) : rawOK R b (d y) := by
    have T := Jb y yY
    have P : max (inner y) (kIndex (d y).x.r)<b := (le_max_right _ _).trans_lt T
    refine ⟨(le_max_left _ _).trans_lt T,?_,
      (lt_kappaVal_iff_kIndex_lt hR bA).2 ((le_max_right _ _).trans_lt P),(C y yY).1.2.2.2⟩
    have Q : inner y<b := (le_max_left _ _).trans_lt P
    unfold inner at Q
    cases e : (d y).x.j with
    | small q => simpa only [e,slotOK] using Q
    | moving => trivial
    | endpoint => trivial
  let f := fun y=>point R b (d y)
  have bounds (y : O) (yY : y∈Y) : kappaVal R b≤f y ∧ f y<nuVal R b (b*ω) := by
    have bb := (inBar_rebase hR aA bA ea eb (C y yY).1 (B y yY)).1 (C y yY).2.1
    obtain ⟨M,P⟩ := phase_point_bar hR bA eb Hb (B y yY) bb
    obtain ⟨b1,bi⟩ := admissible_epsilon eb
    have J := (nuVal_mem_nuSet hR b1 bA bi M.le).1.1
    have SS := (phase_lt_mul_omega b1.pos (B y yY).1)
    have S1 : outerVal b (d y).u+1≤b*ω := Order.add_one_le_of_lt SS
    have next := (nuVal_le_nuVal_iff hR b1 bA bi (S1.trans Hb) Hb).2 S1
    unfold blockJBar at P
    rw [if_pos M] at P
    exact ⟨J.trans P.1,P.2.trans_le next⟩
  have pair (x : O) (xY : x∈Y) (y : O) (yY : y∈Y) (xy : x<y) :
      f x<f y ∧ (R 1 x y ↔ R 1 (f x) (f y)) ∧ (R 2 x y ↔ R 2 (f x) (f y)) := by
    have X := C x xY
    have W := C y yY
    have E : point R a (d x)<point R a (d y) := by rwa [X.2.2,W.2.2]
    simpa only [X.2.2,W.2.2] using
      phase_point_pair_rebase hR aA bA ea eb Ha Hb X.1 (B x xY) W.1 (B y yY) X.2.1 W.2.1 E
  have gatesA (y : O) (yY : y∈Y) :
      point R a (d y)<nuVal R a (outerVal a (d y).u+1) ∧
      nuVal R a (outerVal a (d y).u+1)≤nuVal R a (a*ω) := by
    have G := (C y yY)
    have before := phase_lt_mul_omega p G.1.1
    obtain ⟨a1,ai⟩ := admissible_epsilon ea
    have bh := Order.add_one_le_of_lt before
    have L := ((add_lt_add_iff_left _).2 G.2.1).trans_eq (phase_cap_exact hR aA ea Ha G.1.1)
    exact ⟨L,(nuVal_le_nuVal_iff hR a1 aA ai (bh.trans Ha) Ha).2 bh⟩
  have gatesB (y : O) (yY : y∈Y) :
      f y<nuVal R b (outerVal b (d y).u+1) ∧
      nuVal R b (outerVal b (d y).u+1)≤nuVal R b (b*ω) := by
    have A := (C y yY)
    have B' := B y yY
    have bb := (inBar_rebase hR aA bA ea eb A.1 B').1 A.2.1
    obtain ⟨b1,bi⟩ := admissible_epsilon eb
    have bh := Order.add_one_le_of_lt (phase_lt_mul_omega b1.pos B'.1)
    exact ⟨((add_lt_add_iff_left _).2 bb).trans_eq (phase_cap_exact hR bA eb Hb B'.1),
      (nuVal_le_nuVal_iff hR b1 bA bi (bh.trans Hb) Hb).2 bh⟩
  refine ⟨b,(le_max_left z m).trans_lt L,ba,eb,Hb,Pb,f,⟨fun x xY y yY xy=>(pair x xY y yY xy).1,?_,?_⟩,
    bounds,?_,?_,?_⟩
  · intro x xY y yY
    rcases lt_trichotomy x y with l|rfl|l
    · exact (pair x xY y yY l).2.1
    · exact iff_of_true ((laws hR).refl _) ((laws hR).refl _)
    · exact iff_of_false (fun r=>l.not_ge ((laws hR).le r))
        (fun r=>(pair y yY x xY l).1.not_ge ((laws hR).le r))
  · intro x xY y yY
    rcases lt_trichotomy x y with l|rfl|l
    · exact (pair x xY y yY l).2.2
    · exact iff_of_true (RnSerialCalibration.rows_refl hR (by decide) (by decide) _)
        (RnSerialCalibration.rows_refl hR (by decide) (by decide) _)
    · exact iff_of_false (fun r=>l.not_ge ((laws hR).le (rows2_rows1 hR r)))
        (fun r=>(pair y yY x xY l).1.not_ge ((laws hR).le (rows2_rows1 hR r)))
  · intro y yY
    have Q := C y yY
    nth_rw 1 [←Q.2.2]
    obtain ⟨ga,ga'⟩ := gatesA y yY
    obtain ⟨gb,gb'⟩ := gatesB y yY
    obtain ⟨a1,ai⟩ := admissible_epsilon ea
    obtain ⟨b1,bi⟩ := admissible_epsilon eb
    have ra := (phase_point_bar hR aA ea Ha Q.1 Q.2.1).1
    have bb := (inBar_rebase hR aA bA ea eb Q.1 (B y yY)).1 Q.2.1
    have rb := (phase_point_bar hR bA eb Hb (B y yY) bb).1
    exact (row_one_crosses_bar_iff_reaches_gate hR aA ea ra ga.le ga'
      (nuVal_mem_nuSet hR a1 aA ai Ha).1.2).trans
        ((phase_gate_rebase hR aA bA ea eb Ha Hb Q.1 (B y yY) Q.2.1).trans
          (row_one_crosses_bar_iff_reaches_gate hR bA eb rb gb.le gb'
            (nuVal_mem_nuSet hR b1 bA bi Hb).1.2).symm)
  · intro y yY u hu
    have Q := C y yY
    obtain ⟨ga,ga'⟩ := gatesA y yY
    have M := (phase_point_bar hR aA ea Ha Q.1 Q.2.1).1
    rw [←Q.2.2]
    exact row_two_never_crosses_bar hR aA ea M ga (ga'.trans hu)
  · intro y yY u hu
    have Q := C y yY
    obtain ⟨gb,gb'⟩ := gatesB y yY
    have bb := (inBar_rebase hR aA bA ea eb Q.1 (B y yY)).1 Q.2.1
    exact row_two_never_crosses_bar hR bA eb (phase_point_bar hR bA eb Hb (B y yY) bb).1 gb (gb'.trans hu)

#print axioms cofinal_first_phase_transfer_where
end
end LogicUnity.CrossRepo.DotWilkenBridgeDonorSelection
