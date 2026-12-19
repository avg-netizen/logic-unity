import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitRoom

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitTerminal
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon rel1 rel2)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonIncompressible RnCarlsonRow2Recurrence DotWilkenHeight
open HeightStopsTerminalCaps (nextEps)
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeNativeCycleLimitRoom
open RnSerialCalibration (rows_refl rows2_rows1)
noncomputable section
set_option maxHeartbeats 1400000

/-- One uniform support bound for the entire raw final bar at the
first cycle limit, not just its grid or a prescribed finite stage.
The donor's real native room is the only additional hypothesis. -/
theorem terminal_signed_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (H : idx a≤muVal R a) (S : Room R a r) (Y : Finset O)
    (Yb : ∀ y∈Y,nuVal R a (idx a)≤y ∧ y≤nuVal R a (idx a)+offset a r) :
    ∃ m<a, ∀ b : O, (ω:O)^b=b → m≤b → b≤a → kappaVal R b=b →
      idx b≤muVal R b → Room R b r →
      ∃ f : O→O, IsIsoOn R Y f ∧
        ∀ y∈Y, nuVal R b (idx b)≤f y ∧ f y≤nuVal R b (idx b)+offset b r := by
  let v := nuVal R a (idx a)
  let o := fun y : O=>y-v
  let q := fun y : O=>o y/a
  let s := fun y : O=>o y%a
  let g := fun y : O=>a*q y
  let p := fun y : O=>g y+kIndex (s y)
  have ap := (admissible_epsilon E).1.pos
  have aL : IsSuccLimit a := E ▸ isSuccLimit_omega0_opow ap
  have D (y) (hy : y∈Y) : v+o y=y := Ordinal.add_sub_cancel_of_le (Yb y hy).1
  have Q (y : O) : g y+s y=o y := Ordinal.div_add_mod (o y) a
  have Or (y) (hy : y∈Y) : o y≤offset a r := (add_le_add_iff_left v).1 ((D y hy).trans_le (Yb y hy).2)
  have sA (y) : s y<a := Ordinal.mod_lt _ ap.ne'
  have pA (y) : kIndex (s y)<a :=
    (lt_kappaVal_iff_kIndex_lt hR aA).1 ((sA y).trans_eq K.symm)
  have P (y) (hy : y∈Y) : p y<nextEps a := by
    have gc : g y<nextEps a := (le_self_add.trans_eq (Q y)).trans_lt
      ((Or y hy).trans_lt (offset_lt_next E S.1))
    exact (principal_of_eps (HeightStopsTerminalCaps.nextEps_isEps a)) gc
      ((pA y).trans (HeightStopsTerminalCaps.lt_nextEps a))
  let F : Finset O := insert (offset a r) (Y.image g ∪ Y.image p)
  have gF (y) (hy : y∈Y) : g y∈F :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy))
  have pF (y) (hy : y∈Y) : p y∈F :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
  have Fz (x) (hx : x∈F) : x<nextEps a := by
    rcases Finset.mem_insert.1 hx with rfl|Hx
    · exact offset_lt_next E S.1
    · rcases Finset.mem_union.1 Hx with L|L
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 L
        exact le_self_add.trans_lt (P y hy)
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 L
        exact P y hy
  obtain ⟨m,M,C⟩ := finite_signed_linked_chart E F Fz
  let height := fun y=>max (s y) (kIndex (s y))
  let j := Y.sup height
  have Ja : j<a := (Finset.sup_lt_iff ap).2 fun y _=>max_lt (sA y) (pA y)
  refine ⟨max m (j+1),max_lt M (aL.add_one_lt Ja),?_⟩
  intro b B Z BA KB HB SB
  let SetupB : Setup a b b := ⟨E,B,B,BA,le_rfl⟩
  obtain ⟨h,CH,L⟩ := C b B ((le_max_left _ _).trans Z) BA
  let w := nuVal R b (idx b)
  have sb (y) (hy : y∈Y) : s y<b :=
    ((le_max_left _ _).trans (Finset.le_sup (f:=height) hy)).trans_lt
      ((lt_add_one j).trans_le ((le_max_right _ _).trans Z))
  have pb (y) (hy : y∈Y) : kIndex (s y)<b :=
    ((le_max_right _ _).trans (Finset.le_sup (f:=height) hy)).trans_lt
      ((lt_add_one j).trans_le ((le_max_right _ _).trans Z))
  have HG (y) (hy : y∈Y) : b∣h (g y) :=
    (linked_dvd_mark SetupB (L _ (gF y hy))).1 (dvd_mul_right _ _)
  let f := fun y=>w+(h (g y)+s y)
  have qE (y) (hy : y∈Y) : ∃ t, h (g y)=b*t := HG y hy
  have LF (y) (hy : y∈Y) : Linked a b b (o y) (h (g y)+s y) := by
    rw [←Q y]
    exact linked_add SetupB (L _ (gF y hy)) (linked_const (sb y hy))
  have LE (y) (hy : y∈Y) : h (p y)=h (g y)+kIndex (s y) :=
    (linked_eq SetupB (L _ (pF y hy))
      (linked_add SetupB (L _ (gF y hy)) (linked_const (pb y hy)))).1 rfl
  have cut : h (offset a r)=offset b r :=
    (linked_eq SetupB (L _ (Finset.mem_insert_self _ _)) (offset_linked SetupB SB.1)).1 rfl
  have Bnd (y) (hy : y∈Y) : h (g y)+s y≤offset b r := by
    apply (linked_le SetupB (LF y hy) (offset_linked SetupB SB.1)).1
    exact Or y hy
  have Pair (x) (hx : x∈Y) (y) (hy : y∈Y) (xy : x<y) :
      f x<f y ∧ (R 1 x y ↔ R 1 (f x) (f y)) ∧ (R 2 x y ↔ R 2 (f x) (f y)) := by
    have Oxy : o x<o y := (add_lt_add_iff_left v).1 ((D x hx).trans_lt (xy.trans_eq (D y hy).symm))
    refine ⟨(add_lt_add_iff_left w).2 ((linked_compare SetupB (LF x hx) (LF y hy)).1 Oxy),?_⟩
    obtain ⟨i,I⟩ := qE x hx
    obtain ⟨j,J⟩ := qE y hy
    have Ix := L _ (gF x hx)
    have Jy := L _ (gF y hy)
    have first := CH.first _ (gF x hx) _ (pF y hy)
    rw [LE y hy,I,J] at first
    rw [I] at Ix
    rw [J] at Jy
    have aY := room_point_in_bar hR aA E K H S (Or y hy)
    have bY := room_point_in_bar hR (BA.trans_lt aA) B KB HB SB (Bnd y hy)
    rw [←Q y] at aY
    rw [J] at bY
    have P := native_bar_pair_linked hR aA (BA.trans_lt aA) SetupB K KB H HB
      (sb x hx) (sb y hy) Ix Jy first
      ((Q x).trans_lt (Oxy.trans_eq (Q y).symm)) aY bY
    change (R 1 (v+(g x+s x)) (v+(g y+s y)) ↔ R 1 (w+(b*i+s x)) (w+(b*j+s y))) ∧
      (R 2 (v+(g x+s x)) (v+(g y+s y)) ↔ R 2 (w+(b*i+s x)) (w+(b*j+s y))) at P
    rw [Q x,Q y,D x hx,D y hy,←I,←J] at P
    exact P
  refine ⟨f,⟨fun x hx y hy xy=>(Pair x hx y hy xy).1,?_,?_⟩,
    fun y hy=>⟨le_self_add,(add_le_add_iff_left _).2 (Bnd y hy)⟩⟩
  · intro x hx y hy
    rcases lt_trichotomy x y with O|rfl|O
    · exact (Pair x hx y hy O).2.1
    · exact iff_of_true ((laws hR).refl _) ((laws hR).refl _)
    · exact iff_of_false (fun rr=>O.not_ge ((laws hR).le rr))
        (fun rr=>(Pair y hy x hx O).1.not_ge ((laws hR).le rr))
  · intro x hx y hy
    rcases lt_trichotomy x y with O|rfl|O
    · exact (Pair x hx y hy O).2.2
    · exact iff_of_true (rows_refl hR (by decide) (by decide) _) (rows_refl hR (by decide) (by decide) _)
    · exact iff_of_false (fun rr=>O.not_ge ((laws hR).le (rows2_rows1 hR rr)))
        (fun rr=>(Pair y hy x hx O).1.not_ge ((laws hR).le (rows2_rows1 hR rr)))

#print axioms terminal_signed_rebase
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitTerminal
