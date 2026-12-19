import LogicUnity.CrossRepo.DotWilkenBridgeNativeTowerSaturation
import LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
import LogicUnity.CrossRepo.DotWilkenBridgePowerCapBaseChange

/-!
# General Code-Indexed Room Climbing & Transfinite Second-Tower Climb

Generalizes the native cycle-limit room-climbing engine (`DotWilkenBridgeNativeCycleLimitRoom`,
`DotWilkenBridgeNativeCycleLimitTerminal`, `DotWilkenBridgeNativeCycleLimitAssembly`,
`DotWilkenBridgeNativeSecondTower`) from `ω^(a * ω)` to:
1. Arbitrary `EpsilonHull.Code`-defined successor exponents `ω^(atBase a t + 1)` (unconditionally,
   with no `SuccGrid` side condition), and
2. Arbitrary `EpsilonHull.Code`-defined non-`SuccGrid` limit exponents `ω^(atBase a t)`.

Key ingredient: `nonterminal_prefix_diagram_copy` replaces the polynomial-corridor prefix transfer
(`cofinal_poly_phase_transfer_where`) with a uniform support bound `m < a` for ANY finite set
`Y ⊆ [a, nuVal R a (atBase a t))`, using only `atBase b t ≤ muVal R b` at donors (no terminal guard
needed since every `x ∈ Y` is strictly nonterminal).

Applied along `veblenWith G η` (`G = Sec 1 RnTernaryVeblen.F ω`), this climbs `muVal R a` through
`a^ω * ω^η` for all `η < a` (including `a^ω * ω^n` at `φ(ω, n, i)` and `a^ω * ω^ω` at `φ(ω, ω, i)`),
reaching `a^(ω + 1) ≤ muVal R a` at every `a = Sec 1 RnTernaryVeblen.F (ω + 1) i ≤ nativeChainIndex 1`.
-/

namespace LogicUnity.CrossRepo.WilkenBridgeGeneralRoomClimbing
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 rel2 admissible_epsilon)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonIncompressible RnCarlsonRow2Recurrence DotWilkenHeight
open RnSerialCalibration (rows_refl rows2_rows1)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgeEpsilonHullWalls
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeAllNonterminalWidths
open DotWilkenBridgeBarAssembly DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeSecondTower
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open RnTernaryVeblen FiniteArityVeblen
noncomputable section
set_option maxHeartbeats 4000000

/-! ### Section 1: Universal Nonterminal Prefix Copy -/

/-- Uniform support bound for copying any finite subset `Y ⊆ [a, nuVal R a ξ)` where
`ξ = atBase a t ≤ muVal R a` (`Fits a k t`, `k < a`). Every point of `Y` lies in a strictly
nonterminal bar `ix x < ξ ≤ muVal R a`, so any donor `b ∈ [m, a]` with `atBase b t ≤ muVal R b`
receives an exact signed isomorphism `f : Y → [b, nuVal R b (atBase b t))` preserving the
bar-crossing `R 1` gate to `nuVal R a ξ` and excluding `R 2` across `nuVal R a ξ`. -/
theorem nonterminal_prefix_diagram_copy {R : Rows} (hR : presents (·≤2) false R)
    {a k : O} {t : Code} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (_k0 : 0<k) (ka : k<a) (T : Fits a k t)
    (H : atBase a t≤muVal R a)
    (Y : Finset O) (Ya : ∀ y∈Y, a≤y ∧ y<nuVal R a (atBase a t)) :
    ∃ m<a, ∀ b : O, (ω:O)^b=b → m≤b → b≤a → kappaVal R b=b →
      atBase b t≤muVal R b →
      ∃ f : O→O, IsIsoOn R Y f ∧
        (∀ y∈Y, b≤f y ∧ f y<nuVal R b (atBase b t)) ∧
        (∀ y∈Y, R 1 y (nuVal R a (atBase a t)) ↔ R 1 (f y) (nuVal R b (atBase b t))) ∧
        (∀ y∈Y, ∀ z, nuVal R a (atBase a t)≤z → ¬R 2 y z) := by
  classical
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have aL : IsSuccLimit a := E ▸ isSuccLimit_omega0_opow a1.pos
  have cE := nextEps_isEps a
  let ξ := atBase a t
  have ξc : ξ<nextEps a := by
    have L := linked_lt_next (⟨E,E,E,le_rfl,le_rfl⟩ : Setup a a a)
      ⟨t,fits_weaken ka.le T,rfl,rfl⟩
    exact L.1
  have vL : nuVal R a ξ≤lhVal a := (nuVal_mem_nuSet hR a1 aA ai H).1.2
  have ExistsBar (x) (hx : x∈Y) : ∃ i≤muVal R a, x∈blockJBar R a i :=
    (mem_compI_iff_exists_blockJBar hR a1 aA ai).1
      ⟨K.trans_le (Ya x hx).1,((Ya x hx).2.le).trans vL⟩
  let ix := fun x : O => if hx : x∈Y then (ExistsBar x hx).choose else 0
  have Xa (x) (hx : x∈Y) : ix x≤muVal R a ∧ x∈blockJBar R a (ix x) := by
    simp only [ix,dif_pos hx]
    exact (ExistsBar x hx).choose_spec
  have ix_lt_ξ (x) (hx : x∈Y) : ix x<ξ := by
    by_contra! ge
    have lv : nuVal R a ξ≤nuVal R a (ix x) :=
      (nuVal_le_nuVal_iff hR a1 aA ai H (Xa x hx).1).2 ge
    have bx : nuVal R a (ix x)≤x := DotWilkenBridgeNativeCellFold.in_bar_lower (Xa x hx).2
    exact (Ya x hx).2.not_ge (lv.trans bx)
  have ix_lt_mu (x) (hx : x∈Y) : ix x<muVal R a := (ix_lt_ξ x hx).trans_le H
  let s := fun x : O => nuVal R a (ix x)
  let d := fun x : O => x-s x
  let i := fun x : O => d x/a
  let r := fun x : O => d x%a
  let g := fun x : O => a*i x
  let u := fun x : O => g x+kIndex (r x)
  let w := fun x : O => nuWidth R a (ix x)
  have DX (x) (hx : x∈Y) : s x+d x=x :=
    Ordinal.add_sub_cancel_of_le (DotWilkenBridgeNativeCellFold.in_bar_lower (Xa x hx).2)
  have Q (x) : g x+r x=d x := Ordinal.div_add_mod _ _
  have Cwidth (x) (hx : x∈Y) : w x<nextEps a :=
    nonterminal_width_lt_next hR aA E K (ix_lt_mu x hx) ((ix_lt_ξ x hx).trans ξc)
  have Dx (x) (hx : x∈Y) : d x<w x := by
    have F := (Xa x hx).2
    unfold blockJBar at F
    rw [if_pos (ix_lt_mu x hx),←nuWidth_endpoint hR aA E (ix_lt_mu x hx)] at F
    exact (add_lt_add_iff_left _).1 ((DX x hx).trans_lt F.2)
  have rA (x) : r x<a := Ordinal.mod_lt _ a1.pos.ne'
  have dA (x) : kIndex (r x)<a :=
    (lt_kappaVal_iff_kIndex_lt hR aA).1 ((rA x).trans_eq K.symm)
  have gC (x) (hx : x∈Y) : g x<nextEps a :=
    (le_self_add.trans_eq (Q x)).trans_lt ((Dx x hx).trans (Cwidth x hx))
  have uC (x) (hx : x∈Y) : u x<nextEps a :=
    (principal_of_eps cE) (gC x hx) ((dA x).trans (lt_nextEps a))
  let F : Finset O := insert ξ (((Y.image ix ∪ Y.image g) ∪ Y.image u) ∪ Y.image w)
  have ξF : ξ∈F := Finset.mem_insert_self _ _
  have fromUnion {x : O} (hx : x∈(((Y.image ix ∪ Y.image g) ∪ Y.image u) ∪ Y.image w)) :
      x∈F := Finset.mem_insert_of_mem hx
  have xF (x) (hx : x∈Y) : ix x∈F := fromUnion
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))))
  have gF (x) (hx : x∈Y) : g x∈F := fromUnion
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))))
  have uF (x) (hx : x∈Y) : u x∈F := fromUnion
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  have wF (x) (hx : x∈Y) : w x∈F := fromUnion
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  have Fc (x) (hx : x∈F) : x<nextEps a := by
    simp only [F,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hx
    rcases hx with rfl|(((⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)
    · exact ξc
    · exact (ix_lt_ξ y hy).trans ξc
    · exact gC y hy
    · exact uC y hy
    · exact Cwidth y hy
  obtain ⟨m,ma,Chart⟩ := finite_signed_linked_chart E F Fc
  let hgt := fun y => max (r y) (kIndex (r y))
  let j := Y.sup hgt
  have ja : j<a := (Finset.sup_lt_iff a1.pos).2 fun y _ => max_lt (rA y) (dA y)
  refine ⟨max m (max k (j+1)), max_lt ma (max_lt ka (aL.add_one_lt ja)), ?_⟩
  intro b B Z BA KB HB
  have bA := BA.trans_lt aA
  obtain ⟨b1,bi⟩ := admissible_epsilon B
  let SB : Setup a b b := ⟨E,B,B,BA,le_rfl⟩
  have mb : m≤b := (le_max_left _ _).trans Z
  have kb : k≤b := ((le_max_left _ _).trans (le_max_right _ _)).trans Z
  have jb : j<b := (lt_add_one j).trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans Z))
  obtain ⟨h,CH,LF⟩ := Chart b B mb BA
  let ζ := atBase b t
  have Lξ : Linked a b b ξ ζ := ⟨t,fits_weaken kb T,rfl,rfl⟩
  have hξ : h ξ = ζ := (linked_eq SB (LF _ ξF) Lξ).1 rfl
  let ix' := fun x : O => h (ix x)
  have ix'_lt_ζ (x) (hx : x∈Y) : ix' x<ζ := hξ ▸ (CH.order _ (xF x hx) _ ξF).1 (ix_lt_ξ x hx)
  have ix'_lt_mu (x) (hx : x∈Y) : ix' x<muVal R b := (ix'_lt_ζ x hx).trans_le HB
  have rb (x) (hx : x∈Y) : r x<b :=
    ((le_max_left _ _).trans (Finset.le_sup (f:=hgt) hx)).trans_lt jb
  have kb' (x) (hx : x∈Y) : kIndex (r x)<b :=
    ((le_max_right _ _).trans (Finset.le_sup (f:=hgt) hx)).trans_lt jb
  have Ucomp (x) (hx : x∈Y) : h (u x)=h (g x)+kIndex (r x) :=
    (linked_eq SB (LF _ (uF x hx))
      (linked_add SB (LF _ (gF x hx)) (linked_const (kb' x hx)))).1 rfl
  have wcomp (x) (hx : x∈Y) : h (w x)=nuWidth R b (ix' x) :=
    (linked_eq SB (LF _ (wF x hx))
      (linked_native_width hR aA bA SB b1 K KB (LF _ (xF x hx))
        (ix_lt_mu x hx) (ix'_lt_mu x hx))).1 rfl
  have grdB (x) (hx : x∈Y) : b∣h (g x) :=
    (linked_dvd_mark SB (LF _ (gF x hx))).1 (dvd_mul_right _ _)
  let i' := fun x => h (g x)/b
  have I' (x) (hx : x∈Y) : b*i' x=h (g x) := by
    have Q' := Ordinal.div_add_mod (h (g x)) b
    rw [Ordinal.mod_eq_zero_of_dvd (grdB x hx),add_zero] at Q'
    exact Q'
  let d' := fun x => h (g x)+r x
  let f := fun x => nuVal R b (ix' x)+d' x
  have FX (x) (hx : x∈Y) : f x=nuVal R b (ix' x)+(b*i' x+r x) := by
    change nuVal R b (ix' x)+(h (g x)+r x)=_
    rw [I' x hx]
  have Ld (x) (hx : x∈Y) : Linked a b b (d x) (d' x) := by
    rw [←Q x]
    exact linked_add SB (LF _ (gF x hx)) (linked_const (rb x hx))
  have d'W (x) (hx : x∈Y) : d' x<nuWidth R b (ix' x) :=
    ((linked_compare SB (Ld x hx) (LF _ (wF x hx))).1 (Dx x hx)).trans_eq (wcomp x hx)
  have By (x) (hx : x∈Y) : f x∈blockJBar R b (ix' x) := by
    unfold blockJBar
    rw [if_pos (ix'_lt_mu x hx),←nuWidth_endpoint hR bA B (ix'_lt_mu x hx)]
    exact ⟨le_self_add,(add_lt_add_iff_left _).2 (d'W x hx)⟩
  have gate (x) (hx : x∈Y) :
      R 1 x (nuVal R a (ix x+1)) ↔ R 1 (f x) (nuVal R b (ix' x+1)) := by
    have Cg := LF _ (gF x hx)
    rw [←I' x hx] at Cg
    have cq : rel1 a (a*i x) (nuWidth R a (ix x)) ↔
        rel1 b (b*i' x) (nuWidth R b (ix' x)) := by
      have Q' := CH.first _ (gF x hx) _ (wF x hx)
      rw [←I' x hx,wcomp x hx] at Q'
      exact Q'
    have F' := gate_respects_linked_floor hR aA bA SB K KB (ix_lt_mu x hx) (ix'_lt_mu x hx)
      (rb x hx) Cg ((Q x).trans_lt (Dx x hx))
      (((congrArg (·+r x) (I' x hx))).trans_lt (d'W x hx)) cq
    change (R 1 (s x+(g x+r x)) _ ↔ R 1 (nuVal R b (ix' x)+(b*i' x+r x)) _) at F'
    rw [Q x,DX x hx,←FX x hx] at F'
    exact F'
  have crossOrder (x y) (hx : x∈Y) (hy : y∈Y) (M : ix x < ix y) : x<y := by
    have X := (Xa x hx).2
    unfold blockJBar at X
    rw [if_pos (ix_lt_mu x hx)] at X
    have B' := Order.add_one_le_of_lt M
    exact X.2.trans_le (((nuVal_le_nuVal_iff hR a1 aA ai (B'.trans (Xa y hy).1) (Xa y hy).1).2 B').trans
      (DotWilkenBridgeNativeCellFold.in_bar_lower (Xa y hy).2))
  have pair (x y) (hx : x∈Y) (hy : y∈Y) (xy : x<y) :
      f x<f y ∧ (R 1 x y ↔ R 1 (f x) (f y)) ∧ (R 2 x y ↔ R 2 (f x) (f y)) := by
    rcases lt_trichotomy (ix x) (ix y) with M|M|M
    · have M' : ix' x < ix' y := (CH.order _ (xF x hx) _ (xF y hy)).1 M
      have C := distinct_bar_pair_rebase hR aA bA E B M M' (Xa y hy).1
        (ix'_lt_mu y hy).le (Xa x hx).2 (Xa y hy).2 (By x hx) (By y hy) (gate x hx)
      exact C.2
    · have M' : ix' x = ix' y := congrArg h M
      have Dxy : d x<d y := by
        have T' := (DX x hx).trans_lt (xy.trans_eq (DX y hy).symm)
        change nuVal R a (ix x)+d x<nuVal R a (ix y)+d y at T'
        rw [M] at T'
        exact (add_lt_add_iff_left _).1 T'
      have Pxy := (linked_compare SB (Ld x hx) (Ld y hy)).1 Dxy
      have ord : f x<f y := by
        change nuVal R b (ix' x)+d' x<nuVal R b (ix' y)+d' y
        rw [M']
        exact (add_lt_add_iff_left _).2 Pxy
      have Cx := LF _ (gF x hx)
      have Cy := LF _ (gF y hy)
      rw [←I' x hx] at Cx
      rw [←I' y hy] at Cy
      have S1 := CH.first _ (gF x hx) _ (uF y hy)
      rw [Ucomp y hy,←I' x hx,←I' y hy] at S1
      have Ya' : nuVal R a (ix y)+(g y+r y)∈blockJBar R a (ix y) := by
        change s y+(g y+r y)∈_
        rw [Q y,DX y hy]
        exact (Xa y hy).2
      have Yb' := By y hy
      rw [FX y hy] at Yb'
      have cmp := native_bar_pair_linked hR aA bA SB K KB (Xa y hy).1 (ix'_lt_mu y hy).le
        (rb x hx) (rb y hy) Cx Cy S1 ((Q x).trans_lt (Dxy.trans_eq (Q y).symm)) Ya' Yb'
      change (R 1 (nuVal R a (ix y)+(g x+r x)) (nuVal R a (ix y)+(g y+r y)) ↔
          R 1 (nuVal R b (ix' y)+(b*i' x+r x)) (nuVal R b (ix' y)+(b*i' y+r y))) ∧
        (R 2 (nuVal R a (ix y)+(g x+r x)) (nuVal R a (ix y)+(g y+r y)) ↔
          R 2 (nuVal R b (ix' y)+(b*i' x+r x)) (nuVal R b (ix' y)+(b*i' y+r y))) at cmp
      rw [←M,←M',Q x,Q y] at cmp
      have Apx : nuVal R a (ix x)+d x=x := DX x hx
      have Apy : nuVal R a (ix x)+d y=y := by rw [M]; exact DX y hy
      have Bpx := (FX x hx).symm
      have Bpy : nuVal R b (ix' x)+(b*i' y+r y)=f y := by rw [M']; exact (FX y hy).symm
      rw [Apx,Apy,Bpx,Bpy] at cmp
      exact ⟨ord,cmp⟩
    · exact False.elim (xy.not_gt (crossOrder y x hy hx M))
  refine ⟨f,⟨fun x hx y hy xy => (pair x y hx hy xy).1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx y hy
    rcases lt_trichotomy x y with O|rfl|O
    · exact (pair x y hx hy O).2.1
    · exact iff_of_true ((laws hR).refl _) ((laws hR).refl _)
    · exact iff_of_false (fun rr => O.not_ge ((laws hR).le rr))
        (fun rr => (pair y x hy hx O).1.not_ge ((laws hR).le rr))
  · intro x hx y hy
    rcases lt_trichotomy x y with O|rfl|O
    · exact (pair x y hx hy O).2.2
    · exact iff_of_true (rows_refl hR (by decide) (by decide) _)
        (rows_refl hR (by decide) (by decide) _)
    · exact iff_of_false (fun rr => O.not_ge ((laws hR).le (rows2_rows1 hR rr)))
        (fun rr => (pair y x hy hx O).1.not_ge ((laws hR).le (rows2_rows1 hR rr)))
  · intro y hy
    have B' := By y hy
    unfold blockJBar at B'
    rw [if_pos (ix'_lt_mu y hy)] at B'
    have lo : b ≤ f y := by
      have nb := (nuVal_mem_nuSet hR b1 bA bi (ix'_lt_mu y hy).le).1.1
      rw [KB] at nb
      exact nb.trans B'.1
    have hi : f y < nuVal R b ζ :=
      B'.2.trans_le ((nuVal_le_nuVal_iff hR b1 bA bi
        ((Order.add_one_le_of_lt (ix'_lt_ζ y hy)).trans HB) HB).2
          (Order.add_one_le_of_lt (ix'_lt_ζ y hy)))
    exact ⟨lo,hi⟩
  · intro y hy
    have Xa' := (Xa y hy).2
    unfold blockJBar at Xa'
    rw [if_pos (ix_lt_mu y hy)] at Xa'
    have Xb' := By y hy
    unfold blockJBar at Xb'
    rw [if_pos (ix'_lt_mu y hy)] at Xb'
    have ga : nuVal R a (ix y+1)≤nuVal R a ξ :=
      (nuVal_le_nuVal_iff hR a1 aA ai ((Order.add_one_le_of_lt (ix_lt_ξ y hy)).trans H) H).2
        (Order.add_one_le_of_lt (ix_lt_ξ y hy))
    have gb : nuVal R b (ix' y+1)≤nuVal R b ζ :=
      (nuVal_le_nuVal_iff hR b1 bA bi ((Order.add_one_le_of_lt (ix'_lt_ζ y hy)).trans HB) HB).2
        (Order.add_one_le_of_lt (ix'_lt_ζ y hy))
    have wL : nuVal R b ζ≤lhVal b := (nuVal_mem_nuSet hR b1 bA bi HB).1.2
    exact (row_one_crosses_bar_iff_reaches_gate hR aA E (ix_lt_mu y hy) Xa'.2.le ga vL).trans
      ((gate y hy).trans
        (row_one_crosses_bar_iff_reaches_gate hR bA B (ix'_lt_mu y hy) Xb'.2.le gb wL).symm)
  · intro y hy z hz
    have Xa' := (Xa y hy).2
    unfold blockJBar at Xa'
    rw [if_pos (ix_lt_mu y hy)] at Xa'
    have ga : nuVal R a (ix y+1)≤z :=
      ((nuVal_le_nuVal_iff hR a1 aA ai ((Order.add_one_le_of_lt (ix_lt_ξ y hy)).trans H) H).2
        (Order.add_one_le_of_lt (ix_lt_ξ y hy))).trans hz
    exact row_two_never_crosses_bar hR aA E (ix_lt_mu y hy) Xa'.2 ga

/-! ### Section 2: General Bar Room-Climbing Engine -/

/-- General native room predicate at index `ξ` with base bar offset `off`. -/
def RoomGen (R : Rows) (a ξ off r : O) : Prop :=
  r<a ∧ nuVal R a ξ+(off+r)≤lhVal a

theorem general_room_terminal_rebase {R : Rows} (hR : presents (·≤2) false R)
    {a k r : O} {t : Code} {off : O → O}
    (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (ka : k<a) (H : atBase a t≤muVal R a)
    (OffNext : off a<nextEps a)
    (OffLinked : ∀ b : O, (ω:O)^b=b → k≤b → b≤a → kappaVal R b=b →
      atBase b t≤muVal R b → Linked a b b (off a) (off b))
    (InBarA : ∀ x≤off a+r, nuVal R a (atBase a t)+x∈blockJBar R a (atBase a t))
    (InBarB : ∀ b : O, (ω:O)^b=b → k≤b → b≤a → kappaVal R b=b →
      atBase b t≤muVal R b → RoomGen R b (atBase b t) (off b) r →
      ∀ x≤off b+r, nuVal R b (atBase b t)+x∈blockJBar R b (atBase b t))
    (S : RoomGen R a (atBase a t) (off a) r)
    (Y : Finset O) (Yb : ∀ y∈Y, nuVal R a (atBase a t)≤y ∧ y≤nuVal R a (atBase a t)+(off a+r)) :
    ∃ m<a, ∀ b : O, (ω:O)^b=b → m≤b → b≤a → kappaVal R b=b →
      atBase b t≤muVal R b → RoomGen R b (atBase b t) (off b) r →
      ∃ f : O→O, IsIsoOn R Y f ∧
        ∀ y∈Y, nuVal R b (atBase b t)≤f y ∧ f y≤nuVal R b (atBase b t)+(off b+r) := by
  let v := nuVal R a (atBase a t)
  let o := fun y : O => y-v
  let q := fun y : O => o y/a
  let s := fun y : O => o y%a
  let g := fun y : O => a*q y
  let p := fun y : O => g y+kIndex (s y)
  have ap := (admissible_epsilon E).1.pos
  have aL : IsSuccLimit a := E ▸ isSuccLimit_omega0_opow ap
  have cE := nextEps_isEps a
  have offR_next : off a+r<nextEps a :=
    (principal_of_eps cE) OffNext (S.1.trans (lt_nextEps a))
  have D (y) (hy : y∈Y) : v+o y=y := Ordinal.add_sub_cancel_of_le (Yb y hy).1
  have Q (y : O) : g y+s y=o y := Ordinal.div_add_mod (o y) a
  have Or (y) (hy : y∈Y) : o y≤off a+r :=
    (add_le_add_iff_left v).1 ((D y hy).trans_le (Yb y hy).2)
  have sA (y) : s y<a := Ordinal.mod_lt _ ap.ne'
  have pA (y) : kIndex (s y)<a :=
    (lt_kappaVal_iff_kIndex_lt hR aA).1 ((sA y).trans_eq K.symm)
  have P (y) (hy : y∈Y) : p y<nextEps a := by
    have gc : g y<nextEps a := (le_self_add.trans_eq (Q y)).trans_lt
      ((Or y hy).trans_lt offR_next)
    exact (principal_of_eps cE) gc ((pA y).trans (lt_nextEps a))
  let F : Finset O := insert (off a+r) (Y.image g ∪ Y.image p)
  have gF (y) (hy : y∈Y) : g y∈F :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy))
  have pF (y) (hy : y∈Y) : p y∈F :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
  have Fz (x) (hx : x∈F) : x<nextEps a := by
    rcases Finset.mem_insert.1 hx with rfl|Hx
    · exact offR_next
    · rcases Finset.mem_union.1 Hx with L|L
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 L
        exact le_self_add.trans_lt (P y hy)
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 L
        exact P y hy
  obtain ⟨m,M,C⟩ := finite_signed_linked_chart E F Fz
  let height := fun y => max (s y) (kIndex (s y))
  let j := Y.sup height
  have Ja : j<a := (Finset.sup_lt_iff ap).2 fun y _ => max_lt (sA y) (pA y)
  refine ⟨max m (max k (j+1)), max_lt M (max_lt ka (aL.add_one_lt Ja)), ?_⟩
  intro b B Z BA KB HB SB
  let SetupB : Setup a b b := ⟨E,B,B,BA,le_rfl⟩
  have mb : m≤b := (le_max_left _ _).trans Z
  have kb : k≤b := ((le_max_left _ _).trans (le_max_right _ _)).trans Z
  have jb : j<b := (lt_add_one j).trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans Z))
  obtain ⟨h,CH,L⟩ := C b B mb BA
  let w := nuVal R b (atBase b t)
  have sb (y) (hy : y∈Y) : s y<b :=
    ((le_max_left _ _).trans (Finset.le_sup (f:=height) hy)).trans_lt jb
  have pb (y) (hy : y∈Y) : kIndex (s y)<b :=
    ((le_max_right _ _).trans (Finset.le_sup (f:=height) hy)).trans_lt jb
  have HG (y) (hy : y∈Y) : b∣h (g y) :=
    (linked_dvd_mark SetupB (L _ (gF y hy))).1 (dvd_mul_right _ _)
  let f := fun y => w+(h (g y)+s y)
  have qE (y) (hy : y∈Y) : ∃ u, h (g y)=b*u := HG y hy
  have LF (y) (hy : y∈Y) : Linked a b b (o y) (h (g y)+s y) := by
    rw [←Q y]
    exact linked_add SetupB (L _ (gF y hy)) (linked_const (sb y hy))
  have LE (y) (hy : y∈Y) : h (p y)=h (g y)+kIndex (s y) :=
    (linked_eq SetupB (L _ (pF y hy))
      (linked_add SetupB (L _ (gF y hy)) (linked_const (pb y hy)))).1 rfl
  have offR_linked : Linked a b b (off a+r) (off b+r) :=
    linked_add SetupB (OffLinked b B kb BA KB HB) (linked_const SB.1)
  have Bnd (y) (hy : y∈Y) : h (g y)+s y≤off b+r :=
    (linked_le SetupB (LF y hy) offR_linked).1 (Or y hy)
  have Pair (x) (hx : x∈Y) (y) (hy : y∈Y) (xy : x<y) :
      f x<f y ∧ (R 1 x y ↔ R 1 (f x) (f y)) ∧ (R 2 x y ↔ R 2 (f x) (f y)) := by
    have Oxy : o x<o y := (add_lt_add_iff_left v).1 ((D x hx).trans_lt (xy.trans_eq (D y hy).symm))
    refine ⟨(add_lt_add_iff_left w).2 ((linked_compare SetupB (LF x hx) (LF y hy)).1 Oxy),?_⟩
    obtain ⟨i,I⟩ := qE x hx
    obtain ⟨j',J⟩ := qE y hy
    have Ix := L _ (gF x hx)
    have Jy := L _ (gF y hy)
    have first := CH.first _ (gF x hx) _ (pF y hy)
    rw [LE y hy,I,J] at first
    rw [I] at Ix
    rw [J] at Jy
    have aY := InBarA (o y) (Or y hy)
    have bY := InBarB b B kb BA KB HB SB (h (g y)+s y) (Bnd y hy)
    rw [←Q y] at aY
    rw [J] at bY
    have P' := native_bar_pair_linked hR aA (BA.trans_lt aA) SetupB K KB H HB
      (sb x hx) (sb y hy) Ix Jy first
      ((Q x).trans_lt (Oxy.trans_eq (Q y).symm)) aY bY
    change (R 1 (v+(g x+s x)) (v+(g y+s y)) ↔ R 1 (w+(b*i+s x)) (w+(b*j'+s y))) ∧
      (R 2 (v+(g x+s x)) (v+(g y+s y)) ↔ R 2 (w+(b*i+s x)) (w+(b*j'+s y))) at P'
    rw [Q x,Q y,D x hx,D y hy,←I,←J] at P'
    exact P'
  refine ⟨f,⟨fun x hx y hy xy => (Pair x hx y hy xy).1, ?_, ?_⟩,
    fun y hy => ⟨le_self_add,(add_le_add_iff_left _).2 (Bnd y hy)⟩⟩
  · intro x hx y hy
    rcases lt_trichotomy x y with O|rfl|O
    · exact (Pair x hx y hy O).2.1
    · exact iff_of_true ((laws hR).refl _) ((laws hR).refl _)
    · exact iff_of_false (fun rr => O.not_ge ((laws hR).le rr))
        (fun rr => (Pair y hy x hx O).1.not_ge ((laws hR).le rr))
  · intro x hx y hy
    rcases lt_trichotomy x y with O|rfl|O
    · exact (Pair x hx y hy O).2.2
    · exact iff_of_true (rows_refl hR (by decide) (by decide) _)
        (rows_refl hR (by decide) (by decide) _)
    · exact iff_of_false (fun rr => O.not_ge ((laws hR).le (rows2_rows1 hR rr)))
        (fun rr => (Pair y hy x hx O).1.not_ge ((laws hR).le (rows2_rows1 hR rr)))

theorem general_room_prefix_copy {R : Rows} (hR : presents (·≤2) false R)
    {a k r : O} {t : Code} {off : O → O}
    (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (k0 : 0<k) (ka : k<a) (T : Fits a k t)
    (H : atBase a t≤muVal R a)
    (OffNext : off a<nextEps a)
    (OffLinked : ∀ b : O, (ω:O)^b=b → k≤b → b≤a → kappaVal R b=b →
      atBase b t≤muVal R b → Linked a b b (off a) (off b))
    (InBarA : ∀ x≤off a+r, nuVal R a (atBase a t)+x∈blockJBar R a (atBase a t))
    (InBarB : ∀ b : O, (ω:O)^b=b → k≤b → b≤a → kappaVal R b=b →
      atBase b t≤muVal R b → RoomGen R b (atBase b t) (off b) r →
      ∀ x≤off b+r, nuVal R b (atBase b t)+x∈blockJBar R b (atBase b t))
    (S : RoomGen R a (atBase a t) (off a) r)
    (Donor : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ kappaVal R b=b ∧
      atBase b t≤muVal R b ∧ RoomGen R b (atBase b t) (off b) r)
    (Y : Finset O) (Yb : ∀ y∈Y, a≤y ∧ y≤nuVal R a (atBase a t)+(off a+r)) :
    ∃ b<a, ∃ f : O→O, IsCovering R Y f ∧ ∀ y∈Y, f y<a := by
  let v := nuVal R a (atBase a t)
  let X := Y.filter (·<v)
  let U := Y.filter (v≤·)
  have Xb (y) (hy : y∈X) : a≤y ∧ y<v :=
    ⟨(Yb y (Finset.mem_filter.1 hy).1).1,(Finset.mem_filter.1 hy).2⟩
  have Ub (y) (hy : y∈U) : v≤y ∧ y≤v+(off a+r) :=
    ⟨(Finset.mem_filter.1 hy).2,(Yb y (Finset.mem_filter.1 hy).1).2⟩
  obtain ⟨m₁,m₁a,L₁⟩ := nonterminal_prefix_diagram_copy hR aA E K k0 ka T H X Xb
  obtain ⟨m₂,m₂a,L₂⟩ := general_room_terminal_rebase hR aA E K ka H OffNext OffLinked
    InBarA InBarB S U Ub
  obtain ⟨b,mb,ba,B,KB,HB,SB⟩ := Donor (max m₁ (max m₂ k)) (max_lt m₁a (max_lt m₂a ka))
  have bA := ba.trans aA
  have bI := admissible_epsilon B
  have kb : k≤b := ((le_max_right m₂ k).trans (le_max_right m₁ _)).trans mb.le
  obtain ⟨f,F,FB,Gate,NoA⟩ := L₁ b B ((le_max_left _ _).trans mb.le) ba.le KB HB
  obtain ⟨g,G,GB⟩ := L₂ b B (((le_max_left m₂ k).trans (le_max_right m₁ _)).trans mb.le) ba.le KB HB SB
  let w := nuVal R b (atBase b t)
  let j (y : O) := if y<v then f y else g y
  have jX (y) (hy : y∈X) : j y=f y := if_pos (Xb y hy).2
  have jU (y) (hy : y∈U) : j y=g y := if_neg (Ub y hy).1.not_gt
  have cross (x) (hx : x∈X) (y) (hy : y∈U) (rr : R 1 x y) : R 1 (f x) (g y) := by
    have Rg := (Gate x hx).1 ((laws hR).between rr (Xb x hx).2.le (Ub y hy).1)
    have Wg := InBarB b B kb ba.le KB HB SB (g y-w)
      ((add_le_add_iff_left _).1 ((Ordinal.add_sub_cancel_of_le (GB y hy).1).trans_le (GB y hy).2))
    rw [Ordinal.add_sub_cancel_of_le (GB y hy).1] at Wg
    exact (laws hR).trans Rg (bar_rowone hR bI.1 bA bI.2 HB Wg)
  have part (y) (hy : y∈Y) : y∈X ∨ y∈U :=
    (lt_or_ge y v).imp (fun W => Finset.mem_filter.2 ⟨hy,W⟩) (fun W => Finset.mem_filter.2 ⟨hy,W⟩)
  have top := SB.2.trans_lt (lhVal_lt_kappaVal_of_lt hR ba aA)
  rw [K] at top
  refine ⟨b,ba,j,⟨?_,?_,?_⟩,?_⟩
  · intro x hx y hy O
    rcases part x hx with xt|xt <;> rcases part y hy with yt|yt
    · rw [jX x xt,jX y yt]; exact F.1 x xt y yt O
    · rw [jX x xt,jU y yt]; exact (FB x xt).2.trans_le (GB y yt).1
    · exact False.elim (O.not_gt ((Xb y yt).2.trans_le (Ub x xt).1))
    · rw [jU x xt,jU y yt]; exact G.1 x xt y yt O
  · intro x hx y hy rr
    rcases part x hx with xt|xt <;> rcases part y hy with yt|yt
    · rw [jX x xt,jX y yt]; exact (F.2.1 x xt y yt).1 rr
    · rw [jX x xt,jU y yt]; exact cross x xt y yt rr
    · exact False.elim (((Xb y yt).2.trans_le (Ub x xt).1).not_ge ((laws hR).le rr))
    · rw [jU x xt,jU y yt]; exact (G.2.1 x xt y yt).1 rr
  · intro x hx y hy rr
    rcases part x hx with xt|xt <;> rcases part y hy with yt|yt
    · rw [jX x xt,jX y yt]; exact (F.2.2 x xt y yt).1 rr
    · exact False.elim (NoA x xt y (Ub y yt).1 rr)
    · exact False.elim (((Xb y yt).2.trans_le (Ub x xt).1).not_ge ((laws hR).le (rows2_rows1 hR rr)))
    · rw [jU x xt,jU y yt]; exact (G.2.2 x xt y yt).1 rr
  · intro y hy
    rcases part y hy with ht|ht
    · rw [jX y ht]; exact (FB y ht).2.trans_le (le_self_add : w≤w+(off b+r)) |>.trans top
    · rw [jU y ht]; exact (GB y ht).2.trans_lt top

theorem general_room_succ_of_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {a k r : O} {t : Code} {off : O → O}
    (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (k0 : 0<k) (ka : k<a) (T : Fits a k t)
    (H : atBase a t≤muVal R a)
    (OffNext : off a<nextEps a)
    (OffLinked : ∀ b : O, (ω:O)^b=b → k≤b → b≤a → kappaVal R b=b →
      atBase b t≤muVal R b → Linked a b b (off a) (off b))
    (InBarA : ∀ x≤off a+r, nuVal R a (atBase a t)+x∈blockJBar R a (atBase a t))
    (InBarB : ∀ b : O, (ω:O)^b=b → k≤b → b≤a → kappaVal R b=b →
      atBase b t≤muVal R b → RoomGen R b (atBase b t) (off b) r →
      ∀ x≤off b+r, nuVal R b (atBase b t)+x∈blockJBar R b (atBase b t))
    (S : RoomGen R a (atBase a t) (off a) r)
    (Donor : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ kappaVal R b=b ∧
      atBase b t≤muVal R b ∧ RoomGen R b (atBase b t) (off b) r) :
    RoomGen R a (atBase a t) (off a) (r+1) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have lim : IsSuccLimit a := E ▸ isSuccLimit_omega0_opow a1.pos
  let c := nuVal R a (atBase a t)+(off a+r)
  have C : c+1<Alexander313.Carlson.coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (S.2.trans_lt (lhVal_lt_coreBound aA))
  have base := (nuVal_mem_nuSet hR a1 aA ai H).1.1
  rw [K] at base
  have L : a≤c+1 := base.trans (le_self_add.trans le_self_add)
  have rr := DotWilkenBridgeRootedCover.cover_cut_from_unanchored hR aA E K L C
    (fun F Fz => by
      have B (x : O) (xF : x∈F) : a≤x ∧ x≤nuVal R a (atBase a t)+(off a+r) :=
        ⟨(Fz x xF).1,Order.lt_add_one_iff.1 (Fz x xF).2⟩
      obtain ⟨b,_,f,Hf,Fb⟩ := general_room_prefix_copy hR aA E K k0 ka T H OffNext OffLinked
        InBarA InBarB S Donor F B
      exact ⟨f,Hf,Fb⟩)
  have N : R 1 (kappaVal R a) (c+1) := by rwa [K]
  refine ⟨lim.add_one_lt S.1,?_⟩
  simpa only [c,add_assoc] using (kappaVal_spec hR aA).2.1.2 N

private theorem multiples_cofinal_gen {d i : O} (dp : 0<d) (ip : 0 < i)
    (D : d*ω∣i) :
    IsSuccLimit i ∧ ∀ x < i, ∃ w : O, x<d*w ∧ d*w < i := by
  obtain ⟨u,J⟩ := D
  have up : 0<u := pos_iff_ne_zero.2 (fun z => ip.ne' (by simpa only [z,mul_zero] using J))
  have E : d*(ω*u)=i := by rw [←mul_assoc,←J]
  have lm : IsSuccLimit ((ω:O)*u) := Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 up
  have cm (x : O) (xi : x < i) : ∃ w : O, x<d*w ∧ d*w < i := by
    obtain ⟨w,wi,xw⟩ := ((isNormal_mul_right dp).lt_iff_exists_lt (b:=x) lm).mp (xi.trans_eq E.symm)
    exact ⟨w,xw,((isNormal_mul_right dp).strictMono wi).trans_eq E⟩
  refine ⟨?_,cm⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit i with z|⟨j,e⟩|l
  · exact (ip.ne' z).elim
  · obtain ⟨w,X,W⟩ := cm j ((Order.lt_succ j).trans_eq e)
    exact ((Order.lt_succ_iff.1 (W.trans_eq e.symm)).not_gt X).elim
  · exact l

theorem general_room_by_omega_index {R : Rows} (hR : presents (·≤2) false R)
    (F : O→O) (FN : IsNormal F) (FE : ∀ i, (ω:O)^F i=F i)
    {k : O} (k0 : 0<k) (kF : ∀ i, k<F i)
    (t : Code) (tF : ∀ i, Fits (F i) k t)
    (FH : ∀ i, F i≤nativeChainIndex 1 → atBase (F i) t≤muVal R (F i))
    (off : O→O)
    (OffZero : ∀ i, F i≤nativeChainIndex 1 → RoomGen R (F i) (atBase (F i) t) (off (F i)) 0)
    (OffNext : ∀ i, F i≤nativeChainIndex 1 → off (F i)<nextEps (F i))
    (OffLinked : ∀ i, F i≤nativeChainIndex 1 → ∀ b : O, (ω:O)^b=b → k≤b → b≤F i →
      kappaVal R b=b → atBase b t≤muVal R b → Linked (F i) b b (off (F i)) (off b))
    (InBar : ∀ b r : O, b<A → (ω:O)^b=b → k≤b → kappaVal R b=b →
      atBase b t≤muVal R b → RoomGen R b (atBase b t) (off b) r →
      ∀ x≤off b+r, nuVal R b (atBase b t)+x∈blockJBar R b (atBase b t)) :
    ∀ r i : O, r<F i → F i≤nativeChainIndex 1 → (ω:O)^r∣i →
      (0<r → 0 < i) → RoomGen R (F i) (atBase (F i) t) (off (F i)) r := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r IH =>
    intro i ra ah DVD nz
    let a := F i
    have aA : a<A := ah.trans_lt (nativeChainIndex_lt_A 1)
    have E := FE i
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
    have H := FH i ah
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with z|⟨q,e⟩|lim
    · subst r
      exact OffZero i ah
    · subst r
      have qr : q<Order.succ q := Order.lt_succ q
      have qa : q<a := qr.trans ra
      have ip := nz (zero_le.trans_lt qr)
      have D : (ω:O)^q∣i := (opow_dvd_opow_of_le qr.le).trans DVD
      have S := IH q qr i qa ah D (fun _ => ip)
      rw [Order.succ_eq_add_one] at DVD ⊢
      refine general_room_succ_of_cofinal hR aA E K k0 (kF i) (tF i) H
        (OffNext i ah) (OffLinked i ah)
        (InBar a q aA E (kF i).le K H S)
        (fun b B kb ba KB HB SB => InBar b q (ba.trans_lt aA) B kb KB HB SB) S ?_
      have div : ((ω:O)^q*ω)∣i := by simpa only [opow_add_one] using DVD
      obtain ⟨il,cm⟩ := multiples_cofinal_gen (opow_pos q omega0_pos) ip div
      intro z za
      have t' : max z q<a := max_lt za qa
      obtain ⟨x,xi,px⟩ := (FN.lt_iff_exists_lt il).mp t'
      obtain ⟨w,xw,wi⟩ := cm x xi
      let j := (ω:O)^q*w
      have gd : max z q<F j := px.trans (FN.strictMono xw)
      have qj := (le_max_right z q).trans_lt gd
      have ja : F j<a := FN.strictMono wi
      have jh := ja.le.trans ah
      have jp : 0 < j := zero_le.trans_lt xw
      have Kj := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR jh (FE j)
      exact ⟨F j,(le_max_left z q).trans_lt gd,ja,FE j,Kj,FH j jh,
        IH q qr j qj jh ⟨w,rfl⟩ (fun _ => jp)⟩
    · refine ⟨ra,?_⟩
      let v := nuVal R a (atBase a t)
      change v+(off a+r)≤lhVal a
      rw [←add_assoc,(Ordinal.isNormal_add_right (v+off a)).apply_of_isSuccLimit lim]
      exact Ordinal.iSup_le fun s => by
        simpa only [add_assoc] using
          (IH s.1 s.2 i (s.2.trans ra) ah ((opow_dvd_opow_of_le s.2.le).trans DVD)
            (fun p => nz (p.trans s.2))).2

/-! ### Section 3: Successor-Exponent and Non-SuccGrid Limit-Exponent Instantiations -/

/-- General strict exceedance at a fixed point of a normal epsilon enumeration for ANY
`Code`-defined successor exponent `ω^(atBase a t_g + 1)`, with zero `SuccGrid` side conditions. -/
theorem strict_at_succ_code_of_normal_fixed {R : Rows} (hR : presents (·≤2) false R)
    (F : O→O) (FN : IsNormal F) (FE : ∀ i, (ω:O)^F i=F i)
    {k : O} (k1 : 1<k) (kF : ∀ i, k<F i)
    (t_g t_ξ : Code)
    (tgF : ∀ i, Fits (F i) k t_g)
    (tξF : ∀ i, Fits (F i) k t_ξ)
    (tξ_eq : ∀ b, (ω:O)^b=b → k≤b → atBase b t_ξ=(ω:O)^(atBase b t_g+1))
    (FH : ∀ i, F i≤nativeChainIndex 1 → atBase (F i) t_ξ≤muVal R (F i))
    {a : O} (fix : F a=a) (ah : a≤nativeChainIndex 1) :
    atBase a t_ξ < muVal R a := by
  have k0 : 0<k := zero_lt_one.trans k1
  have E : (ω:O)^a=a := by simpa only [fix] using FE a
  have a1 := (admissible_epsilon E).1
  have a0 := a1.pos
  have aA := ah.trans_lt (nativeChainIndex_lt_A 1)
  have aL : IsSuccLimit a := E ▸ isSuccLimit_omega0_opow a0
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  have ka : k<a := by simpa only [fix] using kF a
  have H : atBase a t_ξ≤muVal R a := by simpa only [fix] using FH a (fix.trans_le ah)
  let off : O → O := fun b => powerCap R b (atBase b t_g)
  have off_lt_next (i : O) (hi : F i≤nativeChainIndex 1) : off (F i)<nextEps (F i) := by
    let b := F i
    have Eb := FE i
    have bA := hi.trans_lt (nativeChainIndex_lt_A 1)
    have Kb := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR hi Eb
    have Hb : (ω:O)^(atBase b t_g+1)≤muVal R b := by
      rw [←tξ_eq b Eb (kF i).le]; exact FH i hi
    have hnt : (ω:O)^(atBase b t_g)<muVal R b :=
      ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le Hb
    have glt : (ω:O)^(atBase b t_g)<nextEps b := by
      have L := linked_lt_next (⟨Eb,Eb,Eb,le_rfl,le_rfl⟩ : Setup b b b)
        ⟨t_g,fits_weaken (kF i).le (tgF i),rfl,rfl⟩
      exact ((isNormal_opow one_lt_omega0).strictMono L.1).trans_eq (nextEps_isEps b)
    have W := nonterminal_width_lt_next hR bA Eb Kb hnt glt
    have eqW : off b = nuWidth R b ((ω:O)^(atBase b t_g)) := by
      have P := powerWidthIdx_mul hR bA Eb hnt
      rw [Kb] at P
      exact P
    exact eqW.trans_lt W
  have off_zero (i : O) (hi : F i≤nativeChainIndex 1) :
      RoomGen R (F i) (atBase (F i) t_ξ) (off (F i)) 0 := by
    let b := F i
    have Eb := FE i
    have bA := hi.trans_lt (nativeChainIndex_lt_A 1)
    obtain ⟨b1,bi⟩ := admissible_epsilon Eb
    have Kb := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR hi Eb
    have Hb := FH i hi
    have Hpow : (ω:O)^(atBase b t_g+1)≤muVal R b := (tξ_eq b Eb (kF i).le) ▸ Hb
    refine ⟨b1.pos,?_⟩
    rw [add_zero,tξ_eq b Eb (kF i).le]
    rcases Hpow.lt_or_eq with nt|term
    · have W := nuWidth_endpoint hR bA Eb nt
      rw [←powerWidthIdx_mul hR bA Eb nt,Kb] at W
      have cap : powerCap R b (atBase b t_g+1)=powerCap R b (atBase b t_g)+b :=
        powerCap_succ hR bA Eb nt
      have le1 : powerCap R b (atBase b t_g)≤b*powerWidthIdx R b (atBase b t_g+1) := by
        change powerCap R b (atBase b t_g)≤powerCap R b (atBase b t_g+1)
        rw [cap]; exact le_self_add
      have hsucc : nuVal R b ((ω:O)^(atBase b t_g+1)+1)≤lhVal b :=
        (nuVal_mem_nuSet hR b1 bA bi (Order.add_one_le_of_lt nt)).1.2
      exact (((add_le_add_iff_left _).2 le1).trans_eq W).trans hsucc
    · obtain ⟨d,_,D⟩ := terminal_succ_cap hR bA Eb term
      have J : off b≤terminalCap R b (atBase b t_g+1) := by
        change powerCap R b (atBase b t_g)≤_; rw [D]; exact le_self_add
      have vL := (nuVal_mem_nuSet hR b1 bA bi Hpow).1.2
      have W := (chart_adjunction hR bA Eb vL).2 J
      have U : liftChart R b (nuVal R b ((ω:O)^(atBase b t_g+1))) (off b) =
          nuVal R b ((ω:O)^(atBase b t_g+1))+off b := by
        change liftChart R (F i) (nuVal R (F i) ((ω:O)^(atBase b t_g+1)))
          (F i*powerWidthIdx R (F i) (atBase b t_g)) = _
        conv_lhs => rw [←add_zero (F i*powerWidthIdx R (F i) (atBase b t_g))]
        rw [lift_mul_add b1.pos,kappaVal_zero hR,add_zero,Kb]
        rfl
      exact U ▸ W
  have off_linked (i : O) (hi : F i≤nativeChainIndex 1) :
      ∀ b : O, (ω:O)^b=b → k≤b → b≤F i → kappaVal R b=b →
        atBase b t_ξ≤muVal R b → Linked (F i) b b (off (F i)) (off b) := by
    intro b B kb bF _ HB
    let c := F i
    have Ec := FE i
    have cA := hi.trans_lt (nativeChainIndex_lt_A 1)
    have bA := bF.trans_lt cA
    let SB : Setup c b b := ⟨Ec,B,B,bF,le_rfl⟩
    have b1 : 1<b := k1.trans_le kb
    have Lg : Linked c b b (atBase c t_g) (atBase b t_g) :=
      ⟨t_g,fits_weaken kb (tgF i),rfl,rfl⟩
    have hc : (ω:O)^(atBase c t_g)<muVal R c :=
      ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le
        ((tξ_eq c Ec (kF i).le) ▸ FH i hi)
    have hb : (ω:O)^(atBase b t_g)<muVal R b :=
      ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le
        ((tξ_eq b B kb) ▸ HB)
    exact linked_power_cap hR cA bA SB b1 _ _ Lg hc hb
  have in_bar (b r : O) (bA : b<A) (B : (ω:O)^b=b) (kb : k≤b) (KB : kappaVal R b=b)
      (HB : atBase b t_ξ≤muVal R b) (SB : RoomGen R b (atBase b t_ξ) (off b) r) :
      ∀ x≤off b+r, nuVal R b (atBase b t_ξ)+x∈blockJBar R b (atBase b t_ξ) := by
    intro x hx
    unfold blockJBar
    by_cases ht : atBase b t_ξ<muVal R b
    · rw [if_pos ht]
      have ht' : (ω:O)^(atBase b t_g+1)<muVal R b := (tξ_eq b B kb) ▸ ht
      have W := nuWidth_endpoint hR bA B ht'
      rw [←powerWidthIdx_mul hR bA B ht',KB] at W
      have cap : b*powerWidthIdx R b (atBase b t_g+1)=off b+b := powerCap_succ hR bA B ht'
      rw [cap] at W
      have q : x<off b+b := hx.trans_lt ((add_lt_add_iff_left _).2 SB.1)
      rw [tξ_eq b B kb]
      exact ⟨le_self_add,((add_lt_add_iff_left _).2 q).trans_eq W⟩
    · rw [if_neg ht]
      exact ⟨le_self_add,((add_le_add_iff_left _).2 hx).trans SB.2⟩
  have all_room : ∀ r<a, RoomGen R a (atBase a t_ξ) (off a) r := by
    intro r ra
    have d : (ω:O)^r∣a := E ▸ opow_dvd_opow_of_le ra.le
    simpa only [fix] using general_room_by_omega_index hR F FN FE k0 kF t_ξ tξF FH off
      off_zero off_lt_next off_linked in_bar r a (ra.trans_eq fix.symm)
      (fix.trans_le ah) d (fun _ => a0)
  by_contra! ge
  have term : (ω:O)^(atBase a t_g+1)=muVal R a :=
    (tξ_eq a E ka.le).symm.trans (le_antisymm H ge)
  have vL := (nuVal_mem_nuSet hR a1 aA (admissible_epsilon E).2 term.le).1.2
  have W : nuVal R a ((ω:O)^(atBase a t_g+1))+(off a+a)≤lhVal a := by
    rw [←add_assoc,(Ordinal.isNormal_add_right _).apply_of_isSuccLimit aL]
    exact Ordinal.iSup_le fun q => by
      have Rq := (all_room q.1 q.2).2
      rw [tξ_eq a E ka.le] at Rq
      simpa only [add_assoc] using Rq
  have U : liftChart R a (nuVal R a ((ω:O)^(atBase a t_g+1))) (off a+a) =
      nuVal R a ((ω:O)^(atBase a t_g+1))+(off a+a) := by
    unfold off powerCap
    conv_lhs => rw [←mul_add_one,←add_zero (a*(powerWidthIdx R a (atBase a t_g)+1))]
    rw [lift_mul_add a0,kappaVal_zero hR,add_zero,K,mul_add_one]
  have J : off a+a≤terminalCap R a (atBase a t_g+1) :=
    (chart_adjunction hR aA E vL).1 (U.trans_le W)
  obtain ⟨d,da,D⟩ := terminal_succ_cap hR aA E term
  rw [D] at J
  exact ((add_lt_add_iff_left (off a)).2 da).not_ge J

/-- General strict exceedance at a fixed point of a normal epsilon enumeration for ANY
`Code`-defined limit exponent `ω^(atBase a t_e)` whose relative wall avoids `SuccGrid`. -/
theorem strict_at_limit_code_of_normal_fixed {R : Rows} (hR : presents (·≤2) false R)
    (F : O→O) (FN : IsNormal F) (FE : ∀ i, (ω:O)^F i=F i)
    {k : O} (k1 : 1<k) (kF : ∀ i, k<F i)
    (t_e t_ξ : Code)
    (teF : ∀ i, Fits (F i) k t_e)
    (tξF : ∀ i, Fits (F i) k t_ξ)
    (tξ_eq : ∀ b, (ω:O)^b=b → k≤b → atBase b t_ξ=(ω:O)^(atBase b t_e))
    (te_lim : ∀ b, (ω:O)^b=b → k≤b → IsSuccLimit (atBase b t_e))
    (no_succ : ∀ b, (ω:O)^b=b → k≤b → ¬SuccGrid b (relativeWallIndex b (b*atBase b t_e)))
    (FH : ∀ i, F i≤nativeChainIndex 1 → atBase (F i) t_ξ≤muVal R (F i))
    {a : O} (fix : F a=a) (ah : a≤nativeChainIndex 1) :
    atBase a t_ξ < muVal R a := by
  have k0 : 0<k := zero_lt_one.trans k1
  have E : (ω:O)^a=a := by simpa only [fix] using FE a
  have a1 := (admissible_epsilon E).1
  have a0 := a1.pos
  have aA := ah.trans_lt (nativeChainIndex_lt_A 1)
  have aL : IsSuccLimit a := E ▸ isSuccLimit_omega0_opow a0
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ah E
  have ka : k<a := by simpa only [fix] using kF a
  have H : atBase a t_ξ≤muVal R a := by simpa only [fix] using FH a (fix.trans_le ah)
  let off : O → O := fun b => relativeWallIndex b (b*atBase b t_e)
  have off_lt_next (i : O) (_ : F i≤nativeChainIndex 1) : off (F i)<nextEps (F i) := by
    let b := F i
    have Eb := FE i
    have Sbb : Setup b b b := ⟨Eb,Eb,Eb,le_rfl,le_rfl⟩
    have Le : Linked b b b (atBase b t_e) (atBase b t_e) :=
      ⟨t_e,fits_weaken (kF i).le (teF i),rfl,rfl⟩
    exact (linked_lt_next Sbb (linked_wall Sbb (linked_mul_mark Sbb Le))).1
  have off_zero (i : O) (hi : F i≤nativeChainIndex 1) :
      RoomGen R (F i) (atBase (F i) t_ξ) (off (F i)) 0 := by
    let b := F i
    have Eb := FE i
    have bA := hi.trans_lt (nativeChainIndex_lt_A 1)
    obtain ⟨b1,bi⟩ := admissible_epsilon Eb
    have Kb := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR hi Eb
    have Hb := FH i hi
    have Hpow : (ω:O)^(atBase b t_e)≤muVal R b := (tξ_eq b Eb (kF i).le) ▸ Hb
    refine ⟨b1.pos,?_⟩
    rw [add_zero,tξ_eq b Eb (kF i).le]
    rcases Hpow.lt_or_eq with nt|term
    · have W := nuWidth_endpoint hR bA Eb nt
      rw [←powerWidthIdx_mul hR bA Eb nt,Kb] at W
      have cap := (nonterminal_limit_cap_exact hR bA Eb (te_lim b Eb (kF i).le) nt).2
        (no_succ b Eb (kF i).le)
      have le1 : off b≤b*powerWidthIdx R b (atBase b t_e) := by
        change off b≤powerCap R b (atBase b t_e); rw [cap]; exact le_self_add
      have hsucc : nuVal R b ((ω:O)^(atBase b t_e)+1)≤lhVal b :=
        (nuVal_mem_nuSet hR b1 bA bi (Order.add_one_le_of_lt nt)).1.2
      exact (((add_le_add_iff_left _).2 le1).trans_eq W).trans hsucc
    · obtain ⟨w,hw,lo,_⟩ := terminal_limit_root_wall hR bA Eb (te_lim b Eb (kF i).le) term
      have J : off b≤terminalCap R b (atBase b t_e) := by
        change relativeWallIndex (F i) (F i * atBase b t_e) ≤ _
        rw [←hw]; exact lo
      have vL := (nuVal_mem_nuSet hR b1 bA bi Hpow).1.2
      have W := (chart_adjunction hR bA Eb vL).2 J
      have divm : b*(off b/b)+off b%b=off b := Ordinal.div_add_mod (off b) b
      have rem_lt : off b%b<b := Ordinal.mod_lt _ b1.pos.ne'
      have U : liftChart R b (nuVal R b ((ω:O)^(atBase b t_e))) (off b) =
          nuVal R b ((ω:O)^(atBase b t_e))+b*(off b/b)+kappaVal R (off b%b) := by
        conv_lhs => rw [←divm]
        rw [lift_mul_add rem_lt,Kb]
      have rk : off b%b≤kappaVal R (off b%b) := le_kappaVal hR (rem_lt.trans bA)
      calc
        nuVal R b ((ω:O)^(atBase b t_e))+off b
          = nuVal R b ((ω:O)^(atBase b t_e))+b*(off b/b)+off b%b := by
            conv_lhs => rw [←divm]
            rw [add_assoc]
        _ ≤ nuVal R b ((ω:O)^(atBase b t_e))+b*(off b/b)+kappaVal R (off b%b) :=
            (add_le_add_iff_left _).2 rk
        _ = liftChart R b (nuVal R b ((ω:O)^(atBase b t_e))) (off b) := U.symm
        _ ≤ lhVal b := W
  have off_linked (i : O) (_ : F i≤nativeChainIndex 1) :
      ∀ b : O, (ω:O)^b=b → k≤b → b≤F i → kappaVal R b=b →
        atBase b t_ξ≤muVal R b → Linked (F i) b b (off (F i)) (off b) := by
    intro b B kb bF _ _
    let SB : Setup (F i) b b := ⟨FE i,B,B,bF,le_rfl⟩
    have Le : Linked (F i) b b (atBase (F i) t_e) (atBase b t_e) :=
      ⟨t_e,fits_weaken kb (teF i),rfl,rfl⟩
    exact linked_wall SB (linked_mul_mark SB Le)
  have in_bar (b r : O) (bA : b<A) (B : (ω:O)^b=b) (kb : k≤b) (KB : kappaVal R b=b)
      (HB : atBase b t_ξ≤muVal R b) (SB : RoomGen R b (atBase b t_ξ) (off b) r) :
      ∀ x≤off b+r, nuVal R b (atBase b t_ξ)+x∈blockJBar R b (atBase b t_ξ) := by
    intro x hx
    unfold blockJBar
    by_cases ht : atBase b t_ξ<muVal R b
    · rw [if_pos ht]
      have ht' : (ω:O)^(atBase b t_e)<muVal R b := (tξ_eq b B kb) ▸ ht
      have W := nuWidth_endpoint hR bA B ht'
      rw [←powerWidthIdx_mul hR bA B ht',KB] at W
      have cap : b*powerWidthIdx R b (atBase b t_e)=off b+b :=
        (nonterminal_limit_cap_exact hR bA B (te_lim b B kb) ht').2 (no_succ b B kb)
      rw [cap] at W
      have q : x<off b+b := hx.trans_lt ((add_lt_add_iff_left _).2 SB.1)
      rw [tξ_eq b B kb]
      exact ⟨le_self_add,((add_lt_add_iff_left _).2 q).trans_eq W⟩
    · rw [if_neg ht]
      exact ⟨le_self_add,((add_le_add_iff_left _).2 hx).trans SB.2⟩
  have all_room : ∀ r<a, RoomGen R a (atBase a t_ξ) (off a) r := by
    intro r ra
    have d : (ω:O)^r∣a := E ▸ opow_dvd_opow_of_le ra.le
    simpa only [fix] using general_room_by_omega_index hR F FN FE k0 kF t_ξ tξF FH off
      off_zero off_lt_next off_linked in_bar r a (ra.trans_eq fix.symm)
      (fix.trans_le ah) d (fun _ => a0)
  by_contra! ge
  have term : (ω:O)^(atBase a t_e)=muVal R a :=
    (tξ_eq a E ka.le).symm.trans (le_antisymm H ge)
  have vL := (nuVal_mem_nuSet hR a1 aA (admissible_epsilon E).2 term.le).1.2
  have W : nuVal R a ((ω:O)^(atBase a t_e))+(off a+a)≤lhVal a := by
    rw [←add_assoc,(Ordinal.isNormal_add_right _).apply_of_isSuccLimit aL]
    exact Ordinal.iSup_le fun q => by
      have Rq := (all_room q.1 q.2).2
      rw [tξ_eq a E ka.le] at Rq
      simpa only [add_assoc] using Rq
  have off_add_eq : off a+a=a*(off a/a+1) := by
    calc
      off a+a = (a*(off a/a)+off a%a)+a := congrArg (·+a) (Ordinal.div_add_mod (off a) a).symm
      _ = a*(off a/a)+a := by
        rw [add_assoc,(principal_of_eps E).add_eq_right (Ordinal.mod_lt _ a0.ne')]
      _ = a*(off a/a+1) := (mul_add_one _ _).symm
  have U : liftChart R a (nuVal R a ((ω:O)^(atBase a t_e))) (off a+a) =
      nuVal R a ((ω:O)^(atBase a t_e))+(off a+a) := by
    rw [off_add_eq]
    conv_lhs => rw [←add_zero (a*(off a/a+1))]
    rw [lift_mul_add a0,kappaVal_zero hR,add_zero,K]
  have J : off a+a≤terminalCap R a (atBase a t_e) :=
    (chart_adjunction hR aA E vL).1 (U.trans_le W)
  obtain ⟨w,hw,_,hi⟩ := terminal_limit_root_wall hR aA E (te_lim a E ka.le) term
  rw [hw] at hi
  exact hi.not_ge J

/-! ### Section 4: Codes and Non-SuccGrid Walls for the Second Tower `a^ω * ω^η` -/

/-- `Code` evaluating to `a * ω + η` at any epsilon `a` (`ω^a = a`). -/
def secondTowerExpCode (η : O) : Code :=
  .cons (.cons .mark (.low 1)) (.low η)

/-- `Code` evaluating to `ω^(a * ω + η) = a^ω * ω^η` at any epsilon `a` (`ω^a = a`). -/
def secondTowerCode (η : O) : Code :=
  .cons (secondTowerExpCode η) (.low 0)

theorem secondTowerExpCode_eval {a : O} (E : (ω:O)^a=a) (η : O) :
    atBase a (secondTowerExpCode η) = a*ω+η := by
  simp only [secondTowerExpCode,atBase]
  rw [E,opow_add_one,E]

theorem secondTowerCode_eval {a : O} (E : (ω:O)^a=a) (η : O) :
    atBase a (secondTowerCode η) = (ω:O)^(a*ω+η) := by
  simp only [secondTowerCode,atBase,add_zero,secondTowerExpCode_eval E]

theorem secondTower_power {a : O} (E : (ω:O)^a=a) (η : O) :
    (ω:O)^(a*ω+η) = a^ω*(ω:O)^η := by
  rw [opow_add,opow_mul,E]

theorem secondTowerExpCode_fits {a k η : O} (k1 : 1<k) (ηk : η<k) :
    Fits a k (secondTowerExpCode η) :=
  .cons (.cons .mark (.low k1) trivial (by simp [high])) (.low ηk) trivial (by simp [high])

theorem secondTowerCode_fits {a k η : O} (k1 : 1<k) (ηk : η<k) :
    Fits a k (secondTowerCode η) :=
  .cons (secondTowerExpCode_fits k1 ηk) (.low (zero_lt_one.trans k1)) trivial (by simp [high])

/-- For any epsilon `a` and any limit ordinal `η < a`, the relative wall at `a * (a * ω + η)`
is never a successor grid multiple of `a` (unconditionally, with no `a < infOp 1` assumption). -/
theorem not_succGrid_secondTower_limit {a η : O} (E : (ω:O)^a=a)
    (lim : IsSuccLimit η) (ηa : η<a) :
    ¬SuccGrid a (relativeWallIndex a (a*(a*ω+η))) := by
  have cE := nextEps_isEps a
  have ac := lt_nextEps a
  have wc : (ω:O)<nextEps a := (omega0_le_of_opow_self E).trans_lt ac
  obtain ⟨z,γ,hη,_⟩ := RnCarlsonRecurrence.exists_add_opow_last η lim.bot_lt
  have γ0 : 0<γ := by
    by_contra! le0
    have hz : γ=0 := le_antisymm le0 bot_le
    rw [hz,opow_zero] at hη
    exact (lim.add_one_lt (hη ▸ lt_add_one z)).ne hη.symm
  have γa : γ<a :=
    ((right_le_opow γ one_lt_omega0).trans (le_add_self.trans_eq hη.symm)).trans_lt ηa
  have e_lt_c : a*ω+η<nextEps a :=
    (principal_of_eps cE) ((epsMult₁₉ cE).1 ac wc) (ηa.trans ac)
  have ae_lt_c : a*(a*ω+η)<nextEps a := (epsMult₁₉ cE).1 ac e_lt_c
  have split : a*(a*ω+η)=(a*(a*ω)+a*z)+a*(ω:O)^γ := by
    rw [hη,mul_add,mul_add,add_assoc]
  have tail_lt_c : a*(ω:O)^γ<nextEps a :=
    (le_add_self.trans_eq split.symm).trans_lt ae_lt_c
  rw [split,relativeWall_add E (split ▸ ae_lt_c),
    relativeWall_principal_grid E tail_lt_c,relativeWall_lt_base E γa]
  have a_le_tail : a≤a*(ω:O)^γ+γ :=
    (Ordinal.le_mul_left a (opow_pos γ omega0_pos)).trans le_self_add
  rw [succGrid_add_large E a_le_tail]
  exact not_succGrid_add_small E γ0 γa

/-! ### Section 5: Transfinite Second-Tower Climb Along `veblenWith G η` up to `a^(ω + 1)` -/

theorem veblen_G_eps (η i : O) : (ω:O)^(veblenWith G η i)=veblenWith G η i := by
  rcases eq_zero_or_pos η with rfl|η0
  · rw [veblenWith_zero]; exact G_eps i
  · have h := veblenWith_veblenWith_of_lt G_normal η0 i
    rw [veblenWith_zero] at h
    rw [←h]; exact G_eps _

theorem strict_step_to_succ_opow {R : Rows} (hR : presents (·≤2) false R)
    {a e : O} (aA : a<A) (E : (ω:O)^a=a)
    (L : (ω:O)^e < muVal R a) : (ω:O)^(e+1) ≤ muVal R a := by
  obtain ⟨m,_,M⟩ := muVal_exists_opow hR aA E
  have P : e<m := (opow_lt_opow_iff_right one_lt_omega0).1 (L.trans_eq M)
  rw [M]
  exact (isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt P)

/-- Complete transfinite second-tower lower bound along `veblenWith G η` (`φ(ω, η, i)`):
for EVERY `η` and `i` with `η < veblenWith G η i ≤ nativeChainIndex 1`,
`a^ω * ω^η ≤ muVal R a` (equivalently `ω^(a * ω + η) ≤ muVal R a`). -/
theorem veblen_G_eta_second_tower {R : Rows} (hR : presents (·≤2) false R) :
    ∀ η i : O, η < veblenWith G η i → veblenWith G η i ≤ nativeChainIndex 1 →
      (veblenWith G η i)^ω * (ω:O)^η ≤ muVal R (veblenWith G η i) := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η IH =>
    intro i ηa ah
    let a := veblenWith G η i
    have E : (ω:O)^a=a := veblen_G_eps η i
    have aA : a<A := ah.trans_lt (nativeChainIndex_lt_A 1)
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl|⟨ζ,rfl⟩|lim
    · rw [opow_zero,mul_one,←idx_power E]
      simpa only [a,veblenWith_zero] using G_admits_limit hR i (by simpa only [veblenWith_zero] using ah)
    · rw [Order.succ_eq_add_one] at ηa ah ⊢
      change a^ω*(ω:O)^(ζ+1) ≤ muVal R a
      rw [←secondTower_power E (ζ+1),←add_assoc]
      apply strict_step_to_succ_opow hR aA E
      have fix_ζ : veblenWith G ζ a = a := by
        simpa only [a] using veblenWith_veblenWith_of_lt G_normal (Order.lt_succ ζ) i
      let F' : O → O := fun j => veblenWith G ζ ((ζ+2)+j)
      have FN' : IsNormal F' :=
        (isNormal_veblenWith G_normal ζ).comp (Ordinal.isNormal_add_right (ζ+2))
      have FE' : ∀ j, (ω:O)^F' j=F' j := fun j => veblen_G_eps ζ ((ζ+2)+j)
      have aL : IsSuccLimit a := E ▸ isSuccLimit_omega0_opow (admissible_epsilon E).1.pos
      have z2a : ζ+2<a := by
        rw [show ζ+2=(ζ+1)+1 by rw [add_assoc,one_add_one_eq_two]]
        exact aL.add_one_lt ηa
      have fix' : F' a = a := by
        change veblenWith G ζ ((ζ+2)+a)=a
        rw [(principal_of_eps E).add_eq_right z2a,fix_ζ]
      have z_lt_F' (j : O) : ζ<F' j := by
        have h1 : ζ<ζ+2 := by
          rw [show ζ+2=(ζ+1)+1 by rw [add_assoc,one_add_one_eq_two]]
          exact (lt_add_one ζ).trans (lt_add_one _)
        exact h1.trans_le (le_self_add.trans ((isNormal_veblenWith G_normal ζ).strictMono.id_le _))
      have FH' (j : O) (hj : F' j≤nativeChainIndex 1) :
          (ω:O)^(F' j*ω+ζ)≤muVal R (F' j) := by
        rw [secondTower_power (FE' j) ζ]
        exact IH ζ (Order.lt_succ ζ) ((ζ+2)+j) (z_lt_F' j) hj
      rcases Ordinal.zero_or_succ_or_isSuccLimit ζ with rfl|⟨ξ,rfl⟩|limζ
      · rw [add_zero]
        exact strict_at_cycle_limit_of_normal_fixed hR F' FN' FE'
          (fun j hj => by simpa only [idx,add_zero] using FH' j hj) fix' ah
      · rw [Order.succ_eq_add_one] at FH' z_lt_F' ⊢
        let k : O := ξ+2
        have k1 : 1<k := by
          have : (1:O)<2 := by norm_num
          exact this.trans_le (le_add_self : (2:O)≤ξ+2)
        have kF (j : O) : k<F' j := by
          have h1 : k<(ξ+1)+2 := by
            show ξ+2<(ξ+1)+2
            rw [add_assoc,show (1:O)+2=2+1 by norm_num,←add_assoc]
            exact lt_add_one (ξ+2)
          exact h1.trans_le (le_self_add.trans ((isNormal_veblenWith G_normal (Order.succ ξ)).strictMono.id_le _))
        have step := strict_at_succ_code_of_normal_fixed hR F' FN' FE' k1 kF
          (secondTowerExpCode ξ) (secondTowerCode (ξ+1))
          (fun _ => secondTowerExpCode_fits k1 (by
            change ξ<ξ+2
            rw [show (2:O)=1+1 by norm_num,←add_assoc]
            exact (lt_add_one ξ).trans (lt_add_one _)))
          (fun _ => secondTowerCode_fits k1 (by
            change ξ+1<ξ+2
            rw [show (2:O)=1+1 by norm_num,←add_assoc]
            exact lt_add_one (ξ+1)))
          (fun b Eb _ => by
            rw [secondTowerCode_eval Eb,secondTowerExpCode_eval Eb,add_assoc])
          (fun j hj => by
            rw [secondTowerCode_eval (FE' j)]
            exact FH' j hj)
          fix' ah
        rwa [secondTowerCode_eval E] at step
      · let k : O := ζ+1
        have k1 : 1<k := by
          have z1 : (1:O)<ζ := (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit limζ))
          exact z1.trans (lt_add_one ζ)
        have kF (j : O) : k<F' j := by
          have h1 : ζ+1<ζ+2 := by
            rw [show ζ+2=(ζ+1)+1 by rw [add_assoc,one_add_one_eq_two]]
            exact lt_add_one _
          exact h1.trans_le (le_self_add.trans ((isNormal_veblenWith G_normal ζ).strictMono.id_le _))
        have step := strict_at_limit_code_of_normal_fixed hR F' FN' FE' k1 kF
          (secondTowerExpCode ζ) (secondTowerCode ζ)
          (fun _ => secondTowerExpCode_fits k1 (lt_add_one ζ))
          (fun _ => secondTowerCode_fits k1 (lt_add_one ζ))
          (fun b Eb _ => by rw [secondTowerCode_eval Eb,secondTowerExpCode_eval Eb])
          (fun b Eb _ => by
            rw [secondTowerExpCode_eval Eb]
            exact isSuccLimit_add (b*ω) limζ)
          (fun b Eb kb => by
            rw [secondTowerExpCode_eval Eb]
            exact not_succGrid_secondTower_limit Eb limζ ((lt_add_one ζ).trans_le kb))
          (fun j hj => by
            rw [secondTowerCode_eval (FE' j)]
            exact FH' j hj)
          fix' ah
        rwa [secondTowerCode_eval E] at step
    · have eqSup : a^ω*(ω:O)^η = ⨆ ζ : Set.Iio η, a^ω*(ω:O)^ζ.1 := by
        exact ((Ordinal.isNormal_mul_right (opow_pos ω (admissible_epsilon E).1.pos)).comp
          (isNormal_opow one_lt_omega0)).apply_of_isSuccLimit lim
      change a^ω*(ω:O)^η ≤ muVal R a
      rw [eqSup]
      refine Ordinal.iSup_le fun ζ => ?_
      have fix_ζ : veblenWith G ζ.1 a = a := by
        simpa only [a] using veblenWith_veblenWith_of_lt G_normal ζ.2 i
      have hIH := IH ζ.1 ζ.2 a (by rw [fix_ζ]; exact ζ.2.trans ηa) (by rwa [fix_ζ])
      rwa [fix_ζ] at hIH

/-- Concrete finite second-tower landmarks: at every `a = veblenWith G n i ≤ nativeChainIndex 1`
(`φ(ω, n, i)`), `a^ω * ω^n ≤ muVal R a`. -/
theorem veblen_G_finite_second_tower {R : Rows} (hR : presents (·≤2) false R)
    (n : ℕ) (i : O) (ah : veblenWith G (n:O) i ≤ nativeChainIndex 1) :
    (veblenWith G (n:O) i)^ω * (ω:O)^(n:O) ≤ muVal R (veblenWith G (n:O) i) := by
  have na : (n:O)<veblenWith G (n:O) i :=
    (natCast_lt_omega0 n).trans_le (omega0_le_of_opow_self (veblen_G_eps (n:O) i))
  exact veblen_G_eta_second_tower hR (n:O) i na ah

/-- Concrete `ω`-level second-tower landmark: at every `a = veblenWith G ω i ≤ nativeChainIndex 1`
(`φ(ω, ω, i)`), `a^ω * ω^ω ≤ muVal R a`. -/
theorem veblen_G_omega_second_tower {R : Rows} (hR : presents (·≤2) false R)
    (i : O) (ah : veblenWith G ω i ≤ nativeChainIndex 1) :
    (veblenWith G ω i)^ω * (ω:O)^ω ≤ muVal R (veblenWith G ω i) := by
  have wa : (ω:O)<veblenWith G ω i := by
    have wle : (ω:O)≤veblenWith G ω i := omega0_le_of_opow_self (veblen_G_eps ω i)
    refine wle.lt_of_ne ?_
    intro eq
    have E := veblen_G_eps ω i
    rw [←eq] at E
    have hlt : (ω:O) < (ω:O)^ω := by
      simpa only [opow_one] using (isNormal_opow one_lt_omega0).strictMono one_lt_omega0
    exact hlt.ne' E
  exact veblen_G_eta_second_tower hR ω i wa ah

/-- Next ternary Veblen section `Sec 1 F (ω + 1)` (`φ(ω + 1, 0, i)`):
every `a = Sec 1 RnTernaryVeblen.F (ω + 1) i ≤ nativeChainIndex 1` satisfies
`a^(ω + 1) ≤ muVal R a`. -/
theorem sec_omega_succ_second_tower {R : Rows} (hR : presents (·≤2) false R)
    (i : O) (ah : Sec 1 RnTernaryVeblen.F (ω+1) i ≤ nativeChainIndex 1) :
    (Sec 1 RnTernaryVeblen.F (ω+1) i)^(ω+1) ≤ muVal R (Sec 1 RnTernaryVeblen.F (ω+1) i) := by
  let a := Sec 1 RnTernaryVeblen.F (ω+1) i
  have diag : veblenWith G a 0 = a := by
    have hEq : Sec 1 RnTernaryVeblen.F (ω+1) = deriv (fun α => veblenWith G α 0) := by
      rw [sec_eq_rangeHierarchy,LogicUnity.Lanes.AstraA6.rangeHierarchy_succ,←sec_eq_rangeHierarchy]
      rfl
    have ha : a = deriv (fun α => veblenWith G α 0) i := by
      simpa only [a] using congrFun hEq i
    have hN : IsNormal (fun α => veblenWith G α 0) :=
      isNormal_veblenWith_zero G_normal (admissible_epsilon (G_eps 0)).1.pos
    rw [ha]
    exact deriv_fp hN i
  have E : (ω:O)^a = a := by rw [←diag]; exact veblen_G_eps a 0
  have a1 := (admissible_epsilon E).1
  have aL : IsSuccLimit a := E ▸ isSuccLimit_omega0_opow a1.pos
  have eqSup : a^(ω+1) = ⨆ η : Set.Iio a, a^ω * (ω:O)^η.1 := by
    have hSup := ((Ordinal.isNormal_mul_right (opow_pos ω a1.pos)).comp
      (isNormal_opow one_lt_omega0)).apply_of_isSuccLimit aL
    dsimp [Function.comp] at hSup
    rw [opow_add_one,←hSup,E]
  change a^(ω+1) ≤ muVal R a
  rw [eqSup]
  refine Ordinal.iSup_le fun η => ?_
  have fix_η : veblenWith G η.1 a = a :=
    calc
      veblenWith G η.1 a = veblenWith G η.1 (veblenWith G a 0) := congrArg _ diag.symm
      _ = veblenWith G a 0 := veblenWith_veblenWith_of_lt G_normal η.2 0
      _ = a := diag
  have hIH := veblen_G_eta_second_tower hR η.1 a (by rw [fix_η]; exact η.2) (by rwa [fix_η])
  rwa [fix_η] at hIH

#print axioms nonterminal_prefix_diagram_copy
#print axioms general_room_terminal_rebase
#print axioms general_room_prefix_copy
#print axioms general_room_succ_of_cofinal
#print axioms general_room_by_omega_index
#print axioms strict_at_succ_code_of_normal_fixed
#print axioms strict_at_limit_code_of_normal_fixed
#print axioms not_succGrid_secondTower_limit
#print axioms veblen_G_eta_second_tower
#print axioms veblen_G_finite_second_tower
#print axioms veblen_G_omega_second_tower
#print axioms sec_omega_succ_second_tower
end
end LogicUnity.CrossRepo.WilkenBridgeGeneralRoomClimbing
