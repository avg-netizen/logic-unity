-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenBridgeNativePairFold; 200 of 222 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenBridgeCellFold
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCellFold

/-! # DotWilkenBridgeNativePairFold

8 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenBridgeNativePairFold:
`fold_native_pair`.
-/

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativePairFold

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 admissible_epsilon native_kappa_gt_one on_grid grid_mono)

open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible

open RnKappaIndex (laws)

open RnSerialCalibration (rows2_rows1 rows_le rows_refl)

open DotWilkenHeight DotWilkenBridgeBlockFold DotWilkenBridgeCellFold DotWilkenBridgeNativeCellFold

theorem bars_strict {R : Rows} (hR : presents (·≤2) false R)
    {α ξ ζ x y : O} (aA : α<A) (ep : (ω:O)^α=α)
    (ημ : ζ≤muVal R α) (lt : ξ<ζ) (X : x∈blockJBar R α ξ) (Y : y∈blockJBar R α ζ) :
    x<y := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have nt := lt.trans_le ημ
  rw [blockJBar,if_pos nt] at X
  have l := Order.add_one_le_of_lt lt
  exact X.2.trans_le (((nuVal_le_nuVal_iff hR a1 aA ai (l.trans ημ) ημ).2 l).trans (in_bar_lower Y))

private theorem address_lt_of_coeff {R : Rows} (hR : presents (·≤2) false R)
    {α ξ q r s t : O} (aA : α<A) (ep : (ω:O)^α=α)
    (rK : r<kappaVal R α) (qs : q<s) :
    address R α ξ q r<address R α ξ s t :=
  cell_order (zero_lt_one.trans (native_kappa_gt_one hR aA ep)) rK qs

private theorem grid_in_bar_dvd {R : Rows} (hR : presents (·≤2) false R)
    {α ξ q r : O} (aA : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal R α)
    (rk : r<kappaVal R α) :
    kappaVal R α∣address R α ξ q r ↔ r=0 := by
  let k := kappaVal R α
  have p := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have D := address_grid_dvd hR aA ep ξμ q
  constructor
  · intro dvdK
    by_contra nz
    exact no_dvd_in_cell p D ((lt_add_iff_pos_right _).2 (pos_iff_ne_zero.2 nz))
      ((add_lt_add_iff_left _).2 rk) dvdK
  · rintro rfl
    simpa only [address,add_zero] using D

private theorem room_of_later_block {R : Rows} (hR : presents (·≤2) false R)
    {α ξ ζ q r y : O} (aA : α<A) (ep : (ω:O)^α=α)
    (ημ : ζ≤muVal R α) (lt : ξ<ζ) (X : address R α ξ q r∈blockJBar R α ξ)
    (Y : y∈blockJBar R α ζ) :
    nuVal R α ξ+kappaVal R α*(q+1) ≤ y ∧
    ∀ s<kappaVal R α, address R α ξ q s∈blockJBar R α ξ := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let k := kappaVal R α
  let v := nuVal R α ξ
  let V := nuVal R α (ξ+1)
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have nt := lt.trans_le ημ
  have le := Order.add_one_le_of_lt lt
  have S := nuVal_mem_nuSet hR a1 aA ai nt.le
  have T := nuVal_mem_nuSet hR a1 aA ai (le.trans ημ)
  have vV : v≤V := (nuVal_le_nuVal_iff hR a1 aA ai nt.le (le.trans ημ)).2 (lt_add_one _).le
  obtain ⟨u,U⟩ := on_grid kp S.2.1 T.2.1 vV
  change V=v+k*u at U
  rw [blockJBar,if_pos nt] at X
  have qV : v+k*q < V := le_self_add.trans_lt X.2
  have qu := (grid_mono kp v).lt_iff_lt.1 (qV.trans_eq U)
  have finish : v+k*(q+1)≤V := U ▸ (grid_mono kp v).monotone (Order.add_one_le_of_lt qu)
  refine ⟨finish.trans (((nuVal_le_nuVal_iff hR a1 aA ai (le.trans ημ) ημ).2 le).trans (in_bar_lower Y)),?_⟩
  intro s sk
  rw [blockJBar,if_pos nt]
  refine ⟨le_self_add.trans le_self_add,?_⟩
  exact (((add_lt_add_iff_left (v+k*q)).2 sk).trans_eq
    (by rw [mul_add_one,add_assoc])).trans_le finish

/-- In a small chart a non-initial source of row one can only stay
inside its own address cell. This includes cross-block exclusion. -/
theorem non_initial_row1_same_address_cell {R : Rows} (hR : presents (·≤2) false R)
    {α ξ ζ q r s t : O} (aA : α<A) (ep : (ω:O)^α=α)
    (ξμ : ξ≤muVal R α) (ζμ : ζ≤muVal R α) (qa : q<α)
    (rk : r<kappaVal R α) (tk : t<kappaVal R α) (inner : 0<q ∨ 0<r)
    (X : address R α ξ q r∈blockJBar R α ξ) (Y : address R α ζ s t∈blockJBar R α ζ)
    (row : R 1 (address R α ξ q r) (address R α ζ s t)) : ξ=ζ ∧ q=s := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let x := address R α ξ q r
  let y := address R α ζ s t
  let z := nuVal R α ξ+kappaVal R α*(q+1)
  have xy : x≤y := rows_le hR (by decide) row
  have xz : x<z := by
    change nuVal R α ξ+kappaVal R α*q+r < nuVal R α ξ + kappaVal R α * (q+1)
    rw [mul_add_one,←add_assoc]
    exact (add_lt_add_iff_left _).2 rk
  have fail (zy : z≤y) (room : ∀ u<kappaVal R α, address R α ξ q u∈blockJBar R α ξ) : False := by
    rcases eq_zero_or_pos r with e|p
    · have qp : 0<q := inner.resolve_right (fun h=> (lt_irrefl (0:O)) (e ▸ h))
      exact internal_grid_cannot_cross hR aA ep ξμ qp qa zy room (e ▸ row)
    · have xzRow := (laws hR).between row xz.le zy
      have D := address_grid_dvd hR aA ep ξμ (q+1)
      exact p.ne' ((grid_in_bar_dvd hR aA ep ξμ rk).1
        (dvd_of_rowOne_dvd hR a1 aA ai D xzRow))
  have e : ξ=ζ := by
    rcases lt_trichotomy ξ ζ with lt|E|gt
    · exact (fail (room_of_later_block hR aA ep ζμ lt X Y).1
        (room_of_later_block hR aA ep ζμ lt X Y).2).elim
    · exact E
    · exact False.elim ((bars_strict hR aA ep ξμ gt Y X).not_ge xy)
  subst ζ
  rcases lt_trichotomy q s with lt|E|gt
  · have zy : z≤y := (add_le_add_right (mul_le_mul_right (Order.add_one_le_of_lt lt) _) _).trans le_self_add
    exact (fail zy (fun u uk=>bar_bounds Y (le_self_add.trans le_self_add)
      (by
        have U : address R α ξ q u < z := by
          change nuVal R α ξ+kappaVal R α*q+u < nuVal R α ξ + kappaVal R α * (q+1)
          rw [mul_add_one,←add_assoc]
          exact (add_lt_add_iff_left _).2 uk
        exact U.le.trans zy))).elim
  · exact ⟨rfl,E⟩
  · exact False.elim ((address_lt_of_coeff hR aA ep tk gt).not_ge xy)

private theorem address_lex {R : Rows} (hR : presents (·≤2) false R)
    {α ξ ζ q r s t : O} (aA : α<A) (ep : (ω:O)^α=α)
    (ξμ : ξ≤muVal R α) (ζμ : ζ≤muVal R α) (rk : r<kappaVal R α) (tk : t<kappaVal R α)
    (X : address R α ξ q r∈blockJBar R α ξ) (Y : address R α ζ s t∈blockJBar R α ζ) :
    address R α ξ q r<address R α ζ s t ↔
      (ξ<ζ ∨ ξ=ζ ∧ (q<s ∨ q=s ∧ r<t)) := by
  rcases lt_trichotomy ξ ζ with l|e|g
  · exact iff_of_true (bars_strict hR aA ep ζμ l X Y) (Or.inl l)
  · subst ζ
    simp only [lt_irrefl, false_or, true_and]
    rcases lt_trichotomy q s with ql|eq|qg
    · exact iff_of_true (address_lt_of_coeff hR aA ep rk ql) (Or.inl ql)
    · subst s
      simpa only [lt_irrefl,false_or,true_and,address] using
        (add_lt_add_iff_left (nuVal R α ξ+kappaVal R α*q))
    · exact iff_of_false (address_lt_of_coeff hR aA ep tk qg).not_gt
        (fun b=>b.elim qg.not_gt (fun h=>qg.ne h.1.symm))
  · exact iff_of_false (bars_strict hR aA ep ξμ g Y X).not_gt
      (fun b=>b.elim g.not_gt (fun h=>g.ne h.1.symm))

private theorem block_unique {R : Rows} (hR : presents (·≤2) false R)
    {α ξ ζ x : O} (aA : α<A) (ep : (ω:O)^α=α)
    (ξμ : ξ≤muVal R α) (ζμ : ζ≤muVal R α)
    (X : x∈blockJBar R α ξ) (Y : x∈blockJBar R α ζ) : ξ=ζ := by
  rcases lt_trichotomy ξ ζ with l|e|g
  · exact ((bars_strict hR aA ep ζμ l X Y).false).elim
  · exact e
  · exact ((bars_strict hR aA ep ξμ g Y X).false).elim

/-- The address rescaling preserves the two native rows and order
on cells admitted by both charts. The proof treats proper residual
edges, interior grid starts, and ν-block starts separately. -/
theorem fold_native_pair {R : Rows} (hR : presents (·≤2) false R)
    {α β ξ ζ q r s t : O} (aA : α<A) (bA : β<A) (ae : (ω:O)^α=α) (be : (ω:O)^β=β)
    (ξμ : ξ≤muVal R α) (ζμ : ζ≤muVal R α) (ξν : ξ≤muVal R β) (ζν : ζ≤muVal R β)
    (qa : q<α) (qb : q<β)
    (ra : r<kappaVal R α) (ta : t<kappaVal R α)
    (rb : r<kappaVal R β) (tb : t<kappaVal R β)
    (X : address R α ξ q r∈blockJBar R α ξ) (Y : address R α ζ s t∈blockJBar R α ζ)
    (X' : address R β ξ q r∈blockJBar R β ξ) (Y' : address R β ζ s t∈blockJBar R β ζ) :
    (address R α ξ q r<address R α ζ s t ↔ address R β ξ q r<address R β ζ s t) ∧
    (R 1 (address R α ξ q r) (address R α ζ s t) → R 1 (address R β ξ q r) (address R β ζ s t)) ∧
    (R 2 (address R α ξ q r) (address R α ζ s t) → R 2 (address R β ξ q r) (address R β ζ s t)) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ae
  obtain ⟨b1,bi⟩ := admissible_epsilon be
  have cmp := (address_lex hR aA ae ξμ ζμ ra ta X Y).trans
    (address_lex hR bA be ξν ζν rb tb X' Y').symm
  have cmp_le : address R α ξ q r≤address R α ζ s t →
      address R β ξ q r≤address R β ζ s t := by
    intro le
    apply le_of_not_gt
    exact fun gt=>le.not_gt (((address_lex hR aA ae ζμ ξμ ta ra Y X).trans
      (address_lex hR bA be ζν ξν tb rb Y' X').symm).2 gt)
  refine ⟨cmp,?_⟩
  by_cases init : q=0 ∧ r=0
  · obtain ⟨rfl,rfl⟩ := init
    have eq0 (γ : O) : address R γ ξ 0 0=nuVal R γ ξ := by simp [address]
    constructor
    · intro row
      have dst := cmp_le (rows_le hR (by decide) row)
      rw [eq0] at dst ⊢
      have hV := nuVal_mem_nuSet hR b1 bA bi ξν
      have lim := isLh_rowOne_eq_lhVal_of_dvd_min2 hR b1 bA bi hV.1 hV.2.1 hV.2.2
      exact (laws hR).between lim.1 dst
        ((mem_compI_iff_exists_blockJBar hR b1 bA bi).2 ⟨ζ,ζν,Y'⟩).2
    · intro row
      rw [eq0] at row ⊢
      obtain ⟨M,D⟩ := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai ξμ).1 row
      have e := block_unique hR aA ae ξμ ζμ M Y
      subst ζ
      have tz := (grid_in_bar_dvd hR aA ae ξμ ta).1 D
      exact (rowTwo_nuVal_iff_mem_bar_dvd hR b1 bA bi ξν).2
        ⟨Y',(grid_in_bar_dvd hR bA be ξν tb).2 tz⟩
  · have inner : 0<q ∨ 0<r := by
      by_contra! h
      exact init ⟨nonpos_iff_eq_zero.1 h.1, nonpos_iff_eq_zero.1 h.2⟩
    constructor
    · intro row
      obtain ⟨rfl,rfl⟩ := non_initial_row1_same_address_cell hR aA ae ξμ ζμ qa ra ta inner X Y row
      rcases eq_zero_or_pos r with e|rp
      · subst r
        have qp := inner.resolve_right (lt_irrefl _)
        have ra' := (lt_kappaVal_iff_kIndex_lt hR aA).1 ta
        have rb' := (lt_kappaVal_iff_kIndex_lt hR bA).1 tb
        have P := relative_square_rebase ae be qa (zero_lt_one.trans a1) qa ra' qb
          (zero_lt_one.trans b1) qb rb'
        have E := (grid_row1_same_cell hR aA ae ξμ qp qa ta Y).1 row
        simp only [add_zero] at P
        exact (grid_row1_same_cell hR bA be ξν qp qb tb Y').2 (P.1.1 E)
      · have rt := (add_le_add_iff_left _).1 (rows_le hR (by decide) row)
        exact (positive_residue_rows (q:=q) hR bA be ξν rp rt tb.le).1.2
          ((positive_residue_rows (q:=q) hR aA ae ξμ rp rt ta.le).1.1 row)
    · intro row
      obtain ⟨rfl,rfl⟩ := non_initial_row1_same_address_cell hR aA ae ξμ ζμ qa ra ta inner X Y
        (rows2_rows1 hR row)
      rcases eq_zero_or_pos r with e|rp
      · have D := dvd_of_rowTwo_dvd hR a1 aA ai ((grid_in_bar_dvd hR aA ae ξμ ra).2 e) row
        have tz := (grid_in_bar_dvd hR aA ae ξμ ta).1 D
        rw [e,tz]
        exact (rows_refl hR (by decide) (by decide) _)
      · have rt := (add_le_add_iff_left _).1 (rows_le hR (by decide) row)
        exact (positive_residue_rows (q:=q) hR bA be ξν rp rt tb.le).2.2
          ((positive_residue_rows (q:=q) hR aA ae ξμ rp rt ta.le).2.1 row)

end LogicUnity.CrossRepo.DotWilkenBridgeNativePairFold
