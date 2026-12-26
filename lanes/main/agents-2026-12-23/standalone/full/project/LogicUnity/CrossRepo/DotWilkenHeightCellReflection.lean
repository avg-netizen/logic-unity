-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightCellReflection; 164 of 182 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightClosedBoundary

/-! # DotWilkenHeightCellReflection

6 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`no_grid_between_successive`, `no_rel2_in_cell`, `previous_cells_minimal_at_grid`,
`relative_cell_reaches_of_cofinal`, `relative_cell_pull_pair`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A BinaryRow rel1 rel2 rel1_le rel2_le rel1_spec rel1_refl rel2_le_rel1 rel1_between)

open RnKappaIndex (Min1 IsLh Wall)

open RnCarlson2016Part1Sec2

theorem no_grid_between_successive {ρ q t : O} (p:0<ρ)
    (lo : ρ*q<t) (hi : t<ρ*q+ρ) : ¬ρ∣t := by
  rintro ⟨j,rfl⟩
  rw [←mul_add_one] at hi
  exact ((mul_lt_mul_iff_right₀ p).1 lo).not_ge
    (Order.le_of_lt_succ ((mul_lt_mul_iff_right₀ p).1 hi))

theorem no_rel2_in_cell {ρ q u v : O} (p : 0<ρ) (uv : u<v)
    (a : ρ*q<v) (vρ : v<ρ*q+ρ) : ¬rel2 ρ u v := by
  intro r
  obtain ⟨t,atx,tv,td⟩ := strict_relative_row2_target_grid_cofinal p uv r _ a
  exact no_grid_between_successive p atx (tv.trans vρ) td

theorem previous_cells_minimal_at_grid {ρ q : O} (p:0<ρ)
    (no : ∀ i<q, ¬rel1 ρ (ρ*i) (ρ*(i+1))) : Min1 (rel1 ρ) (ρ*q) := by
  intro x xa r
  obtain ⟨i,rfl⟩ := DotAnswerCoreWall.proper_rel1_dvd p xa r
  have iq := (mul_lt_mul_iff_right₀ p).1 xa
  exact no i iq (relative_first_between ((mul_le_mul_iff_right₀ p).2 (lt_add_one i).le)
    ((mul_le_mul_iff_right₀ p).2 (Order.add_one_le_of_lt iq)) r)

private theorem f0_of_cell {ρ q d : O} (h:d<ρ) :
    fOp ρ 0 (ρ*q+d)=ρ*q := by rw [fOp_of_mul_add h]; simp

/-- One-cell lower reflection. To pull a finite diagram with base a,
find an earlier grid reaching its largest residue; its other incoming
edges are already excluded by minimality of a. -/
theorem relative_cell_reaches_of_cofinal {ρ q r : O} (p:0<ρ) (rρ:r≤ρ)
    (M : Min1 (rel1 ρ) (ρ*q)) (pa : 0<ρ*q)
    (supply : ∀ d<r, ∀ k<ρ*q, ∃ t<ρ*q, ρ∣t ∧ k<t ∧ rel1 ρ t (t+d)) :
    rel1 ρ (ρ*q) (ρ*q+r) := by
  classical
  let a := ρ*q
  have hd : ρ∣a := dvd_mul_right _ _
  apply rel1_spec.2
  refine ⟨le_self_add,?_⟩
  intro X Y hx hy cl
  by_cases NE : Y.Nonempty
  · let m := Y.max' NE
    have mm := Y.max'_mem NE
    let D := m-a
    have E (y : O) (my : y∈Y) : a+(y-a)=y := Ordinal.add_sub_cancel_of_le (hy y my).1
    have dlt (y : O) (hy' : y∈Y) : y-a<r := (add_lt_add_iff_left a).1 ((E y hy').trans_lt (hy y hy').2)
    have residue (y : O) (hy' : y∈Y) : fOp ρ 0 y=a := by
      rw [←E y hy']
      exact f0_of_cell ((dlt y hy').trans_le rρ)
    have ma : a∈Y := by
      have K := (lemma_2_2_3_f0 p).1 cl m (Finset.mem_union_right _ mm)
      rw [residue m mm] at K
      rcases Finset.mem_union.1 K with h|h
      · exact False.elim ((hx a h).false)
      · exact h
    have Dlt : D<r := dlt m mm
    have u : ∃ k<a,∀ x∈X,x≤k := by
      by_cases NX:X.Nonempty
      · exact ⟨X.max' NX,hx _ (X.max'_mem NX),fun x h=>X.le_max' x h⟩
      · exact ⟨0,pa,fun x hx=>False.elim (NX ⟨x,hx⟩)⟩
    obtain ⟨k,ka,K⟩ := u
    obtain ⟨t,ta,td,kt,Rt⟩ := supply D Dlt k ka
    let g : O→O := fun z=>if a≤z then t+(z-a) else z
    have fx (x : O) (hx' : x∈X) : g x=x := if_neg (hx x hx').not_ge
    have fy (y : O) (hy' : y∈Y) : g y=t+(y-a) := if_pos (hy y hy').1
    have az : a-a=0 := add_left_cancel ((Ordinal.add_sub_cancel_of_le (le_rfl : a≤a)).trans (add_zero a).symm)
    have ga : g a=t := by rw [fy _ ma,az,add_zero]
    obtain ⟨j,T⟩ := td
    have jp : j<q := (mul_lt_mul_iff_right₀ p).1 (T ▸ ta)
    have sep (x : O) (hx' : x∈X) : x<t := (K x hx').trans_lt kt
    have yy (y : O) (hy' : y∈Y) : g y<a := by
      rw [fy y hy',T]
      have tlt : ρ*j+(y-a)<ρ*(j+1) := by
        rw [mul_add_one]; exact (add_lt_add_iff_left _).2 ((dlt y hy').trans_le rρ)
      exact tlt.trans_le ((mul_le_mul_iff_right₀ p).2 (Order.add_one_le_of_lt jp))
    have gsm : StrictMonoOn g (↑(X∪Y):Set O) := by
      intro z hz w hw zw
      rcases Finset.mem_union.1 hz with zx|zy <;> rcases Finset.mem_union.1 hw with wx|wy
      · simpa [fx _ zx,fx _ wx] using zw
      · rw [fx _ zx,fy _ wy]; exact (sep _ zx).trans_le le_self_add
      · exact False.elim ((hx _ wx).not_ge ((hy _ zy).1.trans zw.le))
      · rw [fy _ zy,fy _ wy]; exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left a).1
          ((E z zy).trans_lt (zw.trans_eq (E w wy).symm)))
    have geom : IsRhoEmb ρ (↑(X∪Y):Set O) g := by
      apply lemma_2_4_3_imp_1 p cl gsm
      refine ⟨(lemma_2_2_3_f0 p).2 ?_,?_⟩
      · rintro _ ⟨z,hz,rfl⟩
        rcases Finset.mem_union.1 hz with zx|zy
        · have U := (lemma_2_2_3_f0 p).1 cl z hz
          have UX : fOp ρ 0 z∈X := by
            rcases Finset.mem_union.1 U with h|h
            · exact h
            · exact False.elim ((hy _ h).1.not_gt ((fOp_zero_le ρ z).trans_lt (hx _ zx)))
          exact ⟨fOp ρ 0 z,U,by rw [fx _ UX,fx _ zx]⟩
        · refine ⟨a,Finset.mem_union_right _ ma,?_⟩
          rw [ga,fy _ zy,T,f0_of_cell ((dlt z zy).trans_le rρ)]
      · intro z hz
        rcases Finset.mem_union.1 hz with zx|zy
        · rw [fx _ zx]
        · have u : z=ρ*q+(z-a) := (E _ zy).symm
          have d0 := (dlt z zy).trans_le rρ
          rw [fy _ zy,T]
          exact ((div_rem_unique d0 u).2).symm.trans (div_rem_unique d0 rfl).2
    have ord (y : O) (my : y∈Y) : y-a≤D :=
      (add_le_add_iff_left a).1 ((E y my).trans_le ((Y.le_max' y my).trans_eq (E m mm).symm))
    refine ⟨g,⟨⟨cl,geom,?_⟩,fx⟩,?_,yy,fun _ _=>trivial⟩
    · intro z hz w hw
      constructor
      · intro R
        rcases Finset.mem_union.1 hz with zx|zy <;> rcases Finset.mem_union.1 hw with wx|wy
        · rwa [fx _ zx,fx _ wx]
        · exact False.elim (M z (hx z zx) (relative_first_between (hx z zx).le (hy w wy).1 R))
        · exact False.elim ((hx w wx).not_ge ((hy z zy).1.trans (rel1_le R)))
        · rcases (rel1_le R).lt_or_eq with lt|eq
          · have zd := DotAnswerCoreWall.proper_rel1_dvd p lt R
            have za : z=a := by
              rcases ((hy z zy).1).eq_or_lt with e|l
              · exact e.symm
              · exact False.elim (no_grid_between_successive p l
                  ((hy z zy).2.trans_le ((add_le_add_iff_left a).2 rρ)) zd)
            rw [za,ga,fy _ wy]
            exact relative_first_between le_self_add ((add_le_add_iff_left _).2 (ord w wy)) Rt
          · rw [eq]; exact rel1_refl _ _
      · intro R
        rcases Finset.mem_union.1 hz with zx|zy <;> rcases Finset.mem_union.1 hw with wx|wy
        · rwa [fx _ zx,fx _ wx]
        · exact False.elim (M z (hx z zx) (relative_first_between (hx z zx).le (hy w wy).1 (rel2_le_rel1 R)))
        · exact False.elim ((hx w wx).not_ge ((hy z zy).1.trans (rel2_le R)))
        · rcases (rel2_le R).lt_or_eq with lt|eq
          · exact False.elim (no_rel2_in_cell p lt ((hy z zy).1.trans_lt lt)
              ((hy w wy).2.trans_le ((add_le_add_iff_left a).2 rρ)) R)
          · rw [eq]; exact rel2_refl _ _
    · intro x h y hh
      rw [fy _ hh]; exact (sep _ h).trans_le le_self_add
  · have Y0 : Y=∅ := Finset.not_nonempty_iff_eq_empty.1 NE
    subst Y
    exact (rel1_spec.1 (rel1_refl ρ a)).2 X ∅ hx (by simp) cl

theorem relative_cell_pull_pair {ρ q i r : O} (p:0<ρ) (iq:i<q) (rρ:r<ρ)
    (edge : rel1 ρ (ρ*q) (ρ*q+r)) (long : rel1 ρ (ρ*q) (ρ*q+(r+1))) :
    ∃ j, i<j ∧ j<q ∧ rel1 ρ (ρ*j) (ρ*j+r) := by
  classical
  let a := ρ*q
  let b := ρ*i
  let X : Finset O := {b}
  let Y : Finset O := {a,a+r}
  have Xlt : ∀ x∈X,x<a := by simpa [X,b,a] using ((mul_lt_mul_iff_right₀ p).2 iq)
  have Ylt : ∀ y∈Y,a≤y ∧ y<a+(r+1) := by
    intro y hy
    rcases (by simpa [Y] using hy : y=a ∨ y=a+r) with rfl|rfl
    · exact ⟨le_rfl,(le_self_add : a≤a+r).trans_lt ((add_lt_add_iff_left a).2 (lt_add_one r))⟩
    · exact ⟨le_self_add,(add_lt_add_iff_left _).2 (lt_add_one r)⟩
  have cl : IsRhoClosed ρ (↑(X∪Y):Set O) := by
    apply (lemma_2_2_3_f0 p).2
    intro y hy
    rcases (by simpa [X,Y,or_comm,or_left_comm,or_assoc] using hy : y=a ∨ y=b ∨ y=a+r) with rfl|rfl|rfl
    · rwa [(fOp_zero_eq_self_iff_dvd p).2 (show ρ∣a from dvd_mul_right _ _)]
    · rwa [(fOp_zero_eq_self_iff_dvd p).2 (show ρ∣b from dvd_mul_right _ _)]
    · rw [show fOp ρ 0 (a+r)=a from f0_of_cell rρ]
      exact Finset.mem_union_right _ (by simp [Y])
  obtain ⟨g,hg,sep,bd,_⟩ := (rel1_spec.1 long).2 X Y Xlt Ylt cl
  have aY : a∈Y := by simp [Y]
  have arY : a+r∈Y := by simp [Y]
  have bX : b∈X := by simp [X]
  have G := lemma_2_4_1_imp_2 p cl hg.1.2.1 a r (dvd_mul_right _ _) rρ (Finset.mem_union_right _ arY)
  have ga := sep b bX a aY
  have ga' := bd a aY
  obtain ⟨j,J⟩ := G.2
  have P := (hg.1.2.2 a (Finset.mem_union_right _ aY) (a+r) (Finset.mem_union_right _ arY)).1 edge
  rw [G.1,J] at P
  exact ⟨j,(mul_lt_mul_iff_right₀ p).1 (ga.trans_eq J),
    (mul_lt_mul_iff_right₀ p).1 (J.symm.trans_lt ga'),P⟩

end LogicUnity.CrossRepo.DotWilkenHeight
