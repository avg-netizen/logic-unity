import LogicUnity.CrossRepo.DotWilkenHeightSparseBarrier

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A BinaryRow rel1 rel2 rel1_le rel2_le rel1_spec rel1_refl rel2_le_rel1 rel1_between)
open RnKappaIndex (Min1 IsLh Wall)
open RnCarlson2016Part1Sec2

theorem divisible_minimal_reaches_succ {ρ a : O} (hρ : 0 < ρ)
    (hd : ρ∣a) (M : Min1 (rel1 ρ) a)
    (cof : ∀ k<a, ∃ s<a, ρ∣s ∧ k<s) (pa : 0<a) : rel1 ρ a (a+1) := by
  classical
  refine rel1_spec.mpr ⟨le_self_add,?_⟩
  intro X Y hx hy cl
  have ya : ∀ y ∈ Y, y=a := by
    intro y h
    exact ((Order.lt_add_one_iff.mp (hy y h).2).antisymm (hy y h).1)
  obtain ⟨s,sa,ds,xs⟩ : ∃ s<a, ρ∣s ∧ ∀ x∈X,x<s := by
    by_cases ne : X.Nonempty
    · let m := X.max' ne
      have ma := hx m (Finset.max'_mem _ _)
      obtain ⟨s,sa,sd,ms⟩ := cof m ma
      exact ⟨s,sa,sd,fun x hx => (Finset.le_max' X x hx).trans_lt ms⟩
    · exact ⟨0,pa,dvd_zero _,fun x hx=>False.elim (ne ⟨x,hx⟩)⟩
  let g : O→O := fun z => if z=a then s else z
  have fx : ∀ x ∈ X, g x=x := fun x h => if_neg (hx x h).ne
  have aa : g a=s := if_pos rfl
  have cases_mem : ∀ z ∈ X ∪ Y, z∈X ∨ z=a := fun z h =>
    (Finset.mem_union.mp h).imp_right (ya z)
  have gsm : StrictMonoOn g (↑(X ∪ Y) : Set O) := by
    intro z hz t ht zt
    rcases cases_mem z hz with za|rfl <;> rcases cases_mem t ht with ta|rfl
    · rwa [fx z za,fx t ta]
    · rw [fx z za,aa]; exact xs z za
    · exact ((hx t ta).not_ge zt.le).elim
    · exact (lt_irrefl _ zt).elim
  have hgeom : IsRhoEmb ρ (↑(X ∪ Y) : Set O) g := by
    apply lemma_2_4_3_imp_1 hρ cl gsm
    refine ⟨(lemma_2_2_3_f0 hρ).mpr ?_,?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      rcases cases_mem z hz with hzx|rfl
      · have zlt := hx z hzx
        have x0 : fOp ρ 0 z ∈ X := by
          have hmem := (lemma_2_2_3_f0 hρ).mp cl z hz
          rcases cases_mem _ hmem with h|h
          · exact h
          · exact ((fOp_zero_le ρ z).trans_lt zlt).ne h |>.elim
        refine ⟨fOp ρ 0 z,Finset.mem_union_left _ x0,?_⟩
        rw [fx _ x0,fx _ hzx]
      · refine ⟨z,hz,?_⟩
        rw [aa,(fOp_zero_eq_self_iff_dvd hρ).mpr ds]
    · intro z hz
      rcases cases_mem z hz with h|rfl
      · rw [fx z h]
      · rw [aa,(rem_eq_zero_iff_dvd hρ).mpr ds,(rem_eq_zero_iff_dvd hρ).mpr hd]
  have preserved {r : BinaryRow} (hle : ∀ {x y}, r x y → x ≤ y)
      (no : ∀ x, x<a → ¬r x a) (re : ∀ x, r x x)
      (z : O) (hz : z ∈ X ∪ Y) (t : O) (ht : t ∈ X ∪ Y)
      (zr : r z t) : r (g z) (g t) := by
    rcases cases_mem z hz with za|rfl <;> rcases cases_mem t ht with ta|rfl
    · rw [fx _ za,fx _ ta]; exact zr
    · exact (no _ (hx _ za) zr).elim
    · exact ((hx _ ta).not_ge (hle zr)).elim
    · exact re _
  refine ⟨g,⟨⟨cl,hgeom,?_⟩,fx⟩,?_,?_,fun _ _=>trivial⟩
  · intro z hz t ht
    exact ⟨preserved (fun r=>rel1_le r) M (rel1_refl _) z hz t ht,
      preserved (fun r=>rel2_le r) (fun x h r=>M x h (rel2_le_rel1 r)) (rel2_refl _) z hz t ht⟩
  · intro x h y hh; rw [ya y hh,aa]; exact xs x h
  · intro y h; rw [ya y h,aa]; exact sa


theorem successor_multiple_no_proper_first {ρ j y : O} (hρ : 0<ρ)
    (lt : ρ*(j+1)<y) : ¬rel1 ρ (ρ*(j+1)) y := by
  intro R
  have qj := (mul_lt_mul_iff_right₀ hρ).2 (lt_add_one j)
  obtain ⟨x,qx,xa,k,rfl⟩ := rel_strict_mult_cofinal hρ lt R _ qj
  exact ((mul_lt_mul_iff_right₀ hρ).1 qx).not_ge
    (Order.le_of_lt_succ ((mul_lt_mul_iff_right₀ hρ).1 xa))

theorem finite_gap_successor {q u : O} (qu : q<u) (uq : u<q+ω) : ∃ j, u=j+1 := by
  let d := u-q
  have U : q+d=u := Ordinal.add_sub_cancel_of_le qu.le
  have dw : d<ω := (add_lt_add_iff_left q).1 (U.trans_lt uq)
  obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 dw
  cases n with
  | zero =>
    rw [N,Nat.cast_zero,add_zero] at U
    exact False.elim (qu.ne U)
  | succ n => exact ⟨q+(n:O),by rw [U.symm,N,Nat.cast_succ,add_assoc]⟩

theorem full_last_gap_no_source {ρ q x y : O} (hρ : 0<ρ)
    (lo : ρ*q<x) (hi : x<ρ*(q+ω)) (xy : x<y) : ¬rel1 ρ x y := by
  intro R
  obtain ⟨j,rfl⟩ := DotAnswerCoreWall.proper_rel1_dvd hρ xy R
  obtain ⟨k,rfl⟩ := finite_gap_successor ((mul_lt_mul_iff_right₀ hρ).1 lo)
    ((mul_lt_mul_iff_right₀ hρ).1 hi)
  exact successor_multiple_no_proper_first hρ xy R


private theorem last_gap_omega_pos {q : O} : 0<q+ω :=
  Ordinal.omega0_pos.trans_le le_add_self

private theorem last_gap_omega_limit (q : O) : Order.IsSuccLimit (q+ω) := by
  refine Order.isSuccLimit_iff_of_orderBot.2 ⟨last_gap_omega_pos.ne',?_⟩
  intro x hx
  by_cases xq : x<q
  · exact hx.2 xq (lt_add_of_pos_right _ Ordinal.omega0_pos)
  · have eq : q+(x-q)=x := Ordinal.add_sub_cancel_of_le (not_lt.1 xq)
    have L : x-q<ω := (add_lt_add_iff_left q).1 (eq.trans_lt hx.1)
    have K : x+1<q+ω := by
      rw [←eq,add_assoc]
      exact (add_lt_add_iff_left q).2 (Ordinal.isSuccLimit_omega0.add_one_lt L)
    exact hx.2 (lt_add_one x) K

theorem relative_omega_period {ρ q : O} (hρ : 1<ρ)
    (W : Wall (rel1 ρ) (ρ*q+1)) :
    let a := ρ*(q+ω)
    Min1 (rel1 ρ) a ∧ IsLh (rel1 ρ) a (a+1) ∧ Wall (rel1 ρ) (a+1) := by
  classical
  let a := ρ*(q+ω)
  let b := ρ*q
  have p := zero_lt_one.trans hρ
  have bA : b<a := (mul_lt_mul_iff_right₀ p).2 (lt_add_of_pos_right _ Ordinal.omega0_pos)
  have b1A : b+1<a := by
    have z : q+1<q+ω := (add_lt_add_iff_left q).2 Ordinal.one_lt_omega0
    have zz : ρ*(q+1)<a := (mul_lt_mul_iff_right₀ p).2 z
    rw [mul_add_one] at zz
    exact ((add_lt_add_iff_left b).2 hρ).trans zz
  have M : Min1 (rel1 ρ) a := by
    intro x xa R
    by_cases xw : x≤b+1
    · exact W x xw a b1A R
    · exact full_last_gap_no_source p (le_self_add.trans_lt (lt_of_not_ge xw)) xa xa R
  have cof (u : O) (ua:u<a) : ∃ z<a, ρ∣z ∧ u<z := by
    have Q := (Ordinal.lt_mul_iff_div_lt p.ne').1 ua
    let j := u/ρ+1
    exact ⟨ρ*j,(mul_lt_mul_iff_right₀ p).2 ((last_gap_omega_limit q).add_one_lt Q),
      dvd_mul_right _ _,(Ordinal.lt_mul_iff_div_lt p.ne').2 (lt_add_one _)⟩
  have reach := divisible_minimal_reaches_succ p (dvd_mul_right _ _) M cof
    (mul_pos p last_gap_omega_pos)
  have short : ¬rel1 ρ a (a+2) := by
    intro r
    let X : Finset O := {b}
    let Y : Finset O := {a,a+1}
    have ma : a∈Y := by simp [Y]
    have ma1 : a+1∈Y := by simp [Y]
    have cl : IsRhoClosed ρ (↑(X∪Y):Set O) := by
      apply (lemma_2_2_3_f0 p).mpr
      intro u hu
      rcases (by simpa [X,Y] using hu : u=a ∨ u=b ∨ u=a+1) with rfl|rfl|rfl
      · rw [(fOp_zero_eq_self_iff_dvd p).2 (show ρ∣a from dvd_mul_right _ _)]
        exact hu
      · rw [(fOp_zero_eq_self_iff_dvd p).2 (show ρ∣b from dvd_mul_right _ _)]
        exact hu
      · have e := fOp_of_mul_add (ρ:=ρ) (ξ:=0) (ζ:=q+ω) hρ
        rw [show fOp ρ 0 (a+1)=a by simpa [a] using e]
        exact Finset.mem_union_right _ ma
    have yB : ∀ y∈Y,a≤y ∧ y<a+2 := by
      intro y hy
      rcases (by simpa [Y] using hy : y=a ∨ y=a+1) with rfl|rfl
      · exact ⟨le_rfl,(lt_add_one a).trans ((add_lt_add_iff_left _).2 one_lt_two)⟩
      · exact ⟨le_self_add,(add_lt_add_iff_left _).2 one_lt_two⟩
    have mb : b∈X := by simp [X]
    obtain ⟨g,hg,sep,lt,_⟩ := (rel1_spec.1 r).2 X Y (by simpa [X] using bA) yB cl
    have Rg := (hg.1.2.2 a (Finset.mem_union_right _ ma) (a+1) (Finset.mem_union_right _ ma1)).1 reach
    have gxy := hg.1.2.1.1 (Finset.mem_union_right _ ma) (Finset.mem_union_right _ ma1) (lt_add_one a)
    exact full_last_gap_no_source p (sep b mb a ma) (lt _ ma) gxy Rg
  have H : IsLh (rel1 ρ) a (a+1) := by
    refine ⟨reach,?_⟩
    intro y r
    by_contra! A
    apply short
    have e : a+2≤y := by simpa only [add_assoc,one_add_one_eq_two] using Order.add_one_le_of_lt A
    exact rel1_between le_self_add e r
  exact ⟨M,H,RnKappaIndex.wall_of_isLh (DotAnswerCoreWall.rel1_laws p) M H⟩

theorem relative_omega_finite_periods {ρ : O} (hρ : 1<ρ) (n : ℕ) :
    Wall (rel1 ρ) (ρ*(ω*(n:O))+1) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_add]
    intro x hx y hy r
    have p := zero_lt_one.trans hρ
    have xy := hx.trans_lt hy
    have xx := strict_rel1_pos p xy r
    obtain ⟨j,jE⟩ := DotAnswerCoreWall.proper_rel1_dvd p xy r
    have J : j<1 := (mul_lt_mul_iff_right₀ p).1 ((jE ▸ (hx.trans_lt hρ)).trans_eq (mul_one ρ).symm)
    have jz := Order.lt_one_iff.mp J
    rw [jE,jz,mul_zero] at xx
    exact xx.false
  | succ n ih =>
    rw [Nat.cast_succ,mul_add_one]
    exact (relative_omega_period hρ ih).2.2

#print axioms relative_omega_period
#print axioms relative_omega_finite_periods
end LogicUnity.CrossRepo.DotWilkenHeight
