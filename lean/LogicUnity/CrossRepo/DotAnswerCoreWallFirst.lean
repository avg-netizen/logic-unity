import LogicUnity.CrossRepo.DotAnswerCoreWallRelative

namespace LogicUnity.CrossRepo.DotAnswerCoreWall

open Ordinal
open scoped Ordinal
open RnCarlson2016Part1Sec2

theorem rel1_le {ρ a b : O} (r : rel1 ρ a b) : a ≤ b := (rel1_spec.mp r).1
theorem rel2_le {ρ a b : O} (r : rel2 ρ a b) : a ≤ b := (rel2_spec.mp r).1

theorem rel1_refl (ρ a : O) : rel1 ρ a a := by
  refine rel1_spec.mpr ⟨le_rfl,?_⟩
  intro X Y _ hy cl
  have Y0 : Y=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz => (hy z hz).2.not_ge (hy z hz).1
  subst Y
  refine ⟨id,⟨⟨cl,⟨fun _ _ _ _ h=>h,fun _ _ _ _ _ _=>Iff.rfl⟩,?_⟩,fun _ _=>rfl⟩,?_⟩
  · intro x hx y hy; exact ⟨id,id⟩
  · simp

theorem rel1_between {ρ a b c : O} (ab : a ≤ b) (bc : b ≤ c) (r : rel1 ρ a c) :
    rel1 ρ a b := by
  refine rel1_spec.mpr ⟨ab,fun X Y hx hy cl => ?_⟩
  exact (rel1_spec.mp r).2 X Y hx (fun y hy' => ⟨(hy y hy').1,(hy y hy').2.trans_le bc⟩) cl

private theorem closed_singleton_dvd {ρ a : O} (hρ : 0 < ρ) (ha : ρ ∣ a) :
    IsRhoClosed ρ ({a} : Set O) := by
  apply (lemma_2_2_3_f0 hρ).mpr
  intro z hz
  have e : z=a := hz
  subst z
  rw [(fOp_zero_eq_self_iff_dvd hρ).mpr ha]
  exact rfl

theorem proper_rel1_dvd {ρ a b : O} (hρ : 0 < ρ) (ab : a < b) (h : rel1 ρ a b) :
    ρ ∣ a := by
  by_contra hd
  let x := fOp ρ 0 a
  have xa : x < a := lt_of_le_of_ne (fOp_zero_le ρ a) fun e => hd ((fOp_zero_eq_self_iff_dvd hρ).mp e)
  have xd : ρ ∣ x := ⟨a/ρ,(fOp_zero ρ a)⟩
  let X : Finset O := {x}
  let Y : Finset O := {a}
  have cl : IsRhoClosed ρ (↑(X ∪ Y) : Set O) := by
    apply (lemma_2_2_3_f0 hρ).mpr
    intro t ht
    have ht' : t=x ∨ t=a := by simpa [X,Y] using ht
    rcases ht' with rfl|rfl
    · simp [X,Y,(fOp_zero_eq_self_iff_dvd hρ).mpr xd]
    · simp [X,Y,x]
  obtain ⟨g,hg,_,hb,_⟩ := (rel1_spec.mp h).2 X Y (by simpa [X] using xa)
    (by simpa [Y] using ab) cl
  have gt : g a < a := hb a (by simp [Y])
  have e := (lemma_2_4_1_imp_2 hρ cl hg.1.2.1) x (a % ρ) xd (Ordinal.mod_lt _ hρ.ne')
  have ex : x + a % ρ = a := by change fOp ρ 0 a + a % ρ = a; rw [fOp_zero]; exact Ordinal.div_add_mod a ρ
  rw [ex] at e
  have hm : a ∈ (↑(X ∪ Y) : Set O) := by simp [X,Y]
  have eg := (e hm).1
  rw [hg.2 x (by simp [X]),ex] at eg
  exact gt.ne eg

private theorem below_mul_omega_div {ρ z : O} (hρ : 0 < ρ) (hz : z < ρ * ω) :
    z / ρ < ω := (Ordinal.lt_mul_iff_div_lt hρ.ne').mp hz

private theorem dvd_below_mul_omega {ρ z : O} (hρ : 0 < ρ) (hz : z < ρ * ω) (d : ρ ∣ z) :
    ∃ n : ℕ, z = ρ * (n : O) := by
  rcases d with ⟨k,rfl⟩
  obtain ⟨n,h⟩ := Ordinal.lt_omega0.mp ((mul_lt_mul_iff_right₀ hρ).mp hz)
  exact ⟨n,congrArg (ρ * ·) h⟩

theorem finite_base_no_proper_rel1 {ρ b : O} (hρ : 0 < ρ) (n : ℕ)
    (hb : ρ * (n : O) < b) : ¬ rel1 ρ (ρ * (n : O)) b := by
  classical
  intro h
  let a : O := ρ * (n : O)
  let X : Finset O := (Finset.univ : Finset (Fin n)).image (fun i => ρ * (i.val : O))
  let Y : Finset O := {a}
  have xdiv : ∀ x ∈ X, ρ ∣ x := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j.val,rfl⟩
  have cl : IsRhoClosed ρ (↑(X ∪ Y) : Set O) := by
    apply (lemma_2_2_3_f0 hρ).mpr
    intro x hx
    change x ∈ X ∪ Y at hx
    have hd : ρ ∣ x := by
      rcases Finset.mem_union.mp hx with hX|hY
      · exact xdiv x hX
      · have ex : x=a := by simpa [Y] using hY
        subst x; exact ⟨n,rfl⟩
    rw [(fOp_zero_eq_self_iff_dvd hρ).mpr hd]
    exact hx
  have xlt : ∀ x ∈ X, x < a := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact (mul_lt_mul_iff_right₀ hρ).mpr (by exact_mod_cast j.isLt)
  obtain ⟨g,hg,_,hlt,_⟩ := (rel1_spec.mp h).2 X Y xlt (by simpa [Y,a] using hb) cl
  have ga : g a < a := hlt a (by simp [Y])
  have ma : a ∈ (↑(X ∪ Y) : Set O) := by simp [Y]
  have ga_div : ρ ∣ g a := ((lemma_2_4_1_imp_2 hρ cl hg.1.2.1)
    a 0 ⟨n,rfl⟩ hρ (by simpa using ma)).2
  obtain ⟨k,hk⟩ := ga_div
  have kn : k < (n : O) := (mul_lt_mul_iff_right₀ hρ).mp (hk ▸ ga)
  have kw : k < ω := kn.trans (Ordinal.natCast_lt_omega0 _)
  obtain ⟨j,rfl⟩ := Ordinal.lt_omega0.mp kw
  have jn : j<n := by exact_mod_cast kn
  have ghx : g a ∈ X := by
    rw [hk]
    exact Finset.mem_image.mpr ⟨⟨j,jn⟩,Finset.mem_univ _,rfl⟩
  have gg : g (g a) = g a := hg.2 _ ghx
  have gga := hg.1.2.1.1 (show g a ∈ (↑(X ∪ Y) : Set O) from Finset.mem_union_left _ ghx) ma ga
  exact gga.ne gg

theorem no_proper_rel1_below_first_limit {ρ a b : O} (hρ : 0 < ρ)
    (ha : a < ρ * ω) (ab : a < b) : ¬ rel1 ρ a b := by
  intro h
  obtain ⟨n,rfl⟩ := dvd_below_mul_omega hρ ha (proper_rel1_dvd hρ ab h)
  exact finite_base_no_proper_rel1 hρ n ab h

private theorem finite_bounded_base {ρ : O} (hρ : 0 < ρ) (X : Finset O)
    (hx : ∀ x ∈ X, x < ρ * ω) :
    ∃ σ < ρ * ω, ρ ∣ σ ∧ ∀ x ∈ X, x < σ := by
  classical
  by_cases ne : X.Nonempty
  · let m := X.max' ne
    have hm := hx m (Finset.max'_mem X ne)
    let q := m / ρ + 1
    have hw : q < ω := (Ordinal.isSuccLimit_omega0.succ_lt
      (below_mul_omega_div hρ hm))
    let σ := ρ * q
    have ms : m<σ := (Ordinal.lt_mul_iff_div_lt hρ.ne').mpr (lt_add_one _)
    refine ⟨σ,(mul_lt_mul_iff_right₀ hρ).mpr hw,⟨q,rfl⟩,?_⟩
    intro x hx
    exact (Finset.le_max' X x hx).trans_lt ms
  · have e : X=∅ := Finset.not_nonempty_iff_eq_empty.mp ne
    subst X
    refine ⟨0,mul_pos hρ Ordinal.omega0_pos,dvd_zero _,?_⟩
    simp

theorem first_limit_rel1_succ {ρ : O} (hρ : 0 < ρ) :
    rel1 ρ (ρ * ω) (ρ * ω + 1) := by
  classical
  let a : O := ρ * ω
  refine rel1_spec.mpr ⟨le_self_add,?_⟩
  intro X Y hx hy cl
  have ya : ∀ y ∈ Y, y=a := by
    intro y h
    exact ((Order.lt_add_one_iff.mp (hy y h).2).antisymm (hy y h).1)
  obtain ⟨s,sa,ds,xs⟩ := finite_bounded_base hρ X hx
  let g : O→O := fun z => if z=a then s else z
  have fx : ∀ x ∈ X, g x=x := fun x h => if_neg (hx x h).ne
  have aa : g a=s := if_pos rfl
  have hd : ρ ∣ a := ⟨ω,rfl⟩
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
      · refine ⟨a,hz,?_⟩
        rw [aa,(fOp_zero_eq_self_iff_dvd hρ).mpr ds]
    · intro z hz
      rcases cases_mem z hz with h|rfl
      · rw [fx z h]
      · rw [aa,(rem_eq_zero_iff_dvd hρ).mpr ds,(rem_eq_zero_iff_dvd hρ).mpr hd]
  have preserved {r : BinaryRow} (hle : ∀ {x y}, r x y → x ≤ y)
      (no : ∀ {x y}, x < a → x < y → ¬ r x y) (re : ∀ x, r x x)
      (z : O) (hz : z ∈ X ∪ Y) (t : O) (ht : t ∈ X ∪ Y)
      (zr : r z t) : r (g z) (g t) := by
    have z_le := hle zr
    rcases z_le.lt_or_eq with lt|rfl
    · rcases cases_mem z hz with h|rfl
      · exact (no (hx z h) lt zr).elim
      · rcases cases_mem t ht with h|rfl
        · exact ((hx t h).not_ge lt.le).elim
        · exact (lt_irrefl _ lt).elim
    · exact re _
  refine ⟨g,⟨⟨cl,hgeom,?_⟩,fx⟩,?_,?_,fun _ _=>trivial⟩
  · intro z hz t ht
    constructor
    · intro h
      exact preserved (fun h=>rel1_le h)
        (fun h h' => no_proper_rel1_below_first_limit hρ h h')
        (rel1_refl _) z hz t ht h
    · intro h
      by_cases e : z=t
      · simpa [e] using (show rel2 ρ (g t) (g t) from by
          refine rel2_spec.mpr ⟨le_rfl,fun _ _ _ _ _ _ _ h=>h,?_⟩
          intro X Y _ hy cl
          have hY : Y=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy' =>
            (hy y hy').2.not_ge (hy y hy').1
          subst Y
          refine ⟨id,⟨⟨cl,⟨fun _ _ _ _ h=>h,fun _ _ _ _ _ _=>Iff.rfl⟩,?_⟩,
             fun _ _=>rfl⟩,?_⟩
          · intro x hx y hy; exact ⟨id,id⟩
          · simp)
      · have lt := (rel2_le h).lt_of_ne e
        rcases cases_mem z hz with hz|rfl
        · exact (no_proper_rel1_below_first_limit hρ (hx z hz) lt (rel2_le_rel1 h)).elim
        · rcases cases_mem t ht with ht|rfl
          · exact ((hx t ht).not_ge lt.le).elim
          · exact (lt_irrefl _ lt).elim
  · intro x h y hh; rw [ya y hh,aa]; exact xs x h
  · intro y h; rw [ya y h,aa]; exact sa

theorem first_limit_not_rel1_two {ρ : O} (hρ : 1 < ρ) :
    ¬ rel1 ρ (ρ * ω) (ρ * ω + 2) := by
  classical
  let a : O := ρ * ω
  have hp : 0 < ρ := zero_lt_one.trans hρ
  intro h
  let Y : Finset O := {a,a+1}
  have ha : a∈Y := by simp [Y]
  have hb : a+1∈Y := by simp [Y]
  have cl : IsRhoClosed ρ (↑((∅:Finset O) ∪ Y) : Set O) := by
    apply (lemma_2_2_3_f0 hp).mpr
    intro z hz
    have hz' : z=a ∨ z=a+1 := by simpa [Y] using hz
    rcases hz' with rfl|rfl
    · rw [(fOp_zero_eq_self_iff_dvd hp).mpr (show ρ∣a from ⟨ω,rfl⟩)]; exact hz
    · have e := fOp_of_mul_add (ρ:=ρ) (ξ:=0) (ζ:=ω) hρ
      have val : fOp ρ 0 (a+1)=a := by simpa [a] using e
      rw [val]; simpa using ha
  have yB : ∀ y∈Y, a≤y ∧ y<a+2 := by
    intro y hy
    rcases (by simpa [Y] using hy : y=a ∨ y=a+1) with rfl|rfl
    · exact ⟨le_rfl,(lt_add_one a).trans ((add_lt_add_iff_left _).mpr (one_lt_two : (1:O)<2))⟩
    · exact ⟨le_self_add,(add_lt_add_iff_left _).mpr (one_lt_two : (1:O)<2)⟩
  obtain ⟨g,hg,_,hlt,_⟩ := (rel1_spec.mp h).2 ∅ Y (by simp) yB cl
  have gh := (hg.1.2.2 a (by simpa using ha) (a+1) (by simpa using hb)).1 (first_limit_rel1_succ hp)
  have gxy := hg.1.2.1.1 (by simpa using ha) (by simpa using hb) (lt_add_one a)
  exact no_proper_rel1_below_first_limit hp (hlt a ha) gxy gh

theorem scale_divisible_omega_fails {ρ : O} (hρ : 1 < ρ) :
    ¬ rel1 ρ (ρ * ω) (ρ * (ω+1)) := by
  intro h
  have e : (2 : O) ≤ ρ := by simpa only [one_add_one_eq_two] using Order.add_one_le_of_lt hρ
  apply first_limit_not_rel1_two hρ
  apply rel1_between le_self_add _ h
  rw [mul_add_one]
  exact (add_le_add_iff_left _).mpr e

#print axioms proper_rel1_dvd
#print axioms first_limit_rel1_succ
#print axioms scale_divisible_omega_fails
end LogicUnity.CrossRepo.DotAnswerCoreWall
