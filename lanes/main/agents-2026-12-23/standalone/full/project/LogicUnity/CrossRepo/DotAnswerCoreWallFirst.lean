-- Origin: logic-unity, module LogicUnity.CrossRepo.DotAnswerCoreWallFirst; 91 of 261 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallRelative

/-! # DotAnswerCoreWallFirst

8 of the 14 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotAnswerCoreWall:
`rel1_le`, `rel2_le`, `rel1_refl`, `rel1_between`, `proper_rel1_dvd`, `finite_base_no_proper_rel1`,
`no_proper_rel1_below_first_limit`.
-/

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

end LogicUnity.CrossRepo.DotAnswerCoreWall
