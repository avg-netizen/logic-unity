import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullCharts
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryNativeWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullMarkers
open Ordinal Order
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le)
open RnCarlson2016Part1Sec2 (div_rem_unique)
open HeightStopsTerminalCaps (nextEps)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCharts
noncomputable section

theorem finite_signed_linked_chart {a : O} (A : (ω:O)^a=a) (F : Finset O)
    (H : ∀ x∈F,x<nextEps a) :
    ∃ m<a, ∀ b : O, (ω:O)^b=b → m≤b → b≤a → ∃ f, FiniteSignedChart a b F f ∧ ∀ x∈F,Linked a b b x (f x) := by
  classical
  obtain ⟨k,_,Ka,C⟩ := bounded_support_for_finite_set A F H
  suffices D : ∃ m<a, k≤m ∧ ∀ x∈F,∀ y∈F, ∀ b : O, (ω:O)^b=b → m≤b → b≤a →
      ∀ x' y', Linked a b b x x' → Linked a b b y y' → (rel1 a x y ↔ rel1 b x' y') by
    obtain ⟨m,M,KM,Q⟩ := D
    refine ⟨m,M,?_⟩
    intro b B Mb Ba
    let S : Setup a b b := ⟨A,B,B,Ba,le_rfl⟩
    have ExistsCode (x : O) (hx : x∈F) : ∃ z, Linked a b b x z :=
      linked_point_of_support A B (KM.trans Mb) (C x hx)
    let f : O→O := fun x=>if hx : x∈F then (ExistsCode x hx).choose else 0
    have G (x : O) (hx : x∈F) : Linked a b b x (f x) := by
      simp only [f,dif_pos hx]
      exact (ExistsCode x hx).choose_spec
    refine ⟨f,⟨fun x hx=>(linked_lt_next S (G x hx)).2,?_ ,
      fun x hx y hy=>linked_compare S (G x hx) (G y hy),
      fun x hx y hy=>Q x hx y hy b B Mb Ba _ _ (G x hx) (G y hy),
      fun x hx y hy=>linked_row_two S (G x hx) (G y hy),?_⟩,G⟩
    · intro ha
      exact (linked_eq S (G a ha) linked_mark).1 rfl
    · intro x hx xb
      exact (linked_eq S (G x hx) (linked_const xb)).1 rfl
  let W : O × O → O := fun xy =>
    if h : xy.2∈F then (all_row_one_support A (x:=xy.1) (H xy.2 h)).choose else 0
  have Wa : ∀ xy∈F.product F,W xy<a := by
    intro xy hx
    have Y := (Finset.mem_product.1 hx).2
    simpa only [W,dif_pos Y] using (all_row_one_support A (x:=xy.1) (H xy.2 Y)).choose_spec.1
  let m := max k ((F.product F).sup W)
  have a0 : 0<a := by rw [←A]; exact opow_pos _ omega0_pos
  have M : m<a := max_lt Ka ((Finset.sup_lt_iff a0).2 Wa)
  refine ⟨m,M,le_max_left _ _,?_⟩
  intro x hx y hy b B Mb Ba x' y' X Y
  have Wm : W (x,y)≤m :=
    (Finset.le_sup (f:=W) (Finset.mem_product.2 ⟨hx,hy⟩)).trans (le_max_right _ _)
  change (if h : y∈F then (all_row_one_support A (x:=x) (H y h)).choose else 0)≤m at Wm
  rw [dif_pos hy] at Wm
  exact (all_row_one_support A (x:=x) (H y hy)).choose_spec.2 b B (Wm.trans Mb) Ba _ _ X Y


theorem dvd_of_code_boundary {a k : O} (A : (ω:O)^a=a) (K : k≤a) {t : Code}
    (T : Fits a k t) : a∣atBase a t ↔ (match t with
    | .low x => x=0
    | .mark => True
    | .cons _ r => a∣atBase a r) := by
  have a0 : 0<a := by rw [←A]; exact opow_pos _ omega0_pos
  cases T with
  | low X =>
    change a∣_ ↔ _
    refine ⟨fun D=>?_,fun E=>E.symm ▸ dvd_zero a⟩
    obtain ⟨q,Q⟩ := D
    by_contra N
    have q0 : 0<q := pos_iff_ne_zero.2 (by intro Z; simp [Z] at Q; exact N Q)
    have H := (one_le_iff_pos.2 q0 : (1:O)≤q)
    exact (X.trans_le K).not_ge ((mul_one a).symm.trans_le (mul_le_mul_right H _)|>.trans_eq Q.symm)
  | mark => exact iff_of_true dvd_rfl trivial
  | @cons l r L R H _ =>
    have lA := eval_high A L H
    let q := atBase a l-a
    have E : (ω:O)^atBase a l=a*(ω:O)^q := by
      nth_rw 2 [←A]
      rw [←opow_add,Ordinal.add_sub_cancel_of_le lA]
    change a∣((ω:O)^atBase a l+atBase a r) ↔ a∣atBase a r
    rw [E]
    constructor
    · rintro ⟨m,M⟩
      have G := div_add_mod (atBase a r) a
      have J : a*((ω:O)^q+atBase a r/a)+atBase a r%a=a*m := by rw [M.symm,mul_add,add_assoc,G]
      have S := (div_rem_unique (Ordinal.mod_lt (atBase a r) a0.ne') J.symm).2
      have T := (div_rem_unique a0 (show a*m=a*m+0 by simp)).2
      have Z : atBase a r%a=0 := S.trans T.symm
      exact ⟨atBase a r/a,by simpa only [Z,add_zero] using G.symm⟩
    · exact dvd_add (dvd_mul_right _ _)

theorem linked_dvd_mark {a b k x y : O} (S : Setup a b k) (L : Linked a b k x y) :
    a∣x ↔ b∣y := by
  obtain ⟨t,T,rfl,rfl⟩ := L
  induction T with
  | low H =>
    have X := dvd_of_code_boundary S.A S.KA (Fits.low H)
    have Y := dvd_of_code_boundary S.B S.KB (Fits.low H)
    exact X.trans Y.symm
  | mark => exact iff_of_true dvd_rfl dvd_rfl
  | @cons l r X Y H N IX IY =>
    have C := dvd_of_code_boundary S.A S.KA (Fits.cons X Y H N)
    have D := dvd_of_code_boundary S.B S.KB (moves S.A S.B S.k0 S.KA S.KB (Fits.cons X Y H N))
    exact C.trans (IY.trans D.symm)

#print axioms finite_signed_linked_chart
#print axioms linked_dvd_mark
end
end LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullMarkers
