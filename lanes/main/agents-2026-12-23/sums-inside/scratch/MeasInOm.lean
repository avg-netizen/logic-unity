import MeasInMul

/-!
# x ↦ ω·x in the iterates

`kom`: the function b ↦ ω·b on κ, a constant of M_I, on the image of κ. It keeps order, sums, indecomposable elements and points in both directions
(`kom_lt`, `kom_add`, `kom_ind`, `kom_point`), it fixes each point κ_i (`kom_pt`), it does not depend on the embeddings (`kmap_kom`), and it moves 1 to ω (`kom_jk`).
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal
open Rel MainBench
open LogicUnity.CrossRepo.MainMeasIn (Sums ido_iff ido_pow)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

section Iterates
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I J : Type u} [LinearOrder I] [LinearOrder J]

/-- `law` with two constants X and Y. -/
theorem law2 {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin (n+3) → S.M) → Prop} (hQ : Bd (n+3) Q) (X Y : Lev V (typeLT A))
    (h : ∀ a : Fin n → Ordinal.{u}, (∀ i, a i < place c) → Q (ZV V) (Matrix.vecCons X.1 (Matrix.vecCons Y.1 (Matrix.vecCons (place c).toZFSet fun i => (a i).toZFSet))))
    (x : Fin n → KI hE H I) : Q (siterS hE H I) (Matrix.vecCons (SIter.cst hE H I X) (Matrix.vecCons (SIter.cst hE H I Y) (Matrix.vecCons (SIter.kap hE H I) fun i => (x i).1))) := by
  choose F e using fun i => exists_cl hE H (x i).1
  let K (Y : Lev V (typeLT A)) : SName c V I := ⟨fun _ => Y.1, 0, fun _ => Y.1, Fin.elim0, sfun_const₀ hE Y.2, rfl⟩
  have h1 := (los_bd hE H hQ (I := I) (Matrix.vecCons (K X) (Matrix.vecCons (K Y) (Matrix.vecCons (K ⟨_, lev_kap (c := c) hE⟩) F)))).mpr (by
    have h2 : Lg hE H I {s | ∀ i, s ∈ {s | (F i).1 s ∈ (place c).toZFSet}} := lg_fin hE H fun i => by
      have := (x i).2; rw [← e i] at this; exact this
    refine AE.mono h2 fun s hs => ?_
    choose a ha k using fun i => Ordinal.mem_toZFSet_iff.mp (hs i)
    refine (iff_of_eq (congrArg (Q (ZV V)) (funext ?_))).mp (h a ha)
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => k i)))
  refine (iff_of_eq (congrArg (Q (siterS hE H I)) (funext ?_))).mp h1
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => e i))

/-- The function b ↦ ω·b on κ, as an element of L_δ[V]. -/
noncomputable def omS : Lev V (typeLT A) := ⟨(om_lev hE H).choose, (om_lev hE H).choose_spec.1⟩
theorem omS_spec : IsF (fun b => ω * b) (omS hE H).1 (place c) := (om_lev hE H).choose_spec.2
variable (I) in
/-- The function in M_I. -/
noncomputable abbrev com : SIter hE H I := SIter.cst hE H I (omS hE H)

theorem omS_vl {b : Ordinal.{u}} (hb : b < place c) {w : ZFSet.{u}} : (ZV V).Vl (omS hE H).1 b.toZFSet w ↔ w = (ω * b).toZFSet := by
  rw [vlZ, (omS_spec hE H).vl]
  constructor
  · rintro ⟨b', -, e, rfl⟩; rw [Ordinal.toZFSet_injective e]
  · rintro rfl; exact ⟨b, hb, rfl, rfl⟩

/-- f(x) = y as a bounded formula. -/
theorem bd_vl' {n : ℕ} {f g h : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) (hg : Vr n g) (hh : Vr n h) : Bd n fun S t => S.Vl (f S t) (g S t) (h S t) := bd_vl hf hg hh

theorem ex_kom (x : KI hE H I) : ∃ y : KI hE H I, (siterS hE H I).Vl (com hE H I) x.1 y.1 := by
  have b : Bd.{u+1} 3 fun S t => ∃ w, S.E w (t 1) ∧ S.Vl (t 0) (t 2) w := Bd.ex (Q := fun S t w => S.Vl (t 0) (t 2) w) (vr 1) (bd_vl (vr 0) (vr 2) (vr 3))
  obtain ⟨w, h1, h2⟩ := law hE H (n := 1) b (omS hE H) (fun a ha => ⟨(ω * a 0).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (om_kap hE H (ha 0)), (omS_vl hE H (ha 0)).mpr rfl⟩) ![x]
  exact ⟨⟨w, h1⟩, h2⟩

/-- **ω·x.** -/
noncomputable def kom (x : KI hE H I) : KI hE H I := (ex_kom hE H x).choose

theorem kom_iff {x y : KI hE H I} : (siterS hE H I).Vl (com hE H I) x.1 y.1 ↔ kom hE H x = y := by
  have k := (ex_kom hE H x).choose_spec
  constructor
  · intro h
    have b : Bd.{u+1} 5 fun S t => S.Vl (t 0) (t 2) (t 3) → S.Vl (t 0) (t 2) (t 4) → t 3 = t 4 :=
      (bd_vl (vr 0) (vr 2) (vr 3)).imp ((bd_vl (vr 0) (vr 2) (vr 4)).imp (.eq (vr 3) (vr 4)))
    exact Subtype.ext (law hE H (n := 3) b (omS hE H) (fun a ha h1 h2 => ((omS_vl hE H (ha 0)).mp h1).trans ((omS_vl hE H (ha 0)).mp h2).symm) ![x, kom hE H x, y] k h)
  · rintro rfl; exact k
theorem kvl (x : KI hE H I) : (siterS hE H I).Vl (com hE H I) x.1 (kom hE H x).1 := (kom_iff hE H).mpr rfl

theorem kom_jk (a : Iio (place c)) : kom hE H (jk hE H I a) = jk hE H I ⟨ω * a.1, om_kap hE H a.2⟩ :=
  (kom_iff hE H).mp ((cst_bd hE H (I := I) (n := 3) (Q := fun S t => S.Vl (t 0) (t 1) (t 2)) (bd_vl (vr 0) (vr 1) (vr 2))
    ![omS hE H, ⟨_, below_lev a.2⟩, ⟨_, below_lev (om_kap hE H a.2)⟩]).mpr ((omS_vl hE H a.2).mpr rfl))

theorem kom_mono : StrictMono (kom hE H (I := I)) := fun x y l => by
  have b : Bd.{u+1} 6 fun S t => S.E (t 2) (t 3) → S.Vl (t 0) (t 2) (t 4) → S.Vl (t 0) (t 3) (t 5) → S.E (t 4) (t 5) :=
    (Bd.mem (vr 2) (vr 3)).imp ((bd_vl (vr 0) (vr 2) (vr 4)).imp ((bd_vl (vr 0) (vr 3) (vr 5)).imp (.mem (vr 4) (vr 5))))
  refine law hE H (n := 4) b (omS hE H) (fun a ha h0 h1 h2 => ?_) ![x, y, kom hE H x, kom hE H y] l (kvl hE H _) (kvl hE H _)
  have e1 := Ordinal.toZFSet_injective ((omS_vl hE H (ha 0)).mp h1)
  have e2 := Ordinal.toZFSet_injective ((omS_vl hE H (ha 1)).mp h2)
  refine Ordinal.toZFSet_mem_toZFSet_iff.mpr ?_
  rw [e1, e2]
  exact (mul_lt_mul_iff_right₀ omega0_pos).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mp h0)
theorem kom_lt {x y : KI hE H I} : kom hE H x < kom hE H y ↔ x < y := (kom_mono hE H).lt_iff_lt

theorem kom_ge (x : KI hE H I) : x ≤ kom hE H x := by
  have b : Bd.{u+1} 4 fun S t => S.Vl (t 0) (t 2) (t 3) → ¬ S.E (t 3) (t 2) := (bd_vl (vr 0) (vr 2) (vr 3)).imp (Bd.mem (vr 3) (vr 2)).not
  refine not_lt.mp (law hE H (n := 2) b (omS hE H) (fun a ha h1 => ?_) ![x, kom hE H x] (kvl hE H _))
  have e1 : a 1 = ω * a 0 := Ordinal.toZFSet_injective ((omS_vl hE H (ha 0)).mp h1)
  refine fun k => absurd (Ordinal.toZFSet_mem_toZFSet_iff.mp k) (not_lt.mpr ?_)
  change a 0 ≤ a 1
  rw [e1]; exact Ordinal.le_mul_right _ omega0_pos

/-- ω·(x + y) = ω·x + ω·y. -/
theorem kom_add (x y : KI hE H I) : kom hE H (kadd hE H x y) = kadd hE H (kom hE H x) (kom hE H y) := by
  -- the variables: x, y, x + y, ω·x, ω·y, ω·(x + y), ω·x + ω·y
  have b : Bd.{u+1} 10 fun S t => S.Plus (t 0) (t 3) (t 4) (t 5) → S.Vl (t 1) (t 3) (t 6) → S.Vl (t 1) (t 4) (t 7) → S.Vl (t 1) (t 5) (t 8) → S.Plus (t 0) (t 6) (t 7) (t 9) → t 8 = t 9 :=
    (bd_plus (vr 0) (vr 3) (vr 4) (vr 5)).imp ((bd_vl (vr 1) (vr 3) (vr 6)).imp ((bd_vl (vr 1) (vr 4) (vr 7)).imp ((bd_vl (vr 1) (vr 5) (vr 8)).imp
      ((bd_plus (vr 0) (vr 6) (vr 7) (vr 9)).imp (.eq (vr 8) (vr 9))))))
  refine Subtype.ext (law2 hE H (n := 7) b (addS hE H) (omS hE H) (fun a ha h1 h2 h3 h4 h5 => ?_)
    ![x, y, kadd hE H x y, kom hE H x, kom hE H y, kom hE H (kadd hE H x y), kadd hE H (kom hE H x) (kom hE H y)] (kplus hE H _ _) (kvl hE H _) (kvl hE H _) (kvl hE H _) (kplus hE H _ _))
  have P := addS_spec hE H
  have e1 : a 2 = a 0 + a 1 := Ordinal.toZFSet_injective ((P.plus (ha 0) (ha 1)).mp h1)
  have e2 : a 3 = ω * a 0 := Ordinal.toZFSet_injective ((omS_vl hE H (ha 0)).mp h2)
  have e3 : a 4 = ω * a 1 := Ordinal.toZFSet_injective ((omS_vl hE H (ha 1)).mp h3)
  have e4 := (omS_vl hE H (ha 2)).mp h4
  have e5 := (P.plus (ha 3) (ha 4)).mp h5
  refine e4.trans (Eq.trans ?_ e5.symm)
  rw [e1, e2, e3, mul_add]

theorem ido_om (p : Ordinal.{u}) : Ido (ω * p) ↔ Ido p := by
  rw [ido_iff, ido_iff]
  constructor
  · rintro ⟨g, e⟩
    have hg : 1 ≤ g := by
      by_contra k
      have k : g = 0 := Order.lt_one_iff.mp (not_le.mp k)
      rw [k, opow_zero] at e
      rcases eq_or_ne p 0 with rfl | hp
      · rw [mul_zero] at e; exact zero_ne_one e
      · have : ω ≤ ω * p := Ordinal.le_mul_left _ (pos_iff_ne_zero.mpr hp)
        rw [e] at this; exact absurd this (not_le.mpr one_lt_omega0)
    refine ⟨g - 1, ?_⟩
    have : ω * p = ω * ω ^ (g - 1) := by
      conv_rhs => rw [← opow_one ω, ← opow_mul, one_mul] 
      rw [← opow_add, Ordinal.add_sub_cancel_of_le hg]; exact e
    exact mul_left_cancel₀ omega0_ne_zero this
  · rintro ⟨g, rfl⟩
    exact ⟨1 + g, by rw [opow_add, opow_one]⟩

theorem kom_ind (x : KI hE H I) : (kiS hE H I).Ind (kom hE H x) ↔ (kiS hE H I).Ind x := by
  have b : Bd.{u+1} 5 fun S t => S.Vl (t 1) (t 3) (t 4) → (S.In (t 0) (t 4) ↔ S.In (t 0) (t 3)) :=
    (bd_vl (vr 1) (vr 3) (vr 4)).imp ((bd_in (vr 0) (vr 4)).iff (bd_in (vr 0) (vr 3)))
  rw [ki_ind, ki_ind]
  refine law2 hE H (n := 2) b (addS hE H) (omS hE H) (fun a ha h1 => ?_) ![x, kom hE H x] (kvl hE H _)
  have P := addS_spec hE H
  have e1 : a 1 = ω * a 0 := Ordinal.toZFSet_injective ((omS_vl hE H (ha 0)).mp h1)
  refine (P.ind (V := V) (ha 1).le).trans (Iff.trans ?_ (P.ind (V := V) (ha 0).le).symm)
  rw [e1]; exact ido_om _

/-- **ω·κ_i = κ_i.** -/
theorem kom_pt (i : I) : kom hE H (kpt hE H i) = kpt hE H i := by
  refine le_antisymm (not_lt.mp fun l => ?_) (kom_ge hE H _)
  -- ω·x is the supremum of the ω·x' for x' < x, if x is a limit
  have b : Bd.{u+1} 5 fun S t => S.Dr 1 (t 2) → S.Vl (t 0) (t 2) (t 3) → S.E (t 4) (t 3) → ∃ x, S.E x (t 2) ∧ ∃ y, S.E y (t 1) ∧ (S.Vl (t 0) x y ∧ S.E (t 4) y) :=
    (bd_dr 1 (vr 2)).imp ((bd_vl (vr 0) (vr 2) (vr 3)).imp ((Bd.mem (vr 4) (vr 3)).imp
      (Bd.ex (Q := fun S t x => ∃ y, S.E y (t 1) ∧ (S.Vl (t 0) x y ∧ S.E (t 4) y)) (vr 2) (Bd.ex (n := 6) (Q := fun S t y => S.Vl (t 0) (t 5) y ∧ S.E (t 4) y) (vr 1)
        ((bd_vl (vr 0) (vr 5) (vr 6)).and (.mem (vr 4) (vr 6)))))))
  obtain ⟨x, h1, y, h2, h3, h4⟩ := law hE H (n := 3) b (omS hE H) (fun a ha h1 h2 h3 => by
    have e1 : a 1 = ω * a 0 := Ordinal.toZFSet_injective ((omS_vl hE H (ha 0)).mp h2)
    have d : Der 1 (a 0) := (drZ 1 _).mp h1
    have l : a 2 < a 1 := Ordinal.toZFSet_mem_toZFSet_iff.mp h3
    rw [e1] at l
    obtain ⟨b, hb, l⟩ := lt_om.mp l
    have sb : Order.succ b < a 0 := ((der_one _).mp d).succ_lt hb
    refine ⟨(Order.succ b).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr sb, (ω * Order.succ b).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (om_kap hE H (sb.trans (ha 0))),
      (omS_vl hE H (sb.trans (ha 0))).mpr rfl, Ordinal.toZFSet_mem_toZFSet_iff.mpr ?_⟩
    rw [Ordinal.mul_succ]; exact l) ![kpt hE H i, kom hE H (kpt hE H i), kpt hE H i] ((dr_ki hE H 1 _).mpr (pt_der hE H i)) (kvl hE H _) l
  obtain ⟨y', h5, h6⟩ := pt_two hE H (Q := fun S t => S.Vl (t 0) (t 1) (t 3)) (bd_vl (vr 0) (vr 1) (vr 3)) (omS hE H)
    (fun a ha _ _ => ⟨ω * a, om_kap hE H ha, (omS_vl hE H ha).mpr rfl⟩) i x h1 x h1
  obtain ⟨z, rfl⟩ : ∃ z : KI hE H I, z.1 = y := ⟨⟨y, h2⟩, rfl⟩
  have e : z = KI.mk' hE H (x := kpt hE H i) h5 :=
    ((kom_iff hE H (x := KI.mk' hE H (x := kpt hE H i) h1) (y := z)).mp h3).symm.trans
      ((kom_iff hE H (x := KI.mk' hE H (x := kpt hE H i) h1) (y := KI.mk' hE H (x := kpt hE H i) h5)).mp h6)
  have l1 : z < kpt hE H i := by rw [e]; exact h5
  have l2 : kpt hE H i < z := h4
  exact lt_asymm l1 l2

theorem kom_point (x : KI hE H I) : (∃ i, kom hE H x = kpt hE H i) ↔ ∃ i, x = kpt hE H i := by
  refine exists_congr fun i => ⟨fun h => (kom_mono hE H).injective (h.trans (kom_pt hE H i).symm), ?_⟩
  rintro rfl; exact kom_pt hE H i

theorem kmap_kom {σ : I → J} (hσ : StrictMono σ) (x : KI hE H I) : kmap hE H hσ (kom hE H x) = kom hE H (kmap hE H hσ x) :=
  ((kom_iff hE H).mp ((map_bd hE H hσ (n := 3) (Q := fun S t => S.Vl (t 0) (t 1) (t 2)) (bd_vl (vr 0) (vr 1) (vr 2)) ![com hE H I, x.1, (kom hE H x).1]).mpr (kvl hE H x))).symm
end Iterates
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.kom_point
#print axioms LogicUnity.CrossRepo.MainCoitPart.kom_ind
#print axioms LogicUnity.CrossRepo.MainCoitPart.kom_add
#print axioms LogicUnity.CrossRepo.MainCoitPart.kmap_kom
