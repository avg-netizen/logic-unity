import MeasInSet
import MeasInSum
import LogicUnity.CrossRepo.RoadCrossRootMainMeasColLevel

/-!
# Addition inside the iterates

`kadd`: the addition of M_I on the image of κ, read off from the constant "graph of addition below κ" (`addS`). `law`: what is true for all tuples of
ordinals below κ is true for all tuples below the image of κ. `kiS`: the laws of ordered sums (`Sums`). `kmap_add`, `kmap_ind`: the maps that come from
increasing maps of the index orders respect sums and indecomposable elements. `pt_ind`: points are indecomposable. `knx`: the next indecomposable
element, x·ω in the usual notation; `knx_pt`: it stays below a point.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal
open Rel MainBench
open LogicUnity.CrossRepo.MainMeasIn (Sums)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-- ((x, y), u) ∈ G. -/
def Str.Plus (S : Str.{v}) (G x y w : S.M) : Prop := S.So G fun q w' => S.Pr q x y ∧ w' = w
/-- p is indecomposable for the addition G. -/
def Str.In (S : Str.{v}) (G p : S.M) : Prop := (∃ y, S.E y p ∧ y = y) ∧ ∀ y, S.E y p → ∀ z, S.E z p → ∃ w, S.E w p ∧ S.Plus G y z w

section Formulas
variable {n : ℕ} {G x y w : ∀ S : Str.{v}, (Fin n → S.M) → S.M}

theorem bd_plus (hG : Vr n G) (hx : Vr n x) (hy : Vr n y) (hw : Vr n w) : Bd n fun S t => S.Plus (G S t) (x S t) (y S t) (w S t) := by
  obtain ⟨g, hg⟩ := hG; obtain ⟨i, hi⟩ := hx; obtain ⟨j, hj⟩ := hy; obtain ⟨k, hk⟩ := hw
  have v {n : ℕ} (i : Fin n) : Vr.{v} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩
  have : Bd.{v} 4 fun S t => S.Plus (t 0) (t 1) (t 2) (t 3) :=
    bd_so (T := fun S t q w' => S.Pr q (t 1) (t 2) ∧ w' = t 3) (v 0) ((bd_pr (v 6) (v 1) (v 2)).and (.eq (v 7) (v 3)))
  exact (this.rename ![g, i, j, k]).congr fun S x => by rw [hg, hi, hj, hk]; exact Iff.rfl

theorem bd_in (hG : Vr n G) (hx : Vr n x) : Bd n fun S t => S.In (G S t) (x S t) := by
  obtain ⟨g, hg⟩ := hG; obtain ⟨i, hi⟩ := hx
  have v {n : ℕ} (i : Fin n) : Vr.{v} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩
  have : Bd.{v} 2 fun S t => S.In (t 0) (t 1) :=
    (Bd.ex (Q := fun S t y => y = y) (v 1) (.eq .last .last)).and (Bd.all (Q := fun S t y => ∀ z, S.E z (t 1) → ∃ w, S.E w (t 1) ∧ S.Plus (t 0) y z w) (v 1)
      (Bd.all (n := 3) (Q := fun S t z => ∃ w, S.E w (t 1) ∧ S.Plus (t 0) (t 2) z w) (v 1) (Bd.ex (n := 4) (Q := fun S t w => S.Plus (t 0) (t 2) (t 3) w) (v 1)
        (bd_plus (v 0) (v 2) (v 3) (v 4)))))
  exact (this.rename ![g, i]).congr fun S x => by rw [hg, hi]; exact Iff.rfl
end Formulas

section Sets
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

theorem IsAdd.plus {X : ZFSet.{u}} (h : IsAdd c X) {a b : Ordinal.{u}} (ha : a < place c) (hb : b < place c) {w : ZFSet.{u}} :
    (ZV V).Plus X a.toZFSet b.toZFSet w ↔ w = (a + b).toZFSet := by
  refine Str.so_iff.trans ⟨?_, ?_⟩
  · rintro ⟨q, w', k, k1, rfl⟩
    obtain ⟨a', b', -, -, e⟩ := (h _).mp (vlZ.mp k)
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
    obtain ⟨e3, e4⟩ := ZFSet.pair_inj.mp ((prZ.mp k1).symm.trans e1)
    rw [e2, Ordinal.toZFSet_injective e3, Ordinal.toZFSet_injective e4]
  · rintro rfl
    exact ⟨_, _, vlZ.mpr ((h _).mpr ⟨a, b, ha, hb, rfl⟩), prZ.mpr rfl, rfl⟩

/-- Indecomposable ordinals. -/
def Ido (p : Ordinal.{u}) : Prop := 0 < p ∧ ∀ a < p, ∀ b < p, a + b < p

theorem IsAdd.ind {X : ZFSet.{u}} (h : IsAdd c X) {p : Ordinal.{u}} (hp : p ≤ place c) : (ZV V).In X p.toZFSet ↔ Ido p := by
  refine and_congr ⟨?_, ?_⟩ ⟨fun k a ha b hb => ?_, fun k y hy z hz => ?_⟩
  · rintro ⟨y, hy, -⟩; obtain ⟨b, hb, -⟩ := Ordinal.mem_toZFSet_iff.mp hy; exact zero_le.trans_lt hb
  · exact fun hb => ⟨(0 : Ordinal.{u}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hb, rfl⟩
  · obtain ⟨w, h1, h2⟩ := k _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha) _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
    rw [(h.plus (V := V) (ha.trans_le hp) (hb.trans_le hp)).mp h2] at h1
    exact Ordinal.toZFSet_mem_toZFSet_iff.mp h1
  · obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr (k a ha b hb), (h.plus (ha.trans_le hp) (hb.trans_le hp)).mpr rfl⟩
end Sets

section Iterates
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I J : Type u} [LinearOrder I] [LinearOrder J]

/-- The graph of addition below κ, as an element of L_δ[V]. -/
noncomputable def addS : Lev V (typeLT A) := ⟨(add_lev hE H).choose, (add_lev hE H).choose_spec.1⟩
theorem addS_spec : IsAdd c (addS hE H).1 := (add_lev hE H).choose_spec.2
variable (I) in
/-- The addition of M_I. -/
noncomputable abbrev cadd : SIter hE H I := SIter.cst hE H I (addS hE H)

/-- **What is true for all tuples below κ is true for all tuples below its image**; with a constant X. -/
theorem law {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin (n+2) → S.M) → Prop} (hQ : Bd (n+2) Q) (X : Lev V (typeLT A))
    (h : ∀ a : Fin n → Ordinal.{u}, (∀ i, a i < place c) → Q (ZV V) (Matrix.vecCons X.1 (Matrix.vecCons (place c).toZFSet fun i => (a i).toZFSet)))
    (x : Fin n → KI hE H I) : Q (siterS hE H I) (Matrix.vecCons (SIter.cst hE H I X) (Matrix.vecCons (SIter.kap hE H I) fun i => (x i).1)) := by
  choose F e using fun i => exists_cl hE H (x i).1
  let K (Y : Lev V (typeLT A)) : SName c V I := ⟨fun _ => Y.1, 0, fun _ => Y.1, Fin.elim0, sfun_const₀ hE Y.2, rfl⟩
  have h1 := (los_bd hE H hQ (I := I) (Matrix.vecCons (K X) (Matrix.vecCons (K ⟨_, lev_kap (c := c) hE⟩) F))).mpr (by
    have h2 : Lg hE H I {s | ∀ i, s ∈ {s | (F i).1 s ∈ (place c).toZFSet}} := lg_fin hE H fun i => by
      have := (x i).2; rw [← e i] at this; exact this
    refine AE.mono h2 fun s hs => ?_
    choose a ha k using fun i => Ordinal.mem_toZFSet_iff.mp (hs i)
    refine (iff_of_eq (congrArg (Q (ZV V)) (funext ?_))).mp (h a ha)
    refine Fin.cases rfl (Fin.cases rfl fun i => ?_)
    exact k i)
  refine (iff_of_eq (congrArg (Q (siterS hE H I)) (funext ?_))).mp h1
  refine Fin.cases rfl (Fin.cases rfl fun i => ?_)
  exact e i

theorem vr {n : ℕ} (i : Fin n) : Vr.{v} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩

theorem ex_kadd (x y : KI hE H I) : ∃ w : KI hE H I, (siterS hE H I).Plus (cadd hE H I) x.1 y.1 w.1 := by
  have b : Bd.{u+1} 4 fun S t => ∃ w, S.E w (t 1) ∧ S.Plus (t 0) (t 2) (t 3) w :=
    Bd.ex (Q := fun S t w => S.Plus (t 0) (t 2) (t 3) w) (vr 1) (bd_plus (vr 0) (vr 2) (vr 3) (vr 4))
  obtain ⟨w, h1, h2⟩ := law hE H (n := 2) b (addS hE H) (fun a ha => ⟨(a 0 + a 1).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (kap_add hE H (ha 0) (ha 1)),
    ((addS_spec hE H).plus (ha 0) (ha 1)).mpr rfl⟩) ![x, y]
  exact ⟨⟨w, h1⟩, h2⟩

/-- **The sum of two elements of the image of κ in M_I.** -/
noncomputable def kadd (x y : KI hE H I) : KI hE H I := (ex_kadd hE H x y).choose

theorem kadd_iff {x y w : KI hE H I} : (siterS hE H I).Plus (cadd hE H I) x.1 y.1 w.1 ↔ kadd hE H x y = w := by
  have k := (ex_kadd hE H x y).choose_spec
  constructor
  · intro h
    have b : Bd.{u+1} 6 fun S t => S.Plus (t 0) (t 2) (t 3) (t 4) → S.Plus (t 0) (t 2) (t 3) (t 5) → t 4 = t 5 :=
      (bd_plus (vr 0) (vr 2) (vr 3) (vr 4)).imp ((bd_plus (vr 0) (vr 2) (vr 3) (vr 5)).imp (.eq (vr 4) (vr 5)))
    exact Subtype.ext (law hE H (n := 4) b (addS hE H) (fun a ha h1 h2 =>
      (((addS_spec hE H).plus (ha 0) (ha 1)).mp h1).trans (((addS_spec hE H).plus (ha 0) (ha 1)).mp h2).symm) ![x, y, kadd hE H x y, w] k h)
  · rintro rfl; exact k

theorem kplus (x y : KI hE H I) : (siterS hE H I).Plus (cadd hE H I) x.1 y.1 (kadd hE H x y).1 := (kadd_iff hE H).mpr rfl

theorem jk_add {a b : Iio (place c)} : kadd hE H (jk hE H I a) (jk hE H I b) = jk hE H I ⟨a.1 + b.1, kap_add hE H a.2 b.2⟩ :=
  (kadd_iff hE H).mp ((cst_bd hE H (I := I) (n := 4) (Q := fun S t => S.Plus (t 0) (t 1) (t 2) (t 3)) (bd_plus (vr 0) (vr 1) (vr 2) (vr 3))
    ![addS hE H, ⟨_, below_lev a.2⟩, ⟨_, below_lev b.2⟩, ⟨_, below_lev (kap_add hE H a.2 b.2)⟩]).mpr (((addS_spec hE H).plus a.2 b.2).mpr rfl))

variable (I) in
/-- The least element. -/
noncomputable def kz : KI hE H I := jk hE H I ⟨0, kap_pos hE H⟩

theorem kz_le (x : KI hE H I) : kz hE H I ≤ x := by
  have h : (siterS hE H I).Emp (kz hE H I).1 := (cst_bd hE H (I := I) (n := 1) (Q := fun S t => S.Emp (t 0)) (bd_emp (vr 0)) ![⟨_, below_lev (kap_pos hE H)⟩]).mpr
    (empZ.mpr Ordinal.toZFSet_zero)
  exact not_lt.mp fun l => h x.1 l

theorem kin_iff (p : KI hE H I) : (siterS hE H I).In (cadd hE H I) p.1 ↔ kz hE H I < p ∧ ∀ u < p, ∀ v < p, kadd hE H u v < p := by
  refine and_congr ⟨?_, fun h => ⟨_, h, rfl⟩⟩ ⟨fun h u hu v hv => ?_, fun h y hy z hz => ?_⟩
  · rintro ⟨y, hy, -⟩; exact (kz_le hE H (KI.mk' hE H hy)).trans_lt hy
  · obtain ⟨w, h1, h2⟩ := h u.1 hu v.1 hv
    have : kadd hE H u v = KI.mk' hE H h1 := (kadd_iff hE H).mp h2
    rw [this]; exact h1
  · exact ⟨_, h (KI.mk' hE H hy) hy (KI.mk' hE H hz) hz, kplus hE H (KI.mk' hE H hy) (KI.mk' hE H hz)⟩

variable (I) in
/-- **The laws of ordinal addition in M_I.** -/
noncomputable def kiS : Sums (KI hE H I) where
  z := kz hE H I
  add := kadd hE H
  zle := kz_le hE H
  add_z x := by
    have b : Bd.{u+1} 5 fun S t => S.Emp (t 3) → S.Plus (t 0) (t 2) (t 3) (t 4) → t 4 = t 2 := (bd_emp (vr 3)).imp ((bd_plus (vr 0) (vr 2) (vr 3) (vr 4)).imp (.eq (vr 4) (vr 2)))
    refine Subtype.ext (law hE H (n := 3) b (addS hE H) (fun a ha h1 h2 => ?_) ![x, kz hE H I, kadd hE H x (kz hE H I)] (fun z hz => not_lt.mpr (kz_le hE H (KI.mk' hE H hz)) hz) (kplus hE H _ _))
    have e : a 1 = 0 := Ordinal.toZFSet_injective ((empZ.mp h1).trans Ordinal.toZFSet_zero.symm)
    refine (((addS_spec hE H).plus (ha 0) (ha 1)).mp h2).trans ?_
    rw [e, add_zero]; rfl
  z_add x := by
    have b : Bd.{u+1} 5 fun S t => S.Emp (t 3) → S.Plus (t 0) (t 3) (t 2) (t 4) → t 4 = t 2 := (bd_emp (vr 3)).imp ((bd_plus (vr 0) (vr 3) (vr 2) (vr 4)).imp (.eq (vr 4) (vr 2)))
    refine Subtype.ext (law hE H (n := 3) b (addS hE H) (fun a ha h1 h2 => ?_) ![x, kz hE H I, kadd hE H (kz hE H I) x] (fun z hz => not_lt.mpr (kz_le hE H (KI.mk' hE H hz)) hz) (kplus hE H _ _))
    have e : a 1 = 0 := Ordinal.toZFSet_injective ((empZ.mp h1).trans Ordinal.toZFSet_zero.symm)
    refine (((addS_spec hE H).plus (ha 1) (ha 0)).mp h2).trans ?_
    rw [e, zero_add]; rfl
  assoc x y t := by
    -- the variables: x, y, t, x + y, (x + y) + t, y + t, x + (y + t)
    have b : Bd.{u+1} 9 fun S t => S.Plus (t 0) (t 2) (t 3) (t 5) → S.Plus (t 0) (t 5) (t 4) (t 6) → S.Plus (t 0) (t 3) (t 4) (t 7) → S.Plus (t 0) (t 2) (t 7) (t 8) → t 6 = t 8 :=
      (bd_plus (vr 0) (vr 2) (vr 3) (vr 5)).imp ((bd_plus (vr 0) (vr 5) (vr 4) (vr 6)).imp ((bd_plus (vr 0) (vr 3) (vr 4) (vr 7)).imp
        ((bd_plus (vr 0) (vr 2) (vr 7) (vr 8)).imp (.eq (vr 6) (vr 8)))))
    refine Subtype.ext (law hE H (n := 7) b (addS hE H) (fun a ha h1 h2 h3 h4 => ?_)
      ![x, y, t, kadd hE H x y, kadd hE H (kadd hE H x y) t, kadd hE H y t, kadd hE H x (kadd hE H y t)] (kplus hE H _ _) (kplus hE H _ _) (kplus hE H _ _) (kplus hE H _ _))
    have P := addS_spec hE H
    have e1 : a 3 = a 0 + a 1 := Ordinal.toZFSet_injective ((P.plus (ha 0) (ha 1)).mp h1)
    have e2 := (P.plus (ha 3) (ha 2)).mp h2
    have e3 : a 5 = a 1 + a 2 := Ordinal.toZFSet_injective ((P.plus (ha 1) (ha 2)).mp h3)
    have e4 := (P.plus (ha 0) (ha 5)).mp h4
    refine e2.trans (Eq.trans ?_ e4.symm)
    rw [e1, e3, add_assoc]
  lt_right x y t l := by
    have b : Bd.{u+1} 7 fun S t => S.E (t 3) (t 4) → S.Plus (t 0) (t 2) (t 3) (t 5) → S.Plus (t 0) (t 2) (t 4) (t 6) → S.E (t 5) (t 6) :=
      (Bd.mem (vr 3) (vr 4)).imp ((bd_plus (vr 0) (vr 2) (vr 3) (vr 5)).imp ((bd_plus (vr 0) (vr 2) (vr 4) (vr 6)).imp (.mem (vr 5) (vr 6))))
    refine law hE H (n := 5) b (addS hE H) (fun a ha h0 h1 h2 => ?_) ![x, y, t, kadd hE H x y, kadd hE H x t] l (kplus hE H _ _) (kplus hE H _ _)
    have P := addS_spec hE H
    have e1 := Ordinal.toZFSet_injective ((P.plus (ha 0) (ha 1)).mp h1)
    have e2 := Ordinal.toZFSet_injective ((P.plus (ha 0) (ha 2)).mp h2)
    refine Ordinal.toZFSet_mem_toZFSet_iff.mpr ?_
    rw [e1, e2]; exact (add_lt_add_iff_left _).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mp h0)
  mono_left x y t l := by
    have b : Bd.{u+1} 7 fun S t => ¬ S.E (t 3) (t 2) → S.Plus (t 0) (t 2) (t 4) (t 5) → S.Plus (t 0) (t 3) (t 4) (t 6) → ¬ S.E (t 6) (t 5) :=
      (Bd.mem (vr 3) (vr 2)).not.imp ((bd_plus (vr 0) (vr 2) (vr 4) (vr 5)).imp ((bd_plus (vr 0) (vr 3) (vr 4) (vr 6)).imp (Bd.mem (vr 6) (vr 5)).not))
    refine not_lt.mp (law hE H (n := 5) b (addS hE H) (fun a ha h0 h1 h2 => ?_) ![x, y, t, kadd hE H x t, kadd hE H y t] (not_lt.mpr l) (kplus hE H _ _) (kplus hE H _ _))
    have P := addS_spec hE H
    have e1 := Ordinal.toZFSet_injective ((P.plus (ha 0) (ha 2)).mp h1)
    have e2 := Ordinal.toZFSet_injective ((P.plus (ha 1) (ha 2)).mp h2)
    refine fun k => absurd (Ordinal.toZFSet_mem_toZFSet_iff.mp k) (not_lt.mpr ?_)
    rw [e1, e2]; exact add_le_add_left (not_lt.mp fun l => h0 (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)) _
  absorb p q hp l := by
    have b : Bd.{u+1} 5 fun S t => S.In (t 0) (t 2) → S.E (t 3) (t 2) → S.Plus (t 0) (t 3) (t 2) (t 4) → t 4 = t 2 :=
      (bd_in (vr 0) (vr 2)).imp ((Bd.mem (vr 3) (vr 2)).imp ((bd_plus (vr 0) (vr 3) (vr 2) (vr 4)).imp (.eq (vr 4) (vr 2))))
    refine Subtype.ext (law hE H (n := 3) b (addS hE H) (fun a ha h0 h1 h2 => ?_) ![p, q, kadd hE H q p] ((kin_iff hE H p).mpr hp) l (kplus hE H _ _))
    have P := addS_spec hE H
    have h0 := (P.ind (V := V) (ha 0).le).mp h0
    have h1 : a 1 < a 0 := Ordinal.toZFSet_mem_toZFSet_iff.mp h1
    refine ((P.plus (ha 1) (ha 0)).mp h2).trans (congrArg Ordinal.toZFSet (show a 1 + a 0 = a 0 from le_antisymm (le_of_forall_lt fun e he => ?_) ?_))
    · rcases lt_or_ge e (a 1) with l | l
      · exact l.trans h1
      · have e1 : a 1 + (e - a 1) = e := Ordinal.add_sub_cancel_of_le l
        rw [← e1] at he ⊢
        exact h0.2 _ h1 _ ((add_lt_add_iff_left _).mp he)
    · conv_lhs => rw [← zero_add (a 0)]
      exact add_le_add_left zero_le _

theorem ki_ind (p : KI hE H I) : (kiS hE H I).Ind p ↔ (siterS hE H I).In (cadd hE H I) p.1 := (kin_iff hE H p).symm

/-! ### Maps -/

variable {σ : I → J} (hσ : StrictMono σ)

theorem kmap_add (x y : KI hE H I) : kmap hE H hσ (kadd hE H x y) = kadd hE H (kmap hE H hσ x) (kmap hE H hσ y) :=
  ((kadd_iff hE H).mp ((map_bd hE H hσ (n := 4) (Q := fun S t => S.Plus (t 0) (t 1) (t 2) (t 3)) (bd_plus (vr 0) (vr 1) (vr 2) (vr 3))
    ![cadd hE H I, x.1, y.1, (kadd hE H x y).1]).mpr (kplus hE H x y))).symm

theorem kmap_ind (x : KI hE H I) : (kiS hE H J).Ind (kmap hE H hσ x) ↔ (kiS hE H I).Ind x := by
  rw [ki_ind, ki_ind]
  exact map_bd hE H hσ (n := 2) (Q := fun S t => S.In (t 0) (t 1)) (bd_in (vr 0) (vr 1)) ![cadd hE H I, x.1]

theorem kmap_jk (a : Iio (place c)) : kmap hE H hσ (jk hE H I a) = jk hE H J a := rfl

/-! ### Below a point -/

/-- **What has a solution below κ has a solution below each point**; two arguments and a constant X. -/
theorem pt_two {Q : ∀ S : Str.{u+1}, (Fin 4 → S.M) → Prop} (hQ : Bd 4 Q) (X : Lev V (typeLT A))
    (h : ∀ a < place c, ∀ a' < place c, ∃ b < place c, Q (ZV V) ![X.1, a.toZFSet, a'.toZFSet, b.toZFSet]) (i : I) :
    ∀ x, SIter.mem hE H I x (SIter.pt hE H i) → ∀ x', SIter.mem hE H I x' (SIter.pt hE H i) →
      ∃ y, SIter.mem hE H I y (SIter.pt hE H i) ∧ Q (siterS hE H I) ![SIter.cst hE H I X, x, x', y] := by
  let σ : PUnit.{u+1} → I := fun _ => i
  have hσ : StrictMono σ := fun a b l => absurd l (lt_irrefl _)
  have key : ∀ x, SIter.mem hE H _ x (SIter.pt hE H PUnit.unit.{u+1}) → ∀ x', SIter.mem hE H _ x' (SIter.pt hE H PUnit.unit) →
      ∃ y, SIter.mem hE H _ y (SIter.pt hE H PUnit.unit) ∧ Q (siterS hE H PUnit.{u+1}) ![SIter.cst hE H _ X, x, x', y] := by
    intro x hx x' hx'
    obtain ⟨a, ha, rfl⟩ := (pt_elem hE H x).mp hx
    obtain ⟨a', ha', rfl⟩ := (pt_elem hE H x').mp hx'
    obtain ⟨b, hb, k⟩ := h a ha a' ha'
    refine ⟨Cs hE H _ hb, (pt_elem hE H _).mpr ⟨b, hb, rfl⟩, ?_⟩
    refine (iff_of_eq (congrArg (Q _) (funext fun i => ?_))).mp ((cst_bd hE H hQ ![X, ⟨_, below_lev ha⟩, ⟨_, below_lev ha'⟩, ⟨_, below_lev hb⟩]).mpr
      ((iff_of_eq (congrArg (Q _) (funext fun i => ?_))).mp k))
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  have b : Bd.{u+1} 2 fun S p => ∀ x, S.E x (p 0) → ∀ x', S.E x' (p 0) → ∃ y, S.E y (p 0) ∧ Q S ![p 1, x, x', y] :=
    Bd.all (Q := fun S p x => ∀ x', S.E x' (p 0) → ∃ y, S.E y (p 0) ∧ Q S ![p 1, x, x', y]) (vr 0)
      (Bd.all (n := 3) (Q := fun S p x' => ∃ y, S.E y (p 0) ∧ Q S ![p 1, p 2, x', y]) (vr 0)
        (Bd.ex (n := 4) (Q := fun S p y => Q S ![p 1, p 2, p 3, y]) (vr 0)
          ((hQ.rename (k := 5) ![1, 2, 3, 4]).congr fun S x => iff_of_eq (congrArg (Q S) (funext fun i => by fin_cases i <;> rfl)))))
  intro x hx x' hx'
  obtain ⟨y, h1, h2⟩ := (map_bd hE H hσ b ![SIter.pt hE H PUnit.unit, SIter.cst hE H _ X]).mpr key x hx x' hx'
  exact ⟨y, h1, h2⟩

/-- **Points are indecomposable.** -/
theorem pt_ind (i : I) : (kiS hE H I).Ind (kpt hE H i) := by
  refine (ki_ind hE H _).mpr ⟨(pt_lim hE H i).1.imp fun z h => ⟨h, rfl⟩, ?_⟩
  exact pt_two hE H (Q := fun S t => S.Plus (t 0) (t 1) (t 2) (t 3)) (bd_plus (vr 0) (vr 1) (vr 2) (vr 3)) (addS hE H)
    (fun a ha a' ha' => ⟨a + a', kap_add hE H ha ha', ((addS_spec hE H).plus ha ha').mpr rfl⟩) i

include hE H in
/-- **Below κ there are indecomposable ordinals above every ordinal.** -/
theorem ind_unb : ∀ a < place c, ∃ b < place c, a < b ∧ Ido b := by
  intro a ha
  have h1 := (ki_ind hE H _).mp (pt_ind hE H (PUnit.unit.{u+1}))
  have h2 : SIter.mem hE H _ (Cs hE H _ ha) (SIter.pt hE H PUnit.unit.{u+1}) := (pt_elem hE H _).mpr ⟨a, ha, rfl⟩
  have b : Bd.{u+1} 3 fun S t => S.E (t 1) (t 2) ∧ S.In (t 0) (t 2) := (Bd.mem (vr 1) (vr 2)).and (bd_in (vr 0) (vr 2))
  let K (Y : Lev V (typeLT A)) : SName c V PUnit.{u+1} := ⟨fun _ => Y.1, 0, fun _ => Y.1, Fin.elim0, sfun_const₀ hE Y.2, rfl⟩
  have h3 := (los_bd hE H b (I := PUnit.{u+1}) ![K (addS hE H), K ⟨_, below_lev ha⟩, ⟨fun s => (place (s PUnit.unit).1).toZFSet, 1, _, fun _ => PUnit.unit,
      sfun_coord ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 0, rfl⟩]).mp ⟨h2, h1⟩
  obtain ⟨s, h4, h5⟩ := (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).ae_ne h3
  have hs := place_lt.mpr (s PUnit.unit).2
  exact ⟨_, hs, Ordinal.toZFSet_mem_toZFSet_iff.mp h4, ((addS_spec hE H).ind (V := V) hs.le).mp h5⟩

theorem ex_nx (x : KI hE H I) : ∃ y : KI hE H I, x < y ∧ (kiS hE H I).Ind y ∧ ∀ z : KI hE H I, x < z → (kiS hE H I).Ind z → y ≤ z := by
  have b : Bd.{u+1} 3 fun S t => ∃ y, S.E y (t 1) ∧ ((S.E (t 2) y ∧ S.In (t 0) y) ∧ ∀ z, S.E z y → S.E (t 2) z → ¬ S.In (t 0) z) :=
    Bd.ex (Q := fun S t y => (S.E (t 2) y ∧ S.In (t 0) y) ∧ ∀ z, S.E z y → S.E (t 2) z → ¬ S.In (t 0) z) (vr 1)
      (((Bd.mem (vr 2) (vr 3)).and (bd_in (vr 0) (vr 3))).and (Bd.all (n := 4) (Q := fun S t z => S.E (t 2) z → ¬ S.In (t 0) z) (vr 3)
        ((Bd.mem (vr 2) (vr 4)).imp (bd_in (vr 0) (vr 4)).not)))
  obtain ⟨y, hy, ⟨l, d⟩, k⟩ := law hE H (n := 1) b (addS hE H) (fun a ha => by
    obtain ⟨b, hb, l, d⟩ := ind_unb hE H (a 0) (ha 0)
    let T : Set Ordinal.{u} := {b | a 0 < b ∧ Ido b}
    have hT : T.Nonempty := ⟨b, l, d⟩
    have m := csInf_mem hT
    have lt := (csInf_le' (show b ∈ T from ⟨l, d⟩)).trans_lt hb
    have P := addS_spec hE H
    refine ⟨(sInf T).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr lt, ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr m.1, (P.ind (V := V) lt.le).mpr m.2⟩, fun z hz k1 k => ?_⟩
    obtain ⟨e, he, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact notMem_of_lt_csInf' he ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp k1, (P.ind (V := V) (he.trans lt).le).mp k⟩) ![x]
  exact ⟨⟨y, hy⟩, l, (ki_ind hE H _).mpr d, fun z l' hz => not_lt.mp fun l2 => k z.1 l2 l' ((ki_ind hE H z).mp hz)⟩

/-- **The next indecomposable element** (x·ω, or 1 for x = 0). -/
noncomputable def knx (x : KI hE H I) : KI hE H I := (ex_nx hE H x).choose
theorem knx_spec (x : KI hE H I) : x < knx hE H x ∧ (kiS hE H I).Ind (knx hE H x) ∧ ∀ z : KI hE H I, x < z → (kiS hE H I).Ind z → knx hE H x ≤ z :=
  (ex_nx hE H x).choose_spec

/-- The next indecomposable element of an element below a point is below this point. -/
theorem knx_pt (x : KI hE H I) (i : I) (l : x < kpt hE H i) : knx hE H x < kpt hE H i := by
  obtain ⟨y, h1, h2, h3⟩ := pt_two hE H (I := I) (Q := fun S t => S.E (t 1) (t 3) ∧ S.In (t 0) (t 3)) ((Bd.mem (vr 1) (vr 3)).and (bd_in (vr 0) (vr 3))) (addS hE H)
    (fun a ha _ _ => by
      obtain ⟨b, hb, l, d⟩ := ind_unb hE H a ha
      exact ⟨b, hb, Ordinal.toZFSet_mem_toZFSet_iff.mpr l, ((addS_spec hE H).ind (V := V) hb.le).mpr d⟩) i x.1 l x.1 l
  exact ((knx_spec hE H x).2.2 (KI.mk' hE H (x := kpt hE H i) h1) h2 ((ki_ind hE H _).mpr h3)).trans_lt h1

theorem kmap_knx (x : KI hE H I) : kmap hE H hσ (knx hE H x) = knx hE H (kmap hE H hσ x) := by
  obtain ⟨h1, h2, h3⟩ := knx_spec hE H x
  obtain ⟨k1, k2, k3⟩ := knx_spec hE H (kmap hE H hσ x)
  refine le_antisymm (not_lt.mp fun l => ?_) (k3 _ ((kmap_lt hE H hσ).mpr h1) ((kmap_ind hE H hσ _).mpr h2))
  -- "no indecomposable element between x and y" is bounded
  have b : Bd.{u+1} 3 fun S t => ∀ z, S.E z (t 2) → S.E (t 1) z → ¬ S.In (t 0) z :=
    Bd.all (Q := fun S t z => S.E (t 1) z → ¬ S.In (t 0) z) (vr 2) ((Bd.mem (vr 1) (vr 3)).imp (bd_in (vr 0) (vr 3)).not)
  exact (map_bd hE H hσ b ![cadd hE H I, x.1, (knx hE H x).1]).mpr (fun z hz lz iz =>
    absurd (h3 (KI.mk' hE H hz) lz ((ki_ind hE H _).mpr iz)) (not_le.mpr hz)) _ l k1 ((ki_ind hE H _).mp k2)

end Iterates
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.kiS
#print axioms LogicUnity.CrossRepo.MainCoitPart.kmap_knx
#print axioms LogicUnity.CrossRepo.MainCoitPart.knx_pt
