import LogicUnity.CrossRepo.RoadCrossRootMainCoitCondUnif

/-!
# The enumeration of a definable set of ordinals

M = (L_δ[V], ∈, V) with `Acc V δ`: the parts of levels below δ that are definable over M are elements of M. D is a set of ordinals below δ that is definable
over M, and h : t → D is its increasing enumeration, t < δ.

`dm_enum`: **h is definable over M.** The proof shows by induction that the initial parts of h are elements of M (`seg_mem`).

`enum_cofK`: so **an unbounded set D ⊆ δ of order type κ that is definable over M gives a definable unbounded function κ → δ.**
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Stg
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- Bounded quantifiers over a transitive set. -/
theorem Dl.bex {V X : Set ZFSet.{u}} (t : Trans' X) {n : ℕ} (i : Fin n) {Q : (Fin n → X) → ZFSet.{u} → Prop}
    (h : Dl V X (n+1) fun v => Q (Fin.init v) (v (Fin.last n)).1) : Dl V X n fun v => ∃ a ∈ (v i).1, Q v a := by
  refine (Df.ex (Q := fun (v : Fin n → X) (a : X) => a.1 ∈ (v i).1 ∧ Q v a.1) ((Dl.mem (Fin.last n) i.castSucc).and h)).congr fun v => ?_
  exact ⟨fun ⟨a, ha, q⟩ => ⟨⟨a, t _ (v i).2 _ ha⟩, ha, q⟩, fun ⟨a, ha, q⟩ => ⟨a.1, ha, q⟩⟩

theorem Dl.ball {V X : Set ZFSet.{u}} (t : Trans' X) {n : ℕ} (i : Fin n) {Q : (Fin n → X) → ZFSet.{u} → Prop}
    (h : Dl V X (n+1) fun v => Q (Fin.init v) (v (Fin.last n)).1) : Dl V X n fun v => ∀ a ∈ (v i).1, Q v a := by
  refine (Df.all (Q := fun (v : Fin n → X) (a : X) => a.1 ∈ (v i).1 → Q v a.1) ((Dl.mem (Fin.last n) i.castSucc).imp h)).congr fun v => ?_
  exact ⟨fun k a ha => k a.1 ha, fun k a ha => k ⟨a, t _ (v i).2 _ ha⟩ ha⟩

/-- Two initial parts of a well-order that are isomorphic are equal. -/
theorem iio_eq {A : Type u} [LinearOrder A] [WellFoundedLT A] {y y' : A} (f : Iio y → Iio y') (hf : StrictMono f) (g : Iio y' → Iio y) (hg : StrictMono g) : y = y' := by
  have key : ∀ {y y' : A} (f : Iio y → Iio y'), StrictMono f → y ≤ y' := by
    intro y y' f hf
    by_contra l
    let F : Iio y → Iio y := fun x => ⟨(f x).1, (f x).2.trans (not_le.mp l)⟩
    have hF : StrictMono F := fun a b k => hf k
    have := hF.le_apply (x := ⟨y', not_le.mp l⟩)
    exact absurd (f ⟨y', not_le.mp l⟩).2 (not_lt.mpr this)
  exact le_antisymm (key f hf) (key g hg)

section Enum
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {V : Set ZFSet.{u}} (D : Set Ordinal.{u})

/-- z is an ordinal in D. -/
def InD (z : ZFSet.{u}) : Prop := ∃ o ∈ D, z = o.toZFSet

/-- g contains an isomorphism of the ordinal y onto D ∩ z. -/
def IsoD (g y z : ZFSet.{u}) : Prop :=
  (∀ a ∈ y, ∃ b ∈ z, InD D b ∧ ZFSet.pair a b ∈ g) ∧ (∀ b ∈ z, InD D b → ∃ a ∈ y, ZFSet.pair a b ∈ g) ∧
    ∀ a ∈ y, ∀ a' ∈ y, ∀ b ∈ z, ∀ b' ∈ z, ZFSet.pair a b ∈ g → ZFSet.pair a' b' ∈ g → (a ∈ a' ↔ b ∈ b')

variable (A V) in
/-- D is definable over M. -/
abbrev DS : Prop := DM A V 1 fun v => InD D (v 0).1

variable {D}
theorem dm_iso (hD : DS A V D) : DM A V 3 fun v => IsoD D (v 0).1 (v 1).1 (v 2).1 := by
  have t := lev_transitive (V := V) (typeLT A)
  refine Df.and ?_ (Df.and ?_ ?_)
  · exact Dl.ball t 1 (Q := fun v a => ∃ b ∈ (v 2).1, InD D b ∧ ZFSet.pair a b ∈ (v 0).1)
      (Dl.bex t (2 : Fin 4) (Q := fun v b => InD D b ∧ ZFSet.pair (v 3).1 b ∈ (v 0).1) ((hD.rename ![(4 : Fin 5)]).and (Dl.at t (0 : Fin 5) 3 4)))
  · exact Dl.ball t 2 (Q := fun v b => InD D b → ∃ a ∈ (v 1).1, ZFSet.pair a b ∈ (v 0).1)
      ((hD.rename ![(3 : Fin 4)]).imp (Dl.bex t (1 : Fin 4) (Q := fun v a => ZFSet.pair a (v 3).1 ∈ (v 0).1) (Dl.at t (0 : Fin 5) 4 3)))
  · exact Dl.ball t 1 (Q := fun v a => ∀ a' ∈ (v 1).1, ∀ b ∈ (v 2).1, ∀ b' ∈ (v 2).1, ZFSet.pair a b ∈ (v 0).1 → ZFSet.pair a' b' ∈ (v 0).1 → (a ∈ a' ↔ b ∈ b'))
      (Dl.ball t (1 : Fin 4) (Q := fun v a' => ∀ b ∈ (v 2).1, ∀ b' ∈ (v 2).1, ZFSet.pair (v 3).1 b ∈ (v 0).1 → ZFSet.pair a' b' ∈ (v 0).1 → ((v 3).1 ∈ a' ↔ b ∈ b'))
        (Dl.ball t (2 : Fin 5) (Q := fun v b => ∀ b' ∈ (v 2).1, ZFSet.pair (v 3).1 b ∈ (v 0).1 → ZFSet.pair (v 4).1 b' ∈ (v 0).1 → ((v 3).1 ∈ (v 4).1 ↔ b ∈ b'))
          (Dl.ball t (2 : Fin 6) (Q := fun v b' => ZFSet.pair (v 3).1 (v 5).1 ∈ (v 0).1 → ZFSet.pair (v 4).1 b' ∈ (v 0).1 → ((v 3).1 ∈ (v 4).1 ↔ (v 5).1 ∈ b'))
            ((Dl.at t (0 : Fin 7) 3 5).imp ((Dl.at t (0 : Fin 7) 4 6).imp ((Dl.mem (3 : Fin 7) 4).iff (Dl.mem (5 : Fin 7) 6)))))))

variable {t : A} {h : Iio t → Ordinal.{u}} (mh : StrictMono h) (rh : range h = D)
include mh rh

/-- The graph of h below y is such an isomorphism. -/
theorem iso_seg {g : ZFSet.{u}} {y : Iio t} (hg : ∀ z, z ∈ g ↔ ∃ x < y, z = ZFSet.pair (place x.1).toZFSet (h x).toZFSet) :
    IsoD D g (place y.1).toZFSet (h y).toZFSet := by
  have low {a : ZFSet.{u}} (ha : a ∈ (place y.1).toZFSet) : ∃ x : Iio t, x < y ∧ a = (place x.1).toZFSet := by
    obtain ⟨o, ho, e⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨x, rfl⟩ := below ho
    exact ⟨⟨x.1, lt_trans x.2 y.2⟩, x.2, e.symm⟩
  refine ⟨fun a ha => ?_, fun b hb ⟨o, ho, e⟩ => ?_, fun a _ a' _ b _ b' _ k k' => ?_⟩
  · obtain ⟨x, l, rfl⟩ := low ha
    exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr (mh l), ⟨_, rh ▸ mem_range_self x, rfl⟩, (hg _).mpr ⟨x, l, rfl⟩⟩
  · subst e
    rw [← rh] at ho
    obtain ⟨x, rfl⟩ := ho
    have l := mh.lt_iff_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hb)
    exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr l), (hg _).mpr ⟨x, l, rfl⟩⟩
  · obtain ⟨x, -, e⟩ := (hg _).mp k
    obtain ⟨x', -, e'⟩ := (hg _).mp k'
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective e
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective e'
    rw [Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.toZFSet_mem_toZFSet_iff, mh.lt_iff_lt, place_lt]; exact Iff.rfl

/-- **An isomorphism of y onto D ∩ z, z ∈ D, tells that z is the element with the number y.** -/
theorem iso_val {g : ZFSet.{u}} {y : Iio t} {z : ZFSet.{u}} (hz : InD D z) (k : IsoD D g (place y.1).toZFSet z) : z = (h y).toZFSet := by
  obtain ⟨o, ho, rfl⟩ := hz
  rw [← rh] at ho
  obtain ⟨y', rfl⟩ := ho
  obtain ⟨k1, k2, k3⟩ := k
  have m1 (x : Iio y.1) : (place x.1).toZFSet ∈ (place y.1).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr x.2)
  have ex1 (x : Iio y.1) : ∃ x' : Iio y'.1, ZFSet.pair (place x.1).toZFSet (h ⟨x'.1, lt_trans x'.2 y'.2⟩).toZFSet ∈ g := by
    obtain ⟨b, hb, ⟨o, ho, rfl⟩, p⟩ := k1 _ (m1 x)
    rw [← rh] at ho
    obtain ⟨x', rfl⟩ := ho
    exact ⟨⟨x'.1, mh.lt_iff_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hb)⟩, p⟩
  have m2 (x' : Iio y'.1) : (h ⟨x'.1, lt_trans x'.2 y'.2⟩).toZFSet ∈ (h y').toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (mh x'.2)
  have ex2 (x' : Iio y'.1) : ∃ x : Iio y.1, ZFSet.pair (place x.1).toZFSet (h ⟨x'.1, lt_trans x'.2 y'.2⟩).toZFSet ∈ g := by
    obtain ⟨a, ha, p⟩ := k2 _ (m2 x') ⟨_, rh ▸ mem_range_self _, rfl⟩
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨x, rfl⟩ := below ho
    exact ⟨x, p⟩
  choose f hf using ex1
  choose f' hf' using ex2
  have e : y.1 = y'.1 := by
    refine iio_eq f (fun a b l => ?_) f' fun a b l => ?_
    · have := (k3 _ (m1 a) _ (m1 b) _ (m2 _) _ (m2 _) (hf a) (hf b)).mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr l))
      exact mh.lt_iff_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp this)
    · have := (k3 _ (m1 _) _ (m1 _) _ (m2 a) _ (m2 b) (hf' a) (hf' b)).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr (mh l))
      exact (place_lt (A := A)).mp (Ordinal.toZFSet_mem_toZFSet_iff.mp this)
  rw [show y = y' from Subtype.ext e]

variable (hE : Ample (typeLT A)) (acc : Acc V (typeLT A)) (hD : DS A V D) (lh : ∀ x, h x < typeLT A)
include hE acc hD lh

/-- **The initial parts of h are elements of M.** -/
theorem seg_mem (y : Iio t) : ∃ g ∈ Lev V (typeLT A), ∀ z, z ∈ g ↔ ∃ x < y, z = ZFSet.pair (place x.1).toZFSet (h x).toZFSet := by
  have tr := lev_transitive (V := V) (typeLT A)
  have ordM {o : Ordinal.{u}} (h : o < typeLT A) : o.toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr h
  induction y using WellFoundedLT.induction with | _ y ih
  let K (z : ZFSet.{u}) : Prop := ∃ x < y, z = ZFSet.pair (place x.1).toZFSet (h x).toZFSet
  have yM := ordM (typein_lt_type (α := A) (· < ·) y.1)
  have dK : DM A V 1 fun v => K (v 0).1 := by
    refine (Df.exN (n := 1) (k := 3) (R := fun w : Fin 4 → Lev V (typeLT A) => (w 0).1 = ZFSet.pair (w 1).1 (w 2).1 ∧ (w 1).1 ∈ (place y.1).toZFSet ∧ InD D (w 2).1 ∧
      IsoD D (w 3).1 (w 1).1 (w 2).1) ((Dl.pair tr _ _ _).and ((Dl.memc yM _).and ((hD.rename ![(2 : Fin 4)]).and ((dm_iso hD).rename ![(3 : Fin 4), 1, 2]))))).congr fun v => ?_
    constructor
    · rintro ⟨x, l, e⟩
      obtain ⟨g, hg, kg⟩ := ih x l
      exact ⟨![⟨_, ordM (typein_lt_type (α := A) (· < ·) x.1)⟩, ⟨_, ordM (lh x)⟩, ⟨g, hg⟩], e, Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr l),
        ⟨_, rh ▸ mem_range_self x, rfl⟩, iso_seg mh rh kg⟩
    · rintro ⟨w, e, h1, h2, h3⟩
      have e : (v 0).1 = ZFSet.pair (w 0).1 (w 1).1 := e
      have h1 : (w 0).1 ∈ (place y.1).toZFSet := h1
      have h2 : InD D (w 1).1 := h2
      have h3 : IsoD D (w 2).1 (w 0).1 (w 1).1 := h3
      obtain ⟨o, ho, e1⟩ := Ordinal.mem_toZFSet_iff.mp h1
      obtain ⟨x, rfl⟩ := below ho
      refine ⟨⟨x.1, lt_trans x.2 y.2⟩, x.2, ?_⟩
      rw [← e1] at h3 e
      rw [e, iso_val mh rh (y := ⟨x.1, lt_trans x.2 y.2⟩) h2 h3]
  obtain ⟨g, hg, kg⟩ := Dl.cut (Q := K) dK
  have L := (hE.closed (pos_type t)).limit
  obtain ⟨d, h1, h2, h3⟩ := hE.lt_closed (max_lt (lh y) (typein_lt_type (α := A) (· < ·) y.1))
  have pr {x : Iio t} (l : x < y) : ZFSet.pair (place x.1).toZFSet (h x).toZFSet ∈ Lev V d :=
    pair_lim h3.limit ((ord_mem _ _).mpr ((place_lt.mpr (show x.1 < y.1 from l)).trans ((le_max_right _ _).trans_lt h1))) ((ord_mem _ _).mpr ((mh l).trans ((le_max_left _ _).trans_lt h1)))
  have hg : g ∈ Lev V (typeLT A) := acc d h2 g hg fun z hz => by
    obtain ⟨-, x, l, rfl⟩ := (kg z).mp hz
    exact pr l
  exact ⟨g, hg, fun z => (kg z).trans (and_iff_right_of_imp fun ⟨x, l, e⟩ => e ▸ lev_mono h2.le (pr l))⟩

/-- **The enumeration of D is definable over M.** -/
theorem dm_enum : DM A V 2 fun v => ∃ x : Iio t, (v 0).1 = (place x.1).toZFSet ∧ (v 1).1 = (h x).toZFSet := by
  have ordM {o : Ordinal.{u}} (h : o < typeLT A) : o.toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr h
  refine ((Dl.memc (ordM (typein_lt_type (α := A) (· < ·) t)) (0 : Fin 2)).and ((hD.rename ![(1 : Fin 2)]).and
    (Df.ex (Q := fun (v : Fin 2 → Lev V (typeLT A)) (g : Lev V (typeLT A)) => IsoD D g.1 (v 0).1 (v 1).1) ((dm_iso hD).rename ![(2 : Fin 3), 0, 1])))).congr fun v => ?_
  constructor
  · rintro ⟨x, e1, e2⟩
    obtain ⟨g, hg, kg⟩ := seg_mem mh rh hE acc hD lh x
    refine ⟨by rw [e1]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr x.2), ⟨_, rh ▸ mem_range_self x, e2⟩, ⟨g, hg⟩, ?_⟩
    rw [e1, e2]; exact iso_seg mh rh kg
  · rintro ⟨h1, h2, g, h3⟩
    obtain ⟨o, ho, e1⟩ := Ordinal.mem_toZFSet_iff.mp h1
    obtain ⟨x, rfl⟩ := below ho
    rw [← e1] at h3
    exact ⟨x, e1.symm, iso_val mh rh h2 h3⟩

omit rh in
/-- **An unbounded set of order type κ that is definable over M** gives a definable unbounded function κ → δ. -/
theorem enum_cofK (rh : range h = D) (ub : ∀ b < typeLT A, ∃ x, b ≤ h x) : CofK t V :=
  ⟨h, lh, mh.monotone, ub, dm_enum mh rh hE acc hD lh⟩

end Enum

end LogicUnity.CrossRepo.MainCoitPart
