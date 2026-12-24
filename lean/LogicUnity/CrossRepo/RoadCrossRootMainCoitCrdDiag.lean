import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdUlt
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdHold
import LogicUnity.CrossRepo.RoadCrossRootMainCoitDirRel

/-!
# Functions κ → M that are definable over M

M = (L_δ[V], ∈, V) with `Acc V δ`.

* `choose_one`: a definable relation gives a function of M that chooses values in a fixed level.
* `reg_const`: a function κ → t, t < κ, in M takes one value for arbitrarily large arguments. So κ is regular in M (`reg_bound`).
* `graph_set`: a function κ → κ that is definable over M is an element of M, as a set of pairs.
* `large_up`: largeness of a definable part of κ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Stg
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section Fun
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

variable (A c V) in
/-- The relation D between κ and M is definable over M. -/
abbrev DR (D : Iio c → ZFSet.{u} → Prop) : Prop := DM A V 2 fun v => ∃ x : Iio c, (v 0).1 = (place x.1).toZFSet ∧ D x (v 1).1

theorem plM (x : Iio c) : (place x.1).toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr (typein_lt_type _ _)

include hE H

theorem dm_co : DM A V 2 fun v => ∃ s : Fin 1 → Iio c, (v 0).1 = otup (pl c s) ∧ (v 1).1 = (place (s 0).1).toZFSet :=
  dm_sfun (sfun_coord (n := 1) ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 0)

/-- **Choice of values in a fixed level.** -/
theorem choose_one (acc : Acc V (typeLT A)) {D : Iio c → ZFSet.{u} → Prop} (hD : DR A c V D) (a : A) :
    ∃ G : Iio c → ZFSet.{u}, SFun V (fun s : Fin 1 → Iio c => G (s 0)) ∧ DR A c V (fun x y => y = G x) ∧
      ∀ x, (∃ y ∈ Lev V (place a), D x y) → G x ∈ Lev V (place a) ∧ D x (G x) := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  have co := dm_co (c := c) hE H
  have tup (s : Fin 1 → Iio c) : otup (pl c s) ∈ Lev V (typeLT A) := (sfun_tup hV hE m 1).into s
  have one (s : Fin 1 → Iio c) : s = fun _ => s 0 := funext fun i => congrArg s (Subsingleton.elim i 0)
  obtain ⟨G, hG, kG⟩ := choose_acc acc (k := 1) (R := fun s y => D (s 0) y) (((Df.ex (Q := fun (v : Fin 2 → Lev V (typeLT A)) (b : Lev V (typeLT A)) =>
      (∃ s : Fin 1 → Iio c, (v 0).1 = otup (pl c s) ∧ b.1 = (place (s 0).1).toZFSet) ∧ ∃ x : Iio c, b.1 = (place x.1).toZFSet ∧ D x (v 1).1)
      ((co.rename (![0, 2] : Fin 2 → Fin 3)).and (hD.rename (![2, 1] : Fin 2 → Fin 3))))).congr fun v => by
        constructor
        · rintro ⟨s, e, d⟩; exact ⟨⟨_, plM (s 0)⟩, ⟨s, e, rfl⟩, s 0, rfl, d⟩
        · rintro ⟨b, ⟨s, e1, e2⟩, x, e3, d⟩
          obtain rfl := zpl_inj (e2.symm.trans e3)
          exact ⟨s, e1, d⟩) a hE H
  refine ⟨fun x => G fun _ => x, by convert hG using 2 with s; exact congrArg G (one s).symm, ?_, fun x h => kG (fun _ => x) h⟩
  refine (Df.ex (Q := fun (v : Fin 2 → Lev V (typeLT A)) (b : Lev V (typeLT A)) =>
      (∃ s : Fin 1 → Iio c, b.1 = otup (pl c s) ∧ (v 0).1 = (place (s 0).1).toZFSet) ∧ ∃ s : Fin 1 → Iio c, b.1 = otup (pl c s) ∧ (v 1).1 = G s)
      ((co.rename (![2, 0] : Fin 2 → Fin 3)).and ((dm_sfun hG).rename (![2, 1] : Fin 2 → Fin 3)))).congr fun v => ?_
  constructor
  · rintro ⟨x, e, d⟩; exact ⟨⟨_, tup fun _ => x⟩, ⟨_, rfl, e⟩, _, rfl, d⟩
  · rintro ⟨b, ⟨s, e1, e2⟩, s', e3, d⟩
    obtain rfl := pl_inj (otup_inj (e1.symm.trans e3))
    exact ⟨s 0, e2, d.trans (congrArg G (one s))⟩

/-- **A function κ → t in M**, t < κ, takes one value for arbitrarily large arguments. -/
theorem reg_const {G : Iio c → ZFSet.{u}} (hG : SFun V fun s : Fin 1 → Iio c => G (s 0)) {k : Iio c → Iio c} (e : ∀ x, G x = (place (k x).1).toZFSet) {t : Iio c}
    (ht : ∀ x, k x < t) : ∃ z, ∀ x, ∃ x', x < x' ∧ k x' = z := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  let M := inner (hE.limC (pos_type c)) m
  let f (s : Fin 1 → Iio c) : Iio c := k (s 0)
  have hf : f ∈ M.fn 1 := by
    obtain ⟨g', hg', kg'⟩ := num_ord hV hE hG
    have : (fun s => (f s).1) = g' := funext fun s => place_inj (Ordinal.toZFSet_injective ((e (s 0)).symm.trans (kg' s (by rw [e]; exact ZFSet.isOrdinal_toZFSet _))))
    change NumF c _ fun s => (f s).1
    rw [this]; exact hg'
  let J := ULift.{u} (Fin 1)
  obtain ⟨z, hz⟩ := low_const M (I := J) (f := fun s => f fun j => s ⟨j⟩) ⟨1, f, fun j => ⟨j⟩, hf, rfl⟩ (y := t) (ae_of_forall _ fun s => ht _)
  refine ⟨z, fun x => ?_⟩
  have h2 : M.ae {s : J → Iio c | x < s ⟨0⟩} := M.ae_snoc (a := (Fin.elim0 : Fin 0 → J)) (fun k => k.elim0) (fun _ => Ioi x) (ae_of_forall _ fun _ => M.tail _)
  obtain ⟨s, s1, s2⟩ := M.ae_ne (AE.inter hz h2)
  exact ⟨s ⟨0⟩, s2, s1⟩

/-- **κ is regular in M**: fewer than κ elements of κ, given by a relation definable over M, have a bound below κ. -/
theorem reg_bound (acc : Acc V (typeLT A)) {t : Iio c} {F : Iio c → Iio c → Prop} (fn : ∀ x y y', F x y → F x y' → y = y')
    (hF : DR A c V fun x z => ∃ y : Iio c, z = (place y.1).toZFSet ∧ F x y) : ∃ b : Iio c, ∀ x < t, ∀ y, F x y → y < b := by
  by_contra no
  push Not at no
  have tr := lev_transitive (V := V) (typeLT A)
  -- b ↦ some x < t with a value ≥ b
  have dD : DR A c V fun b z => ∃ x : Iio c, z = (place x.1).toZFSet ∧ x < t ∧ ∃ y, F x y ∧ b ≤ y := by
    refine ((Dl.memc (lev_kap (c := c) hE) (0 : Fin 2)).and ((Dl.memc (plM t) (1 : Fin 2)).and (Df.ex (Q := fun (v : Fin 2 → Lev V (typeLT A)) (y : Lev V (typeLT A)) =>
      (∃ x : Iio c, (v 1).1 = (place x.1).toZFSet ∧ ∃ y' : Iio c, y.1 = (place y'.1).toZFSet ∧ F x y') ∧ ¬ y.1 ∈ (v 0).1)
      ((hF.rename (![1, 2] : Fin 2 → Fin 3)).and (Dl.mem (2 : Fin 3) 0).not)))).congr fun v => ?_
    constructor
    · rintro ⟨b, e1, x, e2, l, y, f, le⟩
      refine ⟨mem_kap.mpr ⟨b, e1⟩, by rw [e2]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr l), ⟨_, plM y⟩, ⟨x, e2, y, rfl, f⟩, ?_⟩
      rw [e1]
      exact fun k => not_lt.mpr le ((place_lt (A := A)).mp (Ordinal.toZFSet_mem_toZFSet_iff.mp k))
    · rintro ⟨h1, h2, y, ⟨x, e2, y', e3, f⟩, k⟩
      obtain ⟨b, e1⟩ := mem_kap.mp h1
      rw [e2] at h2
      rw [e1, e3] at k
      exact ⟨b, e1, x, e2, (place_lt (A := A)).mp (Ordinal.toZFSet_mem_toZFSet_iff.mp h2), y', f, not_lt.mp fun l => k (Ordinal.toZFSet_mem_toZFSet_iff.mpr ((place_lt (A := A)).mpr l))⟩
  obtain ⟨G, hG, -, kG⟩ := choose_one hE H acc dD c
  have kG (b) := (kG b (by obtain ⟨x, l, y, f, le⟩ := no b; exact ⟨_, place_lev' x, x, rfl, l, y, f, le⟩)).2
  choose k k1 k2 y k3 k4 using kG
  obtain ⟨z, hz⟩ := reg_const hE H hG k1 k2
  obtain ⟨b, -, e⟩ := hz ⟨_, t.2⟩
  obtain ⟨b', l, e'⟩ := hz (y b)
  have := fn _ _ _ (e ▸ k3 b) (e' ▸ k3 b')
  exact not_lt.mpr (k4 b') (this ▸ l)

/-- **A definable function κ → κ is an element of M.** -/
theorem graph_set (acc : Acc V (typeLT A)) {g : Iio c → Iio c} (hg : DR A c V fun x y => y = (place (g x).1).toZFSet) :
    ∃ y ∈ Lev V (typeLT A), ∀ z, z ∈ y ↔ ∃ x, z = ZFSet.pair (place x.1).toZFSet (place (g x).1).toZFSet := by
  have tr := lev_transitive (V := V) (typeLT A)
  have LE := (hE.closed (pos_type c)).limit
  obtain ⟨y, hy, ky⟩ := Dl.cut (V := V) (a := typeLT A) (Q := fun z => ∃ x, z = ZFSet.pair (place x.1).toZFSet (place (g x).1).toZFSet)
    ((Df.exN (n := 1) (k := 2) (R := fun w : Fin 3 → Lev V (typeLT A) => (w 0).1 = ZFSet.pair (w 1).1 (w 2).1 ∧ ∃ x : Iio c, (w 1).1 = (place x.1).toZFSet ∧ (w 2).1 = (place (g x).1).toZFSet)
      ((Dl.pair tr 0 1 2).and (hg.rename (![1, 2] : Fin 2 → Fin 3)))).congr fun v => by
        constructor
        · rintro ⟨x, e⟩; exact ⟨![⟨_, plM x⟩, ⟨_, plM (g x)⟩], e, x, rfl, rfl⟩
        · rintro ⟨w, e, x, e1, e2⟩
          have e1 : (w 0).1 = _ := e1
          have e2 : (w 1).1 = _ := e2
          exact ⟨x, by rw [← e1, ← e2]; exact e⟩)
  obtain ⟨d, h1, h2, h3⟩ := hE.lt_closed (typein_lt_type (α := A) (· < ·) c)
  have pr (x : Iio c) : ZFSet.pair (place x.1).toZFSet (place (g x).1).toZFSet ∈ Lev V d :=
    pair_lim h3.limit ((ord_mem _ _).mpr ((place_lt.mpr x.2).trans h1)) ((ord_mem _ _).mpr ((place_lt.mpr (g x).2).trans h1))
  exact ⟨y, acc d h2 y hy fun z hz => by obtain ⟨-, x, rfl⟩ := (ky z).mp hz; exact pr x,
    fun z => (ky z).trans (and_iff_right_of_imp fun ⟨x, e⟩ => e ▸ lev_mono h2.le (pr x))⟩

/-- The set of a definable part of κ is in M. -/
theorem dm_zl (acc : Acc V (typeLT A)) {X : Set (Iio c)} (h : DM A V 1 fun v => ∃ x ∈ X, (v 0).1 = (place x.1).toZFSet) : ZL V X := by
  obtain ⟨y, hy, ky⟩ := Dl.cut (V := V) (a := typeLT A) (Q := fun z => ∃ x ∈ X, z = (place x.1).toZFSet) h
  have : MainCoitPart.zs c X = y := by
    ext z
    rw [mem_zs, ky]
    exact (and_iff_right_of_imp fun ⟨x, _, e⟩ => e ▸ plM x).symm
  rw [ZL, this]
  exact acc _ (typein_lt_type (α := A) (· < ·) c) y hy fun z hz => by obtain ⟨-, x, -, rfl⟩ := (ky z).mp hz; exact place_lev' x

/-- **Largeness**: a definable part of κ that contains a large one above some point is large. -/
theorem large_up (acc : Acc V (typeLT A)) {R R' : Lev V (typeLT A) → Prop} (h : (levS A V).Large (kapL c V hE) R) (hR : DM A V 1 fun v => R' (v 0)) (a : Iio c)
    (k : ∀ x : Iio c, a < x → R ⟨_, plM x⟩ → R' ⟨_, plM x⟩) : (levS A V).Large (kapL c V hE) R' := by
  obtain ⟨u, h1, h2⟩ := h
  let X : Set (Iio c) := {x | R ⟨_, plM x⟩}
  let Y : Set (Iio c) := {x | R' ⟨_, plM x⟩}
  have eu : MainCoitPart.zs c X = u.1 := by
    ext z
    rw [mem_zs]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (h1 ⟨_, plM x⟩).mpr ⟨mem_kap.mpr ⟨x, rfl⟩, hx⟩
    · intro hz
      obtain ⟨l, r⟩ := (h1 ⟨z, lev_transitive _ _ u.2 _ hz⟩).mp hz
      obtain ⟨x, rfl⟩ := mem_kap.mp l
      exact ⟨x, r, rfl⟩
  have zX : ZL V X := by rw [ZL, eu]; exact u.2
  have zY : ZL V Y := dm_zl hE H acc (((Dl.memc (lev_kap (c := c) hE) (0 : Fin 1)).and hR).congr fun v => by
    constructor
    · rintro ⟨x, hx, e⟩
      exact ⟨mem_kap.mpr ⟨x, e⟩, by rw [show v 0 = ⟨_, plM x⟩ from Subtype.ext e]; exact hx⟩
    · rintro ⟨l, r⟩
      obtain ⟨x, e⟩ := mem_kap.mp l
      exact ⟨x, by change R' _; rw [← show v 0 = ⟨_, plM x⟩ from Subtype.ext e]; exact r, e⟩)
  have zT := ZL.tail (V := V) (hE.limC (pos_type c)).lims a
  have hT : MainCoitPart.zs c (Ioi a) ∈ V := (mem_dfil (hE.limC (pos_type c)).lims H zT).mp (tail_dfil (hE.limC (pos_type c)).lims H a)
  have hI : MainCoitPart.zs c (X ∩ Ioi a) ∈ V := by rw [zs_inter]; exact H.inter _ zX _ zT (eu ▸ h2) hT
  have hY := H.up (hE.limC (pos_type c)).lims (zX.inter (hE.limC (pos_type c)).lims zT) zY (fun x hx => k x hx.2 hx.1) hI
  refine ⟨⟨_, zY⟩, fun x => ?_, hY⟩
  change x.1 ∈ MainCoitPart.zs c Y ↔ x.1 ∈ (place c).toZFSet ∧ _
  rw [mem_zs]
  constructor
  · rintro ⟨x', hx, e⟩
    exact ⟨mem_kap.mpr ⟨x', e⟩, by rw [show x = ⟨_, plM x'⟩ from Subtype.ext e]; exact hx⟩
  · rintro ⟨l, r⟩
    obtain ⟨x', e⟩ := mem_kap.mp l
    exact ⟨x', by change R' _; rw [← show x = ⟨_, plM x'⟩ from Subtype.ext e]; exact r, e⟩

end Fun
end LogicUnity.CrossRepo.MainCoitPart
