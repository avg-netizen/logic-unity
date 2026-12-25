import LogicUnity.CrossRepo.RoadCrossRootMainCoitCondNum
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCondCol

/-!
# For which δ the maps are elementary

M = (L_δ[V], ∈, V), V normal at δ. `Acc V δ`: the parts of the levels below δ that are definable over M are elements of M. This holds for every cardinal δ > κ
(`acc_card`). `CofK`: a nondecreasing function κ → δ with unbounded values is definable over M, with parameters.

`unif_iff`: **if `Acc V δ`, then Łoś's theorem holds for all formulas iff there is no such function**, along each linear order that is not empty.

`low_const`: a function of the structure with values below a fixed element of κ is constant almost everywhere.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Stg
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- **Functions bounded by a constant are constant** almost everywhere. -/
theorem low_const {Ω : Type u} [LinearOrder Ω] (M : Measured Ω) {I : Type u} [LinearOrder I] {f : (I → Ω) → Ω} (hf : f ∈ M.names I) {y : Ω}
    (h : M.ae {s | f s < y}) : ∃ z, M.ae {s | f s = z} := by
  obtain ⟨n, g, a, hg, ha, e⟩ := M.name_increasing (M.el f hf)
  have e := M.el_eq.mp e
  match n, g, a, hg, ha, e with
  | 0, g, a, hg, ha, e => exact ⟨g Fin.elim0, AE.mono e fun s hs => (show f s = g (s ∘ a) from hs).trans (congrArg g (Subsingleton.elim _ _))⟩
  | n+1, g, a, hg, ha, e =>
    let J := ULift.{u} (Fin (n+1))
    let τ : J → I := fun j => a j.down
    have hτ : StrictMono τ := fun j j' l => ha l
    let q : (J → Ω) → Ω := fun t => g (t ∘ fun k => ⟨k⟩)
    have hq : q ∈ M.names J := ⟨n+1, g, fun k => ⟨k⟩, hg, rfl⟩
    have h1 : M.ae {t : J → Ω | q t < y} := ae_unmap M hτ (AE.mono (AE.inter h e) fun s hs => by
      have h2 : f s = g (s ∘ a) := hs.2
      have h3 : f s < y := hs.1
      rw [h2] at h3; exact h3)
    let i₀ : J := ⟨0⟩
    have h2 : M.ae {t : J → Ω | y < t i₀} := M.ae_snoc (a := (Fin.elim0 : Fin 0 → J)) (fun k => k.elim0) (fun _ => Ioi y) (ae_of_forall _ fun _ => M.tail _)
    have l : M.el q hq < M.seed i₀ := M.el_lt.mpr (AE.mono (AE.inter h1 h2) fun t ht => lt_trans (show q t < y from ht.1) ht.2)
    obtain ⟨m, g', b, hg', -, hb, e'⟩ := M.below_seed l
    have m0 : m = 0 := by
      by_contra no
      exact absurd (hb ⟨0, Nat.pos_of_ne_zero no⟩) (not_lt.mpr (Fin.zero_le _))
    subst m0
    have e' := M.el_eq.mp e'
    refine ⟨g' Fin.elim0, AE.mono (AE.inter e (M.ae_map hτ e')) fun s hs => ?_⟩
    have h3 : f s = g (s ∘ a) := hs.1
    have h4 : q (s ∘ τ) = g' ((s ∘ τ) ∘ b) := hs.2
    exact h3.trans (h4.trans (congrArg g' (Subsingleton.elim _ _)))

/-- Finitely many large sets. -/
theorem ae_fin {Ω : Type u} [LinearOrder Ω] (M : Measured Ω) {I : Type u} [LinearOrder I] : ∀ {n : ℕ} {T : Fin n → Set (I → Ω)}, (∀ i, M.ae (T i)) → M.ae {s | ∀ i, s ∈ T i}
  | 0, _, _ => ae_of_forall _ fun _ i => i.elim0
  | n+1, _, h => AE.mono (AE.inter (ae_fin M fun i => h i.castSucc) (h (Fin.last n))) fun _ hs => Fin.lastCases hs.2 hs.1

section Exact
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

variable (A V) in
/-- Definable over M = (L_δ[V], ∈, V) with parameters. -/
abbrev DM (n : ℕ) (Q : (Fin n → Lev V (typeLT A)) → Prop) : Prop := Dl V (Lev V (typeLT A)) n Q

variable (c V) in
/-- **There is a nondecreasing function κ → δ with unbounded values that is definable over M.** -/
def CofK : Prop := ∃ h : Iio c → Ordinal.{u}, (∀ x, h x < typeLT A) ∧ Monotone h ∧ (∀ b < typeLT A, ∃ x, b ≤ h x) ∧
  DM A V 2 fun v => ∃ x : Iio c, (v 0).1 = (place x.1).toZFSet ∧ (v 1).1 = (h x).toZFSet

theorem dm_sfun {k : ℕ} {f : (Fin k → Iio c) → ZFSet.{u}} (hf : SFun V f) : DM A V 2 fun v => ∃ s : Fin k → Iio c, (v 0).1 = otup (pl c s) ∧ (v 1).1 = f s := by
  obtain ⟨g, hg, kg⟩ := hf
  refine (((Dl.at (lev_transitive _) (Fin.last 2) 0 1).fix (⟨g, hg⟩ : Lev V (typeLT A))).congr fun v => ?_)
  refine Iff.trans ?_ ((kg (ZFSet.pair (v 0).1 (v 1).1)).symm)
  exact exists_congr fun s => ZFSet.pair_inj.symm

section Defs
include hE H

theorem dm_form {k n : ℕ} (φ : F (n+1)) {f : Fin n → (Fin k → Iio c) → ZFSet.{u}} (hf : ∀ i, SFun V (f i)) :
    DM A V 2 fun v => ∃ s : Fin k → Iio c, (v 0).1 = otup (pl c s) ∧ TrM A V φ (Fin.snoc (fun i => ⟨f i s, (hf i).into s⟩) (v 1)) := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  refine (Df.exN (n := 2) (k := n) (R := fun w : Fin (2+n) → Lev V (typeLT A) =>
    (∃ s : Fin k → Iio c, (w (Fin.castAdd n 0)).1 = otup (pl c s) ∧ (w (Fin.castAdd n 0)).1 = otup (pl c s)) ∧
    (∀ i, ∃ s : Fin k → Iio c, (w (Fin.castAdd n 0)).1 = otup (pl c s) ∧ (w (Fin.natAdd 2 i)).1 = f i s) ∧
      In' V (Lev V (typeLT A)) φ (w ∘ (Fin.snoc (Fin.natAdd 2) (Fin.castAdd n 1) : Fin (n+1) → Fin (2+n))))
    (((dm_sfun (sfun_tup hV hE m k)).rename ![Fin.castAdd n 0, Fin.castAdd n 0]).and
      ((Df.allFin fun i => (dm_sfun (hf i)).rename ![Fin.castAdd n 0, Fin.natAdd 2 i]).and ((Dl.form φ).rename _)))).congr fun v => ?_
  have e (x : Fin n → Lev V (typeLT A)) : (Fin.append v x ∘ (Fin.snoc (Fin.natAdd 2) (Fin.castAdd n 1) : Fin (n+1) → Fin (2+n))) = (Fin.snoc x (v 1) : Fin (n+1) → _) := by
    funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  simp only [Fin.append_left, Fin.append_right, e]
  constructor
  · rintro ⟨s, e1, k1⟩
    exact ⟨fun i => ⟨f i s, (hf i).into s⟩, ⟨s, e1, e1⟩, fun i => ⟨s, e1, rfl⟩, k1⟩
  · rintro ⟨x, ⟨s, e1, -⟩, k1, k2⟩
    refine ⟨s, e1, ?_⟩
    have : x = fun i => ⟨f i s, (hf i).into s⟩ := funext fun i => Subtype.ext (by
      obtain ⟨s', h1, h2⟩ := k1 i
      obtain rfl := pl_inj (otup_inj (e1.symm.trans h1))
      exact h2)
    rw [this] at k2; exact k2

/-- The tuples below x. -/
theorem dm_below (k : ℕ) : DM A V 2 fun v => ∃ (x : Iio c) (t : Fin k → Iio c), (v 0).1 = (place x.1).toZFSet ∧ (∀ i, t i < x) ∧ (v 1).1 = otup (pl c t) := by
  have LE := (hE.closed (pos_type c)).limit
  refine (Df.exN (n := 2) (k := k) (R := fun w : Fin (2+k) → Lev V (typeLT A) => (w (Fin.castAdd k 0)).1 ∈ (place c).toZFSet ∧
    (∀ i, (w (Fin.natAdd 2 i)).1 ∈ (w (Fin.castAdd k 0)).1) ∧ (w (Fin.castAdd k 1)).1 = ztup fun i => (w (Fin.natAdd 2 i)).1)
    ((Dl.memc (lev_kap (c := c) hE) _).and ((Df.allFin fun i => Dl.mem _ _).and (Dl.tup LE _ _)))).congr fun v => ?_
  simp only [Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨x, t, e1, l, e2⟩
    have up (y : Iio c) : (place y.1).toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr (typein_lt_type _ _)
    exact ⟨fun i => ⟨_, up (t i)⟩, by rw [e1]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr x.2),
      fun i => by rw [e1]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr (show (t i).1 < x.1 from l i)), e2⟩
  · rintro ⟨y, h1, h2, h3⟩
    obtain ⟨o, ho, e1⟩ := Ordinal.mem_toZFSet_iff.mp h1
    obtain ⟨x, rfl⟩ := below ho
    have ex (i) : ∃ t : Iio c, t < x ∧ (y i).1 = (place t.1).toZFSet := by
      have := h2 i
      rw [← e1] at this
      obtain ⟨o', ho', e⟩ := Ordinal.mem_toZFSet_iff.mp this
      obtain ⟨t, rfl⟩ := below (ho'.trans ho)
      exact ⟨t, (place_lt.mp ho' : t.1 < x.1), e.symm⟩
    choose t ht et using ex
    refine ⟨x, t, e1.symm, ht, h3.trans ?_⟩
    simp only [et]; rfl

end Defs

/-- **A relation that is definable over M gives a function of M that chooses values in a fixed level.** `Acc` puts the relation into M. -/
theorem choose_acc (acc : Acc V (typeLT A)) {k : ℕ} {R : (Fin k → Iio c) → ZFSet.{u} → Prop} (hR : DM A V 2 fun v => ∃ s : Fin k → Iio c, (v 0).1 = otup (pl c s) ∧ R s (v 1).1)
    (a : A) (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) :
    ∃ G : (Fin k → Iio c) → ZFSet.{u}, SFun V G ∧ ∀ s, (∃ y ∈ Lev V (place a), R s y) → G s ∈ Lev V (place a) ∧ R s (G s) := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  have t := lev_transitive (V := V) (typeLT A)
  have k1 : ∀ i, SFun V ((![fun s => otup (pl c s)] : Fin 1 → (Fin k → Iio c) → ZFSet.{u}) i) := Fin.forall_fin_one.mpr (sfun_tup hV hE m k)
  obtain ⟨d, cd, ad, hd⟩ := sfun_bound (V := V) hE k1 a
  have hd (s) : otup (pl c s) ∈ Lev V (place d) := hd 0 s
  let K (z : ZFSet.{u}) : Prop := ∃ s, ∃ y ∈ Lev V (place a), R s y ∧ z = ZFSet.pair (otup (pl c s)) y
  obtain ⟨B, hB, kB⟩ := MainCoitPart.lev_set V (place a)
  have LE := (hE.closed (pos_type c)).limit
  have hB : B ∈ Lev V (typeLT A) := lev_mono (LE.succ_lt (typein_lt_type _ a)).le hB
  have da : ∀ y ∈ Lev V (place a), y ∈ Lev V (place d) := fun y hy => lev_mono (place_lt.mpr (place_lt.mp ad)).le hy
  have up {b : A} {y : ZFSet.{u}} (hy : y ∈ Lev V (place b)) : y ∈ Lev V (typeLT A) := lev_mono (typein_lt_type _ b).le hy
  have dK : DM A V 1 fun v => K (v 0).1 := by
    refine (Df.exN (n := 1) (k := 2) (R := fun w : Fin 3 → Lev V (typeLT A) => (w 0).1 = ZFSet.pair (w 1).1 (w 2).1 ∧ (w 2).1 ∈ B ∧ ∃ s : Fin k → Iio c, (w 1).1 = otup (pl c s) ∧ R s (w 2).1)
      ((Dl.pair t _ _ _).and ((Dl.memc hB _).and (hR.rename ![1, 2])))).congr fun v => ?_
    constructor
    · rintro ⟨s, y, hy, r, e⟩
      exact ⟨![⟨_, up (hd s)⟩, ⟨y, up hy⟩], e, (kB _).mpr hy, s, rfl, r⟩
    · rintro ⟨x, e, h1, s, e1, r⟩
      have e : (v 0).1 = ZFSet.pair (x 0).1 (x 1).1 := e
      have e1 : (x 0).1 = otup (pl c s) := e1
      exact ⟨s, (x 1).1, (kB _).mp h1, r, by rw [e, e1]⟩
  obtain ⟨Y, hY, kY⟩ := Dl.cut (Q := K) dK
  have hY : Y ∈ Lev V (typeLT A) := acc (place d) (typein_lt_type _ d) Y hY fun z hz => by
    obtain ⟨-, s, y, hy, -, rfl⟩ := (kY z).mp hz
    exact pair_lim cd.limit (hd s) (da y hy)
  have mY (z) : z ∈ Y ↔ K z := (kY z).trans (and_iff_right_of_imp fun ⟨s, y, hy, _, e⟩ => e ▸ pair_lim LE (up (hd s)) (up hy))
  obtain ⟨G, hG, kG⟩ := sfun_skolem hV hE m (F := ![fun s : Fin k → Iio c => otup (pl c s), fun _ => Y])
    (Fin.forall_fin_two.mpr ⟨sfun_tup hV hE m k, sfun_const hV hE m hY⟩) a (R := fun S x => S.Vl (x 1) (x 0) (x 2))
    (Bd.ex (Q := fun S x p => S.Pr p (x 0) (x 2)) ⟨1, fun _ _ => rfl⟩ (bd_pr ⟨3, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩))
  refine ⟨G, hG, fun s ⟨y, hy, r⟩ => ?_⟩
  have h1 : (ZV V).Vl Y (otup (pl c s)) (G s) := kG s ⟨y, hy, vlZ.mpr ((mY _).mpr ⟨s, y, hy, r, rfl⟩)⟩
  obtain ⟨s', y', hy', r', e⟩ := (mY _).mp (vlZ.mp h1)
  obtain ⟨e1, e2⟩ := ZFSet.pair_injective e
  obtain rfl := pl_inj (otup_inj e1)
  rw [e2]; exact ⟨hy', r'⟩

include hE H in
/-- **Definable functions κᵏ → δ are bounded almost everywhere**, if there is no definable unbounded function κ → δ. -/
theorem core_bound (acc : Acc V (typeLT A)) (no : ¬ CofK c V) {k : ℕ} {l : (Fin k → Iio c) → Ordinal.{u}} (hl : ∀ s, l s < typeLT A)
    (dl : DM A V 2 fun v => ∃ s : Fin k → Iio c, (v 0).1 = otup (pl c s) ∧ (v 1).1 = (l s).toZFSet) {I : Type u} [LinearOrder I] (a : Fin k → I) :
    ∃ b < typeLT A, Lg hE H I {s | l (s ∘ a) ≤ b} := by
  classical
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  let M := inner (hE.limC (pos_type c)) m
  have t := lev_transitive (V := V) (typeLT A)
  have tupM (s : Fin k → Iio c) : otup (pl c s) ∈ Lev V (typeLT A) := (sfun_tup hV hE m k).into s
  have ordM {o : Ordinal.{u}} (h : o < typeLT A) : o.toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr h
  by_cases C2 : ∃ x : Iio c, ∀ b < typeLT A, ∃ t : Fin k → Iio c, (∀ i, t i < x) ∧ b ≤ l t
  · obtain ⟨x, hx⟩ := C2
    have hxM := ordM (typein_lt_type (α := A) (· < ·) x.1)
    -- a function that finds a tuple below x with a larger value
    have dR : DM A V 2 fun v => ∃ s : Fin k → Iio c, (v 0).1 = otup (pl c s) ∧ ∃ t : Fin k → Iio c, (∀ i, t i < x) ∧ l s ≤ l t ∧ (v 1).1 = otup (pl c t) := by
      refine (Df.exN (n := 2) (k := 2) (R := fun w : Fin 4 → Lev V (typeLT A) => (∃ s : Fin k → Iio c, (w 0).1 = otup (pl c s) ∧ (w 2).1 = (l s).toZFSet) ∧
        (∃ s : Fin k → Iio c, (w 1).1 = otup (pl c s) ∧ (w 3).1 = (l s).toZFSet) ∧ ((w 2).1 ∈ (w 3).1 ∨ (w 2).1 = (w 3).1) ∧
          ∃ (x' : Iio c) (t : Fin k → Iio c), (place x.1).toZFSet = (place x'.1).toZFSet ∧ (∀ i, t i < x') ∧ (w 1).1 = otup (pl c t))
        ((dl.rename ![0, 2]).and ((dl.rename ![1, 3]).and (((Dl.mem _ _).or (Dl.eq _ _)).and
          ((((dm_below hE H k).rename (![4, 1] : Fin 2 → Fin 5)).fix (⟨_, hxM⟩ : Lev V (typeLT A))).congr fun v => Iff.rfl))))).congr fun v => ?_
      constructor
      · rintro ⟨s, e1, t, h1, h2, e2⟩
        exact ⟨![⟨_, ordM (hl s)⟩, ⟨_, ordM (hl t)⟩], ⟨s, e1, rfl⟩, ⟨t, e2, rfl⟩,
          h2.lt_or_eq.imp (fun h => Ordinal.toZFSet_mem_toZFSet_iff.mpr h) fun h => congrArg Ordinal.toZFSet h, x, t, rfl, h1, e2⟩
      · rintro ⟨w, ⟨s, e1, e2⟩, ⟨s', e3, e4⟩, h1, x', t, e5, h2, e6⟩
        obtain rfl : x = x' := Subtype.ext (place_inj (Ordinal.toZFSet_injective e5))
        obtain rfl := pl_inj (otup_inj (e3.symm.trans e6))
        have e2 : (w 0).1 = (l s).toZFSet := e2
        have e4 : (w 1).1 = (l s').toZFSet := e4
        have h1 : (w 0).1 ∈ (w 1).1 ∨ (w 0).1 = (w 1).1 := h1
        rw [e2, e4] at h1
        refine ⟨s, e1, s', h2, ?_, e3⟩
        rcases h1 with h | h
        · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp h).le
        · exact (Ordinal.toZFSet_injective h).le
    obtain ⟨d, hd⟩ := (sfun_tup hV hE m k).bounded hV hE
    obtain ⟨G, hG, kG⟩ := choose_acc acc (R := fun s y => ∃ t : Fin k → Iio c, (∀ i, t i < x) ∧ l s ≤ l t ∧ y = otup (pl c t)) dR d hE H
    have kG (s) := (kG s (by obtain ⟨t, h1, h2⟩ := hx _ (hl s); exact ⟨_, hd t, t, h1, h2, rfl⟩)).2
    choose tt h1 h2 h3 using kG
    -- its coordinates are functions of the structure
    have nm (i : Fin k) : (fun s => tt s i) ∈ M.fn k := by
      obtain ⟨P, hP, kP⟩ := id (sfun_coord (n := k) hV hE m i)
      obtain ⟨d', hd'⟩ := (sfun_coord (n := k) hV hE m i).bounded hV hE
      obtain ⟨g, hg, kg⟩ := sfun_skolem hV hE m (F := ![G, fun _ => P]) (Fin.forall_fin_two.mpr ⟨hG, sfun_const hV hE m hP⟩) d' (R := fun S x => S.Vl (x 1) (x 0) (x 2))
        (Bd.ex (Q := fun S x p => S.Pr p (x 0) (x 2)) ⟨1, fun _ _ => rfl⟩ (bd_pr ⟨3, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩))
      have val (s) : g s = (place (tt s i).1).toZFSet := by
        have : (ZV V).Vl P (G s) (g s) := kg s ⟨_, hd' (tt s), vlZ.mpr ((kP _).mpr ⟨tt s, by rw [← h3 s]; rfl⟩)⟩
        obtain ⟨s', e⟩ := (kP _).mp (vlZ.mp this)
        obtain ⟨e1, e2⟩ := ZFSet.pair_injective e
        obtain rfl := pl_inj (otup_inj ((h3 s).symm.trans e1))
        exact e2
      obtain ⟨g', hg', kg'⟩ := num_ord hV hE hg
      have : (fun s => (tt s i).1) = g' := funext fun s => place_inj (Ordinal.toZFSet_injective ((val s).symm.trans (kg' s (by rw [val]; exact ZFSet.isOrdinal_toZFSet _))))
      change NumF c _ fun s => (tt s i).1
      rw [this]; exact hg'
    have cst (i : Fin k) : ∃ z : Iio c, M.ae {s : I → Iio c | tt (s ∘ a) i = z} :=
      low_const M (f := fun s => tt (s ∘ a) i) ⟨k, _, a, nm i, rfl⟩ (y := x) (ae_of_forall _ fun s => h1 _ i)
    choose z hz using cst
    refine ⟨l z, hl z, AE.mono (ae_fin M hz) fun s hs => ?_⟩
    have : tt (s ∘ a) = z := funext hs
    exact this ▸ h2 (s ∘ a)
  · push Not at C2
    let S (x : Iio c) : Set Ordinal.{u} := {b | ∀ t : Fin k → Iio c, (∀ i, t i < x) → l t ≤ b}
    let h (x : Iio c) : Ordinal.{u} := sInf (S x)
    have ne (x : Iio c) : ∃ b < typeLT A, b ∈ S x := by obtain ⟨b, hb, k⟩ := C2 x; exact ⟨b, hb, fun t ht => (k t ht).le⟩
    have hS (x) : h x ∈ S x := csInf_mem (by obtain ⟨b, -, k⟩ := ne x; exact ⟨b, k⟩)
    have hlt (x) : h x < typeLT A := by obtain ⟨b, hb, k⟩ := ne x; exact (csInf_le' k).trans_lt hb
    have mono : Monotone h := fun x y le => csInf_le' fun t ht => hS y t fun i => (ht i).trans_le le
    -- it is definable
    have dB : DM A V 2 fun v => ∃ (x : Iio c), (v 0).1 = (place x.1).toZFSet ∧ ∃ b, (v 1).1 = b.toZFSet ∧ b ∈ S x := by
      refine (((Dl.memc (lev_kap (c := c) hE) (0 : Fin 2)).and ((Dl.ord t (1 : Fin 2)))).and (Df.all (Q := fun (v : Fin 2 → Lev V (typeLT A)) (w : Lev V (typeLT A)) => ∀ d : Lev V (typeLT A),
        (∃ (x : Iio c) (t : Fin k → Iio c), (v 0).1 = (place x.1).toZFSet ∧ (∀ i, t i < x) ∧ w.1 = otup (pl c t)) →
          (∃ s : Fin k → Iio c, w.1 = otup (pl c s) ∧ d.1 = (l s).toZFSet) → (d.1 ∈ (v 1).1 ∨ d.1 = (v 1).1))
        (Df.all (Q := fun (v : Fin 3 → Lev V (typeLT A)) (d : Lev V (typeLT A)) =>
          (∃ (x : Iio c) (t : Fin k → Iio c), (v 0).1 = (place x.1).toZFSet ∧ (∀ i, t i < x) ∧ (v 2).1 = otup (pl c t)) →
          (∃ s : Fin k → Iio c, (v 2).1 = otup (pl c s) ∧ d.1 = (l s).toZFSet) → (d.1 ∈ (v 1).1 ∨ d.1 = (v 1).1))
          (((dm_below hE H k).rename (![0, 2] : Fin 2 → Fin 4)).imp ((dl.rename (![2, 3] : Fin 2 → Fin 4)).imp ((Dl.mem (3 : Fin 4) 1).or (Dl.eq (3 : Fin 4) 1))))))).congr fun v => ?_
      constructor
      · rintro ⟨x, e1, b, e2, hb⟩
        refine ⟨⟨by rw [e1]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr x.2), by rw [e2]; exact ZFSet.isOrdinal_toZFSet b⟩, ?_⟩
        rintro w d ⟨x', t, e3, ht, e4⟩ ⟨s, e5, e6⟩
        obtain rfl : x = x' := Subtype.ext (place_inj (Ordinal.toZFSet_injective (e1.symm.trans e3)))
        obtain rfl := pl_inj (otup_inj (e4.symm.trans e5))
        rw [e6, e2]
        exact (hb t ht).lt_or_eq.imp (fun h => Ordinal.toZFSet_mem_toZFSet_iff.mpr h) fun h => congrArg _ h
      · rintro ⟨⟨h1, h2⟩, h3⟩
        obtain ⟨o, ho, e1⟩ := Ordinal.mem_toZFSet_iff.mp h1
        obtain ⟨x, rfl⟩ := below ho
        refine ⟨x, e1.symm, _, h2.toZFSet_rank_eq.symm, fun t ht => ?_⟩
        have := h3 ⟨_, tupM t⟩ ⟨_, ordM (hl t)⟩ ⟨x, t, e1.symm, ht, rfl⟩ ⟨t, rfl, rfl⟩
        rw [← h2.toZFSet_rank_eq] at this
        rcases this with h | h
        · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp h).le
        · exact (Ordinal.toZFSet_injective h).le
    have dh : DM A V 2 fun v => ∃ x : Iio c, (v 0).1 = (place x.1).toZFSet ∧ (v 1).1 = (h x).toZFSet := by
      refine (dB.and (Df.all (Q := fun (v : Fin 2 → Lev V (typeLT A)) (d : Lev V (typeLT A)) => d.1 ∈ (v 1).1 →
        ¬ ∃ (x : Iio c), (v 0).1 = (place x.1).toZFSet ∧ ∃ b : Ordinal.{u}, d.1 = b.toZFSet ∧ b ∈ S x) ((Dl.mem (2 : Fin 3) 1).imp (dB.rename (![0, 2] : Fin 2 → Fin 3)).not))).congr fun v => ?_
      constructor
      · rintro ⟨x, e1, e2⟩
        refine ⟨⟨x, e1, _, e2, hS x⟩, fun d hd ⟨x', e3, b, e4, hb⟩ => ?_⟩
        obtain rfl : x = x' := Subtype.ext (place_inj (Ordinal.toZFSet_injective (e1.symm.trans e3)))
        rw [e2, e4] at hd
        exact not_lt.mpr (csInf_le' hb) (Ordinal.toZFSet_mem_toZFSet_iff.mp hd)
      · rintro ⟨⟨x, e1, b, e2, hb⟩, k⟩
        refine ⟨x, e1, e2.trans (congrArg _ (le_antisymm (not_lt.mp fun lt => ?_) (csInf_le' hb)))⟩
        exact k ⟨_, ordM (hlt x)⟩ (by rw [e2]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) ⟨x, e1, _, rfl, hS x⟩
    obtain ⟨b, hb, kb⟩ : ∃ b < typeLT A, ∀ x, h x < b := by
      by_contra q
      push Not at q
      exact no ⟨h, hlt, mono, q, dh⟩
    refine ⟨b, hb, ae_of_forall _ fun s => ?_⟩
    haveI := M.neBot
    obtain ⟨x, hx⟩ : ∃ x : Iio c, ∀ i, s (a i) < x := by
      obtain ⟨x, hx⟩ := Filter.nonempty_of_mem ((Filter.iInter_mem (f := M.D)).mpr fun i => M.tail (s (a i)))
      exact ⟨x, fun i => mem_iInter.mp hx i⟩
    exact (hS x (s ∘ a) hx).trans (kb x).le

end Exact
end LogicUnity.CrossRepo.MainCoitPart
