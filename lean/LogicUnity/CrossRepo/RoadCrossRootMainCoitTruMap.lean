import LogicUnity.CrossRepo.RoadCrossRootMainCoitTruSet

/-!
# A map from ω onto κ in L_{d+2}[V]

κ < d, d a limit, and each ordinal below κ is definable over (L_d[V], ∈, V) from one finite tuple q. `exists_onto`: **L_{d+2}[V] has a map from ω onto κ.** `exists_thin`: it has a subset of κ that is unbounded, with finite initial parts.
`thin_not_normal`: such a set does not go together with a normal measure. So `not_all_def`: **if V is normal on κ at d + 2, then for each q some ordinal below κ is not definable from q over L_d[V]**, and
`no_extension`: if W is normal on κ at d and each ordinal below κ is definable from q over L_d[W], then no W' ⊇ W is normal on κ at any e ≥ d + 2.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Tru

/-! ### An order of type ω -/

section Order
variable {κ : Ordinal.{u}} (G : Iio κ → ℕ)

/-- First by G, then by size. -/
def Lt (a b : Iio κ) : Prop := G a < G b ∨ G a = G b ∧ a < b

theorem Lt.irr (a : Iio κ) : ¬ Lt G a a := fun h => by rcases h with h | h; exacts [lt_irrefl _ h, lt_irrefl _ h.2]
theorem Lt.tr {a b c : Iio κ} (h : Lt G a b) (k : Lt G b c) : Lt G a c := by
  rcases h with h | ⟨h, h'⟩ <;> rcases k with k | ⟨k, k'⟩
  · exact .inl (h.trans k)
  · exact .inl (k ▸ h)
  · exact .inl (h ▸ k)
  · exact .inr ⟨h.trans k, h'.trans k'⟩
theorem Lt.tri (a b : Iio κ) : Lt G a b ∨ a = b ∨ Lt G b a := by
  rcases lt_trichotomy (G a) (G b) with h | h | h
  · exact .inl (.inl h)
  · rcases lt_trichotomy a b with k | k | k
    · exact .inl (.inr ⟨h, k⟩)
    · exact .inr (.inl k)
    · exact .inr (.inr (.inr ⟨h.symm, k⟩))
  · exact .inr (.inr (.inl h))
theorem Lt.wf : WellFounded (Lt G) := by
  have : Subrelation (Lt G) (InvImage (Prod.Lex (· < ·) (· < ·)) fun a => (G a, a)) := fun {a b} h => by
    rcases h with h | ⟨h, k⟩
    · exact Prod.Lex.left _ _ h
    · change Prod.Lex _ _ (G a, a) (G b, b); rw [h]; exact Prod.Lex.right _ k
  exact this.wf (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt))

variable (fin : ∀ n, {a | G a = n}.Finite)
include fin

theorem Lt.below (b : Iio κ) : {a | Lt G a b}.Finite := by
  refine ((Set.finite_Iic (G b)).biUnion fun n _ => fin n).subset fun a h => ?_
  simp only [mem_iUnion]
  refine ⟨G a, ?_, rfl⟩
  rcases h with h | h
  · exact h.le
  · exact h.1.le

/-- The number of the predecessors. -/
noncomputable def cn (b : Iio κ) : ℕ := {a | Lt G a b}.ncard

theorem cn_lt {a b : Iio κ} (h : Lt G a b) : cn G a < cn G b := by
  refine Set.ncard_lt_ncard ⟨fun x hx => Lt.tr G hx h, fun k => Lt.irr G a (k h)⟩ (Lt.below G fin b)

theorem cn_inj {a b : Iio κ} (h : cn G a = cn G b) : a = b := by
  rcases Lt.tri G a b with k | k | k
  · exact absurd (cn_lt G fin k) (by omega)
  · exact k
  · exact absurd (cn_lt G fin k) (by omega)

/-- If κ is infinite, each n is the number of the predecessors of one element. -/
theorem cn_onto [Infinite (Iio κ)] (n : ℕ) : ∃ b, cn G b = n := by
  have ex : ∃ b, n ≤ cn G b := by
    by_contra no
    push Not at no
    exact not_injective_infinite_finite (fun b : Iio κ => (⟨cn G b, no b⟩ : Fin n)) fun a b h => cn_inj G fin (congrArg Fin.val h)
  obtain ⟨b, hb, mn⟩ := (Lt.wf G).has_min {b | n ≤ cn G b} ex
  refine ⟨b, le_antisymm ?_ hb⟩
  by_contra l
  have l : n < cn G b := not_le.mp l
  -- the last predecessor
  have ne : {a | Lt G a b}.Nonempty := by
    by_contra e
    rw [Set.not_nonempty_iff_eq_empty] at e
    have : cn G b = 0 := by rw [cn, e, Set.ncard_empty]
    omega
  obtain ⟨a, ha, mx⟩ : ∃ a, Lt G a b ∧ ∀ x, Lt G x b → x = a ∨ Lt G x a := by
    obtain ⟨a, ha, mx⟩ := Set.exists_max_image _ (cn G) (Lt.below G fin b) ne
    refine ⟨a, ha, fun x hx => ?_⟩
    rcases Lt.tri G x a with k | k | k
    · exact .inr k
    · exact .inl k
    · exact absurd (mx x hx) (not_le.mpr (cn_lt G fin k))
  have e : {x | Lt G x b} = insert a {x | Lt G x a} := by
    ext x
    refine ⟨fun h => mx x h, fun h => ?_⟩
    rcases h with rfl | h
    · exact ha
    · exact Lt.tr G h ha
  have : cn G b = cn G a + 1 := by
    rw [cn, e]; exact Set.ncard_insert_of_notMem (Lt.irr G a) (Lt.below G fin a)
  exact mn a (show n ≤ cn G a by omega) ha

/-- The elements that are larger than all their predecessors. -/
def Rc (x : Iio κ) : Prop := ∀ a, Lt G a x → a < x

theorem rc_above (a : Iio κ) : ∃ x, Rc G x ∧ a ≤ x := by
  obtain ⟨x, hx, mn⟩ := (Lt.wf G).has_min {x | a ≤ x} ⟨a, le_refl a⟩
  exact ⟨x, fun y hy => lt_of_lt_of_le (not_le.mp fun k => mn y k hy) hx, hx⟩

theorem rc_fin (x : Iio κ) : {y | Rc G y ∧ y < x}.Finite := by
  obtain ⟨x', hx', l⟩ := rc_above G fin x
  refine (Lt.below G fin x').subset fun y hy => ?_
  rcases Lt.tri G y x' with k | k | k
  · exact k
  · exact absurd (hy.2.trans_le l) (by rw [k]; exact lt_irrefl _)
  · exact absurd (hy.1 x' k) (not_lt.mpr (hy.2.le.trans l))

end Order

/-! ### The depth of a definition is definable over L_{d+1}[V] -/

section Depth
variable {V : Set ZFSet.{u}} {d : Ordinal.{u}} (hd : Order.IsSuccLimit d) {m : ℕ} (q : Fin m → Lev V d)

/-- A program of depth n defines x from q. -/
def Nd (x : ZFSet.{u}) (n : ℕ) : Prop := ∃ p, dp p = n ∧ ∀ y ∈ Lev V d, ev V (lz V d) p (ZFSet.pair (vt fun i => (q i).1) y) ↔ y = x

theorem nd_of {x : Lev V d} (h : DfE q x) : ∃ n, Nd q x.1 n := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨p, hp⟩ := exists_pg (m+1) φ
  refine ⟨_, p, rfl, fun y hy => ?_⟩
  have := hp V (Lev V d) (lz V d) (fun z => mem_lz V d) (Fin.snoc q ⟨y, hy⟩)
  have e1 : (vt fun i => ((Fin.snoc q ⟨y, hy⟩ : Fin (m+1) → Lev V d) i).1) = ZFSet.pair (vt fun i => (q i).1) y := by
    rw [← vt_snoc]
    refine congrArg _ (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  rw [e1] at this
  exact this.trans ((h ⟨y, hy⟩).trans Subtype.ext_iff)

theorem nd_fin (n : ℕ) : {x | x ∈ Lev V d ∧ Nd q x n}.Finite := by
  classical
  let f : Pg → ZFSet.{u} := fun p => if h : ∃ x ∈ Lev V d, ∀ y ∈ Lev V d, ev V (lz V d) p (ZFSet.pair (vt fun i => (q i).1) y) ↔ y = x then h.choose else ∅
  refine ((dp_finite n).image f).subset ?_
  rintro x ⟨hx, p, e, h⟩
  refine ⟨p, e.le, ?_⟩
  have ex : ∃ x ∈ Lev V d, ∀ y ∈ Lev V d, ev V (lz V d) p (ZFSet.pair (vt fun i => (q i).1) y) ↔ y = x := ⟨x, hx, h⟩
  simp only [f, dif_pos ex]
  exact (h _ ex.choose_spec.1).mp ((ex.choose_spec.2 _ ex.choose_spec.1).mpr rfl)

include hd

theorem dl_nd : Dl V (Lev V (Order.succ d)) 2 fun v => (v 0).1 ∈ Lev V d ∧ ∃ n, (v 1).1 = nu n ∧ Nd q (v 0).1 n := by
  have t := lev_transitive (V := V) (Order.succ d)
  have g := goo_lz (V := V) hd
  have up {z} (h : z ∈ Lev V d) : z ∈ Lev V (Order.succ d) := lev_mono (Order.le_succ d) h
  have hq : (vt fun i => (q i).1) ∈ Lev V d := vt_lev hd _ fun i => (q i).2
  refine (Df.and (Dl.memc (lz_mem V d) 0) (Df.ex (Q := fun (v : Fin 2 → Lev V (Order.succ d)) (c : Lev V (Order.succ d)) => ∃ r : Lev V (Order.succ d), c.1 = ZFSet.pair (v 1).1 r.1 ∧ (∃ p, c.1 = gc p) ∧
      ∀ y w z : Lev V (Order.succ d), y.1 ∈ lz V d → w.1 = (vt fun i => (q i).1) → z.1 = ZFSet.pair w.1 y.1 → ((∃ p, c.1 = gc p ∧ z.1 ∈ Lev V d ∧ ev V (lz V d) p z.1) ↔ y.1 = (v 0).1))
    (Df.ex (Q := fun (v : Fin 3 → Lev V (Order.succ d)) (r : Lev V (Order.succ d)) => (v 2).1 = ZFSet.pair (v 1).1 r.1 ∧ (∃ p, (v 2).1 = gc p) ∧
      ∀ y w z : Lev V (Order.succ d), y.1 ∈ lz V d → w.1 = (vt fun i => (q i).1) → z.1 = ZFSet.pair w.1 y.1 → ((∃ p, (v 2).1 = gc p ∧ z.1 ∈ Lev V d ∧ ev V (lz V d) p z.1) ↔ y.1 = (v 0).1))
      ((Dl.pair t 2 1 3).and (((dl_code hd).rename fun _ => 2).and
      (Df.all (Q := fun (v : Fin 4 → Lev V (Order.succ d)) (y : Lev V (Order.succ d)) => ∀ w z : Lev V (Order.succ d), y.1 ∈ lz V d → w.1 = (vt fun i => (q i).1) → z.1 = ZFSet.pair w.1 y.1 → ((∃ p, (v 2).1 = gc p ∧ z.1 ∈ Lev V d ∧ ev V (lz V d) p z.1) ↔ y.1 = (v 0).1))
      (Df.all (Q := fun (v : Fin 5 → Lev V (Order.succ d)) (w : Lev V (Order.succ d)) => ∀ z : Lev V (Order.succ d), (v 4).1 ∈ lz V d → w.1 = (vt fun i => (q i).1) → z.1 = ZFSet.pair w.1 (v 4).1 → ((∃ p, (v 2).1 = gc p ∧ z.1 ∈ Lev V d ∧ ev V (lz V d) p z.1) ↔ (v 4).1 = (v 0).1))
      (Df.all (Q := fun (v : Fin 6 → Lev V (Order.succ d)) (z : Lev V (Order.succ d)) => (v 4).1 ∈ lz V d → (v 5).1 = (vt fun i => (q i).1) → z.1 = ZFSet.pair (v 5).1 (v 4).1 → ((∃ p, (v 2).1 = gc p ∧ z.1 ∈ Lev V d ∧ ev V (lz V d) p z.1) ↔ (v 4).1 = (v 0).1))
        ((Dl.memc (lz_mem V d) 4).imp ((Dl.eqc (up hq) 5).imp ((Dl.pair t 6 5 4).imp (((dl_sat hd).rename ![2, 6]).iff (Dl.eq 4 0))))))))))))).congr fun v => and_congr (mem_lz V d).symm ?_
  constructor
  · rintro ⟨n, e, p, rfl, h⟩
    obtain ⟨r, er⟩ := gc_dp.{u} p
    have m1 := gc_mem g p
    refine ⟨⟨_, up ((mem_lz V d).mp m1)⟩, ⟨r, up ((mem_lz V d).mp (g.parts (er ▸ m1)).2)⟩, by rw [e]; exact er, ⟨p, rfl⟩, fun y w z hy ew ez => ?_⟩
    have hy := (mem_lz V d).mp hy
    rw [ew] at ez
    rw [ez, ← h _ hy]
    constructor
    · rintro ⟨p', e', -, k⟩; obtain rfl := gc_inj e'; exact k
    · exact fun k => ⟨p, rfl, pair_lim hd hq hy, k⟩
  · rintro ⟨c, r, e, ⟨p, e'⟩, h⟩
    obtain ⟨r', er⟩ := gc_dp.{u} p
    have e1 : (v 1).1 = nu (dp p) := (pair_iff.mp (e.symm.trans (e'.trans er))).1
    refine ⟨_, e1, p, rfl, fun y hy => ?_⟩
    have := h ⟨y, up hy⟩ ⟨_, up hq⟩ ⟨_, up (pair_lim hd hq hy)⟩ ((mem_lz V d).mpr hy) rfl rfl
    refine Iff.trans ⟨fun k => ⟨p, e', pair_lim hd hq hy, k⟩, ?_⟩ this
    rintro ⟨p', e2, -, k⟩; obtain rfl := gc_inj (e'.symm.trans e2); exact k

variable {κ : Ordinal.{u}} (κd : κ < d) (hq : ∀ x (h : x < κ), DfE q ⟨x.toZFSet, (ord_mem _ _).mpr (h.trans κd)⟩)

/-- The least depth of a definition. -/
noncomputable def Gd (V : Set ZFSet.{u}) (d : Ordinal.{u}) {m : ℕ} (q : Fin m → Lev V d) (κ : Ordinal.{u}) (x : Iio κ) : ℕ := sInf {n | Nd q x.1.toZFSet n}

include κd hq
omit hd in
theorem gd_mem (x : Iio κ) : Nd q x.1.toZFSet (Gd V d q κ x) := Nat.sInf_mem (nd_of q (hq x.1 x.2))
omit hd in
theorem gd_iff (x : Iio κ) (n : ℕ) : Gd V d q κ x = n ↔ Nd q x.1.toZFSet n ∧ ∀ m < n, ¬ Nd q x.1.toZFSet m := by
  constructor
  · rintro rfl; exact ⟨gd_mem q κd hq x, fun m h => Nat.notMem_of_lt_sInf h⟩
  · rintro ⟨h, k⟩
    exact le_antisymm (Nat.sInf_le h) (not_lt.mp fun l => k _ l (gd_mem q κd hq x))
omit hd in
theorem gd_fin (n : ℕ) : {a | Gd V d q κ a = n}.Finite := by
  refine Set.Finite.of_finite_image (f := fun a : Iio κ => a.1.toZFSet) ((nd_fin q n).subset ?_) fun a _ b _ h => Subtype.ext (Ordinal.toZFSet_injective h)
  rintro _ ⟨a, rfl, rfl⟩
  exact ⟨(ord_mem _ _).mpr (a.2.trans κd), gd_mem q κd hq a⟩

/-- "G(x) = n." -/
theorem dl_gd : Dl V (Lev V (Order.succ d)) 2 fun v => ∃ a : Iio κ, (v 0).1 = a.1.toZFSet ∧ (v 1).1 = nu (Gd V d q κ a) := by
  have up {z} (h : z ∈ Lev V d) : z ∈ Lev V (Order.succ d) := lev_mono (Order.le_succ d) h
  have kL : κ.toZFSet ∈ Lev V (Order.succ d) := up ((ord_mem _ _).mpr κd)
  refine ((Dl.memc kL 0).and ((dl_nd hd q).and (Df.all (Q := fun (v : Fin 2 → Lev V (Order.succ d)) (k : Lev V (Order.succ d)) => k.1 ∈ (v 1).1 → ¬ ((v 0).1 ∈ Lev V d ∧ ∃ n, k.1 = nu n ∧ Nd q (v 0).1 n))
    ((Dl.mem 2 1).imp ((dl_nd hd q).rename ![0, 2]).not)))).congr fun v => ?_
  constructor
  · rintro ⟨a, e, e'⟩
    have := (gd_iff q κd hq a _).mp rfl
    refine ⟨by rw [e]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr a.2, ⟨by rw [e]; exact (ord_mem _ _).mpr (a.2.trans κd), _, e', by rw [e]; exact this.1⟩, fun k hk => ?_⟩
    rintro ⟨-, n, e2, h⟩
    rw [e', e2] at hk
    exact this.2 n (nu_mem.mp hk) (e ▸ h)
  · rintro ⟨h1, ⟨h2, n, e, h3⟩, h4⟩
    obtain ⟨a, ha, ea⟩ := Ordinal.mem_toZFSet_iff.mp h1
    refine ⟨⟨a, ha⟩, ea.symm, ?_⟩
    rw [(gd_iff q κd hq ⟨a, ha⟩ n).mpr ⟨by rw [ea]; exact h3, fun m hm k => h4 ⟨_, up (nu_lev hd m)⟩ (by rw [e]; exact nu_mem.mpr hm) ⟨h2, m, rfl, by rw [← ea]; exact k⟩⟩]
    exact e

/-- The order of type ω. -/
theorem dl_lt : Dl V (Lev V (Order.succ d)) 2 fun v => ∃ a b : Iio κ, (v 0).1 = a.1.toZFSet ∧ (v 1).1 = b.1.toZFSet ∧ Lt (Gd V d q κ) a b := by
  have up {z} (h : z ∈ Lev V d) : z ∈ Lev V (Order.succ d) := lev_mono (Order.le_succ d) h
  refine (Df.ex (Q := fun (v : Fin 2 → Lev V (Order.succ d)) (n : Lev V (Order.succ d)) => ∃ k : Lev V (Order.succ d), (∃ a : Iio κ, (v 0).1 = a.1.toZFSet ∧ n.1 = nu (Gd V d q κ a)) ∧ (∃ a : Iio κ, (v 1).1 = a.1.toZFSet ∧ k.1 = nu (Gd V d q κ a)) ∧ (n.1 ∈ k.1 ∨ n.1 = k.1 ∧ (v 0).1 ∈ (v 1).1))
    (Df.ex (Q := fun (v : Fin 3 → Lev V (Order.succ d)) (k : Lev V (Order.succ d)) => (∃ a : Iio κ, (v 0).1 = a.1.toZFSet ∧ (v 2).1 = nu (Gd V d q κ a)) ∧ (∃ a : Iio κ, (v 1).1 = a.1.toZFSet ∧ k.1 = nu (Gd V d q κ a)) ∧ ((v 2).1 ∈ k.1 ∨ (v 2).1 = k.1 ∧ (v 0).1 ∈ (v 1).1))
      (((dl_gd hd q κd hq).rename ![0, 2]).and (((dl_gd hd q κd hq).rename ![1, 3]).and ((Dl.mem 2 3).or ((Dl.eq 2 3).and (Dl.mem 0 1))))))).congr fun v => ?_
  constructor
  · rintro ⟨a, b, e, e', h⟩
    refine ⟨⟨_, up (nu_lev hd _)⟩, ⟨_, up (nu_lev hd _)⟩, ⟨a, e, rfl⟩, ⟨b, e', rfl⟩, ?_⟩
    rcases h with h | ⟨h, k⟩
    · exact .inl (nu_mem.mpr h)
    · exact .inr ⟨congrArg nu h, by rw [e, e']; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr k⟩
  · rintro ⟨n, k, ⟨a, e, e1⟩, ⟨b, e', e2⟩, h⟩
    refine ⟨a, b, e, e', ?_⟩
    rw [e1, e2, e, e'] at h
    rcases h with h | ⟨h, k⟩
    · exact .inl (nu_mem.mp h)
    · exact .inr ⟨nu_inj h, Ordinal.toZFSet_mem_toZFSet_iff.mp k⟩

/-- "x is larger than all its predecessors" is definable. -/
theorem dl_rc : Dl V (Lev V (Order.succ d)) 1 fun v => ∃ a : Iio κ, (v 0).1 = a.1.toZFSet ∧ Rc (Gd V d q κ) a := by
  have up {z} (h : z ∈ Lev V d) : z ∈ Lev V (Order.succ d) := lev_mono (Order.le_succ d) h
  have kL : κ.toZFSet ∈ Lev V (Order.succ d) := up ((ord_mem _ _).mpr κd)
  refine ((Dl.memc kL 0).and (Df.all (Q := fun (v : Fin 1 → Lev V (Order.succ d)) (y : Lev V (Order.succ d)) => (∃ a b : Iio κ, y.1 = a.1.toZFSet ∧ (v 0).1 = b.1.toZFSet ∧ Lt (Gd V d q κ) a b) → y.1 ∈ (v 0).1)
    (((dl_lt hd q κd hq).rename ![1, 0]).imp (Dl.mem 1 0)))).congr fun v => ?_
  constructor
  · rintro ⟨a, e, h⟩
    refine ⟨by rw [e]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr a.2, ?_⟩
    rintro y ⟨b, a', e1, e2, k⟩
    obtain rfl : a = a' := Subtype.ext (Ordinal.toZFSet_injective (e.symm.trans e2))
    rw [e1, e]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (h b k)
  · rintro ⟨h1, h⟩
    obtain ⟨a, ha, ea⟩ := Ordinal.mem_toZFSet_iff.mp h1
    refine ⟨⟨a, ha⟩, ea.symm, fun b hb => ?_⟩
    have := h ⟨b.1.toZFSet, up ((ord_mem _ _).mpr (b.2.trans κd))⟩ ⟨b, ⟨a, ha⟩, rfl, ea.symm, hb⟩
    rw [← ea] at this
    exact Ordinal.toZFSet_mem_toZFSet_iff.mp this

/-- **L_{d+2}[V] has an unbounded subset of κ with finite initial parts.** -/
theorem exists_thin : ∃ S ∈ Lev V (Order.succ (Order.succ d)), S ⊆ κ.toZFSet ∧ (∀ a < κ, ∃ x < κ, a ≤ x ∧ x.toZFSet ∈ S) ∧ ∀ a < κ, {x : Ordinal.{u} | x < a ∧ x.toZFSet ∈ S}.Finite := by
  have fin := gd_fin q κd hq
  have up {z} (h : z ∈ Lev V d) : z ∈ Lev V (Order.succ d) := lev_mono (Order.le_succ d) h
  obtain ⟨S, hS, eS⟩ := Dl.cut (V := V) (Q := fun z => ∃ a : Iio κ, z = a.1.toZFSet ∧ Rc (Gd V d q κ) a) (dl_rc hd q κd hq)
  refine ⟨S, hS, fun z hz => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨-, a, rfl, -⟩ := (eS z).mp hz; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr a.2
  · obtain ⟨x, h1, h2⟩ := rc_above _ fin ⟨a, ha⟩
    exact ⟨x.1, x.2, h2, (eS _).mpr ⟨up ((ord_mem _ _).mpr (x.2.trans κd)), x, rfl, h1⟩⟩
  · refine ((rc_fin _ fin ⟨a, ha⟩).image Subtype.val).subset ?_
    rintro x ⟨h1, h2⟩
    obtain ⟨-, b, e, h⟩ := (eS _).mp h2
    obtain rfl := Ordinal.toZFSet_injective e
    exact ⟨b, ⟨h, h1⟩, rfl⟩

/-- **L_{d+2}[V] has a map from ω onto κ**, κ ≥ ω. -/
theorem exists_onto (inf : ω ≤ κ) : ∃ h ∈ Lev V (Order.succ (Order.succ d)), ∃ f : ℕ → Iio κ, Function.Bijective f ∧ ∀ z, z ∈ h ↔ ∃ n, z = ZFSet.pair (nu n) (f n).1.toZFSet := by
  have fin := gd_fin q κd hq
  have t := lev_transitive (V := V) (Order.succ d)
  have up {z} (h : z ∈ Lev V d) : z ∈ Lev V (Order.succ d) := lev_mono (Order.le_succ d) h
  have ol (a : Iio κ) : a.1.toZFSet ∈ Lev V d := (ord_mem _ _).mpr (a.2.trans κd)
  have : Infinite (Iio κ) := Infinite.of_injective (fun n : ℕ => (⟨n, (Ordinal.natCast_lt_omega0 n).trans_le inf⟩ : Iio κ)) fun a b h => Nat.cast_injective (R := Ordinal.{u}) (congrArg Subtype.val h)
  choose f hf using cn_onto _ fin
  have bij : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun x => ⟨cn (Gd V d q κ) x, cn_inj _ fin (hf _)⟩⟩
    rw [← hf a, ← hf b, h]
  -- "n is the number of the predecessors of x"
  have D : Dl V (Lev V (Order.succ d)) 2 fun v => ∃ a : Iio κ, (v 1).1 = a.1.toZFSet ∧ (v 0).1 = nu (cn (Gd V d q κ) a) := by
    let P : ZFSet.{u} → ZFSet.{u} → Prop := fun x y => ∃ a b : Iio κ, x = a.1.toZFSet ∧ y = b.1.toZFSet ∧ Lt (Gd V d q κ) a b
    have dP : Dl V (Lev V (Order.succ d)) 2 fun v => P (v 0).1 (v 1).1 := dl_lt hd q κd hq
    have kL : κ.toZFSet ∈ Lev V (Order.succ d) := up ((ord_mem _ _).mpr κd)
    have oL : (ω : Ordinal.{u}).toZFSet ∈ Lev V (Order.succ d) := up ((ord_mem _ _).mpr (inf.trans_lt κd))
    have h1 : Dl V (Lev V (Order.succ d)) 3 fun v => ∀ k : Lev V (Order.succ d), k.1 ∈ (v 0).1 → ∃ y : Lev V (Order.succ d), P y.1 (v 1).1 ∧ ZFSet.pair k.1 y.1 ∈ (v 2).1 :=
      Df.all (Q := fun (v : Fin 3 → Lev V (Order.succ d)) (k : Lev V (Order.succ d)) => k.1 ∈ (v 0).1 → ∃ y : Lev V (Order.succ d), P y.1 (v 1).1 ∧ ZFSet.pair k.1 y.1 ∈ (v 2).1)
        ((Dl.mem 3 0).imp (Df.ex (Q := fun (v : Fin 4 → Lev V (Order.succ d)) (y : Lev V (Order.succ d)) => P y.1 (v 1).1 ∧ ZFSet.pair (v 3).1 y.1 ∈ (v 2).1) ((dP.rename ![4, 1]).and (Dl.at t 2 3 4))))
    have h2 : Dl V (Lev V (Order.succ d)) 3 fun v => ∀ y : Lev V (Order.succ d), P y.1 (v 1).1 → ∃ k : Lev V (Order.succ d), k.1 ∈ (v 0).1 ∧ ZFSet.pair k.1 y.1 ∈ (v 2).1 :=
      Df.all (Q := fun (v : Fin 3 → Lev V (Order.succ d)) (y : Lev V (Order.succ d)) => P y.1 (v 1).1 → ∃ k : Lev V (Order.succ d), k.1 ∈ (v 0).1 ∧ ZFSet.pair k.1 y.1 ∈ (v 2).1)
        ((dP.rename ![3, 1]).imp (Df.ex (Q := fun (v : Fin 4 → Lev V (Order.succ d)) (k : Lev V (Order.succ d)) => k.1 ∈ (v 0).1 ∧ ZFSet.pair k.1 (v 3).1 ∈ (v 2).1) ((Dl.mem 4 0).and (Dl.at t 2 4 3))))
    have h3 : Dl V (Lev V (Order.succ d)) 3 fun v => ∀ k y k' y' : Lev V (Order.succ d), ZFSet.pair k.1 y.1 ∈ (v 2).1 → ZFSet.pair k'.1 y'.1 ∈ (v 2).1 → (k.1 = k'.1 ↔ y.1 = y'.1) :=
      Df.all (Q := fun (v : Fin 3 → Lev V (Order.succ d)) (k : Lev V (Order.succ d)) => ∀ y k' y' : Lev V (Order.succ d), ZFSet.pair k.1 y.1 ∈ (v 2).1 → ZFSet.pair k'.1 y'.1 ∈ (v 2).1 → (k.1 = k'.1 ↔ y.1 = y'.1))
      (Df.all (Q := fun (v : Fin 4 → Lev V (Order.succ d)) (y : Lev V (Order.succ d)) => ∀ k' y' : Lev V (Order.succ d), ZFSet.pair (v 3).1 y.1 ∈ (v 2).1 → ZFSet.pair k'.1 y'.1 ∈ (v 2).1 → ((v 3).1 = k'.1 ↔ y.1 = y'.1))
      (Df.all (Q := fun (v : Fin 5 → Lev V (Order.succ d)) (k' : Lev V (Order.succ d)) => ∀ y' : Lev V (Order.succ d), ZFSet.pair (v 3).1 (v 4).1 ∈ (v 2).1 → ZFSet.pair k'.1 y'.1 ∈ (v 2).1 → ((v 3).1 = k'.1 ↔ (v 4).1 = y'.1))
      (Df.all (Q := fun (v : Fin 6 → Lev V (Order.succ d)) (y' : Lev V (Order.succ d)) => ZFSet.pair (v 3).1 (v 4).1 ∈ (v 2).1 → ZFSet.pair (v 5).1 y'.1 ∈ (v 2).1 → ((v 3).1 = (v 5).1 ↔ (v 4).1 = y'.1))
        ((Dl.at t 2 3 4).imp ((Dl.at t 2 5 6).imp ((Dl.eq 3 5).iff (Dl.eq 4 6)))))))
    refine ((Dl.memc kL 1).and ((Dl.memc oL 0).and (Df.ex (Q := fun (v : Fin 2 → Lev V (Order.succ d)) (b : Lev V (Order.succ d)) => (∀ k : Lev V (Order.succ d), k.1 ∈ (v 0).1 → ∃ y : Lev V (Order.succ d), P y.1 (v 1).1 ∧ ZFSet.pair k.1 y.1 ∈ b.1) ∧
      (∀ y : Lev V (Order.succ d), P y.1 (v 1).1 → ∃ k : Lev V (Order.succ d), k.1 ∈ (v 0).1 ∧ ZFSet.pair k.1 y.1 ∈ b.1) ∧
      ∀ k y k' y' : Lev V (Order.succ d), ZFSet.pair k.1 y.1 ∈ b.1 → ZFSet.pair k'.1 y'.1 ∈ b.1 → (k.1 = k'.1 ↔ y.1 = y'.1)) (h1.and (h2.and h3))))).congr fun v => ?_
    constructor
    · rintro ⟨a, e, e'⟩
      refine ⟨by rw [e]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr a.2, by rw [e']; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 _), ?_⟩
      let N := cn (Gd V d q κ) a
      -- the predecessors in order
      have lt (k : ℕ) (hk : k < N) : Lt (Gd V d q κ) (f k) a := by
        rcases Lt.tri (Gd V d q κ) (f k) a with h | h | h
        · exact h
        · exact absurd (hf k) (by rw [h]; exact (show k < N from hk).ne')
        · have := cn_lt _ fin h; rw [hf] at this; exact absurd this (not_lt.mpr hk.le)
      obtain ⟨b, hb, eb⟩ := Dl.cut (V := V) (a := d) (Q := fun z => ∃ k ∈ List.range N, z = ZFSet.pair (nu k) (f k).1.toZFSet)
        (Df.list _ fun k => Dl.eqc (pair_lim hd (nu_lev hd k) (ol (f k))) 0)
      have mb (k y : ZFSet.{u}) : ZFSet.pair k y ∈ b ↔ ∃ i < N, k = nu i ∧ y = (f i).1.toZFSet := by
        rw [eb]
        constructor
        · rintro ⟨-, i, hi, e⟩; exact ⟨i, List.mem_range.mp hi, pair_iff.mp e⟩
        · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨pair_lim hd (nu_lev hd i) (ol (f i)), i, List.mem_range.mpr hi, rfl⟩
      refine ⟨⟨b, hb⟩, fun k hk => ?_, ?_, fun k y k' y' h h' => ?_⟩
      · rw [e'] at hk
        obtain ⟨i, hi, ei⟩ := mem_nu.mp hk
        exact ⟨⟨_, up (ol (f i))⟩, ⟨f i, a, rfl, e, lt i hi⟩, (mb _ _).mpr ⟨i, hi, ei, rfl⟩⟩
      · rintro y ⟨x, a', e1, e2, h⟩
        obtain rfl : a = a' := Subtype.ext (Ordinal.toZFSet_injective (e.symm.trans e2))
        have l := cn_lt _ fin h
        refine ⟨⟨nu (cn (Gd V d q κ) x), up (nu_lev hd _)⟩, by rw [e']; exact nu_mem.mpr l, (mb _ _).mpr ⟨_, l, rfl, ?_⟩⟩
        rw [e1, show f (cn (Gd V d q κ) x) = x from cn_inj _ fin (hf _)]
      · obtain ⟨i, -, e1, e2⟩ := (mb _ _).mp h
        obtain ⟨j, -, e3, e4⟩ := (mb _ _).mp h'
        rw [e1, e2, e3, e4]
        exact ⟨fun h => by rw [nu_inj h], fun h => by rw [bij.1 (Subtype.ext (Ordinal.toZFSet_injective h))]⟩
    · rintro ⟨h0, ho, b, h1, h2, h3⟩
      obtain ⟨a, ha, ea⟩ := Ordinal.mem_toZFSet_iff.mp h0
      obtain ⟨o, ho, eo⟩ := Ordinal.mem_toZFSet_iff.mp ho
      obtain ⟨N, rfl⟩ := Ordinal.lt_omega0.mp ho
      have eN : (v 0).1 = nu N := eo.symm
      refine ⟨⟨a, ha⟩, ea.symm, eN.trans (congrArg nu ?_)⟩
      have g1 (i : Fin N) : ∃ x : Iio κ, Lt (Gd V d q κ) x ⟨a, ha⟩ ∧ ZFSet.pair (nu i) x.1.toZFSet ∈ b.1 := by
        obtain ⟨y, ⟨x, a', e1, e2, h⟩, k⟩ := h1 ⟨nu i, up (nu_lev hd i)⟩ (by rw [eN]; exact nu_mem.mpr i.2)
        obtain rfl : (⟨a, ha⟩ : Iio κ) = a' := Subtype.ext (Ordinal.toZFSet_injective (ea.trans e2))
        exact ⟨x, h, by rw [← e1]; exact k⟩
      choose g g2 g3 using g1
      have ig : Function.Injective g := fun i j h => by
        have := (h3 ⟨_, up (nu_lev hd i)⟩ ⟨_, up (ol (g i))⟩ ⟨_, up (nu_lev hd j)⟩ ⟨_, up (ol (g j))⟩ (g3 i) (g3 j)).mpr (by rw [h])
        exact Fin.ext (nu_inj this)
      have rg : range g = {x | Lt (Gd V d q κ) x ⟨a, ha⟩} := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩; exact g2 i
        · intro hx
          obtain ⟨k, hk, k'⟩ := h2 ⟨_, up (ol x)⟩ ⟨x, ⟨a, ha⟩, rfl, ea.symm, hx⟩
          rw [eN] at hk
          obtain ⟨i, hi, ei⟩ := mem_nu.mp hk
          refine ⟨⟨i, hi⟩, Subtype.ext (Ordinal.toZFSet_injective ?_)⟩
          exact (h3 ⟨_, up (nu_lev hd i)⟩ ⟨_, up (ol (g ⟨i, hi⟩))⟩ k ⟨_, up (ol x)⟩ (g3 ⟨i, hi⟩) k').mp ei.symm
      rw [cn, ← rg, ← Set.image_univ, Set.ncard_image_of_injective _ ig, Set.ncard_univ, Nat.card_fin]
  obtain ⟨h, hh, eh⟩ := Dl.cut (V := V) (a := Order.succ d) (Q := fun z => ∃ n x : Lev V (Order.succ d), z = ZFSet.pair n.1 x.1 ∧ ∃ a : Iio κ, x.1 = a.1.toZFSet ∧ n.1 = nu (cn (Gd V d q κ) a))
    (Df.ex (Q := fun (v : Fin 1 → Lev V (Order.succ d)) (n : Lev V (Order.succ d)) => ∃ x : Lev V (Order.succ d), (v 0).1 = ZFSet.pair n.1 x.1 ∧ ∃ a : Iio κ, x.1 = a.1.toZFSet ∧ n.1 = nu (cn (Gd V d q κ) a))
      (Df.ex (Q := fun (v : Fin 2 → Lev V (Order.succ d)) (x : Lev V (Order.succ d)) => (v 0).1 = ZFSet.pair (v 1).1 x.1 ∧ ∃ a : Iio κ, x.1 = a.1.toZFSet ∧ (v 1).1 = nu (cn (Gd V d q κ) a)) ((Dl.pair t 0 1 2).and (D.rename ![1, 2]))))
  refine ⟨h, hh, f, bij, fun z => (eh z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨-, n, x, e, a, e1, e2⟩
    refine ⟨cn (Gd V d q κ) a, ?_⟩
    rw [e, e2, e1, show f (cn (Gd V d q κ) a) = a from cn_inj _ fin (hf _)]
  · rintro ⟨n, rfl⟩
    exact ⟨up (pair_lim hd (nu_lev hd n) (ol (f n))), ⟨_, up (nu_lev hd n)⟩, ⟨_, up (ol (f n))⟩, rfl, f n, rfl, by rw [hf]⟩

end Depth

/-! ### No normal measure with such a set -/

/-- **A normal measure excludes an unbounded subset S of κ with finite initial parts.** S is definable over L_b[V], κ < d ≤ b < e, d a limit. -/
theorem thin_not_normal {V : Set ZFSet.{u}} {κ d b e : Ordinal.{u}} (hd : Order.IsSuccLimit d) (κd : κ < d) (db : d ≤ b) (be : b < e) (H : NormalAt V κ e) (h0 : 0 < κ) {S : Ordinal.{u} → Prop}
    (hS : Dl V (Lev V b) 1 fun v => ∃ x < κ, (v 0).1 = x.toZFSet ∧ S x) (un : ∀ a < κ, ∃ x < κ, a ≤ x ∧ S x) (fin : ∀ a < κ, {x | x < a ∧ S x}.Finite) : False := by
  have t := lev_transitive (V := V) b
  have up {z} (h : z ∈ Lev V d) : z ∈ Lev V b := lev_mono db h
  have us {z} (h : z ∈ Lev V (Order.succ b)) : z ∈ Lev V e := lev_mono (Order.succ_le_of_lt be) h
  have ol {a} (h : a < κ) : a.toZFSet ∈ Lev V b := up ((ord_mem _ _).mpr (h.trans κd))
  have kL : κ.toZFSet ∈ Lev V b := up ((ord_mem _ _).mpr κd)
  have zL : (0 : Ordinal.{u}).toZFSet ∈ Lev V b := ol h0
  let S' : ZFSet.{u} → Prop := fun z => ∃ x < κ, z = x.toZFSet ∧ S x
  have s' {x} (h : x < κ) : S' x.toZFSet ↔ S x := ⟨fun ⟨y, _, e, k⟩ => Ordinal.toZFSet_injective e ▸ k, fun k => ⟨x, h, rfl, k⟩⟩
  -- the last element of S below x
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun x y => x ∈ κ.toZFSet ∧ (S' y ∧ y ∈ x ∧ (∀ z ∈ Lev V b, S' z → z ∈ x → z = y ∨ z ∈ y) ∨ y = (0 : Ordinal.{u}).toZFSet ∧ ∀ z ∈ Lev V b, S' z → ¬ z ∈ x)
  have dR : Dl V (Lev V b) 2 fun v => R (v 0).1 (v 1).1 := by
    refine ((Dl.memc kL 0).and (((hS.rename fun _ => 1).and ((Dl.mem 1 0).and (Df.all (Q := fun (v : Fin 2 → Lev V b) (z : Lev V b) => S' z.1 → z.1 ∈ (v 0).1 → z.1 = (v 1).1 ∨ z.1 ∈ (v 1).1)
      ((hS.rename fun _ => 2).imp ((Dl.mem 2 0).imp ((Dl.eq 2 1).or (Dl.mem 2 1))))))).or ((Dl.eqc zL 1).and (Df.all (Q := fun (v : Fin 2 → Lev V b) (z : Lev V b) => S' z.1 → ¬ z.1 ∈ (v 0).1)
      ((hS.rename fun _ => 2).imp (Dl.mem 2 0).not))))).congr fun v => ?_
    simp only [R, SetCoe.forall]; exact Iff.rfl
  have total (x) (hx : x < κ) : ∃ y < κ, R x.toZFSet y.toZFSet := by
    rcases Set.eq_empty_or_nonempty {y | y < x ∧ S y} with k | k
    · refine ⟨0, h0, Ordinal.toZFSet_mem_toZFSet_iff.mpr hx, .inr ⟨rfl, ?_⟩⟩
      rintro z - ⟨y, -, rfl, h⟩ l
      exact (Set.eq_empty_iff_forall_notMem.mp k y) ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp l, h⟩
    · obtain ⟨y, hy, mx⟩ := Set.exists_max_image _ id (fin x hx) k
      have yκ := hy.1.trans hx
      refine ⟨y, yκ, Ordinal.toZFSet_mem_toZFSet_iff.mpr hx, .inl ⟨(s' yκ).mpr hy.2, Ordinal.toZFSet_mem_toZFSet_iff.mpr hy.1, ?_⟩⟩
      rintro z - ⟨w, -, rfl, h⟩ l
      rcases (mx w ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp l, h⟩ : w ≤ y).lt_or_eq with k | k
      · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr k)
      · exact .inl (congrArg _ k)
  have uniq {x y y' : ZFSet.{u}} (hy : y ∈ Lev V b) (hy' : y' ∈ Lev V b) (h : R x y) (h' : R x y') : y = y' := by
    rcases h.2 with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;> rcases h'.2 with ⟨b1, b2, b3⟩ | ⟨b1, b2⟩
    · rcases a3 y' hy' b1 b2 with k | k
      · exact k.symm
      · rcases b3 y hy a1 a2 with k' | k'
        · exact k'
        · exact absurd k (ZFSet.mem_asymm k')
    · exact absurd a2 (b2 y hy a1)
    · exact absurd b2 (a2 y' hy' b1)
    · exact a1.trans b1.symm
  have bd {x y : ZFSet.{u}} (h : R x y) : y ∈ κ.toZFSet := by
    rcases h.2 with ⟨⟨a, ha, rfl, -⟩, -, -⟩ | ⟨rfl, -⟩
    · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ha
    · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr h0
  obtain ⟨f, hf, ef⟩ := Dl.cut (V := V) (a := b) (Q := fun z => ∃ x y : Lev V b, z = ZFSet.pair x.1 y.1 ∧ R x.1 y.1) (Df.ex (Q := fun (v : Fin 1 → Lev V b) (x : Lev V b) => ∃ y : Lev V b, (v 0).1 = ZFSet.pair x.1 y.1 ∧ R x.1 y.1)
    (Df.ex (Q := fun (v : Fin 2 → Lev V b) (y : Lev V b) => (v 0).1 = ZFSet.pair (v 1).1 y.1 ∧ R (v 1).1 y.1) ((Dl.pair t 0 1 2).and (dR.rename ![1, 2]))))
  have kt {z} (h : z ∈ κ.toZFSet) : z ∈ Lev V d := lev_transitive d _ ((ord_mem _ _).mpr κd) _ h
  have mf {x y : ZFSet.{u}} : ZFSet.pair x y ∈ f ↔ R x y := by
    rw [ef]
    constructor
    · rintro ⟨-, x', y', e, h⟩
      obtain ⟨e1, e2⟩ := pair_iff.mp e
      rw [e1, e2]; exact h
    · intro h
      exact ⟨up (pair_lim hd (kt h.1) (kt (bd h))), ⟨x, up (kt h.1)⟩, ⟨y, up (kt (bd h))⟩, rfl, h⟩
  have func : ZFSet.IsFunc κ.toZFSet κ.toZFSet f := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨-, x, y, e, h⟩ := (ef z).mp hz
      exact ZFSet.mem_prod.mpr ⟨x.1, h.1, y.1, bd h, e⟩
    · obtain ⟨x, hx, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      obtain ⟨y, hy, h⟩ := total x hx
      exact ⟨_, mf.mpr h, fun y' h' => uniq (up (kt (bd (mf.mp h')))) (ol hy) (mf.mp h') h⟩
  have reg : regr κ f = ZFSet.sep (fun x => (0 : Ordinal.{u}).toZFSet ∈ x) κ.toZFSet := by
    ext x
    rw [regr, ZFSet.mem_sep, ZFSet.mem_sep]
    refine and_congr_right fun hx => ?_
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    constructor
    · rintro ⟨y, hy, -⟩
      obtain ⟨c, hc, -⟩ := Ordinal.mem_toZFSet_iff.mp hy
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((zero_le).trans_lt hc)
    · intro h
      obtain ⟨y, hy, k⟩ := total a ha
      refine ⟨_, ?_, mf.mpr k⟩
      rcases k.2 with k | k
      · exact k.2.1
      · rw [k.1]; exact h
  obtain ⟨a, ha, hF⟩ := H.normal f (us hf) func (reg ▸ H.tail 0 h0)
  -- κ is a limit
  have a1 : Order.succ a < κ := by
    refine lt_of_le_of_ne (Order.succ_le_of_lt ha) fun k => ?_
    refine H.empty ?_
    have := H.tail a ha
    rwa [show ZFSet.sep (fun x => a.toZFSet ∈ x) κ.toZFSet = ∅ from ?_] at this
    ext x
    simp only [ZFSet.mem_sep, ZFSet.notMem_empty, iff_false, not_and]
    intro hx l
    obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    rw [← k] at hc
    exact absurd (Ordinal.toZFSet_mem_toZFSet_iff.mp l) (not_lt.mpr (Order.lt_succ_iff.mp hc))
  obtain ⟨s, hs, as, Ss⟩ := un _ a1
  have as : a < s := (Order.lt_succ a).trans_le as
  obtain ⟨T, hT, eT⟩ := Dl.cut (V := V) (a := b) (Q := fun z => z ∈ κ.toZFSet ∧ s.toZFSet ∈ z) ((Dl.memc kL 0).and (((Dl.mem 1 0).fix (⟨_, ol hs⟩ : Lev V b)).congr fun v => Iff.rfl))
  have eT' : T = ZFSet.sep (fun x => s.toZFSet ∈ x) κ.toZFSet := by
    ext z; rw [eT, ZFSet.mem_sep]; exact ⟨fun h => h.2, fun h => ⟨up (kt h.1), h⟩⟩
  obtain ⟨F, hF', eF⟩ := Dl.cut (V := V) (a := b) (Q := fun z => z ∈ κ.toZFSet ∧ R z a.toZFSet) ((Dl.memc kL 0).and ((dR.fix (⟨_, ol ha⟩ : Lev V b)).congr fun v => Iff.rfl))
  have eF' : F = fiber κ f a := by
    ext z; rw [eF, fiber, ZFSet.mem_sep, mf]; exact ⟨fun h => h.2, fun h => ⟨up (kt h.1), h⟩⟩
  have := H.inter _ (us hT) _ (us hF') (eT' ▸ H.tail s hs) (eF' ▸ hF)
  refine H.empty ?_
  rwa [show T ∩ F = ∅ from ?_] at this
  ext z
  simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false, not_and]
  intro h1 h2
  obtain ⟨-, h3, h4⟩ := (eT z).mp h1
  obtain ⟨-, -, h5⟩ := (eF z).mp h2
  rcases h5.2 with ⟨-, -, k⟩ | ⟨-, k⟩
  · rcases k _ (ol hs) ((s' hs).mpr Ss) h4 with k | k
    · exact as.ne' (Ordinal.toZFSet_injective k)
    · exact absurd (Ordinal.toZFSet_mem_toZFSet_iff.mp k) (not_lt.mpr as.le)
  · exact k _ (ol hs) ((s' hs).mpr Ss) h4

/-- Normal at e, so normal at each d ≤ e. -/
theorem norm_anti {V : Set ZFSet.{u}} {κ d e : Ordinal.{u}} (h : d ≤ e) (H : NormalAt V κ e) : NormalAt V κ d where
  sub := H.sub
  empty := H.empty
  inter x hx y hy := H.inter x (lev_mono h hx) y (lev_mono h hy)
  ultra x hx := H.ultra x (lev_mono h hx)
  tail := H.tail
  normal f hf := H.normal f (lev_mono h hf)

section Main
variable {V : Set ZFSet.{u}} {d : Ordinal.{u}} (hd : Order.IsSuccLimit d) {m : ℕ} {κ : Ordinal.{u}} (κd : κ < d)
include hd

/-- **Normality at d + 2 leaves an ordinal below κ that is not definable from q over L_d[V].** -/
theorem not_all_def (q : Fin m → Lev V d) (h0 : 0 < κ) {e : Ordinal.{u}} (he : Order.succ (Order.succ d) ≤ e) (H : NormalAt V κ e) : ∃ x, ∃ h : x < κ, ¬ DfE q ⟨x.toZFSet, (ord_mem _ _).mpr (h.trans κd)⟩ := by
  by_contra no
  push Not at no
  have fin := gd_fin q κd no
  have ex {x : Ordinal.{u}} : (∃ h : x < κ, Rc (Gd V d q κ) ⟨x, h⟩) ↔ ∃ a : Iio κ, a.1 = x ∧ Rc (Gd V d q κ) a :=
    ⟨fun ⟨h, k⟩ => ⟨⟨x, h⟩, rfl, k⟩, fun ⟨a, e, k⟩ => by subst e; exact ⟨a.2, k⟩⟩
  refine thin_not_normal hd κd (Order.le_succ d) (Order.succ_le_iff.mp he) H h0 (S := fun x => ∃ a : Iio κ, a.1 = x ∧ Rc (Gd V d q κ) a) ((dl_rc hd q κd no).congr fun v => ?_) (fun a ha => ?_) fun a ha => ?_
  · exact ⟨fun ⟨x, _, e, a, e', k⟩ => ⟨a, by rw [e']; exact e, k⟩, fun ⟨a, e, k⟩ => ⟨a.1, a.2, e, a, rfl, k⟩⟩
  · obtain ⟨x, h1, h2⟩ := rc_above _ fin ⟨a, ha⟩
    exact ⟨x.1, x.2, h2, x, rfl, h1⟩
  · refine ((rc_fin _ fin ⟨a, ha⟩).image Subtype.val).subset ?_
    rintro x ⟨h1, b, rfl, h⟩
    exact ⟨b, ⟨h, h1⟩, rfl⟩

omit hd in
/-- Truth depends only on the part of the family in the level. -/
theorem in_same {W W' X X' : Set ZFSet.{u}} (e : X = X') (h : ∀ y ∈ X, y ∈ W ↔ y ∈ W') {n : ℕ} (φ : F n) (v : Fin n → X) (v' : Fin n → X') (hv : ∀ i, (v i).1 = (v' i).1) : In' W X φ v ↔ In' W' X' φ v' := by
  subst e
  obtain rfl : v = v' := funext fun i => Subtype.ext (hv i)
  have : (fun x : X => x.1 ∈ W) = fun x : X => x.1 ∈ W' := funext fun x => propext (h _ x.2)
  unfold In'; rw [this]

/-- **No extension.** W is normal on κ at d, and each ordinal below κ is definable over (L_d[W], ∈, W) from the finite tuple q. Then no W' ⊇ W is normal on κ at any e ≥ d + 2. -/
theorem no_extension {W W' : Set ZFSet.{u}} (q : Fin m → Lev W d) (h0 : 0 < κ) (H : NormalAt W κ d) (hq : ∀ x (h : x < κ), DfE q ⟨x.toZFSet, (ord_mem _ _).mpr (h.trans κd)⟩) (s : W ⊆ W')
    {e : Ordinal.{u}} (he : Order.succ (Order.succ d) ≤ e) : ¬ NormalAt W' κ e := by
  intro H'
  have de : d ≤ e := ((Order.le_succ d).trans (Order.le_succ _)).trans he
  obtain ⟨h1, h2⟩ := lev_extend H (norm_anti de H') le_rfl hd κd s
  have eL := h2 d le_rfl
  obtain ⟨x, hx, no⟩ := not_all_def hd κd (fun i => (⟨(q i).1, eL ▸ (q i).2⟩ : Lev W' d)) h0 he H'
  obtain ⟨φ, hφ⟩ := hq x hx
  refine no ⟨φ, fun z => ?_⟩
  refine ((in_same eL h1 φ (Fin.snoc q ⟨z.1, by rw [eL]; exact z.2⟩) _ fun i => ?_).symm.trans (hφ ⟨z.1, by rw [eL]; exact z.2⟩)).trans ⟨fun k => Subtype.ext (congrArg (fun y : Lev W d => y.1) k), fun k => Subtype.ext (congrArg (fun y : Lev W' d => y.1) k)⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

end Main
end Tru
end LogicUnity.CrossRepo.MainCoitPart
