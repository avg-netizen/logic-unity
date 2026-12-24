import LogicUnity.CrossRepo.RoadCrossRootMainCoitMnyHull
import LogicUnity.CrossRepo.RoadCrossRootMainCoitMnyBound
import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndMain

/-!
# Relations between sets that are definable in L[V]

`InL V x`: x is in some L_a[V]. `Ev V n Q`: the relation Q is definable, with parameters, over L_b[V] for all limits b from some a on. `Tm V n t`: the same for a function t on sets, with values in L_b[V].
`Ev` is closed under the logical operations and under quantifiers bounded by the value of a `Tm`; `Ev.sep`: **for Q with `Ev` and c in L[V] the set of the x ∈ c with Q x is in L[V].**
The tactic `evt` proves `Ev` and `Tm` for a written relation.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz gc nu ev vt Pg pair_iff Full)
open Sam (Sp fam SmL)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Gap

/-- x is in L[V]. -/
def InL (V : Set ZFSet.{u}) (x : ZFSet.{u}) : Prop := ∃ a, x ∈ Lev V a

variable {V : Set ZFSet.{u}}

theorem InL.up {x y : ZFSet.{u}} (h : InL V x) (m : y ∈ x) : InL V y := h.imp fun a k => lev_transitive a _ k _ m

theorem exists_lt_lim (a : Ordinal.{u}) : ∃ b, a < b ∧ Order.IsSuccLimit b := by
  obtain ⟨b, h, -, l, -⟩ := Mny.exists_big a 0 0 0
  exact ⟨b.ord, l, isSuccLimit_ord h.le⟩

theorem inl_ord (o : Ordinal.{u}) : InL V o.toZFSet := ⟨Order.succ o, (ord_mem _ _).mpr (Order.lt_succ o)⟩
theorem inl_lz (a : Ordinal.{u}) : InL V (lz V a) := ⟨_, lz_mem V a⟩
theorem inl_lev {a : Ordinal.{u}} {x : ZFSet.{u}} (h : x ∈ Lev V a) : InL V x := ⟨a, h⟩

theorem inl_pair {x y : ZFSet.{u}} (hx : InL V x) (hy : InL V y) : InL V (ZFSet.pair x y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨a', ha'⟩ := hy
  obtain ⟨b, l, L⟩ := exists_lt_lim (max a a')
  exact ⟨b, pair_lim L (lev_mono ((le_max_left _ _).trans l.le) ha) (lev_mono ((le_max_right _ _).trans l.le) ha')⟩

/-- **Definable over all levels at limits from some a on.** -/
def Ev (V : Set ZFSet.{u}) (n : ℕ) (Q : (Fin n → ZFSet.{u}) → Prop) : Prop :=
  ∃ a, ∀ b, a < b → Order.IsSuccLimit b → Dl V (Lev V b) n fun v => Q fun i => (v i).1

/-- The same for a function. -/
def Tm (V : Set ZFSet.{u}) (n : ℕ) (t : (Fin n → ZFSet.{u}) → ZFSet.{u}) : Prop :=
  ∃ a, ∀ b, a < b → Order.IsSuccLimit b → (∀ v : Fin n → Lev V b, t (fun i => (v i).1) ∈ Lev V b) ∧ Dl V (Lev V b) (n+1) fun v => (v (Fin.last n)).1 = t fun i => (v i.castSucc).1

section Calc
variable {n : ℕ} {Q R : (Fin n → ZFSet.{u}) → Prop} {t s : (Fin n → ZFSet.{u}) → ZFSet.{u}}

theorem Ev.congr (h : Ev V n Q) (e : ∀ v, R v ↔ Q v) : Ev V n R := (funext fun v => propext (e v) : R = Q) ▸ h

theorem Ev.imp (h : Ev V n Q) (k : Ev V n R) : Ev V n fun v => Q v → R v := by
  obtain ⟨a, h⟩ := h; obtain ⟨a', k⟩ := k
  exact ⟨max a a', fun b l L => (h b ((le_max_left _ _).trans_lt l) L).imp (k b ((le_max_right _ _).trans_lt l) L)⟩
theorem Ev.not (h : Ev V n Q) : Ev V n fun v => ¬ Q v := h.imp ⟨0, fun _ _ _ => Df.false⟩
theorem Ev.and (h : Ev V n Q) (k : Ev V n R) : Ev V n fun v => Q v ∧ R v := (h.imp k.not).not.congr fun _ => by tauto
theorem Ev.or (h : Ev V n Q) (k : Ev V n R) : Ev V n fun v => Q v ∨ R v := (h.not.imp k).congr fun _ => by tauto
theorem Ev.iff (h : Ev V n Q) (k : Ev V n R) : Ev V n fun v => (Q v ↔ R v) := ((h.imp k).and (k.imp h)).congr fun _ => by tauto

theorem Tm.var (i : Fin n) : Tm V n fun v => v i := ⟨0, fun _ _ _ => ⟨fun v => (v i).2, Dl.eq _ _⟩⟩

theorem Tm.const {c : ZFSet.{u}} (h : InL V c) : Tm V n fun _ => c := by
  obtain ⟨a, h⟩ := h
  exact ⟨a, fun b l _ => ⟨fun _ => lev_mono l.le h, Dl.eqc (lev_mono l.le h) _⟩⟩

/-- A definable relation of the values. -/
theorem Ev.sub {k : ℕ} {P : (Fin k → ZFSet.{u}) → Prop} (h : Ev V k P) {t : Fin k → (Fin n → ZFSet.{u}) → ZFSet.{u}} (ht : ∀ i, Tm V n (t i)) : Ev V n fun v => P fun i => t i v := by
  choose a ha using ht
  obtain ⟨a', h⟩ := h
  refine ⟨max a' (Finset.univ.sup a), fun b l L => ?_⟩
  have l1 := (le_max_left _ _).trans_lt l
  have l2 (i) : a i < b := (Finset.le_sup (Finset.mem_univ i)).trans_lt ((le_max_right _ _).trans_lt l)
  have h1 : Dl V (Lev V b) (n+k) fun w => (∀ i : Fin k, (w (Fin.natAdd n i)).1 = t i fun j => (w (Fin.castAdd k j)).1) ∧ P fun i => (w (Fin.natAdd n i)).1 := by
    refine (Df.allFin fun i => ?_).and ((h b l1 L).rename (Fin.natAdd n))
    refine (((ha i b (l2 i) L).2).rename (Fin.snoc (Fin.castAdd k) (Fin.natAdd n i) : Fin (n+1) → Fin (n+k))).congr fun w => ?_
    simp only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]
  refine (Df.exN h1).congr fun v => ?_
  simp only [Fin.append_right, Fin.append_left]
  constructor
  · exact fun p => ⟨fun i => ⟨_, (ha i b (l2 i) L).1 v⟩, fun i => rfl, p⟩
  · rintro ⟨x, e, p⟩
    exact (funext e : (fun i => (x i).1) = fun i => t i fun j => (v j).1) ▸ p

theorem Ev.sub1 {P : ZFSet.{u} → Prop} (h : Ev V 1 fun v => P (v 0)) (ht : Tm V n t) : Ev V n fun v => P (t v) := h.sub (t := fun _ => t) fun _ => ht
theorem Ev.sub2 {P : ZFSet.{u} → ZFSet.{u} → Prop} (h : Ev V 2 fun v => P (v 0) (v 1)) (ht : Tm V n t) (hs : Tm V n s) : Ev V n fun v => P (t v) (s v) :=
  h.sub (t := ![t, s]) (Fin.forall_fin_two.mpr ⟨ht, hs⟩)
theorem Ev.sub3 {P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} {r : (Fin n → ZFSet.{u}) → ZFSet.{u}} (h : Ev V 3 fun v => P (v 0) (v 1) (v 2)) (ht : Tm V n t) (hs : Tm V n s) (hr : Tm V n r) :
    Ev V n fun v => P (t v) (s v) (r v) := h.sub (t := ![t, s, r]) (Fin.forall_fin_succ.mpr ⟨ht, Fin.forall_fin_two.mpr ⟨hs, hr⟩⟩)

theorem Ev.mem (ht : Tm V n t) (hs : Tm V n s) : Ev V n fun v => t v ∈ s v := Ev.sub2 (P := fun x y => x ∈ y) ⟨0, fun _ _ _ => Dl.mem 0 1⟩ ht hs
theorem Ev.eq (ht : Tm V n t) (hs : Tm V n s) : Ev V n fun v => t v = s v := Ev.sub2 (P := fun x y => x = y) ⟨0, fun _ _ _ => Dl.eq 0 1⟩ ht hs
theorem Ev.big (ht : Tm V n t) : Ev V n fun v => t v ∈ V := Ev.sub1 (P := fun x => x ∈ V) ⟨0, fun _ _ _ => Dl.big 0⟩ ht

theorem Tm.pair (ht : Tm V n t) (hs : Tm V n s) : Tm V n fun v => ZFSet.pair (t v) (s v) := by
  have h : Ev V (n+1) fun v => v (Fin.last n) = ZFSet.pair (t fun i => v i.castSucc) (s fun i => v i.castSucc) := by
    have up {t : (Fin n → ZFSet.{u}) → ZFSet.{u}} (ht : Tm V n t) : Tm V (n+1) fun v => t fun i => v i.castSucc := by
      obtain ⟨a, h⟩ := ht
      refine ⟨a, fun b l L => ⟨fun v => (h _ l L).1 fun i => v i.castSucc, ?_⟩⟩
      refine (((h b l L).2).rename (Fin.snoc (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+1+1))).congr fun w => ?_
      simp only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]
    exact Ev.sub3 (P := fun x y z => x = ZFSet.pair y z) ⟨0, fun _ _ _ => Dl.pair (lev_transitive _) 0 1 2⟩ (Tm.var _) (up ht) (up hs)
  obtain ⟨a1, h1⟩ := ht
  obtain ⟨a2, h2⟩ := hs
  obtain ⟨a3, h3⟩ := h
  refine ⟨max a3 (max a1 a2), fun b l L => ⟨fun v => ?_, h3 b ((le_max_left _ _).trans_lt l) L⟩⟩
  exact pair_lim L ((h1 b (((le_max_left _ _).trans (le_max_right _ _)).trans_lt l) L).1 v) ((h2 b (((le_max_right _ _).trans (le_max_right _ _)).trans_lt l) L).1 v)

/-- **Quantifiers bounded by a value.** -/
theorem Ev.bex {Q : (Fin n → ZFSet.{u}) → ZFSet.{u} → Prop} (ht : Tm V n t) (h : Ev V (n+1) fun v => Q (Fin.init v) (v (Fin.last n))) : Ev V n fun v => ∃ x ∈ t v, Q v x := by
  have h2 : Ev V (n+1) fun v => v (Fin.last n) ∈ t (Fin.init v) := by
    obtain ⟨a, k⟩ := ht
    refine ⟨a, fun b l L => ?_⟩
    refine (Df.ex (Q := fun (v : Fin (n+1) → Lev V b) (y : Lev V b) => (v (Fin.last n)).1 ∈ y.1 ∧ y.1 = t fun i => (v i.castSucc).1) ((Dl.mem (Fin.last n).castSucc (Fin.last (n+1))).and
      ((((k b l L).2).rename (Fin.snoc (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+1+1))).congr fun w => ?_))).congr fun v => ?_
    · simp only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]; exact Iff.rfl
    · exact ⟨fun m => ⟨⟨_, (k b l L).1 fun i => v i.castSucc⟩, m, rfl⟩, fun ⟨y, m, e⟩ => (e ▸ m :)⟩
  obtain ⟨a0, h0⟩ := ht
  obtain ⟨a, h⟩ := h2.and h
  refine ⟨max a a0, fun b l L => ?_⟩
  refine (Df.ex (Q := fun (v : Fin n → Lev V b) (x : Lev V b) => x.1 ∈ t (fun i => (v i).1) ∧ Q (fun i => (v i).1) x.1) (h b ((le_max_left _ _).trans_lt l) L)).congr fun v => ?_
  constructor
  · rintro ⟨x, m, q⟩
    exact ⟨⟨x, lev_transitive b _ ((h0 b ((le_max_right _ _).trans_lt l) L).1 v) _ m⟩, m, q⟩
  · rintro ⟨x, m, q⟩; exact ⟨x.1, m, q⟩

theorem Ev.ball {Q : (Fin n → ZFSet.{u}) → ZFSet.{u} → Prop} (ht : Tm V n t) (h : Ev V (n+1) fun v => Q (Fin.init v) (v (Fin.last n))) : Ev V n fun v => ∀ x ∈ t v, Q v x :=
  (Ev.bex (Q := fun v x => ¬ Q v x) ht h.not).not.congr fun v => by push Not; rfl

/-- **A definable part of a set of L[V] is in L[V].** -/
theorem Ev.sep {P : ZFSet.{u} → Prop} (h : Ev V 1 fun v => P (v 0)) {c : ZFSet.{u}} (hc : InL V c) : ∃ y, InL V y ∧ ∀ x, x ∈ y ↔ x ∈ c ∧ P x := by
  obtain ⟨a, h⟩ := (Ev.mem (Tm.var 0) (Tm.const hc)).and h
  obtain ⟨a', hc⟩ := hc
  obtain ⟨b, l, L⟩ := exists_lt_lim (max a a')
  obtain ⟨y, hy, e⟩ := Dl.cut (V := V) (a := b) (Q := fun x => x ∈ c ∧ P x) (h b ((le_max_left _ _).trans_lt l) L)
  exact ⟨y, ⟨_, hy⟩, fun x => (e x).trans ⟨fun k => k.2, fun k => ⟨lev_transitive b _ (lev_mono ((le_max_right _ _).trans l.le) hc) _ k.1, k⟩⟩⟩

/-- The pairs for a definable relation. -/
theorem Ev.graph {P : ZFSet.{u} → ZFSet.{u} → Prop} (h : Ev V 2 fun v => P (v 0) (v 1)) {c d : ZFSet.{u}} (hc : InL V c) (hd : InL V d) : ∃ y, InL V y ∧ (∀ x z, ZFSet.pair x z ∈ y ↔ x ∈ c ∧ z ∈ d ∧ P x z) ∧
    ∀ w ∈ y, ∃ x ∈ c, ∃ z ∈ d, w = ZFSet.pair x z := by
  have h1 : Ev V 1 fun v => ∃ x ∈ c, ∃ z ∈ d, v 0 = ZFSet.pair x z ∧ P x z :=
    Ev.bex (Q := fun v x => ∃ z ∈ d, v 0 = ZFSet.pair x z ∧ P x z) (Tm.const hc) (Ev.bex (Q := fun v z => v 0 = ZFSet.pair (v 1) z ∧ P (v 1) z) (Tm.const hd)
      ((Ev.eq (Tm.var 0) (Tm.pair (Tm.var 1) (Tm.var 2))).and (h.sub2 (Tm.var 1) (Tm.var 2))))
  obtain ⟨a, ha⟩ := hc
  obtain ⟨a', ha'⟩ := hd
  obtain ⟨b, l, L⟩ := exists_lt_lim (max a a')
  obtain ⟨y, hy, e⟩ := Ev.sep (P := fun w => ∃ x ∈ c, ∃ z ∈ d, w = ZFSet.pair x z ∧ P x z) h1 (inl_lz (V := V) b)
  refine ⟨y, hy, fun x z => ?_, fun w hw => ?_⟩
  · rw [e, mem_lz]
    constructor
    · rintro ⟨-, x', hx, z', hz, e, p⟩
      obtain ⟨rfl, rfl⟩ := pair_iff.mp e
      exact ⟨hx, hz, p⟩
    · rintro ⟨hx, hz, p⟩
      exact ⟨pair_lim L (lev_transitive b _ (lev_mono ((le_max_left _ _).trans l.le) ha) _ hx) (lev_transitive b _ (lev_mono ((le_max_right _ _).trans l.le) ha') _ hz), x, hx, z, hz, rfl, p⟩
  · obtain ⟨-, x, hx, z, hz, e, -⟩ := (e w).mp hw; exact ⟨x, hx, z, hz, e⟩

end Calc

/-- One step of `evt`. -/
macro "ev1" : tactic => `(tactic| first
  | assumption
  | exact Tm.var _
  | refine Tm.pair ?_ ?_
  | refine Tm.const ?_
  | exact inl_ord _
  | exact inl_lz _
  | with_reducible refine Ev.and ?_ ?_
  | with_reducible refine Ev.or ?_ ?_
  | with_reducible refine Ev.not ?_
  | with_reducible refine Ev.iff ?_ ?_
  | with_reducible refine Ev.big ?_
  | with_reducible refine Ev.mem ?_ ?_
  | with_reducible refine Ev.eq ?_ ?_
  | with_reducible refine Ev.bex (Q := fun _ _ => _) ?_ ?_
  | with_reducible refine Ev.ball (Q := fun _ _ => _) ?_ ?_
  | with_reducible refine Ev.imp ?_ ?_)

/-- `Ev` for a relation that is written with the logical operations, bounded quantifiers and pairs. -/
macro "evt" : tactic => `(tactic| repeat' ev1)

/-- The same, with one known relation of two or three places. -/
macro "evw " h:term : tactic => `(tactic| repeat' first
  | with_reducible refine Ev.sub2 $h ?_ ?_
  | with_reducible refine Ev.sub3 $h ?_ ?_ ?_
  | ev1)

end Gap
end LogicUnity.CrossRepo.MainCoitPart
