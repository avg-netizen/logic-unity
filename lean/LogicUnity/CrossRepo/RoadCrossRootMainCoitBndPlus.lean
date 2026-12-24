import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndHull

/-!
# The first ordinal that is not an image of κ in L[V]

V is a family of subsets of κ, κ ∈ V, κ is closed (an uncountable cardinal, for example). `OntoV V κ S`: a function in some L_E[V] maps κ onto S. `plus V κ`: the least e such that κ is not mapped onto e in this way; this is κ⁺ of L[V].
It is at most κ⁺ (`plus_le`).

`onto_low`: κ is mapped onto L_κ[V]. `onto_col`: the same for a level in which each element is definable from one x and one element of L_κ[V]. `exists_onto`: **for every x in L[V] and e < `plus V κ` there is a level L_d[V], e < d < `plus V κ`,
onto which κ is mapped, and x ∈ L_d[V] if x ⊆ L_κ[V].** So all subsets of L_κ[V] in L[V] are in L_μ[V], μ = `plus V κ` (`small_plus`).

`normal_plus`: **if V is normal on κ at some length δ ≥ `plus V κ`, then at all lengths.** `exists_list`: for S ∩ V, κ mapped onto S, there is a list in L[V] with κ rows, all of them in V.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz gc nu ev vt Pg pair_iff)
open Dis Mix

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Bnd

/-- κ is mapped onto S by a function in L[V]. -/
def OntoV (V : Set ZFSet.{u}) (κ : Ordinal.{u}) (S : Set ZFSet.{u}) : Prop := ∃ E, ∃ f ∈ Lev V E, (∀ a y y', ZFSet.pair a y ∈ f → ZFSet.pair a y' ∈ f → y = y') ∧ ∀ y ∈ S, ∃ a < κ, ZFSet.pair a.toZFSet y ∈ f

/-- The ordinals below e. -/
def Od (e : Ordinal.{u}) : Set ZFSet.{u} := {z | ∃ a < e, z = a.toZFSet}

/-- **κ⁺ of L[V]**: the least e that is not an image of κ in L[V]. -/
noncomputable def plus (V : Set ZFSet.{u}) (κ : Ordinal.{u}) : Ordinal.{u} := sInf {e | ¬ OntoV V κ (Od e)}

variable {V : Set ZFSet.{u}} {κ : Ordinal.{u}}

theorem OntoV.mono {S S' : Set ZFSet.{u}} (h : S ⊆ S') : OntoV V κ S' → OntoV V κ S := fun ⟨E, f, hf, h1, h2⟩ => ⟨E, f, hf, h1, fun y hy => h2 y (h hy)⟩

theorem od_mono {e e' : Ordinal.{u}} (h : e ≤ e') : Od.{u} e ⊆ Od e' := fun _ ⟨a, ha, k⟩ => ⟨a, ha.trans_le h, k⟩

theorem od_lev (V : Set ZFSet.{u}) (e : Ordinal.{u}) : Od e ⊆ Lev V e := by rintro _ ⟨a, ha, rfl⟩; exact (ord_mem _ _).mpr ha

theorem not_onto : ¬ OntoV V κ (Od (Order.succ κ.card).ord) := by
  rintro ⟨E, f, -, h1, h2⟩
  choose g hg k using fun a : Iio (Order.succ κ.card).ord => h2 _ ⟨a.1, a.2, rfl⟩
  have := Cardinal.mk_le_of_injective (f := fun a => (⟨g a, hg a⟩ : Iio κ)) fun a b e => Subtype.ext (Ordinal.toZFSet_injective (h1 _ _ _ (k a) (by
    have e : g a = g b := congrArg (fun x : Iio κ => x.1) e
    rw [e]; exact k b)))
  rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.lift_le, card_ord] at this
  exact absurd this (not_le.mpr (Order.lt_succ _))

/-- **It is at most κ⁺.** -/
theorem plus_le : plus V κ ≤ (Order.succ κ.card).ord := csInf_le' not_onto

theorem onto_iff {e : Ordinal.{u}} : OntoV V κ (Od e) ↔ e < plus V κ := by
  constructor
  · exact fun h => not_le.mp fun l => csInf_mem (s := {e | ¬ OntoV V κ (Od e)}) ⟨_, not_onto⟩ (h.mono (od_mono l))
  · intro h; by_contra no; exact not_lt.mpr (csInf_le' (s := {e | ¬ OntoV V κ (Od e)}) no) h

/-! ### κ is mapped onto L_κ[V] -/

/-- `exists_ready` for a given closed D. -/
theorem ready_at {N : Set (Set Ordinal.{u})} {E D : Ordinal.{u}} (hE : Ample E) (hc : Closed D) (h2 : D < E) : ∃ eo d, D < d ∧ d < E ∧ LimC d ∧ Ready N d D eo := by
  obtain ⟨s, R⟩ := hE D h2
  obtain ⟨eo, he, hEo⟩ := exists_eo (N := N) hc
  have L := all_levels hc he hEo
  have top := R.lim (D*D) le_rfl
  have num (x) (hx : x < D) : ∃ z < s (D*D), T N z = Upto D (step N D eo) x := by
    obtain ⟨z, hz, e⟩ := truth_num (N := N) hc he R hx
    refine ⟨z, hz.trans_le ?_, e⟩
    rcases (rk_bd hc hx 1).lt_or_eq with l | l
    · rw [Nat.cast_one] at l; exact (R.mono _ _ l le_rfl).le
    · rw [Nat.cast_one] at l; rw [l]
  have cd {x z : Ordinal.{u}} (hz : z < s (D*D)) : Cd N (s (D*D)) D eo x z ↔ T N z = Upto D (step N D eo) x :=
    ap_iff hz fun y hy _ => num y hy
  refine ⟨eo, s (D*D), R.lo _ le_rfl, R.hi _ le_rfl, top, ⟨hc, he⟩, fun x hx => ?_, fun b hb => ?_⟩
  · obtain ⟨z, hz, e⟩ := num x hx
    exact ⟨z, hz, (cd hz).mpr e⟩
  · obtain ⟨z, hz, e⟩ := num (pr (b+1) 0) (hc.pr (by simpa using hc.nat hb 1) hc.zero)
    refine ⟨z, hz, (cd hz).mpr e, fun a ha hab => ?_⟩
    rw [e, isO_iff hc (L b hb) ⟨a, ha, hab⟩, tru_eo hc he hb]
    exact hEo b (L b hb) fun _ => ⟨a, ha, hab⟩

/-- An ample ordinal above two given ones. -/
theorem ample_above (a b : Ordinal.{u}) : ∃ c, Ample c ∧ a < c ∧ b < c := by
  let ν := Order.succ (max (max a.card b.card) ℵ₀)
  have ν0 : ℵ₀ < ν := (le_max_right _ _).trans_lt (Order.lt_succ _)
  exact ⟨ν.ord, ample_card ν0, lt_ord.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)), lt_ord.mpr (((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _))⟩

/-- **κ is mapped onto L_κ[V]** in L[V], for closed κ. -/
theorem onto_low (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hc : Closed κ) : OntoV V κ (Lev V κ) := by
  obtain ⟨E, hE, κE, -⟩ := ample_above κ κ
  obtain ⟨eo, d, h1, h2, h3, rd⟩ := ready_at (N := low κ V) hE hc κE
  obtain ⟨g, hg, kg⟩ := nam_graph hE h3 h2 h1 rd
  rw [lev_low hV] at hg
  refine ⟨E, g, hg, fun a y y' h h' => ?_, fun y hy => ?_⟩
  · obtain ⟨b, -, e⟩ := (kg _).mp h
    obtain ⟨b', -, e'⟩ := (kg _).mp h'
    obtain ⟨p1, p2⟩ := ZFSet.pair_injective e
    obtain ⟨p1', p2'⟩ := ZFSet.pair_injective e'
    obtain rfl := Ordinal.toZFSet_injective (p1.symm.trans p1')
    exact p2.trans p2'.symm
  · obtain ⟨a, ha, e⟩ := rd.onto (y := y) (by rw [lev_low hV]; exact hy)
    exact ⟨a, ha, (kg _).mpr ⟨a, ha, by rw [e]⟩⟩

/-! ### κ is mapped onto a level with names -/

/-- (a, y): the parameters g, T, M, b and then w = (a, y). y is the only element of M such that (c, ((b, q), y)) ∈ T, where g(a) = (c, q). -/
def FnQ : LvR.{u} 5 := fun V δ x => ∃ t : Fin 6 → Lev V δ, (x 4).1 = ZFSet.pair (t 0).1 (t 1).1 ∧ ZFSet.pair (t 0).1 (t 2).1 ∈ (x 0).1 ∧ (t 2).1 = ZFSet.pair (t 3).1 (t 4).1 ∧ (t 5).1 = ZFSet.pair (x 3).1 (t 4).1 ∧ (t 1).1 ∈ (x 2).1 ∧
  ∀ y' : Lev V δ, y'.1 ∈ (x 2).1 → ((∃ v : Lev V δ, v.1 = ZFSet.pair (t 5).1 y'.1 ∧ ZFSet.pair (t 3).1 v.1 ∈ (x 1).1) ↔ y'.1 = (t 1).1)

theorem uf_fnQ : UF.{u} 5 FnQ := by
  refine (UF.exN (n := 5) 6 (Q := fun V δ x => (x 4).1 = ZFSet.pair (x 5).1 (x 6).1 ∧ ZFSet.pair (x 5).1 (x 7).1 ∈ (x 0).1 ∧ (x 7).1 = ZFSet.pair (x 8).1 (x 9).1 ∧ (x 10).1 = ZFSet.pair (x 3).1 (x 9).1 ∧ (x 6).1 ∈ (x 2).1 ∧
    ∀ y' : Lev V δ, y'.1 ∈ (x 2).1 → ((∃ v : Lev V δ, v.1 = ZFSet.pair (x 10).1 y'.1 ∧ ZFSet.pair (x 8).1 v.1 ∈ (x 1).1) ↔ y'.1 = (x 6).1)) ?_).congr fun V δ _ x => Iff.rfl
  refine (UF.pair 4 5 6).and ((UF.at 0 5 7).and ((UF.pair 7 8 9).and ((UF.pair 10 3 9).and ((UF.mem 6 2).and ?_))))
  refine UF.all (n := 11) (Q := fun V δ x (y' : Lev V δ) => y'.1 ∈ (x 2).1 → ((∃ v : Lev V δ, v.1 = ZFSet.pair (x 10).1 y'.1 ∧ ZFSet.pair (x 8).1 v.1 ∈ (x 1).1) ↔ y'.1 = (x 6).1)) ((UF.mem 11 2).imp (UF.iff ?_ (UF.eq 11 6)))
  exact UF.ex (n := 12) (Q := fun V δ x (v : Lev V δ) => v.1 = ZFSet.pair (x 10).1 (x 11).1 ∧ ZFSet.pair (x 8).1 v.1 ∈ (x 1).1) ((UF.pair 12 10 11).and (UF.at 1 8 12))

/-- **κ is mapped onto a level in which every element is definable from x' and one element of L_κ[V].** -/
theorem onto_col (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hc : Closed κ) {d : Ordinal.{u}} (Ld : Order.IsSuccLimit d) (κd : κ < d) (x' : Lev V d) (names : ∀ y ∈ Lev V d, ∃ q : Lev V d, q.1 ∈ Lev V κ ∧ y ∈ dfS ![x', q]) :
    OntoV V κ (Lev V d) := by
  obtain ⟨E, g, hg, g1, g2⟩ := onto_low hV hc
  obtain ⟨C, hC, T, hT, full⟩ := Tru.truth_mem (V := V) Ld
  have mT := ((Tru.full_iff (goo_lz Ld)).mp full).2
  obtain ⟨B, LB, l1, l2⟩ := exists_above E (Order.succ (Order.succ d))
  have dB : d ≤ B := ((Order.le_succ d).trans (Order.le_succ _)).trans l2.le
  have m0 : (∅ : ZFSet.{u}) ∈ Lev V d := by simpa using (ord_mem (V := V) d 0).mpr Ld.bot_lt
  have mb : ZFSet.pair ∅ x'.1 ∈ Lev V d := pair_lim Ld m0 x'.2
  have Lκ : Order.IsSuccLimit κ := hc.limit
  obtain ⟨φ, hφ⟩ := uf_fnQ.{u}
  let P : Fin 4 → Lev V B := ![⟨g, lev_mono l1.le hg⟩, ⟨T, lev_mono l2.le hT⟩, ⟨lz V d, lev_mono ((Order.le_succ _).trans l2.le) (lz_mem V d)⟩, ⟨_, lev_mono dB mb⟩]
  obtain ⟨f, hf, ef⟩ := lev_cut (V := V) (a := B) φ P
  have t := lev_transitive (V := V) B
  -- what the formula says for g(a) = (gc p, q)
  have sat (p : Pg) {q y' : ZFSet.{u}} (hq : q ∈ Lev V d) (hy' : y' ∈ Lev V d) : (∃ v : Lev V B, v.1 = ZFSet.pair (ZFSet.pair (ZFSet.pair ∅ x'.1) q) y' ∧ ZFSet.pair (gc p) v.1 ∈ T) ↔ ev V (lz V d) p (vt ![x'.1, q, y']) := by
    have m : ZFSet.pair (ZFSet.pair (ZFSet.pair ∅ x'.1) q) y' ∈ Lev V d := pair_lim Ld (pair_lim Ld mb hq) hy'
    constructor
    · rintro ⟨v, e, k⟩
      obtain ⟨p', y, -, e', k'⟩ := (mT _).mp k
      obtain ⟨e1, e2⟩ := pair_iff.mp e'
      obtain rfl := Tru.gc_inj e1
      rw [← e2, e] at k'; exact k'
    · intro k
      exact ⟨⟨_, lev_mono dB m⟩, rfl, (mT _).mpr ⟨p, _, (mem_lz V d).mpr m, rfl, k⟩⟩
  refine ⟨_, f, hf, fun a y y' h h' => ?_, fun y hy => ?_⟩
  · obtain ⟨m, h⟩ := (ef _).mp h
    obtain ⟨m', h'⟩ := (ef _).mp h'
    obtain ⟨s, a1, a2, a3, a4, a5, a6⟩ := (hφ V B LB _).mpr h
    obtain ⟨s', b1, b2, b3, b4, b5, b6⟩ := (hφ V B LB _).mpr h'
    have a1 : ZFSet.pair a y = ZFSet.pair (s 0).1 (s 1).1 := a1
    have b1 : ZFSet.pair a y' = ZFSet.pair (s' 0).1 (s' 1).1 := b1
    obtain ⟨c1, c2⟩ := pair_iff.mp a1
    obtain ⟨d1, d2⟩ := pair_iff.mp b1
    have e0 : (s 0).1 = (s' 0).1 := c1.symm.trans d1
    have e2 : (s 2).1 = (s' 2).1 := g1 _ _ _ a2 (e0 ▸ b2)
    obtain ⟨e3, e4⟩ := pair_iff.mp ((a3.symm.trans e2).trans b3)
    have e5 : (s 5).1 = (s' 5).1 := a4.trans ((congrArg (ZFSet.pair (ZFSet.pair ∅ x'.1)) e4).trans b4.symm)
    have k := (a6 (s 1) a5).mpr rfl
    rw [e3, e5] at k
    rw [c2, d2]; exact (b6 (s 1) a5).mp k
  · obtain ⟨q, hq, hy', χ, hχ⟩ := names y hy
    obtain ⟨p, hp⟩ := Tru.exists_pg _ χ
    have cκ : gc p ∈ Lev V κ := (mem_lz V κ).mp (Tru.gc_mem (goo_lz (V := V) Lκ) p)
    obtain ⟨a, ha, k⟩ := g2 _ (pair_lim Lκ cκ hq)
    have up {z : ZFSet.{u}} (h : z ∈ Lev V d) : z ∈ Lev V B := lev_mono dB h
    have ma : a.toZFSet ∈ Lev V B := (ord_mem _ _).mpr ((ha.trans κd).trans_le dB)
    have mu : ZFSet.pair (ZFSet.pair ∅ x'.1) q.1 ∈ Lev V d := pair_lim Ld mb q.2
    refine ⟨a, ha, (ef _).mpr ⟨pair_lim LB ma (up hy), (hφ V B LB _).mp ⟨![⟨_, ma⟩, ⟨y, up hy⟩, ⟨_, up (lev_mono κd.le (pair_lim Lκ cκ hq))⟩, ⟨_, up (lev_mono κd.le cκ)⟩, ⟨_, up q.2⟩, ⟨_, up mu⟩], rfl, k, rfl, rfl, (mem_lz V d).mpr hy, fun y1 hy1 => ?_⟩⟩⟩
    have hy1 := (mem_lz V d).mp hy1
    refine (sat p q.2 hy1).trans (Iff.trans ?_ ((hχ ⟨y1, hy1⟩).trans Subtype.ext_iff))
    refine Iff.trans (iff_of_eq (congrArg (ev V (lz V d) p) (congrArg vt (funext fun i => ?_)))) (hp V (Lev V d) (lz V d) (fun z => mem_lz V d) (Fin.snoc ![x', q] ⟨y1, hy1⟩))
    fin_cases i <;> rfl

/-! ### Levels of size κ in L[V] -/

variable (H : Topd V κ) (hc : Closed κ)
include H hc

/-- **For x in L[V] and e < `plus V κ`** there is a level L_d[V], e < d < `plus V κ`, onto which κ is mapped; it contains x if x is a subset of L_κ[V]. -/
theorem exists_onto {E : Ordinal.{u}} {x : ZFSet.{u}} (hx : x ∈ Lev V E) {e : Ordinal.{u}} (he : e < plus V κ) :
    ∃ d, e < d ∧ κ < d ∧ d < plus V κ ∧ Order.IsSuccLimit d ∧ OntoV V κ (Lev V d) ∧ ((∀ z ∈ x, z ∈ Lev V κ) → x ∈ Lev V d) := by
  obtain ⟨E', f, hf, f1, f2⟩ := onto_iff.mpr he
  obtain ⟨δ, hδ, l1, l2⟩ := ample_above (max E E') (max e κ)
  have κδ : κ < δ := (le_max_right _ _).trans_lt l2
  have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
  have Lκ : Order.IsSuccLimit κ := hc.limit
  let x0 : Lev V δ := ⟨x, lev_mono ((le_max_left _ _).trans l1.le) hx⟩
  let f0 : Lev V δ := ⟨f, lev_mono ((le_max_right _ _).trans l1.le) hf⟩
  let e0 : Lev V δ := ⟨e.toZFSet, (ord_mem _ _).mpr ((le_max_left _ _).trans_lt l2)⟩
  let fe : Lev V δ := ⟨ZFSet.pair f e.toZFSet, pair_lim L f0.2 e0.2⟩
  let X : Lev V δ := ⟨ZFSet.pair x (ZFSet.pair f e.toZFSet), pair_lim L x0.2 fe.2⟩
  obtain ⟨d, dδ, κd, Ld, ⟨x', names⟩, low, -, fix⟩ := nx_col hδ κδ H Lκ X
  have m0 : (∅ : ZFSet.{u}) ∈ Lev V κ := by simpa using (ord_mem (V := V) κ 0).mpr Lκ.bot_lt
  let o : Lev V δ := ⟨∅, lev_mono κδ.le m0⟩
  -- the members of the parameter
  have dx (q : Lev V δ) : x ∈ dfS ![X, q] := by
    obtain ⟨φ, h⟩ := UF.ex.{u} (n := 3) (Q := fun V δ v (t : Lev V δ) => (v 0).1 = ZFSet.pair (v 2).1 t.1) (UF.pair 0 2 3)
    refine ⟨x0.2, φ, fun z => (h V δ L _).symm.trans ⟨fun ⟨t, e⟩ => Subtype.ext (ZFSet.pair_injective e).1.symm, ?_⟩⟩
    rintro rfl; exact ⟨fe, rfl⟩
  have dfe (q : Lev V δ) : fe.1 ∈ dfS ![X, q] := by
    obtain ⟨φ, h⟩ := UF.ex.{u} (n := 3) (Q := fun V δ v (t : Lev V δ) => (v 0).1 = ZFSet.pair t.1 (v 2).1) (UF.pair 0 3 2)
    refine ⟨fe.2, φ, fun z => (h V δ L _).symm.trans ⟨fun ⟨t, e⟩ => Subtype.ext (ZFSet.pair_injective e).2.symm, ?_⟩⟩
    rintro rfl; exact ⟨x0, rfl⟩
  have de (q : Lev V δ) : e.toZFSet ∈ dfS ![X, q] := by
    refine dfS_trans L (v := ![fe, q]) (Fin.forall_fin_two.mpr ⟨dfe q, dfS_self _ 1⟩) ?_
    obtain ⟨φ, h⟩ := UF.ex.{u} (n := 3) (Q := fun V δ v (t : Lev V δ) => (v 0).1 = ZFSet.pair t.1 (v 2).1) (UF.pair 0 3 2)
    refine ⟨e0.2, φ, fun z => (h V δ L _).symm.trans ⟨fun ⟨t, e⟩ => Subtype.ext (ZFSet.pair_injective e).2.symm, ?_⟩⟩
    rintro rfl; exact ⟨f0, rfl⟩
  have da (q : Lev V δ) {z : ZFSet.{u}} (hz : z ∈ Lev V δ) (k : ZFSet.pair q.1 z ∈ f) : z ∈ dfS ![X, q] := by
    refine dfS_trans L (v := ![fe, q]) (Fin.forall_fin_two.mpr ⟨dfe q, dfS_self _ 1⟩) ?_
    obtain ⟨φ, h⟩ := UF.ex.{u} (n := 3) (Q := fun V δ v (t : Lev V δ) => ∃ s : Lev V δ, (v 0).1 = ZFSet.pair t.1 s.1 ∧ ZFSet.pair (v 1).1 (v 2).1 ∈ t.1)
      (UF.ex (n := 4) (Q := fun V δ v (s : Lev V δ) => (v 0).1 = ZFSet.pair (v 3).1 s.1 ∧ ZFSet.pair (v 1).1 (v 2).1 ∈ (v 3).1) ((UF.pair 0 3 4).and (UF.at 3 1 2)))
    refine ⟨hz, φ, fun z' => (h V δ L _).symm.trans ⟨fun ⟨t, s, e, k'⟩ => ?_, ?_⟩⟩
    · have ef : f = t.1 := (ZFSet.pair_injective e).1
      exact Subtype.ext (f1 _ _ _ (by rw [ef]; exact k') k)
    · rintro rfl; exact ⟨f0, e0, rfl, k⟩
  have ed : e < d := by
    have s : {z : ZFSet.{u} | ∃ a ≤ e, z = a.toZFSet} ⊆ Nx κ X := by
      rintro _ ⟨a, ha, rfl⟩
      rcases ha.eq_or_lt with rfl | l
      · exact ⟨o, m0, de o⟩
      · obtain ⟨b, hb, k⟩ := f2 _ ⟨a, l, rfl⟩
        have mb : b.toZFSet ∈ Lev V κ := (ord_mem _ _).mpr hb
        exact ⟨⟨_, lev_mono κδ.le mb⟩, mb, da _ (lev_transitive (V := V) δ _ e0.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)) k⟩
    have := fix _ (by
      rintro _ ⟨a, ha, rfl⟩ z hz
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      exact ⟨b, hb.le.trans ha, rfl⟩) s ⟨e, le_rfl, rfl⟩
    exact (ord_mem _ _).mp this
  have on := onto_col H.sub hc Ld κd x' names
  refine ⟨d, ed, κd, onto_iff.mp (on.mono (od_lev V d)), Ld, on, fun sub => ?_⟩
  refine fix (Lev V κ ∪ {x}) ?_ (Set.union_subset low (Set.singleton_subset_iff.mpr ⟨o, m0, dx o⟩)) (.inr rfl)
  rintro y (hy | rfl) z hz
  · exact .inl (lev_transitive κ _ hy _ hz)
  · exact .inl (sub z hz)

theorem plus_pos : 0 < plus V κ := by
  refine onto_iff.mp ((onto_low H.sub hc).mono ?_)
  rintro _ ⟨a, ha, -⟩; exact absurd ha not_lt_zero

/-- **All subsets of L_κ[V] in L[V] are in L_μ[V]**, μ = `plus V κ`. -/
theorem small_plus {E : Ordinal.{u}} {x : ZFSet.{u}} (hx : x ∈ Lev V E) (sub : ∀ z ∈ x, z ∈ Lev V κ) : ∃ d < plus V κ, x ∈ Lev V d := by
  obtain ⟨d, -, -, h, -, -, k⟩ := exists_onto H hc hx (plus_pos H hc)
  exact ⟨d, h, k sub⟩

theorem kap_plus : κ < plus V κ := by
  obtain ⟨d, -, h, h', -⟩ := exists_onto H hc (E := 1) (x := ∅) (by simpa using (ord_mem (V := V) 1 0).mpr one_pos) (plus_pos H hc)
  exact h.trans h'

theorem plus_limit : Order.IsSuccLimit (plus V κ) := ⟨not_isMin_iff.mpr ⟨κ, kap_plus H hc⟩, Order.isSuccPrelimit_iff_succ_lt.mpr fun o ho => by
  obtain ⟨d, h1, -, h2, -⟩ := exists_onto H hc (E := 1) (x := ∅) (by simpa using (ord_mem (V := V) 1 0).mpr one_pos) ho
  exact (Order.succ_le_of_lt h1).trans_lt h2⟩

theorem small_sub {E : Ordinal.{u}} {x : ZFSet.{u}} (hx : x ∈ Lev V E) (sub : x ⊆ κ.toZFSet) : x ∈ Lev V (plus V κ) := by
  obtain ⟨d, h, k⟩ := small_plus H hc hx fun z hz => by
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (sub hz); exact (ord_mem _ _).mpr ha
  exact lev_mono h.le k

omit H in
/-- **Normality at a length δ ≥ `plus V κ` gives normality at all lengths.** -/
theorem normal_plus {δ : Ordinal.{u}} (H : NormalAt V κ δ) (l : plus V κ ≤ δ) (h0 : 0 < δ) (δ' : Ordinal.{u}) : NormalAt V κ δ' := by
  have T := topd_of H h0
  have Lκ : Order.IsSuccLimit κ := hc.limit
  have sm {y : ZFSet.{u}} (hy : y ∈ Lev V δ') (sub : y ⊆ κ.toZFSet) : y ∈ Lev V δ := lev_mono l (small_sub T hc hy sub)
  have od {x : ZFSet.{u}} (h : x ∈ κ.toZFSet) : x ∈ Lev V κ := by obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h; exact (ord_mem _ _).mpr ho
  refine ⟨H.sub, H.empty, fun x hx y hy h1 h2 => H.inter x (sm hx (H.sub x h1)) y (sm hy (H.sub y h2)) h1 h2, fun x hx sub => H.ultra x (sm hx sub) sub, H.tail, fun f hf func k => ?_⟩
  obtain ⟨d, h1, h2⟩ := small_plus T hc hf fun z hz => by
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (func.1 hz)
    exact pair_lim Lκ (od hx) (od hy)
  exact H.normal f (lev_mono (h1.le.trans l) h2) func k

/-! ### A list -/

/-- **A list for S ∩ V**, if κ is mapped onto S in L[V]. All rows are in V. -/
theorem exists_list {S : Set ZFSet.{u}} (h : OntoV V κ S) : ∃ R, (∀ s ∈ R, s.rank < κ) ∧ (∃ E, R ∈ Lev V E) ∧ (∀ a < κ, row R κ a ∈ V) ∧ ∀ y ∈ S, y ∈ V → ∃ a < κ, row R κ a = y := by
  obtain ⟨E, f, hf, f1, f2⟩ := h
  have Lκ : Order.IsSuccLimit κ := hc.limit
  obtain ⟨b, Lb, l1, l2⟩ := exists_above E κ
  have mf := lev_mono l1.le hf
  have mκ : κ.toZFSet ∈ Lev V b := (ord_mem _ _).mpr l2
  have t := lev_transitive (V := V) b
  obtain ⟨φ, hφ⟩ : UF.{u} 3 fun V δ v => ∃ a : Lev V δ, ∃ z : Lev V δ, a.1 ∈ (v 1).1 ∧ z.1 ∈ (v 1).1 ∧ (v 2).1 = ZFSet.pair a.1 z.1 ∧ ∀ y : Lev V δ, ZFSet.pair a.1 y.1 ∈ (v 0).1 → y.1 ∈ V → z.1 ∈ y.1 :=
    UF.ex (n := 3) (Q := fun V δ v (a : Lev V δ) => ∃ z : Lev V δ, a.1 ∈ (v 1).1 ∧ z.1 ∈ (v 1).1 ∧ (v 2).1 = ZFSet.pair a.1 z.1 ∧ ∀ y : Lev V δ, ZFSet.pair a.1 y.1 ∈ (v 0).1 → y.1 ∈ V → z.1 ∈ y.1)
      (UF.ex (n := 4) (Q := fun V δ v (z : Lev V δ) => (v 3).1 ∈ (v 1).1 ∧ z.1 ∈ (v 1).1 ∧ (v 2).1 = ZFSet.pair (v 3).1 z.1 ∧ ∀ y : Lev V δ, ZFSet.pair (v 3).1 y.1 ∈ (v 0).1 → y.1 ∈ V → z.1 ∈ y.1)
        ((UF.mem 3 1).and ((UF.mem 4 1).and ((UF.pair 2 3 4).and (UF.all (n := 5) (Q := fun V δ v (y : Lev V δ) => ZFSet.pair (v 3).1 y.1 ∈ (v 0).1 → y.1 ∈ V → (v 4).1 ∈ y.1) ((UF.at 0 3 5).imp ((UF.big 5).imp (UF.mem 4 5))))))))
  obtain ⟨R, hR, eR⟩ := lev_cut (V := V) (a := b) φ ![⟨f, mf⟩, ⟨_, mκ⟩]
  have key (a : Ordinal.{u}) (ha : a < κ) (z : ZFSet.{u}) : z ∈ row R κ a ↔ z ∈ κ.toZFSet ∧ ∀ y, ZFSet.pair a.toZFSet y ∈ f → y ∈ V → z ∈ y := by
    have ma : a.toZFSet ∈ κ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr ha
    rw [mem_row, eR]
    refine and_congr_right fun hz => ⟨?_, fun k => ?_⟩
    · rintro ⟨m, k⟩ y h1 h2
      obtain ⟨a', z', -, -, e, k⟩ := (hφ V b Lb _).mpr k
      obtain ⟨e1, e2⟩ := pair_iff.mp (show ZFSet.pair a.toZFSet z = ZFSet.pair a'.1 z'.1 from e)
      have := k ⟨y, right_mem t (t _ mf _ h1)⟩ (by rw [← e1]; exact h1) h2
      rw [← e2] at this; exact this
    · exact ⟨pair_lim Lb (t _ mκ _ ma) (t _ mκ _ hz), (hφ V b Lb _).mp ⟨⟨_, t _ mκ _ ma⟩, ⟨_, t _ mκ _ hz⟩, ma, hz, rfl, fun y h1 h2 => k _ h1 h2⟩⟩
  have val {a : Ordinal.{u}} (ha : a < κ) {y : ZFSet.{u}} (h1 : ZFSet.pair a.toZFSet y ∈ f) (h2 : y ∈ V) : row R κ a = y := by
    ext z
    rw [key a ha]
    exact ⟨fun k => k.2 y h1 h2, fun hz => ⟨H.sub _ h2 hz, fun y' h1' _ => f1 _ _ _ h1 h1' ▸ hz⟩⟩
  refine ⟨R, fun s hs => ?_, ⟨_, hR⟩, fun a ha => ?_, fun y hy yV => ?_⟩
  · obtain ⟨m, k⟩ := (eR s).mp hs
    obtain ⟨a, z, h1, h2, e, -⟩ := (hφ V b Lb _).mpr k
    have e : s = ZFSet.pair a.1 z.1 := e
    rw [e]; exact pair_rank Lκ (rank_mem_ord h1) (rank_mem_ord h2)
  · by_cases h : ∃ y, ZFSet.pair a.toZFSet y ∈ f ∧ y ∈ V
    · obtain ⟨y, h1, h2⟩ := h
      rw [val ha h1 h2]; exact h2
    · have : row R κ a = κ.toZFSet := by
        ext z; rw [key a ha]; exact ⟨fun k => k.1, fun k => ⟨k, fun y h1 h2 => absurd ⟨y, h1, h2⟩ h⟩⟩
      rw [this]; exact H.top
  · obtain ⟨a, ha, k⟩ := f2 y hy
    exact ⟨a, ha, val ha k yV⟩

end Bnd
end LogicUnity.CrossRepo.MainCoitPart
