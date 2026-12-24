import LogicUnity.CrossRepo.RoadCrossRootMainCoitMixKap

/-!
# A part of L_δ[V] with κ names, and its collapse

V is a family of subsets of κ with κ ∈ V (`Topd`); nothing else is needed, in particular no measure. δ is ample, κ < δ.

`dfK_elm`: the elements of L_δ[V] that are definable from one x form an elementary part, if κ is one of the parameters or not. `Nx x`: the elements that are definable from x and one
element of L_κ[V]. `nx_elm`: this part is elementary. `nx_col`: **its collapse is a level L_d[V] in which every element is definable from the value of x and one element of L_κ[V]**; the
subsets of L_κ[V] in the part do not move.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert Stg

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Bnd

/-- V is a family of subsets of κ, and κ is one of them. -/
structure Topd (V : Set ZFSet.{u}) (κ : Ordinal.{u}) : Prop where
  sub : ∀ x ∈ V, x ⊆ κ.toZFSet
  top : κ.toZFSet ∈ V

theorem topd_of {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (H : NormalAt V κ δ) (h : 0 < δ) : Topd V κ := ⟨H.sub, kap_big H h⟩

/-! ### Names and definable witnesses, without a measure -/

section Names
variable {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (hδ : Ample δ) (κδ : κ < δ) (H : Topd V κ)
include κδ H

theorem kapQ_iff' {n : ℕ} (k : Fin n) (x : Fin n → Lev V δ) : kapQ k V δ x ↔ (x k).1 = κ.toZFSet := by
  have kM : κ.toZFSet ∈ Lev V δ := (ord_mem _ _).mpr κδ
  constructor
  · rintro ⟨h1, h2⟩
    ext z
    exact ⟨fun hz => H.sub _ h1 hz, fun hz => h2 ⟨_, kM⟩ H.top ⟨z, lev_transitive δ _ kM _ hz⟩ hz⟩
  · intro e
    exact ⟨e ▸ H.top, fun y hy z hz => e ▸ H.sub _ hy hz⟩

include hδ

/-- **Each element is given by four ordinals**, by one formula. -/
theorem exists_nm' : ∃ N : LvR.{u} 5, UF 5 N ∧ 
    (∀ (w : Fin 4 → Lev V δ) y, N V δ (Fin.snoc w y : Fin 5 → Lev V δ) → ∀ i, (w i).1.IsOrdinal) ∧
    (∀ (w : Fin 4 → Lev V δ) y y', N V δ (Fin.snoc w y : Fin 5 → Lev V δ) → N V δ (Fin.snoc w y' : Fin 5 → Lev V δ) → y = y') ∧
    ∀ y : Lev V δ, ∃ w : Fin 4 → Lev V δ, N V δ (Fin.snoc w y : Fin 5 → Lev V δ) := by
  obtain ⟨χ, hχ⟩ := exists_nmF.{u}
  obtain ⟨χ', hχ'⟩ := exists_cls.{u} 5 χ 6 Fin.castSucc (Fin.last 5)
  let N : LvR.{u} 5 := fun V δ x => ∃ k : Lev V δ, kapQ (Fin.last 5) V δ (Fin.snoc x k : Fin 6 → Lev V δ) ∧ ∃ g G : Lev V δ, In' V (Lev V δ) χ' ![x 0, x 1, x 2, g, G, k] ∧ (x 3).1 ∈ (x 1).1 ∧ ZFSet.pair (x 3).1 (x 4).1 ∈ G.1
  refine ⟨N, ?_, ?_⟩
  · refine UF.ex (Q := fun V δ x k => kapQ (Fin.last 5) V δ (Fin.snoc x k : Fin 6 → Lev V δ) ∧ ∃ g G : Lev V δ, In' V (Lev V δ) χ' ![x 0, x 1, x 2, g, G, k] ∧ (x 3).1 ∈ (x 1).1 ∧ ZFSet.pair (x 3).1 (x 4).1 ∈ G.1) (UF.and ?_ ?_)
    · exact (uf_kapQ (Fin.last 5)).congr fun V δ _ x => by rw [Fin.snoc_init_self]
    · refine UF.ex (Q := fun V δ (x : Fin 6 → Lev V δ) g => ∃ G : Lev V δ, In' V (Lev V δ) χ' ![x 0, x 1, x 2, g, G, x 5] ∧ (x 3).1 ∈ (x 1).1 ∧ ZFSet.pair (x 3).1 (x 4).1 ∈ G.1) ?_
      refine UF.ex (Q := fun V δ (x : Fin 7 → Lev V δ) G => In' V (Lev V δ) χ' ![x 0, x 1, x 2, x 6, G, x 5] ∧ (x 3).1 ∈ (x 1).1 ∧ ZFSet.pair (x 3).1 (x 4).1 ∈ G.1) ?_
      refine UF.and ?_ ((UF.mem 3 1).and (UF.at 7 3 4))
      refine ((UF.of χ').rename (![0, 1, 2, 6, 7, 5] : Fin 6 → Fin 8)).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
      fin_cases i <;> rfl
  · have hV := H.sub
    have t := lev_transitive (V := V) δ
    have mean (x : Fin 5 → Lev V δ) : N V δ x ↔ ∃ g G : Lev V δ, (LcX (Lev V δ) (x 0).1 ∧ Nms (low κ V) (x 0).1 (x 1).1 (x 2).1 g.1 G.1) ∧ (x 3).1 ∈ (x 1).1 ∧ ZFSet.pair (x 3).1 (x 4).1 ∈ G.1 := by
      have c1 (T d o g G k : Lev V δ) (hk : k.1 = κ.toZFSet) : In' V (Lev V δ) χ' ![T, d, o, g, G, k] ↔ LcX (Lev V δ) T.1 ∧ Nms (low κ V) T.1 d.1 o.1 g.1 G.1 :=
        (hχ' V κ _ t (lev_cut' V κ δ) ![T, d, o, g, G, k] hk).trans ((hχ (low κ V) _ t _).trans Iff.rfl)
      constructor
      · rintro ⟨k, hk, g, G, h1, h2⟩
        have ek := (kapQ_iff' κδ H _ _).mp hk
        rw [Fin.snoc_last] at ek
        exact ⟨g, G, (c1 _ _ _ _ _ _ ek).mp h1, h2⟩
      · rintro ⟨g, G, h1, h2⟩
        exact ⟨⟨κ.toZFSet, (ord_mem _ _).mpr κδ⟩, (kapQ_iff' κδ H _ _).mpr (by rw [Fin.snoc_last]), g, G, (c1 _ _ _ _ _ _ rfl).mpr h1, h2⟩
    have mean' (w : Fin 4 → Lev V δ) (y) : N V δ (Fin.snoc w y : Fin 5 → Lev V δ) ↔ ∃ g G : Lev V δ, (LcX (Lev V δ) (w 0).1 ∧ Nms (low κ V) (w 0).1 (w 1).1 (w 2).1 g.1 G.1) ∧ (w 3).1 ∈ (w 1).1 ∧ ZFSet.pair (w 3).1 y.1 ∈ G.1 := mean _
    refine ⟨fun w y h => ?_, fun w y y' h h' => ?_, fun y => ?_⟩
    · obtain ⟨g, G, ⟨-, T, D, O, -, -, -, e1, e2, e3, -, -⟩, h3, -⟩ := (mean' w y).mp h
      have od (o : Ordinal.{u}) := ZFSet.isOrdinal_toZFSet o
      refine Fin.forall_fin_succ.mpr ⟨e1 ▸ od T, Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩⟩
      · exact (show (w 1).1 = _ from e2) ▸ od D
      · exact (show (w 2).1 = _ from e3) ▸ od O
      · obtain ⟨a, -, e⟩ := Ordinal.mem_toZFSet_iff.mp (e2 ▸ h3)
        exact (show _ = (w 3).1 from e) ▸ od a
    · obtain ⟨g, G, ⟨-, T, D, O, -, -, -, e1, e2, e3, -, kG⟩, h3, h4⟩ := (mean' w y).mp h
      obtain ⟨g', G', ⟨-, T', D', O', -, -, -, e1', e2', e3', -, kG'⟩, h3', h4'⟩ := (mean' w y').mp h'
      obtain rfl := Ordinal.toZFSet_injective (e2.symm.trans e2')
      obtain rfl := Ordinal.toZFSet_injective (e3.symm.trans e3')
      obtain ⟨a, -, e⟩ := (kG _).mp h4
      obtain ⟨a', -, e'⟩ := (kG' _).mp h4'
      obtain ⟨p1, p2⟩ := ZFSet.pair_injective e
      obtain ⟨p1', p2'⟩ := ZFSet.pair_injective e'
      obtain rfl := Ordinal.toZFSet_injective (p1.symm.trans p1')
      exact Subtype.ext (p2.trans p2'.symm)
    · have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
      obtain ⟨b, hb, yb⟩ := lev_lt L y.2
      obtain ⟨D, O, T, h1, h2, h3, h4, rd⟩ := exists_ready (N := low κ V) hδ hb
      obtain ⟨G, hG, kG⟩ := nam_graph hδ h4 h3 h2 rd
      have hg := graph_mem pairRule (low κ V) T
      rw [h4.1.omega_mul, lev_low hV] at hg
      have hg : graph pairRule (low κ V) T ∈ Lev V δ := lev_mono (by
        have := L.succ_lt (L.succ_lt h3)
        rw [show Order.succ (Order.succ T) = T + 2 by rw [Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] ] at this
        exact this.le) hg
      rw [lev_low hV] at hG
      have hy' : y.1 ∈ Lev (cls (low κ V)) D := by rw [lev_low hV]; exact lev_mono h1.le yb
      obtain ⟨a, ha, e⟩ := rd.onto hy'
      have Dδ := h2.trans h3
      refine ⟨![⟨T.toZFSet, (ord_mem _ _).mpr h3⟩, ⟨D.toZFSet, (ord_mem _ _).mpr Dδ⟩, ⟨O.toZFSet, (ord_mem _ _).mpr (rd.1.2.trans Dδ)⟩, ⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans Dδ)⟩], (mean' _ _).mpr ?_⟩
      exact ⟨⟨_, hg⟩, ⟨G, hG⟩, ⟨lcX_lev hV L h4 h3, T, D, O, h4, h2, rd, rfl, rfl, rfl, rfl, kG⟩, zmem.mpr ha, (kG _).mpr ⟨a, ha, by rw [← e]; rfl⟩⟩

/-- **Definable witnesses.** -/
theorem exists_sk' {n : ℕ} (φ : F (n+1)) : ∃ S : LvR.{u} (n+1), UF (n+1) S ∧ ∀ v : Fin n → Lev V δ, (∃ y, In' V (Lev V δ) φ (Fin.snoc v y : Fin (n+1) → Lev V δ)) →
    ∃ y, In' V (Lev V δ) φ (Fin.snoc v y : Fin (n+1) → Lev V δ) ∧ ∀ z, S V δ (Fin.snoc v z : Fin (n+1) → Lev V δ) ↔ z = y := by
  obtain ⟨N, hN, n1, n2, n3⟩ := exists_nm' hδ κδ H
  -- the condition on ordinals and the uniqueness belong to one level only, so they are added to the formula
  let R0 : LvR.{u} (n+4+1) := fun V δ x => In' V (Lev V δ) φ (Fin.snoc (fun i => x (Fin.castAdd 4 i)↟) (x (Fin.last _)) : Fin (n+1) → Lev V δ) ∧ N V δ (Fin.snoc (fun i => x (Fin.natAdd n i)↟) (x (Fin.last _)) : Fin 5 → Lev V δ)
  have hR : UF (n+4+1) R0 := by
    refine UF.and ?_ ?_
    · refine ((UF.of φ).rename (Fin.snoc (fun i => (Fin.castAdd 4 i)↟) (Fin.last _) : Fin (n+1) → Fin (n+4+1))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    · refine (hN.rename (Fin.snoc (fun i => (Fin.natAdd n i)↟) (Fin.last _) : Fin 5 → Fin (n+4+1))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, Fin.snoc_last]
      · simp only [Function.comp_apply, Fin.snoc_castSucc]
  have mR (w : Fin (n+4) → Lev V δ) (y) : R0 V δ (Fin.snoc w y : Fin (n+4+1) → Lev V δ) ↔ In' V (Lev V δ) φ (Fin.snoc (fun i => w (Fin.castAdd 4 i)) y : Fin (n+1) → Lev V δ) ∧ N V δ (Fin.snoc (fun i => w (Fin.natAdd n i)) y : Fin 5 → Lev V δ) := by
    simp only [R0, Fin.snoc_last, Fin.snoc_castSucc]
  obtain ⟨S, hS, kS⟩ := exists_unif 4 R0 hR
  refine ⟨S, hS, fun v ⟨y, hy⟩ => ?_⟩
  obtain ⟨w, hw⟩ := n3 y
  obtain ⟨t, y', h1, h2⟩ := kS V δ (fun w y h i => n1 _ y ((mR w y).mp h).2 i) (fun w y y' h h' => n2 _ y y' ((mR w y).mp h).2 ((mR w y').mp h').2) v
    ⟨w, y, (mR _ _).mpr ⟨by simpa only [Fin.append_left] using hy, by simpa only [Fin.append_right] using hw⟩⟩
  have := ((mR _ _).mp h1).1
  simp only [Fin.append_left] at this
  exact ⟨y', this, h2⟩

end Names

/-! ### Definable elements -/

section Dfs
variable {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}}

/-- An element that is definable from definable elements is definable. -/
theorem dfS_trans (L : Order.IsSuccLimit δ) {m n : ℕ} {p : Fin m → Lev V δ} {v : Fin n → Lev V δ} (hv : ∀ i, (v i).1 ∈ dfS p) : dfS v ⊆ dfS p := by
  rintro y ⟨hy, φ, h2⟩
  choose hv' ψ hψ using hv
  have U : UF.{u} (m+1) fun V δ x => ∃ w : Fin n → Lev V δ, (∀ i, In' V (Lev V δ) (ψ i) (Fin.snoc (Fin.init x) (w i) : Fin (m+1) → Lev V δ)) ∧ In' V (Lev V δ) φ (Fin.snoc w (x (Fin.last m)) : Fin (n+1) → Lev V δ) := by
    refine (UF.exN (n := m+1) n (Q := fun V δ x => (∀ i, In' V (Lev V δ) (ψ i) (Fin.snoc (fun j => x (Fin.castAdd n j↟)) (x (Fin.natAdd (m+1) i)) : Fin (m+1) → Lev V δ)) ∧
      In' V (Lev V δ) φ (Fin.snoc (fun i => x (Fin.natAdd (m+1) i)) (x (Fin.castAdd n (Fin.last m))) : Fin (n+1) → Lev V δ)) (UF.and (UF.fin fun i => ?_) ?_)).congr fun V δ _ x => ?_
    · refine ((UF.of (ψ i)).rename (Fin.snoc (fun j => Fin.castAdd n j↟) (Fin.natAdd (m+1) i) : Fin (m+1) → Fin (m+1+n))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    · refine ((UF.of φ).rename (Fin.snoc (fun i => Fin.natAdd (m+1) i) (Fin.castAdd n (Fin.last m)) : Fin (n+1) → Fin (m+1+n))).congr fun V δ _ x => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    · simp only [Fin.append_left, Fin.append_right]; rfl
  obtain ⟨χ, hχ⟩ := U
  refine ⟨hy, χ, fun z => (hχ V δ L _).symm.trans ?_⟩
  simp only [Fin.init_snoc, Fin.snoc_last]
  constructor
  · rintro ⟨w, h3, h4⟩
    have : w = v := funext fun i => (hψ i _).mp (h3 i)
    rw [this] at h4; exact (h2 z).mp h4
  · rintro rfl
    exact ⟨v, fun i => (hψ i _).mpr rfl, (h2 _).mpr rfl⟩

variable (hδ : Ample δ) (κδ : κ < δ) (H : Topd V κ)
include hδ κδ H

theorem dfK_kap {m : ℕ} (p : Fin m → Lev V δ) : κ.toZFSet ∈ dfS p := by
  obtain ⟨φ, h⟩ := uf_kapQ.{u} (Fin.last m)
  refine ⟨(ord_mem _ _).mpr κδ, φ, fun z => (h V δ (hδ.closed (pos_of_gt κδ)).limit _).symm.trans ((kapQ_iff' κδ H _ _).trans ?_)⟩
  rw [Fin.snoc_last]
  exact ⟨fun e => Subtype.ext e, fun e => congrArg (fun z : Lev V δ => z.1) e⟩

/-- **The elements that are definable from p form an elementary part.** -/
theorem dfK_elm {m : ℕ} (p : Fin m → Lev V δ) : Elm V (Lev V δ) (dfS p) := by
  have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
  refine elm_of_wit (fun y h => h.1) fun n φ v ex => ?_
  obtain ⟨S, ⟨χ, hS⟩, kS⟩ := exists_sk' hδ κδ H φ
  obtain ⟨y, h1, h2⟩ := kS _ ex
  exact ⟨⟨y.1, dfS_trans L (v := fun i => ⟨(v i).1, (v i).2.1⟩) (fun i => (v i).2) ⟨y.2, χ, fun z => (hS V δ L _).symm.trans (h2 z)⟩⟩, h1⟩

/-! ### One element of L_κ[V] as a parameter -/

/-- The elements that are definable from x and one element of L_κ[V]. -/
def Nx (κ : Ordinal.{u}) (x : Lev V δ) : Set ZFSet.{u} := {y | ∃ q : Lev V δ, q.1 ∈ Lev V κ ∧ y ∈ dfS ![x, q]}

omit hδ κδ H in
/-- The two members of a pair are definable from it. -/
theorem df_pair (L : Order.IsSuccLimit δ) (x a b : Lev V δ) : a.1 ∈ dfS ![x, ⟨ZFSet.pair a.1 b.1, pair_lim L a.2 b.2⟩] ∧ b.1 ∈ dfS ![x, ⟨ZFSet.pair a.1 b.1, pair_lim L a.2 b.2⟩] := by
  constructor
  · obtain ⟨φ, h⟩ := UF.ex.{u} (n := 3) (Q := fun V δ v (t : Lev V δ) => (v 1).1 = ZFSet.pair (v 2).1 t.1) (UF.pair 1 2 3)
    refine ⟨a.2, φ, fun z => (h V δ L _).symm.trans ⟨fun ⟨t, e⟩ => Subtype.ext (ZFSet.pair_injective e).1.symm, ?_⟩⟩
    rintro rfl; exact ⟨b, rfl⟩
  · obtain ⟨φ, h⟩ := UF.ex.{u} (n := 3) (Q := fun V δ v (t : Lev V δ) => (v 1).1 = ZFSet.pair t.1 (v 2).1) (UF.pair 1 3 2)
    refine ⟨b.2, φ, fun z => (h V δ L _).symm.trans ⟨fun ⟨t, e⟩ => Subtype.ext (ZFSet.pair_injective e).2.symm, ?_⟩⟩
    rintro rfl; exact ⟨a, rfl⟩

omit hδ κδ H in
/-- One parameter is enough for finitely many elements. -/
theorem nx_fin (L : Order.IsSuccLimit δ) (Lκ : Order.IsSuccLimit κ) (κδ : κ ≤ δ) (x : Lev V δ) : ∀ {n : ℕ} (v : Fin n → Lev V δ), (∀ i, (v i).1 ∈ Nx κ x) → ∃ q : Lev V δ, q.1 ∈ Lev V κ ∧ ∀ i, (v i).1 ∈ dfS ![x, q]
  | 0, _, _ => by
    have m : (∅ : ZFSet.{u}) ∈ Lev V κ := by simpa using (ord_mem (V := V) κ 0).mpr Lκ.bot_lt
    exact ⟨⟨∅, lev_mono κδ m⟩, m, fun i => i.elim0⟩
  | n+1, v, h => by
    obtain ⟨q, hq, k⟩ := nx_fin L Lκ κδ x (fun i => v i↟) fun i => h _
    obtain ⟨q', hq', k'⟩ := h (Fin.last n)
    obtain ⟨h1, h2⟩ := df_pair L x q q'
    let r : Lev V δ := ⟨ZFSet.pair q.1 q'.1, pair_lim L q.2 q'.2⟩
    refine ⟨r, pair_lim Lκ hq hq', fun i => Fin.lastCases ?_ (fun i => ?_) i⟩
    · exact dfS_trans L (v := ![x, q']) (Fin.forall_fin_two.mpr ⟨dfS_self ![x, r] 0, h2⟩) k'
    · exact dfS_trans L (v := ![x, q]) (Fin.forall_fin_two.mpr ⟨dfS_self ![x, r] 0, h1⟩) (k i)

/-- **This part is elementary.** -/
theorem nx_elm (Lκ : Order.IsSuccLimit κ) (x : Lev V δ) : Elm V (Lev V δ) (Nx κ x) := by
  have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
  refine elm_of_wit (fun y ⟨_, _, h⟩ => h.1) fun n φ v ex => ?_
  obtain ⟨q, hq, k⟩ := nx_fin L Lκ κδ.le x (fun i => ⟨(v i).1, (v i).2.choose_spec.2.1⟩) fun i => (v i).2
  obtain ⟨S, ⟨χ, hS⟩, kS⟩ := exists_sk' hδ κδ H φ
  obtain ⟨y, h1, h2⟩ := kS _ ex
  exact ⟨⟨y.1, q, hq, dfS_trans L k ⟨y.2, χ, fun z => (hS V δ L _).symm.trans (h2 z)⟩⟩, h1⟩

/-- **The collapse of this part**: a level of the same V in which every element is definable from one x' and one element of L_κ[V]. Elements of a transitive subset of the part do not move. -/
theorem nx_col (Lκ : Order.IsSuccLimit κ) (x : Lev V δ) : ∃ d ≤ δ, κ < d ∧ Order.IsSuccLimit d ∧ (∃ x' : Lev V d, ∀ y ∈ Lev V d, ∃ q : Lev V d, q.1 ∈ Lev V κ ∧ y ∈ dfS ![x', q]) ∧
    Lev V κ ⊆ Nx κ x ∧ x.1 ∈ Nx κ x ∧ ∀ Y, Trans' Y → Y ⊆ Nx κ x → Y ⊆ Lev V d := by
  have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
  have E := nx_elm hδ κδ H Lκ x
  have low : Lev V κ ⊆ Nx κ x := fun y hy => ⟨⟨y, lev_mono κδ.le hy⟩, hy, dfS_self _ 1⟩
  have m0 : (∅ : ZFSet.{u}) ∈ Lev V κ := by simpa using (ord_mem (V := V) κ 0).mpr Lκ.bot_lt
  have xX : x.1 ∈ Nx κ x := ⟨⟨∅, lev_mono κδ.le m0⟩, m0, dfS_self _ 0⟩
  have kX : ∀ a ≤ κ, a.toZFSet ∈ Nx κ x := fun a ha => by
    rcases ha.eq_or_lt with rfl | l
    · exact ⟨⟨∅, lev_mono κδ.le m0⟩, m0, dfK_kap hδ κδ H _⟩
    · exact low ((ord_mem _ _).mpr l)
  obtain ⟨d, dδ, κd, Ld, main, i, hi, -, fix⟩ := condensation (E.sub1 (lev_transitive (V := V) δ)) H.sub kX hδ κδ
  have fix' (Y) (t : Trans' Y) (s : Y ⊆ Nx κ x) : Y ⊆ Lev V d := fun y hy => by
    have := fix Y t s ⟨y, s hy⟩ hy
    rw [← show _ = y from this]; exact (i.e ⟨y, s hy⟩).2
  refine ⟨d, dδ, κd, Ld, ⟨i.e ⟨x.1, xX⟩, fun y hy => ?_⟩, low, xX, fix'⟩
  obtain ⟨sX, E⟩ := E
  let y0 := i.e.symm ⟨y, hy⟩
  have ey : i.e y0 = ⟨y, hy⟩ := i.e.apply_symm_apply _
  obtain ⟨q, hq, hy0, φ, k⟩ := y0.2
  have eq : (i.e ⟨q.1, low hq⟩).1 = q.1 := fix _ (lev_transitive κ) low ⟨q.1, low hq⟩ hq
  refine ⟨i.e ⟨q.1, low hq⟩, by rw [eq]; exact hq, hy, φ, fun z => ?_⟩
  have tr := tr_equiv (E := fun a b : Nx κ x => a.1 ∈ b.1) (P := fun a : Nx κ x => a.1 ∈ V) (E' := fun a b : Lev V d => a.1 ∈ b.1) (P' := fun a : Lev V d => a.1 ∈ V) i.e i.mem i.big
  have h1 := (tr _ φ (Fin.snoc ![⟨x.1, xX⟩, ⟨q.1, low hq⟩] (i.e.symm z))).symm
  have e1 : i.e ∘ (Fin.snoc ![⟨x.1, xX⟩, ⟨q.1, low hq⟩] (i.e.symm z) : Fin 3 → Nx κ x) = Fin.snoc ![i.e ⟨x.1, xX⟩, i.e ⟨q.1, low hq⟩] z := by
    funext j; refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · fin_cases j <;> rfl
  refine (iff_of_eq (congrArg (In' V (Lev V d) φ) e1.symm)).trans (h1.trans ((E _ φ _).trans ?_))
  have e2 : (fun j => (⟨((Fin.snoc ![⟨x.1, xX⟩, ⟨q.1, low hq⟩] (i.e.symm z) : Fin 3 → Nx κ x) j).1, sX ((Fin.snoc ![⟨x.1, xX⟩, ⟨q.1, low hq⟩] (i.e.symm z) : Fin 3 → Nx κ x) j).2⟩ : Lev V δ)) =
      (Fin.snoc ![x, q] ⟨(i.e.symm z).1, sX (i.e.symm z).2⟩ : Fin 3 → Lev V δ) := by
    funext j; refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · fin_cases j <;> rfl
  rw [e2, k]
  constructor
  · intro e
    have : i.e.symm z = y0 := Subtype.ext (congrArg (fun t : Lev V δ => t.1) e)
    rw [← ey, ← this, Equiv.apply_symm_apply]
  · rintro rfl; rfl

end Dfs

end Bnd
end LogicUnity.CrossRepo.MainCoitPart
