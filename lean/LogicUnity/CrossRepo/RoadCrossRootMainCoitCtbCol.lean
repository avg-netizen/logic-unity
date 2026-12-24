import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbElem

/-!
# Condensation when κ moves

V is a family of subsets of κ, δ > κ is ample, X ⊆ L_δ[V] contains κ and witnesses for the true statements ∃y φ, φ bounded (`Sub1`). The ordinals below κ need not be in X. `imgV V X`: the family W of the collapses of the
elements of V in X. `condensation_move`: **the collapse of X is L_d[W] for a limit d ≤ δ**, W is a family of subsets of κ' = mos X κ ≤ κ, and (X, ∈, V) ≅ (L_d[W], ∈, W).

`exists_level`: for each countable P ⊆ L_δ[V] there are countable κ' < d and an elementary J : L_d[W] → L_δ[V], for all formulas, with J κ' = κ and P in its range. `EMap.long`: if the members of `fixC κ` are unbounded in δ, then those of `fixC κ'` are unbounded in d, so d is ample too (`LongC.ample`).
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

/-- **The image of V** under the collapse of X. -/
def imgV (V X : Set ZFSet.{u}) : Set ZFSet.{u} := {z | ∃ x ∈ X, x ∈ V ∧ mos X x = z}

/-- Ordinals are collapsed to ordinals. -/
theorem mos_ord (X : Set ZFSet.{u}) {x : ZFSet.{u}} (hx : x.IsOrdinal) : (mos X x).IsOrdinal := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    refine ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
    · obtain ⟨a, h1, h2, rfl⟩ := mem_mos.mp hy
      obtain ⟨b, h3, h4, rfl⟩ := mem_mos.mp hz
      exact mem_mos.mpr ⟨b, hx.mem_trans h3 h1, h4, rfl⟩
    · obtain ⟨a, h1, h2, rfl⟩ := mem_mos.mp hy
      exact ih a h1 (hx.mem h1)

section Move
variable {V X : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (h : Sub1 V (Lev V δ) X)
include h

theorem mos_img {x : ZFSet.{u}} (hx : x ∈ X) : mos X x ∈ imgV V X ↔ x ∈ V := by
  constructor
  · rintro ⟨y, h1, h2, e⟩
    exact mos_inj h y h1 x hx e ▸ h2
  · exact fun k => ⟨x, hx, k, rfl⟩

/-- **The collapse keeps the truth of bounded formulas**, V read as its image. -/
theorem mos_sat' {n : ℕ} (φ : Fm n) (v : Fin n → ZFSet.{u}) (hv : ∀ i, v i ∈ X) : φ.Sat (ZV (imgV V X)) (fun i => mos X (v i)) ↔ φ.Sat (ZV V) v := by
  induction φ with
  | bot => exact Iff.rfl
  | mem i j => exact mos_mem h (hv i) (hv j)
  | eq i j => exact ⟨fun k => mos_inj h _ (hv i) _ (hv j) k, fun k => congrArg (mos X) k⟩
  | big i => exact mos_img h (hv i)
  | imp φ ψ a b => exact imp_congr (a v hv) (b v hv)
  | @all n j φ ih =>
    have e (y : ZFSet.{u}) : (fun i => mos X ((Fin.snoc v y : Fin (n+1) → ZFSet.{u}) i)) = (Fin.snoc (fun i => mos X (v i)) (mos X y) : Fin (n+1) → ZFSet.{u}) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hs (y : ZFSet.{u}) (hy : y ∈ X) : ∀ i, (Fin.snoc v y : Fin (n+1) → ZFSet.{u}) i ∈ X := snoc_in hv hy
    constructor
    · intro k y hy
      by_contra no
      obtain ⟨y', h1, h2, h3⟩ := h.wit (Q := fun S x => S.E (x (Fin.last n)) (x j.castSucc) ∧ ¬ φ.Sat S x)
        ((Bd.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩).and (Bd.not ⟨φ, fun _ _ => Iff.rfl⟩)) v hv
        ⟨y, lev_transitive δ _ (h.1 (hv j)) _ hy, by rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hy, no⟩
      rw [Fin.snoc_last, Fin.snoc_castSucc] at h2
      refine h3 ((ih _ (hs y' h1)).mp ?_)
      rw [e]; exact k _ ((mos_mem h h1 (hv j)).mpr h2)
    · intro k z hz
      obtain ⟨y, h1, h2, rfl⟩ := mem_mos.mp hz
      have := (ih _ (hs y h2)).mpr (k y h1)
      rw [e] at this; exact this

variable (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (kX : κ.toZFSet ∈ X)
include hV kX

/-- **Condensation, κ moves.** -/
theorem condensation_move (hδ : Ample δ) (κδ : κ < δ) : ∃ κ' ≤ κ, ∃ d ≤ δ, κ' < d ∧ Order.IsSuccLimit d ∧ mos X κ.toZFSet = κ'.toZFSet ∧ (∀ w ∈ imgV V X, w ⊆ κ'.toZFSet) ∧
    (∀ z, z ∈ Lev (imgV V X) d ↔ ∃ x ∈ X, mos X x = z) ∧ ∃ i : Str.Iso (strX V X) (levZ (imgV V X) d), ∀ x : X, (i.e x).1 = mos X x.1 := by
  obtain ⟨κ', ek⟩ : ∃ κ' : Ordinal.{u}, mos X κ.toZFSet = κ'.toZFSet := ⟨_, (mos_ord X (ZFSet.isOrdinal_toZFSet κ)).toZFSet_rank_eq.symm⟩
  have κκ : κ' ≤ κ := by
    have := mos_rank X κ.toZFSet
    rwa [ek, Ordinal.rank_toZFSet, Ordinal.rank_toZFSet] at this
  have hW : ∀ w ∈ imgV V X, w ⊆ κ'.toZFSet := by
    rintro _ ⟨x, hx, xV, rfl⟩ z hz
    obtain ⟨y, h1, h2, rfl⟩ := mem_mos.mp hz
    rw [← ek]
    exact mem_mos.mpr ⟨y, hV x xV h1, h2, rfl⟩
  obtain ⟨Θ, hΘ⟩ := exists_levF.{u}
  obtain ⟨so, co⟩ := hΘ V κ hV
  obtain ⟨so', -⟩ := hΘ (imgV V X) κ' hW
  have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
  have tr {x z : ZFSet.{u}} (hz : z ∈ mos X x) : ∃ y ∈ X, mos X y = z := by obtain ⟨y, -, h1, h2⟩ := mem_mos.mp hz; exact ⟨y, h1, h2⟩
  have rcg (x : ZFSet.{u}) (hx : x ∈ X) : ∃ D T : Ordinal.{u}, D < T ∧ (∃ y ∈ X, mos X y = T.toZFSet) ∧ mos X x ∈ Lev (imgV V X) D ∧ ∀ z ∈ Lev (imgV V X) D, ∃ y ∈ X, mos X y = z := by
    obtain ⟨b, hb, xb⟩ := lev_lt L (h.1 hx)
    obtain ⟨D, h1, h2, w, hw, k⟩ := co δ hδ κδ b hb
    have k := k x (lev_mono h1.le xb)
    obtain ⟨-, D₀, T₀, e0, -, l0, m0, -, s0⟩ := so _ _ _ k
    have Dw : D.toZFSet ∈ w := by
      obtain rfl := Ordinal.toZFSet_injective e0
      exact (so _ _ _ k).1 _ m0 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l0)
    have B : Bd.{u+1} 4 fun S x => Θ.Sat S ![x 0, x 3, x 1, x 2] := (Bd.rename (Q := fun S x => Θ.Sat S x) ⟨Θ, fun _ _ => Iff.rfl⟩ ![0, 3, 1, 2]).congr fun S x =>
      iff_of_eq (congrArg _ (funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩⟩)))
    obtain ⟨w', w1, d', d1, d2⟩ := h.wit (Q := fun S x => ∃ d, S.E d (x 2) ∧ Θ.Sat S ![x 0, d, x 1, x 2]) (Bd.ex (Q := fun S x d => Θ.Sat S ![x 0, d, x 1, x 2]) ⟨2, fun _ _ => rfl⟩ B)
      ![x, κ.toZFSet] (Fin.forall_fin_two.mpr ⟨hx, kX⟩) ⟨w, hw, D.toZFSet, Dw, k⟩
    obtain ⟨d', d3, d4, d5⟩ := h.wit (Q := fun S x => S.E (x 3) (x 2) ∧ Θ.Sat S ![x 0, x 3, x 1, x 2]) ((Bd.mem ⟨3, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩).and B)
      ![x, κ.toZFSet, w'] (Fin.forall_fin_succ.mpr ⟨hx, Fin.forall_fin_two.mpr ⟨kX, w1⟩⟩) ⟨d', lev_transitive δ _ (h.1 w1) _ d1, d1, d2⟩
    have d5 : Θ.Sat (ZV V) ![x, d', κ.toZFSet, w'] := d5
    have := (mos_sat' h Θ ![x, d', κ.toZFSet, w'] (Fin.forall_fin_succ.mpr ⟨hx, Fin.forall_fin_succ.mpr ⟨d3, Fin.forall_fin_two.mpr ⟨kX, w1⟩⟩⟩)).mpr d5
    have e : (fun i => mos X (![x, d', κ.toZFSet, w'] i)) = ![mos X x, mos X d', κ'.toZFSet, mos X w'] :=
      funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨ek, rfl⟩⟩⟩)
    rw [e] at this
    obtain ⟨-, D', T', -, -, l, m1, m2, m3⟩ := so' _ _ _ this
    exact ⟨D', T', l, tr m1, m2, fun z hz => tr (m3 z hz)⟩
  let P (o : Ordinal.{u}) : Prop := ∃ y ∈ X, mos X y = o.toZFSet
  have down {a b : Ordinal.{u}} (l : a < b) (hb : P b) : P a := by
    obtain ⟨y, -, e⟩ := hb
    exact tr (x := y) (e ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  have hP : ¬ P δ := by
    rintro ⟨y, hy, e⟩
    have := (mos_rank X y).trans_lt (rank_lt (h.1 hy))
    rw [e, Ordinal.rank_toZFSet] at this; exact lt_irrefl _ this
  let d := sInf {o | ¬ P o}
  have hd : ¬ P d := csInf_mem (s := {o | ¬ P o}) ⟨δ, hP⟩
  have iff (o : Ordinal.{u}) : P o ↔ o < d := by
    refine ⟨fun k => not_le.mp fun l => hd (l.eq_or_lt.elim (fun e => e ▸ k) fun l => down l k), fun k => ?_⟩
    by_contra no; exact not_lt.mpr (csInf_le' (s := {o | ¬ P o}) no) k
  have κd : κ' < d := (iff κ').mp ⟨_, kX, ek⟩
  have dδ : d ≤ δ := csInf_le' (s := {o | ¬ P o}) hP
  have step {o : Ordinal.{u}} (ho : o < d) : ∃ D, o < D ∧ D < d ∧ ∀ z ∈ Lev (imgV V X) D, ∃ y ∈ X, mos X y = z := by
    obtain ⟨x, hx, e⟩ := (iff o).mpr ho
    obtain ⟨D, T, l, hT, m, s⟩ := rcg x hx
    rw [e, ord_mem] at m
    exact ⟨D, m, l.trans ((iff T).mp hT), s⟩
  have Ld : Order.IsSuccLimit d := ⟨not_isMin_iff.mpr ⟨κ', κd⟩, Order.isSuccPrelimit_iff_succ_lt.mpr fun o ho => by
    obtain ⟨D, h1, h2, -⟩ := step ho; exact (Order.succ_le_of_lt h1).trans_lt h2⟩
  have main (z) : z ∈ Lev (imgV V X) d ↔ ∃ x ∈ X, mos X x = z := by
    constructor
    · intro hz
      obtain ⟨b, hb, m⟩ := lev_lt Ld hz
      obtain ⟨D, h1, -, s⟩ := step hb
      exact s z (lev_mono h1.le m)
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨D, T, l, hT, m, -⟩ := rcg x hx
      exact lev_mono (l.trans ((iff T).mp hT)).le m
  let e : X ≃ Lev (imgV V X) d := Equiv.ofBijective (fun x => ⟨mos X x.1, (main _).mpr ⟨x.1, x.2, rfl⟩⟩)
    ⟨fun x y k => Subtype.ext (mos_inj h _ x.2 _ y.2 (congrArg Subtype.val k)), fun z => by
      obtain ⟨x, hx, k⟩ := (main _).mp z.2; exact ⟨⟨x, hx⟩, Subtype.ext k⟩⟩
  exact ⟨κ', κκ, d, dδ, κd, Ld, ek, hW, main, ⟨e, fun x y => (mos_mem h x.2 y.2).symm, fun x => (mos_img h x.2).symm⟩, fun x => rfl⟩

end Move
end Stg

open Stg

/-- A level with countably many elements has a countable length. -/
theorem card_level {W : Set ZFSet.{u}} {d : Ordinal.{u}} (h : (Lev W d).Countable) : d.card ≤ ℵ₀ := by
  have h1 : (Iio d).Countable := (h.preimage Ordinal.toZFSet_injective).mono fun o ho => (ord_mem _ _).mpr ho
  have := h1.le_aleph0
  rwa [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0] at this

/-- **The level of an elementary part** X of L_δ[V], for all formulas, with κ ∈ X: J is the inverse of the collapse. -/
theorem level_of_elm {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hδ : Ample δ) (κδ : κ < δ) {X : Set ZFSet.{u}} (E : Elm V (Lev V δ) X) (kX : κ.toZFSet ∈ X) :
    ∃ (W : Set ZFSet.{u}) (κ' d : Ordinal.{u}) (J : Lev W d → Lev V δ), EMap W d V δ J ∧ κ' ≤ κ ∧ d ≤ δ ∧ Order.IsSuccLimit d ∧
      (∀ w ∈ W, w ⊆ κ'.toZFSet) ∧ W ⊆ Lev W d ∧ (∃ k : κ' < d, (J ⟨κ'.toZFSet, (ord_mem _ _).mpr k⟩).1 = κ.toZFSet) ∧ ∀ y : Lev V δ, y ∈ range J ↔ y.1 ∈ X := by
  have h := E.sub1 (lev_transitive (V := V) δ)
  obtain ⟨κ', κκ, d, dδ, κd, Ld, ek, hW, main, i, hi⟩ := condensation_move h hV kX hδ κδ
  obtain ⟨sX, E⟩ := E
  refine ⟨imgV V X, κ', d, fun z => ⟨(i.e.symm z).1, sX (i.e.symm z).2⟩, fun n φ x => ?_, κκ, dδ, Ld, hW, ?_, ⟨κd, ?_⟩, fun y => ⟨?_, fun hy => ?_⟩⟩
  · refine Iff.trans ?_ (E n φ fun j => i.e.symm (x j))
    have := tr_equiv (E := fun a b : X => a.1 ∈ b.1) (P := fun a : X => a.1 ∈ V) (E' := fun a b : Lev (imgV V X) d => a.1 ∈ b.1) (P' := fun a : Lev (imgV V X) d => a.1 ∈ imgV V X) i.e i.mem i.big n φ
      fun j => i.e.symm (x j)
    refine Iff.trans (iff_of_eq (congrArg _ ?_)) this.symm
    funext j; exact (i.e.apply_symm_apply _).symm
  · rintro _ ⟨x, hx, -, rfl⟩; exact (main _).mpr ⟨x, hx, rfl⟩
  · have : i.e ⟨_, kX⟩ = ⟨κ'.toZFSet, (ord_mem _ _).mpr κd⟩ := Subtype.ext ((hi _).trans ek)
    change (i.e.symm _).1 = _
    rw [← this, Equiv.symm_apply_apply]
  · rintro ⟨x, rfl⟩; exact (i.e.symm x).2
  · refine ⟨i.e ⟨y.1, hy⟩, Subtype.ext ?_⟩
    change (i.e.symm _).1 = _
    rw [Equiv.symm_apply_apply]

/-- J with a countable range has a countable domain. -/
theorem EMap.countable {W V : Set ZFSet.{u}} {d δ : Ordinal.{u}} {J : Lev W d → Lev V δ} (h : EMap W d V δ J) {X : Set ZFSet.{u}} (cX : X.Countable) (s : ∀ x, (J x).1 ∈ X) : (Lev W d).Countable := by
  have := cX.to_subtype
  exact Set.countable_coe_iff.mp (Function.Injective.countable (f := fun x : Lev W d => (⟨(J x).1, s x⟩ : X)) fun x y e => h.inj (Subtype.ext (congrArg (fun z : X => z.1) e)))

/-- **Small levels.** V is a family of subsets of κ, δ > κ is ample. Then each countable set P ⊆ L_δ[V] is in the range of an elementary map J : L_d[W] → L_δ[V] with d countable, and κ is the value of κ' at J. -/
theorem exists_level {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hδ : Ample δ) (κδ : κ < δ) {P : Set ZFSet.{u}} (hP : P ⊆ Lev V δ) (cP : P.Countable) :
    ∃ (W : Set ZFSet.{u}) (κ' d : Ordinal.{u}) (J : Lev W d → Lev V δ), EMap W d V δ J ∧ κ' ≤ κ ∧ d ≤ δ ∧ Order.IsSuccLimit d ∧ d.card ≤ ℵ₀ ∧ (Lev W d).Countable ∧
      (∀ w ∈ W, w ⊆ κ'.toZFSet) ∧ W ⊆ Lev W d ∧ (∃ k : κ' < d, (J ⟨κ'.toZFSet, (ord_mem _ _).mpr k⟩).1 = κ.toZFSet) ∧ ∀ p ∈ P, ∃ x, (J x).1 = p := by
  have inf : ω ≤ δ := Ordinal.omega0_le_of_isSuccLimit (hδ.closed (pos_of_gt κδ)).limit
  obtain ⟨X, s, cX, E⟩ := exists_hull V inf (Set.insert_subset ((ord_mem _ _).mpr κδ) hP) (cP.insert κ.toZFSet)
  obtain ⟨W, κ', d, J, h, h1, h2, h3, h4, h5, h6, h7⟩ := level_of_elm hV hδ κδ E (s (Set.mem_insert _ _))
  have cL := h.countable cX fun x => (h7 _).mp ⟨x, rfl⟩
  exact ⟨W, κ', d, J, h, h1, h2, h3, card_level cL, cL, h4, h5, h6, fun p hp => by
    obtain ⟨x, hx⟩ := (h7 ⟨p, hP hp⟩).mpr (s (Set.mem_insert_of_mem _ hp))
    exact ⟨x, congrArg Subtype.val hx⟩⟩

/-! ### Ample lengths -/

/-- **The members of `fixC κ` are unbounded in δ.** -/
def LongC (κ δ : Ordinal.{u}) : Prop := ∀ x < δ, ∃ e ∈ fixC κ, x < e ∧ e < δ

theorem LongC.ample {κ δ : Ordinal.{u}} (h : LongC κ δ) : Ample δ := fun D hD => by
  obtain ⟨e, he, h1, h2⟩ := h D hD
  obtain ⟨s, hs⟩ := fixC_ample he D h1
  exact ⟨s, hs.lo, fun x hx => (hs.hi x hx).trans h2, hs.lim, hs.mono⟩

theorem LongC.lt {κ δ : Ordinal.{u}} (h : LongC κ δ) (h0 : 0 < δ) : κ < δ := by
  obtain ⟨e, he, -, h2⟩ := h 0 h0
  exact he.2.1.trans h2

/-- Limit cardinals above κ have this property. -/
theorem long_card {κ : Ordinal.{u}} {θ : Cardinal.{u}} (h : ℵ₀ < θ) (l : ∀ x < θ, Order.succ x < θ) (hκ : κ < θ.ord) : LongC κ θ.ord := by
  intro x hx
  have hm : max (max x κ).card ℵ₀ < θ := max_lt (Cardinal.lt_ord.mp (max_lt hx hκ)) h
  have k : max x κ < (Order.succ (max (max x κ).card ℵ₀)).ord := Cardinal.lt_ord.mpr ((le_max_left _ _).trans_lt (Order.lt_succ _))
  exact ⟨_, fixC_regular (isRegular_succ (le_max_right _ _)) ((le_max_right _ _).trans_lt (Order.lt_succ _)) ((le_max_right _ _).trans_lt k), (le_max_left _ _).trans_lt k, Cardinal.ord_lt_ord.mpr (l _ hm)⟩

theorem uf_trans {n : ℕ} (i : Fin n) : UF.{u} n fun _ _ x => (x i).1.IsTransitive := by
  refine (UF.all (Q := fun V δ x (y : Lev V δ) => ∀ z : Lev V δ, y.1 ∈ (x i).1 → z.1 ∈ y.1 → z.1 ∈ (x i).1)
    (UF.all (Q := fun V δ x (z : Lev V δ) => (x (Fin.last n)).1 ∈ (x i.castSucc).1 → z.1 ∈ (x (Fin.last n)).1 → z.1 ∈ (x i.castSucc).1)
      ((UF.mem (Fin.last n).castSucc i.castSucc.castSucc).imp ((UF.mem (Fin.last (n+1)) (Fin.last n).castSucc).imp (UF.mem (Fin.last (n+1)) i.castSucc.castSucc))))).congr fun V δ _ x => ?_
  have t := lev_transitive (V := V) δ
  constructor
  · intro h y z h1 h2; exact h.mem_trans h2 h1
  · intro h y hy z hz
    have ym := t _ (x i).2 _ hy
    exact h ⟨y, ym⟩ ⟨z, t _ ym _ hz⟩ hy hz

theorem uf_ord {n : ℕ} (i : Fin n) : UF.{u} n fun _ _ x => (x i).1.IsOrdinal := by
  refine ((uf_trans i).and (UF.all (Q := fun V δ x (y : Lev V δ) => y.1 ∈ (x i).1 → y.1.IsTransitive) ((UF.mem (Fin.last n) i.castSucc).imp (uf_trans (Fin.last n))))).congr fun V δ _ x => ?_
  refine ZFSet.isOrdinal_iff_forall_mem_isTransitive.trans (and_congr_right fun _ => ⟨fun h y hy => h _ hy, fun h y hy => ?_⟩)
  exact h ⟨y, lev_transitive (V := V) δ _ (x i).2 _ hy⟩ hy

theorem uf_fix {n : ℕ} (k e : Fin n) : UF.{u} n fun V δ x => FxX (Lev V δ) (x k).1 (x e).1 :=
  ⟨fxF k e, fun V δ _ x => (tr_fxF (lev_transitive (V := V) δ) k e x).symm⟩

section Map
variable {W V : Set ZFSet.{u}} {κ κ' d δ : Ordinal.{u}} {J : Lev W d → Lev V δ} (h : EMap W d V δ J) (hd : Order.IsSuccLimit d) (hδ : Order.IsSuccLimit δ)
  (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hW : ∀ x ∈ W, x ⊆ κ'.toZFSet) (kd : κ' < d) (hk : (J ⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩).1 = κ.toZFSet)
include h hd hδ hV hk

/-- **So the length of the small level is long too.** -/
theorem EMap.long (l : LongC κ δ) : LongC κ' d := by
  have U : UF.{u} 1 fun V δ v => ∀ x : Lev V δ, x.1.IsOrdinal → ∃ e : Lev V δ, FxX (Lev V δ) (v 0).1 e.1 ∧ x.1 ∈ e.1 := by
    refine UF.all (Q := fun V δ v (x : Lev V δ) => x.1.IsOrdinal → ∃ e : Lev V δ, FxX (Lev V δ) (v 0).1 e.1 ∧ x.1 ∈ e.1) ((uf_ord (Fin.last 1)).imp ?_)
    exact UF.ex (Q := fun V δ v (e : Lev V δ) => FxX (Lev V δ) (v 0).1 e.1 ∧ (v (Fin.last 1)).1 ∈ e.1) ((uf_fix (0 : Fin 3) (Fin.last 2)).and (UF.mem (1 : Fin 3) (Fin.last 2)))
  have k := (h.uf hd hδ U ![⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩]).mpr (by
    rintro ⟨x, hx⟩ ox
    obtain ⟨o, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp ox
    obtain ⟨e, he, h1, h2⟩ := l o ((ord_mem _ _).mp hx)
    refine ⟨⟨e.toZFSet, (ord_mem _ _).mpr h2⟩, ?_, Ordinal.toZFSet_mem_toZFSet_iff.mpr h1⟩
    change FxX _ (J ⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩).1 _
    rw [hk]
    exact fxX_lev hV hδ he h2)
  intro x hx
  obtain ⟨⟨e, me⟩, h1, h2⟩ := k ⟨x.toZFSet, (ord_mem _ _).mpr hx⟩ (ZFSet.isOrdinal_toZFSet x)
  obtain ⟨o, rfl, ho⟩ := FxX.fixC (lev_transitive (V := W) d) me h1
  exact ⟨o, ho, Ordinal.toZFSet_mem_toZFSet_iff.mp h2, (ord_mem _ _).mp me⟩

end Map

end LogicUnity.CrossRepo.MainCoitPart
