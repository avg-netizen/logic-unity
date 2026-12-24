import LogicUnity.CrossRepo.RoadCrossRootMainCoitDisCtb

/-!
# Disagreement among the small levels that contain given large sets

U is a normal measure on all subsets of κ, V = `fam U`. S ∈ L[V] is a list of sets of V: for each a < κ the row S_a = {z ∈ κ : (a, z) ∈ S} is in V. `Rc S ξ W d`: the level L_d[W] contains S_a ∩ ξ, and S_a ∩ ξ ∈ W, for all a < ξ.
`no_agr_rel`: **the small levels at ξ with `Rc S ξ` do not agree with each other, for almost all ξ.** So S cannot decide the measure.

The proof is the one of `Dis.no_agr`, with S as a part of the parameter P, and with the formula "each row of P is in the measure, and I am not true".
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz Goo gc nu ev vt Pg pair_iff Full)
open Sam (Sp dfS_sub fam place_iso sp_elm sp_card)
open Dis

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Mix

/-- The row a of S, up to κ. -/
noncomputable def row (S : ZFSet.{u}) (κ a : Ordinal.{u}) : ZFSet.{u} := ZFSet.sep (fun z => ZFSet.pair a.toZFSet z ∈ S) κ.toZFSet

theorem mem_row {S : ZFSet.{u}} {κ a : Ordinal.{u}} {z : ZFSet.{u}} : z ∈ row S κ a ↔ z ∈ κ.toZFSet ∧ ZFSet.pair a.toZFSet z ∈ S := ZFSet.mem_sep

/-- The level contains the rows below ξ, as large sets. -/
def Rc (S : ZFSet.{u}) (ξ : Ordinal.{u}) (W : Set ZFSet.{u}) (d : Ordinal.{u}) : Prop := ∀ a < ξ, row S ξ a ∈ Lev W d ∧ row S ξ a ∈ W

/-! ### The rows in the parameter -/

section Formula
variable (S : Str.{v})

/-- "(ρ, (∅, (η, a))) ∈ p for some ρ." -/
def Rr (p η a : S.M) : Prop := ∃ w, S.E w p ∧ ∃ b, S.E b w ∧ ∃ ρ, S.E ρ b ∧ ∃ z, S.E z b ∧ S.Pr w ρ z ∧ ∃ b1, S.E b1 z ∧ ∃ e, S.E e b1 ∧ ∃ z1, S.E z1 b1 ∧ S.Pr z e z1 ∧ (∀ x, S.E x e → False) ∧ S.Pr z1 η a

end Formula

theorem bd_rr : Bd.{v} 3 fun S x => Rr S (x 0) (x 1) (x 2) := by unfold Rr; bdp

theorem rr_iff {V : Set ZFSet.{u}} {p η a : ZFSet.{u}} : Rr (ZV V) p η a ↔ ∃ ρ, ZFSet.pair ρ (ZFSet.pair ∅ (ZFSet.pair η a)) ∈ p := by
  constructor
  · rintro ⟨w, hw, -, -, ρ, -, z, -, e1, -, -, e, -, z1, -, e2, h0, e3⟩
    obtain rfl : e = (∅ : ZFSet.{u}) := (ZFSet.eq_empty _).mpr fun x hx => h0 x hx
    have e1 := prZ.mp e1
    rw [prZ.mp e2, prZ.mp e3] at e1
    exact ⟨ρ, e1 ▸ hw⟩
  · rintro ⟨ρ, h⟩
    obtain ⟨b, h1, h2, h3⟩ := pair_parts (a := ρ) (b := ZFSet.pair ∅ (ZFSet.pair η a))
    obtain ⟨b1, k1, k2, k3⟩ := pair_parts (a := (∅ : ZFSet.{u})) (b := ZFSet.pair η a)
    exact ⟨_, h, b, h1, ρ, h2, _, h3, prZ.mpr rfl, b1, k1, _, k2, _, k3, prZ.mpr rfl, fun x hx => ZFSet.notMem_empty x hx, prZ.mpr rfl⟩

/-- "Each row of p is in the measure." -/
def Phi : LvR.{u} 2 := fun V δ v => ∀ η : Lev V δ, η.1 ∈ (v 0).1 → ∃ r : Lev V δ, r.1 ∈ V ∧ ∀ a : Lev V δ, a.1 ∈ r.1 ↔ a.1 ∈ (v 0).1 ∧ Rr (ZV V) (v 1).1 η.1 a.1

theorem uf_phi : UF.{u} 2 Phi := by
  have h1 : UF.{u} 5 fun V δ v => (v 4).1 ∈ (v 3).1 ↔ (v 4).1 ∈ (v 0).1 ∧ Rr (ZV V) (v 1).1 (v 2).1 (v 4).1 :=
    (UF.mem 4 3).iff ((UF.mem 4 0).and ((UF.bd (bd_rr.rename (![1, 2, 4] : Fin 3 → Fin 5))).congr fun V δ _ v => Iff.rfl))
  have h2 : UF.{u} 4 fun V δ v => (v 3).1 ∈ V ∧ ∀ a : Lev V δ, a.1 ∈ (v 3).1 ↔ a.1 ∈ (v 0).1 ∧ Rr (ZV V) (v 1).1 (v 2).1 a.1 :=
    (UF.big 3).and (UF.all (Q := fun V δ (v : Fin 4 → Lev V δ) (a : Lev V δ) => a.1 ∈ (v 3).1 ↔ a.1 ∈ (v 0).1 ∧ Rr (ZV V) (v 1).1 (v 2).1 a.1) (h1.congr fun V δ _ v => Iff.rfl))
  have h3 : UF.{u} 3 fun V δ v => (v 2).1 ∈ (v 0).1 → ∃ r : Lev V δ, r.1 ∈ V ∧ ∀ a : Lev V δ, a.1 ∈ r.1 ↔ a.1 ∈ (v 0).1 ∧ Rr (ZV V) (v 1).1 (v 2).1 a.1 :=
    (UF.mem 2 0).imp (UF.ex (Q := fun V δ (v : Fin 3 → Lev V δ) (r : Lev V δ) => r.1 ∈ V ∧ ∀ a : Lev V δ, a.1 ∈ r.1 ↔ a.1 ∈ (v 0).1 ∧ Rr (ZV V) (v 1).1 (v 2).1 a.1) (h2.congr fun V δ _ v => Iff.rfl))
  exact UF.all (Q := fun V δ (v : Fin 2 → Lev V δ) (η : Lev V δ) => η.1 ∈ (v 0).1 → ∃ r : Lev V δ, r.1 ∈ V ∧ ∀ a : Lev V δ, a.1 ∈ r.1 ↔ a.1 ∈ (v 0).1 ∧ Rr (ZV V) (v 1).1 η.1 a.1) (h3.congr fun V δ _ v => Iff.rfl)

/-! ### Agreement for two given levels -/

/-- Two levels that agree on common sets, each the least long one with q, are the same. -/
theorem same_pair {ξ : Ordinal.{u}} {W W' : Set ZFSet.{u}} {d d' : Ordinal.{u}} (ag : ∀ x ∈ Lev W d, x ∈ Lev W' d' → (x ∈ W ↔ x ∈ W')) (s : SmG W ξ d) (s' : SmG W' ξ d') {q : ZFSet.{u}} (m : q ∈ Lev W d) (m' : q ∈ Lev W' d') (l : Lst W ξ d q) (l' : Lst W' ξ d' q) :
    d = d' ∧ Lev W d = Lev W' d' ∧ ∀ y ∈ Lev W d, y ∈ W ↔ y ∈ W' := by
  have L := lev_common ag
  have e : d = d' := by
    rcases lt_trichotomy d d' with h | h | h
    · exact absurd (L d le_rfl h.le ▸ m) (l'.2 d h s.long)
    · exact h
    · exact absurd (L d' h.le le_rfl ▸ m') (l.2 d' h s'.long)
  subst e
  have e := L d le_rfl le_rfl
  exact ⟨rfl, e, fun y hy => ag y hy (e ▸ hy)⟩

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

/-- **A trace comes from a level at ξ**, with the same formulas true at p and p ∩ V_ξ. -/
theorem trace_down {ξ : Ordinal.{u}} (inf : ω ≤ ξ) (ξκ : ξ < typeLT Ω) {e : Ordinal.{u}} {p : ZFSet.{u}} (w : Wt (fam U) (typeLT Ω) ξ e p) :
    ∃ W d, SmG W ξ d ∧ tr p ξ ∈ Lev W d ∧ Lst W ξ d (tr p ξ) ∧
      (∀ c, ev (fam U) (lz (fam U) e) c (ZFSet.pair (vt ![(typeLT Ω).toZFSet, p]) (gc c)) ↔ ev W (lz W d) c (ZFSet.pair (vt ![ξ.toZFSet, tr p ξ]) (gc c))) ∧
      ∀ {Q : LvR.{u} 2}, UF 2 Q → ∀ (x : Fin 2 → Lev (fam U) e) (v : Fin 2 → Lev W d), (x 0).1 = (typeLT Ω).toZFSet → (x 1).1 = p → (v 0).1 = ξ.toZFSet → (v 1).1 = tr p ξ → (Q (fam U) e x ↔ Q W d v) := by
  obtain ⟨Q, hQ, kQ⟩ := exists_lst.{u}
  have hV := (fam_normal U 0).sub
  have Le := (w.lst.1.ample.closed (pos_of_gt w.lt)).limit
  obtain ⟨W, d, J, h, s, h1, h2, q, h3, h4⟩ := exists_col U ξκ w
  have Ld := (s.long.ample.closed (pos_of_gt s.lt)).limit
  let x : Lev W d := ⟨ξ.toZFSet, (ord_mem _ _).mpr s.lt⟩
  have hx : (J x).1 = (typeLT Ω).toZFSet := h1 x rfl
  refine ⟨W, d, s, h3 ▸ q.2, ?_, fun c => ?_, fun {R} hR y v y0 y1 v0 v1 => ?_⟩
  · have := (h.uf Ld Le hQ ![x, q]).mpr ((kQ _ (typeLT Ω) e hV Le _ hx).mpr (by change Lst _ _ _ (J q).1; rw [h4]; exact w.lst))
    have := (kQ W ξ d s.normal.sub Ld ![x, q] rfl).mp this
    have this : Lst W ξ d q.1 := this
    rwa [h3] at this
  · obtain ⟨g, g1, g2⟩ := h2 ⟨gc c, (mem_lz _ e).mp (Tru.gc_mem (goo_lz (V := fam U) Le) c)⟩ ((gc_rank c).trans_le inf)
    have := h.uf Ld Le (uf_evv c 3) ![x, q, g]
    have this : ev W (lz W d) c (ZFSet.pair (vt ![x.1, q.1]) g.1) ↔ ev (fam U) (lz (fam U) e) c (ZFSet.pair (vt ![(J x).1, (J q).1]) (J g).1) := this
    rw [hx, h4, g2, g1, h3] at this
    exact this.symm
  · obtain rfl : v = ![x, q] := funext (Fin.forall_fin_two.mpr ⟨Subtype.ext v0, Subtype.ext (v1.trans h3.symm)⟩)
    obtain rfl : y = fun i => J (![x, q] i) := funext (Fin.forall_fin_two.mpr ⟨Subtype.ext (y0.trans hx.symm), Subtype.ext (y1.trans h4.symm)⟩)
    exact (h.uf Ld Le hR ![x, q]).symm

/-- The set K with ranks. -/
theorem exists_ranked {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) {E0 : Ordinal.{u}} {K : ZFSet.{u}} (hK : K ∈ Lev V E0) : ∃ E, ∃ P ∈ Lev V E, ∀ w, w ∈ P ↔ ∃ z ∈ K, w = ZFSet.pair z.rank.toZFSet z := by
  obtain ⟨E1, F, hF, eF⟩ := rank_graph hV E0
  let ν := Order.succ (max (max E0.card E1.card) ℵ₀)
  have ν0 : ℵ₀ < ν := (le_max_right _ _).trans_lt (Order.lt_succ _)
  let b := ν.ord
  have Lb : Order.IsSuccLimit b := isSuccLimit_ord ν0.le
  have b0 : E0 < b := lt_ord.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _))
  have b1 : E1 < b := lt_ord.mpr (((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _))
  have t := lev_transitive (V := V) b
  have mK := lev_mono b0.le hK
  have mF := lev_mono b1.le hF
  obtain ⟨P, hP, eP⟩ := Dl.cut (V := V) (a := b) (Q := fun w => ∃ z o : Lev V b, z.1 ∈ K ∧ ZFSet.pair z.1 o.1 ∈ F ∧ w = ZFSet.pair o.1 z.1)
    (Df.ex (Q := fun (v : Fin 1 → Lev V b) (z : Lev V b) => ∃ o : Lev V b, z.1 ∈ K ∧ ZFSet.pair z.1 o.1 ∈ F ∧ (v 0).1 = ZFSet.pair o.1 z.1)
      (Df.ex (Q := fun (v : Fin 2 → Lev V b) (o : Lev V b) => (v 1).1 ∈ K ∧ ZFSet.pair (v 1).1 o.1 ∈ F ∧ (v 0).1 = ZFSet.pair o.1 (v 1).1)
        ((Dl.memc mK 1).and (Df.and (((Dl.at t (3 : Fin 4) 1 2).fix (⟨F, mF⟩ : Lev V b)).congr fun v => Iff.rfl) (Dl.pair t 0 2 1)))))
  refine ⟨_, P, hP, fun w => (eP w).trans ⟨?_, ?_⟩⟩
  · rintro ⟨-, z, o, h1, h2, rfl⟩
    obtain ⟨z', -, e⟩ := (eF _).mp h2
    obtain ⟨e1, e2⟩ := pair_iff.mp e
    exact ⟨z.1, h1, by rw [e2, ← e1]⟩
  · rintro ⟨z, hz, rfl⟩
    have h0 := lev_transitive (V := V) _ _ hK _ hz
    have mz := lev_mono b0.le h0
    have mr : z.rank.toZFSet ∈ Lev V b := (ord_mem _ _).mpr ((rank_lt h0).trans b0)
    exact ⟨pair_lim Lb mr mz, ⟨z, mz⟩, ⟨_, mr⟩, hz, (eF _).mpr ⟨z, h0, rfl⟩, rfl⟩

/-- The traces and the list S in one set. -/
def Kp (S : ZFSet.{u}) (z : ZFSet.{u}) : Prop := KP (fam U) (typeLT Ω) z ∨ ∃ s ∈ S, s.rank < typeLT Ω ∧ z = ZFSet.pair ∅ s

theorem exists_Kp {E : Ordinal.{u}} {S : ZFSet.{u}} (hS : S ∈ Lev (fam U) E) (Sκ : ∀ s ∈ S, s.rank < typeLT Ω) : ∃ E, ∃ K ∈ Lev (fam U) E, ∀ z, z ∈ K ↔ Kp U S z := by
  have hV := (fam_normal U 0).sub
  obtain ⟨θ, r, hθ, eθ⟩ := fam_card U
  have Lκ : Order.IsSuccLimit (typeLT Ω) := by rw [← eθ]; exact isSuccLimit_ord hθ.le
  obtain ⟨E0, K, hK, eK⟩ := exists_K hV Lκ
  let ν := Order.succ (max (max E0.card E.card) ℵ₀)
  have ν0 : ℵ₀ < ν := (le_max_right _ _).trans_lt (Order.lt_succ _)
  let b := ν.ord
  have Lb : Order.IsSuccLimit b := isSuccLimit_ord ν0.le
  have b0 : E0 < b := lt_ord.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _))
  have b1 : E < b := lt_ord.mpr (((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _))
  have t := lev_transitive (V := fam U) b
  have mK := lev_mono b0.le hK
  have mS := lev_mono b1.le hS
  have m0 : (∅ : ZFSet.{u}) ∈ Lev (fam U) b := by simpa using (ord_mem (V := fam U) b 0).mpr Lb.bot_lt
  obtain ⟨P, hP, eP⟩ := Dl.cut (V := fam U) (a := b) (Q := fun w => w ∈ K ∨ ∃ s : Lev (fam U) b, s.1 ∈ S ∧ w = ZFSet.pair ∅ s.1)
    ((Dl.memc mK 0).or (Df.ex (Q := fun (v : Fin 1 → Lev (fam U) b) (s : Lev (fam U) b) => s.1 ∈ S ∧ (v 0).1 = ZFSet.pair ∅ s.1)
      ((Dl.memc mS 1).and (((Dl.pair t (0 : Fin 3) 2 1).fix (⟨∅, m0⟩ : Lev (fam U) b)).congr fun v => Iff.rfl))))
  refine ⟨_, P, hP, fun w => (eP w).trans ⟨?_, ?_⟩⟩
  · rintro ⟨-, h | ⟨s, h, rfl⟩⟩
    · exact .inl ((eK w).mp h)
    · exact .inr ⟨_, h, Sκ _ h, rfl⟩
  · rintro (h | ⟨s, h, -, rfl⟩)
    · have h := (eK w).mpr h
      exact ⟨t _ mK _ h, .inl h⟩
    · have ms := t _ mS _ h
      exact ⟨pair_lim Lb m0 ms, .inr ⟨⟨s, ms⟩, h, rfl⟩⟩

end Main

end Mix
end LogicUnity.CrossRepo.MainCoitPart
