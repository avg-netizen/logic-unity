import LogicUnity.CrossRepo.RoadCrossRootMainCoitLowCond
import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndMain
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbElem

/-!
# Condensation of a level with a normal measure

ω·δ = δ, κ < δ, V is normal on κ for the sets and functions in L_δ[V], and X ⊆ L_δ[V] has witnesses for the bounded formulas (`Sub1`). There is no condition on the ordinals in X.

`kap_in`: κ ∈ X. `condensation_normal`: **the collapse of X is L_d[V'] with ω·d = d, V' the image of V ∩ X, and V' is normal on κ', the image of κ, for the sets and functions in L_d[V']**; κ' ≤ κ.
`same_iff`: the two readings. If all ordinals below κ are in X then κ' = κ and L_d[V'] = L_d[V], with the same measure. If κ' < κ then κ', as a set, is in V' and not in V: **the measure is another one**.
`same_long`: if κ' = κ and d is at least κ⁺ of L[V'], the measure is the same, whatever X is.
`small_part`: X with κ' < κ exist for all δ (κ is uncountable): each countable X.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Low
open Set Ordinal FirstOrder Cardinal
open Rel Dir Dir.Cld Str Cert
open Stg (Sub1 strX mos mem_mos mos_fix mos_rank imgV)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-- An ordinal, with bounded quantifiers. -/
theorem bd_ord : Bd.{u+1} 1 fun S x => (∀ a, S.E a (x 0) → ∀ b, S.E b a → S.E b (x 0)) ∧ ∀ a, S.E a (x 0) → ∀ b, S.E b a → ∀ c, S.E c b → S.E c a := by bdf

theorem ord_of {x : ZFSet.{u}} (h : (∀ a, a ∈ x → ∀ b, b ∈ a → b ∈ x) ∧ ∀ a, a ∈ x → ∀ b, b ∈ a → ∀ c, c ∈ b → c ∈ a) : ∃ o : Ordinal.{u}, x = o.toZFSet := by
  have : x.IsOrdinal := ⟨fun a ha b hb => h.1 a ha b hb, fun {a b c} h1 h2 h3 => h.2 c h3 b h2 a h1⟩
  exact ⟨_, this.toZFSet_rank_eq.symm⟩
theorem ord_is (o : Ordinal.{u}) : (∀ a, a ∈ o.toZFSet → ∀ b, b ∈ a → b ∈ o.toZFSet) ∧ ∀ a, a ∈ o.toZFSet → ∀ b, b ∈ a → ∀ c, c ∈ b → c ∈ a := by
  have h := ZFSet.isOrdinal_toZFSet o
  exact ⟨fun a ha b hb => h.mem_trans hb ha, fun a ha b hb c hc => (h.mem ha).mem_trans hc hb⟩

section One
variable {V X : Set ZFSet.{u}} {δ : Ordinal.{u}} (hδ : Omc δ) (w : Sub1 V (Lev V δ) X)
include w

theorem sat_all {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (hQ : Bd n Q) (v : Fin n → ZFSet.{u}) (hv : ∀ i, v i ∈ X) :
    Q (ZV (imgV V X)) (fun i => mos X (v i)) ↔ Q (ZV V) v := by
  obtain ⟨φ, e⟩ := hQ
  rw [e, e]; exact sat_low (lev_transitive δ) w.1 (wit_sub1 w _) φ (wit_sub1 w _) v hv

/-- The inverse of the collapse goes from ordinals to ordinals. -/
theorem back_ord {x : ZFSet.{u}} (hx : x ∈ X) {o : Ordinal.{u}} (e : mos X x = o.toZFSet) : ∃ a < δ, x = a.toZFSet := by
  have := (sat_all w bd_ord ![x] fun i => by rw [Subsingleton.elim i 0]; exact hx).mp (by
    change (∀ a, a ∈ mos X x → ∀ b, b ∈ a → b ∈ mos X x) ∧ ∀ a, a ∈ mos X x → ∀ b, b ∈ a → ∀ c, c ∈ b → c ∈ a
    rw [e]; exact ord_is o)
  obtain ⟨a, rfl⟩ := ord_of this
  exact ⟨a, (ord_mem _ _).mp (w.1 hx), rfl⟩

include hδ in
/-- **ω·d = d.** -/
theorem cond_omc {d : Ordinal.{u}} (h : Cnd V X δ d) : Omc d := by
  refine omc_iff.mpr ⟨h.limit.bot_lt, fun o ho k => ?_⟩
  obtain ⟨x, hx, e⟩ := (h.lev _).mp ((ord_mem (V := imgV V X) d o).mpr ho)
  obtain ⟨a, ha, rfl⟩ := back_ord w hx e
  obtain ⟨φ, hφ⟩ := bd_ap.{u} k
  have b : Bd.{u+1} 2 fun S x => φ.Sat S x ∧ ((∀ a, S.E a (x 1) → ∀ b, S.E b a → S.E b (x 1)) ∧ ∀ a, S.E a (x 1) → ∀ b, S.E b a → ∀ c, S.E c b → S.E c a) := Bd.and ⟨φ, fun _ _ => Iff.rfl⟩ (by bdf)
  obtain ⟨g, g1, g2, g3⟩ := w.wit b ![a.toZFSet] (fun i => by rw [Subsingleton.elim i 0]; exact hx)
    ⟨(a + ω ^ k).toZFSet, (ord_mem _ _).mpr (hδ.add ha k), (hφ V _).mp (ap_exists k a), ord_is _⟩
  obtain ⟨g', eg⟩ : ∃ g' : Ordinal.{u}, mos X g = g'.toZFSet := by
    obtain ⟨c, hc⟩ := ord_of g3
    have hc : g = c.toZFSet := hc
    exact ⟨_, (Stg.mos_ord X (hc ▸ ZFSet.isOrdinal_toZFSet c : g.IsOrdinal)).toZFSet_rank_eq.symm⟩
  have g2 : φ.Sat (ZV V) ![a.toZFSet, g] := by
    have e : (Fin.snoc ![a.toZFSet] g : Fin 2 → ZFSet.{u}) = ![a.toZFSet, g] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    exact Eq.mp (congrArg (φ.Sat (ZV V)) e) g2
  have q := (sat_all w ⟨φ, fun _ _ => Iff.rfl⟩ ![a.toZFSet, g] (Fin.forall_fin_two.mpr ⟨hx, g1⟩)).mpr g2
  have q : Dir.Cld.Ap k (mos X a.toZFSet) (mos X g) := (hφ (imgV V X) fun i => mos X (![a.toZFSet, g] i)).mpr q
  rw [e, eg] at q
  exact (ap_sound k _ _ q).trans_lt ((ord_mem _ _).mp (eg ▸ (h.lev _).mpr ⟨g, g1, rfl⟩))
end One

section Normal
variable {V X : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (hδ : Omc δ) (κδ : κ < δ) (H : NormalAt V κ δ) (w : Sub1 V (Lev V δ) X)
include hδ κδ H

/-- The sets of V in L_δ[V] are not bounded in κ. -/
theorem unbdd {x : ZFSet.{u}} (hx : x ∈ Lev V δ) (hV : x ∈ V) {a : Ordinal.{u}} (ha : a < κ) : ∃ b ∈ x, a.toZFSet ∈ b := by
  by_contra no
  push Not at no
  have k : (od V κδ).1 ∈ Lev V δ := (od V κδ).2
  obtain ⟨b, hb, m⟩ := lev_lt hδ.limit k
  have ta : ZFSet.sep (fun x => a.toZFSet ∈ x) κ.toZFSet ∈ Lev V δ := by
    have m' := lev_mono (le_max_left b (Order.succ κ)) m
    have ma : a.toZFSet ∈ Lev V (max b (Order.succ κ)) := (ord_mem _ _).mpr ((ha.trans (Order.lt_succ κ)).trans_le (le_max_right _ _))
    obtain ⟨y, h1, h2⟩ := Dl.cut (V := V) (a := max b (Order.succ κ)) (Q := fun z => z ∈ κ.toZFSet ∧ a.toZFSet ∈ z)
      ((PlainMeas.Jh.df_mem (.vr ⟨0, fun _ => rfl⟩) (.con m')).and (PlainMeas.Jh.df_mem (.con ma) (.vr ⟨0, fun _ => rfl⟩)))
    have : y = ZFSet.sep (fun x => a.toZFSet ∈ x) κ.toZFSet := ZFSet.ext fun z => by
      rw [h2, ZFSet.mem_sep]; exact ⟨fun h => h.2, fun h => ⟨lev_transitive _ _ m' _ h.1, h⟩⟩
    exact lev_mono (Order.succ_le_of_lt (max_lt hb (hδ.limit.succ_lt κδ))) (this ▸ h1)
  have := H.inter x hx _ ta hV (H.tail a ha)
  rw [show x ∩ ZFSet.sep (fun x => a.toZFSet ∈ x) κ.toZFSet = ∅ from (ZFSet.eq_empty _).mpr fun z hz => by
    rw [ZFSet.mem_inter, ZFSet.mem_sep] at hz; exact no z hz.1 hz.2.2] at this
  exact H.empty this

include w

/-- **κ is in X.** -/
theorem kap_in : κ.toZFSet ∈ X := by
  have b0 : Bd.{u+1} 1 fun S x => S.P (x 0) := by bdf
  obtain ⟨x, hx, hV⟩ := w.wit b0 (Fin.elim0 : Fin 0 → ZFSet.{u}) (fun i => i.elim0) ⟨κ.toZFSet, (ord_mem _ _).mpr κδ, kap_big H hδ.1⟩
  have hV : x ∈ V := hV
  have b1 : Bd.{u+1} 2 fun S x => (∀ a, S.E a (x 1) → ∀ b, S.E b a → S.E b (x 1)) ∧ (∀ a, S.E a (x 0) → S.E a (x 1)) ∧ ∀ a, S.E a (x 1) → ∃ b, S.E b (x 0) ∧ S.E a b := by bdf
  obtain ⟨o, ho, o1, o2, o3⟩ := w.wit b1 ![x] (fun i => by rw [Subsingleton.elim i 0]; exact hx) ⟨κ.toZFSet, (ord_mem _ _).mpr κδ, (ord_is κ).1, fun a ha => H.sub x hV ha, fun a ha => by
    obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha; exact unbdd hδ κδ H (w.1 hx) hV hc⟩
  have o1 : ∀ a, a ∈ o → ∀ b, b ∈ a → b ∈ o := o1
  have o2 : ∀ a, a ∈ x → a ∈ o := o2
  have o3 : ∀ a, a ∈ o → ∃ b, b ∈ x ∧ a ∈ b := o3
  have : o = κ.toZFSet := by
    ext z
    constructor
    · intro hz; obtain ⟨b, h1, h2⟩ := o3 z hz; exact (ord_is κ).1 _ (H.sub x hV h1) _ h2
    · intro hz
      obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      obtain ⟨b, h1, h2⟩ := unbdd hδ κδ H (w.1 hx) hV hc
      exact o1 _ (o2 b h1) _ h2
  exact this ▸ ho

/-- **Condensation, with a normal measure.** -/
theorem condensation_normal : ∃ d κ' : Ordinal.{u}, Cnd V X δ d ∧ Omc d ∧ mos X κ.toZFSet = κ'.toZFSet ∧ κ' ≤ κ ∧ κ' < d ∧ NormalAt (imgV V X) κ' d := by
  obtain ⟨L, hL⟩ := condensation_low.{u}
  obtain ⟨d, h⟩ := hL V X δ hδ w.1 (wit_sub1 w L)
  have kX := kap_in hδ κδ H w
  obtain ⟨κ', ek⟩ : ∃ κ' : Ordinal.{u}, mos X κ.toZFSet = κ'.toZFSet := ⟨_, (Stg.mos_ord X (ZFSet.isOrdinal_toZFSet κ)).toZFSet_rank_eq.symm⟩
  have κκ : κ' ≤ κ := by
    have := mos_rank X κ.toZFSet
    rwa [ek, Ordinal.rank_toZFSet, Ordinal.rank_toZFSet] at this
  have κd : κ' < d := (ord_mem _ _).mp (ek ▸ (h.lev _).mpr ⟨_, kX, rfl⟩)
  refine ⟨d, κ', h, cond_omc hδ w h, ek, κκ, κd, ?_⟩
  let j : X → Lev (imgV V X) d := fun x => ⟨mos X x.1, (h.lev _).mpr ⟨x.1, x.2, rfl⟩⟩
  have hj : Dir.Bdd V (imgV V X) j := fun n φ x => (sat_all w ⟨φ, fun _ _ => Iff.rfl⟩ (fun i => (x i).1) fun i => (x i).2).symm
  refine normalAt_of_nr ?_ ?_ h.limit κd fun o ho => ?_
  · rintro _ ⟨x, hx, xV, rfl⟩ z hz
    obtain ⟨y, h1, h2, rfl⟩ := mem_mos.mp hz
    rw [← ek]; exact mem_mos.mpr ⟨y, H.sub x xV h1, h2, rfl⟩
  · rintro _ ⟨x, hx, xV, rfl⟩; exact (h.lev _).mpr ⟨x, hx, rfl⟩
  -- a level at a limit, with κ and the ordinal for o
  obtain ⟨x, hx, ex⟩ := (h.lev _).mp ((ord_mem (V := imgV V X) d o).mpr ho)
  obtain ⟨a, ha, rfl⟩ := back_ord w hx ex
  obtain ⟨Θ, h1, h2, h3⟩ := exists_lvF.{u}
  have B0 : Bd.{u+1} 5 fun S x => (S.E (x 0) (x 4) ∧ S.E (x 1) (x 4) ∧ ∀ y, S.E y (x 4) → ∃ v, S.E v (x 4) ∧ S.E v (x 3) ∧ S.E y v) ∧ Θ.Sat S ![x 4, x 3, x 2] :=
    Bd.and (by bdf) ((Bd.rename (Q := fun S x => Θ.Sat S x) ⟨Θ, fun _ _ => Iff.rfl⟩ ![4, 3, 2]).congr fun S x => iff_of_eq (congrArg _ (funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩))))
  let R (S : Str.{u+1}) (a k B Y z : S.M) : Prop := (S.E a z ∧ S.E k z ∧ ∀ y, S.E y z → ∃ v, S.E v z ∧ S.E v Y ∧ S.E y v) ∧ Θ.Sat S ![z, Y, B]
  have B1 : Bd.{u+1} 4 fun S x => ∃ z, S.E z (x 3) ∧ R S (x 0) (x 1) (x 2) (x 3) z := Bd.ex (Q := fun S x z => R S (x 0) (x 1) (x 2) (x 3) z) ⟨3, fun _ _ => rfl⟩ B0
  have B2 : Bd.{u+1} 3 fun S x => ∃ Y, S.E Y (x 2) ∧ ∃ z, S.E z Y ∧ R S (x 0) (x 1) (x 2) Y z := Bd.ex (Q := fun S x Y => ∃ z, S.E z Y ∧ R S (x 0) (x 1) (x 2) Y z) ⟨2, fun _ _ => rfl⟩ B1
  obtain ⟨z, hz, Y, hY, B, hB, zX, YX, BX, r⟩ : ∃ z, z ∈ X ∧ ∃ Y, Y ∈ X ∧ ∃ B, B ∈ X ∧ True ∧ True ∧ True ∧ R (ZV V) a.toZFSet κ.toZFSet B Y z := by
    let D := max a κ + ω
    have lD : D < δ := by simpa using hδ.add (max_lt ha κδ) 1
    have LD : Order.IsSuccLimit D := isSuccLimit_add _ isSuccLimit_omega0
    have aD : max a κ < D := lt_add_of_pos_right _ omega0_pos
    obtain ⟨z, hz, Y, hY, B, hB, kz, l⟩ := h3 V δ hδ D lD
    have r : R (ZV V) a.toZFSet κ.toZFSet B Y z := by
      refine ⟨⟨(kz _).mpr ((ord_mem _ _).mpr ((le_max_left _ _).trans_lt aD)), (kz _).mpr ((ord_mem _ _).mpr ((le_max_right _ _).trans_lt aD)), fun y hy => ?_⟩, (h1 V z Y B).mpr l⟩
      obtain ⟨b, hb, k⟩ := mem_lev.mp ((kz y).mp hy)
      -- L_{b+1}[V] is in Y
      obtain ⟨v, v1, v2⟩ := lev_set V (Order.succ b)
      have vz : v ∈ z := (kz _).mpr (lev_mono (Order.succ_le_of_lt (LD.succ_lt hb)) v1)
      have := (l.2.2.2 ⟨z, l.1.1.tr _ l.2.1 _ l.2.2.1⟩ l.2.2.1 ⟨v, l.1.1.tr _ (l.1.1.tr _ l.2.1 _ l.2.2.1) _ vz⟩).mp vz
      obtain ⟨u, u1, u2, u3⟩ := this
      obtain ⟨β, kβ⟩ := h2 V u.1 Y B ⟨l.1, l.2.1, u1, l.2.2.2⟩
      have cv := crt_sound l.1.1 u3
      rw [PlainMeas.Jh.fd_eq (U := Lev V β) kβ (lev_transitive _), ← lev_succ] at cv
      refine ⟨u.1, u2, u1, (kβ y).mpr ?_⟩
      have : Order.succ b ≤ β := by
        by_contra c
        have c := not_le.mp c
        have m : v ∈ Lev V (Order.succ b) := lev_mono (Order.succ_le_of_lt c) cv
        exact ZFSet.mem_irrefl v ((v2 v).mpr m)
      exact lev_mono this (by rw [lev_succ]; exact k)
    have xx : ∀ i, (![a.toZFSet, κ.toZFSet] : Fin 2 → ZFSet.{u}) i ∈ X := Fin.forall_fin_two.mpr ⟨hx, kX⟩
    obtain ⟨B', b1, Y', y1, y2⟩ := w.wit B2 ![a.toZFSet, κ.toZFSet] xx ⟨B, hB, Y, l.2.1, z, l.2.2.1, r⟩
    obtain ⟨Y'', c1, z', z1, z2⟩ := w.wit B1 ![a.toZFSet, κ.toZFSet, B'] (Fin.forall_fin_succ.mpr ⟨hx, Fin.forall_fin_two.mpr ⟨kX, b1⟩⟩) ⟨Y', lev_transitive δ _ (w.1 b1) _ y1, y2⟩
    obtain ⟨z'', d1, d2⟩ := w.wit B0 ![a.toZFSet, κ.toZFSet, B', Y''] (Fin.forall_fin_succ.mpr ⟨hx, Fin.forall_fin_succ.mpr ⟨kX, Fin.forall_fin_two.mpr ⟨b1, c1⟩⟩⟩)
      ⟨z', lev_transitive δ _ (w.1 c1) _ z1, z2⟩
    exact ⟨z'', d1, Y'', c1, B', b1, trivial, trivial, trivial, d2⟩
  obtain ⟨⟨r1, r2, r3⟩, r4⟩ := r
  have r1 : a.toZFSet ∈ z := r1
  have r2 : κ.toZFSet ∈ z := r2
  have r3 : ∀ y, y ∈ z → ∃ v, v ∈ z ∧ v ∈ Y ∧ y ∈ v := r3
  have l := (h1 V z Y B).mp r4
  obtain ⟨D, kD⟩ := h2 _ _ _ _ l
  have κD : κ < D := (ord_mem _ _).mp ((kD _).mp r2)
  have LD : Order.IsSuccLimit D := ⟨not_isMin_iff.mpr ⟨κ, κD⟩, Order.isSuccPrelimit_iff_succ_lt.mpr fun b hb => by
    obtain ⟨v, v1, v2, v3⟩ := r3 _ ((kD _).mpr ((ord_mem _ _).mpr hb))
    obtain ⟨β, kβ⟩ := h2 V v Y B ⟨l.1, l.2.1, v2, l.2.2.2⟩
    have bβ : b < β := (ord_mem _ _).mp ((kβ _).mp v3)
    refine (Order.succ_le_of_lt bβ).trans_lt (not_le.mp fun c => ZFSet.mem_irrefl v ((kβ v).mpr (lev_mono c ((kD v).mp v1))))⟩
  have Dδ : D ≤ δ := le_of_forall_lt fun b hb => (ord_mem _ _).mp (lev_transitive (V := V) δ _ (w.1 hz) _ ((kD _).mpr ((ord_mem _ _).mpr hb)))
  have q := nr_of_normal H LD κD Dδ
  -- its image
  have r4' := (sat_all w ⟨Θ, fun _ _ => Iff.rfl⟩ ![z, Y, B] (Fin.forall_fin_succ.mpr ⟨hz, Fin.forall_fin_two.mpr ⟨hY, hB⟩⟩)).mpr r4
  have e : (fun i => mos X (![z, Y, B] i)) = ![mos X z, mos X Y, mos X B] := funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩)
  rw [e] at r4'
  obtain ⟨D', kD'⟩ := h2 _ _ _ _ ((h1 _ _ _ _).mp r4')
  have κD' : κ' < D' := (ord_mem _ _).mp ((kD' _).mp (ek ▸ mem_mos.mpr ⟨_, r2, kX, rfl⟩))
  have oD' : o < D' := (ord_mem _ _).mp ((kD' _).mp (ex ▸ mem_mos.mpr ⟨_, r1, hx, rfl⟩))
  have D'd : D' < d := by
    refine not_le.mp fun c => ZFSet.mem_irrefl (mos X z) ((kD' _).mpr (lev_mono c ((h.lev _).mpr ⟨z, hz, rfl⟩)))
  refine ⟨D', κD', oD', D'd, ?_⟩
  have eB : Lev V D = {y | y ∈ z} := Set.ext fun y => (kD y).symm
  have eB' : Lev (imgV V X) D' = {y | y ∈ mos X z} := Set.ext fun y => (kD' y).symm
  have key {X Y : Set ZFSet.{u}} {W : Set ZFSet.{u}} (e : X = Y) {k : ZFSet.{u}} (h : k ∈ X) (h' : k ∈ Y) : NrX W X ⟨k, h⟩ ↔ NrX W Y ⟨k, h'⟩ := by subst e; exact Iff.rfl
  have q1 := (key eB (od V κD).2 r2).mp q
  have tB : Trans' {y | y ∈ (⟨z, hz⟩ : X).1} := eB ▸ lev_transitive D
  have q2 := (ud_nr.transfer hj (B := ⟨z, hz⟩) tB (fun _ => ⟨κ.toZFSet, kX⟩) fun _ => r2).mp q1
  have q3 : κ'.toZFSet ∈ mos X z := ek ▸ mem_mos.mpr ⟨_, r2, kX, rfl⟩
  refine (key eB' (od (imgV V X) κD').2 q3).mpr ?_
  convert q2 using 1
  exact Subtype.ext ek.symm

/-- **When is it the same measure?** -/
theorem same_iff {d κ' : Ordinal.{u}} (h : Cnd V X δ d) (ek : mos X κ.toZFSet = κ'.toZFSet) :
    ((∀ a < κ, a.toZFSet ∈ X) → κ' = κ ∧ (∀ x ∈ Lev (imgV V X) d, x ∈ imgV V X ↔ x ∈ V) ∧ ∀ a ≤ d, Lev (imgV V X) a = Lev V a) ∧
    (κ' < κ → κ'.toZFSet ∈ imgV V X ∧ κ'.toZFSet ∉ V ∧ κ'.toZFSet ∈ Lev (imgV V X) d ∧ κ'.toZFSet ∈ Lev V d) := by
  have kX := kap_in hδ κδ H w
  refine ⟨fun low => ⟨?_, same_measure h w.1 H.sub low (wit_sub1 w _) kX⟩, fun l => ?_⟩
  · have := fix_low H.sub low kX fun _ h => h
    exact Ordinal.toZFSet_injective (ek.symm.trans this)
  · have κd : κ' < d := (ord_mem _ _).mp (ek ▸ (h.lev _).mpr ⟨_, kX, rfl⟩)
    refine ⟨⟨_, kX, kap_big H hδ.1, ek⟩, fun hV => ?_, (ord_mem _ _).mpr κd, (ord_mem _ _).mpr κd⟩
    obtain ⟨b, h1, h2⟩ := unbdd hδ κδ H ((ord_mem _ _).mpr (κd.trans_le h.le)) hV l
    exact ZFSet.mem_irrefl _ ((ord_is κ').1 b h1 _ h2)

/-- **Long parts have the same measure**, if κ does not move. -/
theorem same_long (hc : Closed κ) {d : Ordinal.{u}} (n : NormalAt (imgV V X) κ d) (h : Cnd V X δ d) (l : Bnd.plus (imgV V X) κ ≤ d) (l' : Bnd.plus V κ ≤ δ) (a : Ordinal.{u}) :
    Lev (imgV V X) a = Lev V a ∧ ∀ y ∈ Lev (imgV V X) a, y ∈ imgV V X ↔ y ∈ V :=
  (Bnd.same_plus hc n H l l' h.limit.bot_lt hδ.1).1 a

omit w in
/-- **Parts in which κ moves exist** for each such δ, if κ is not countable. -/
theorem small_part (big : ℵ₀ < κ.card) {P : Set ZFSet.{u}} (hP : P ⊆ Lev V δ) (cP : P.Countable) : ∃ X, P ⊆ X ∧ Sub1 V (Lev V δ) X ∧ ∃ d κ' : Ordinal.{u}, Cnd V X δ d ∧ Omc d ∧ mos X κ.toZFSet = κ'.toZFSet ∧
    κ' < κ ∧ κ' < d ∧ NormalAt (imgV V X) κ' d ∧ κ'.toZFSet ∈ imgV V X ∧ κ'.toZFSet ∉ V := by
  obtain ⟨X, h1, h2, h3⟩ := exists_hull V (omega0_le_of_isSuccLimit hδ.limit) hP cP
  have w := h3.sub1 (lev_transitive δ)
  obtain ⟨d, κ', c, o, ek, κκ, κd, n⟩ := condensation_normal hδ κδ H w
  have lt : κ' < κ := by
    refine lt_of_le_of_ne κκ fun e => ?_
    subst e
    -- the elements of κ' are images of elements of X
    have cc : (Iio κ').Countable := by
      have : (mos X '' X).Countable := h2.image _
      refine Countable.mono (s₂ := Ordinal.toZFSet ⁻¹' (mos X '' X)) (fun a ha => ?_) (this.preimage Ordinal.toZFSet_injective)
      have ha' : a.toZFSet ∈ mos X κ'.toZFSet := by rw [ek]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ha
      obtain ⟨y, -, h, e⟩ := mem_mos.mp ha'
      exact ⟨y, h, e⟩
    have := cc.le_aleph0
    rw [Cardinal.mk_Iio_ordinal] at this
    exact absurd big (not_lt.mpr (Cardinal.lift_le_aleph0.mp this))
  have := (same_iff hδ κδ H w c ek).2 lt
  exact ⟨X, h1, w, d, κ', c, o, ek, lt, κd, n, this.1, this.2.1⟩
end Normal

end LogicUnity.CrossRepo.MainCoitPart.Low
