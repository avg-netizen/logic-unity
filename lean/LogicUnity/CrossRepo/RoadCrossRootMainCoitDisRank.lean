import LogicUnity.CrossRepo.RoadCrossRootMainCoitSamUnif

/-!
# The rank function of a level, as a set

`RkG F`: F consists of pairs (u, rank u), and with u it has all elements of u. This is one bounded formula (`rf_iff`, `bd_rf`). `rank_graph`: **for each d the function u ↦ rank u on L_d[V] is an element of some L_E[V].**
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz Goo gc nu ev vt)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Dis

/-- The pair (u, rank u). -/
noncomputable def rp (u : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair u u.rank.toZFSet

/-- F is a part of the rank function, and its domain is transitive. -/
def RkG (F : ZFSet.{u}) : Prop := ∀ w ∈ F, ∃ u, w = rp u ∧ ∀ v ∈ u, rp v ∈ F

/-- The same inside a structure; H bounds the quantifiers. -/
def Rf (S : Str.{v}) (H F : S.M) : Prop := ∀ w, S.E w F → ∃ u, S.E u H ∧ ∃ o, S.E o H ∧ S.Pr w u o ∧ (∀ v, S.E v u → ∃ o', S.E o' o ∧ S.Vl F v o') ∧
  (∀ o', S.E o' o → ∃ v, S.E v u ∧ ∃ o'', S.E o'' H ∧ S.Vl F v o'' ∧ (S.E o' o'' ∨ o' = o'')) ∧ ∀ t, S.E t o → ∀ t', S.E t' t → S.E t' o

theorem bd_rf : Bd.{v} 2 fun S x => Rf S (x 0) (x 1) := by unfold Rf; bdp

theorem rp_eq {F : ZFSet.{u}} (h : RkG F) {u o : ZFSet.{u}} (m : ZFSet.pair u o ∈ F) : o = u.rank.toZFSet := by
  obtain ⟨u', e, -⟩ := h _ m
  obtain ⟨rfl, e⟩ := Tru.pair_iff.mp e
  exact e

theorem rf_iff {V : Set ZFSet.{u}} {H F : ZFSet.{u}} (tH : ∀ x ∈ H, ∀ y ∈ x, y ∈ H) (FH : ∀ w ∈ F, w ∈ H) : Rf (ZV V) H F ↔ RkG F := by
  have parts {a b : ZFSet.{u}} (h : ZFSet.pair a b ∈ H) : a ∈ H ∧ b ∈ H := by
    have t : Trans' {z | z ∈ H} := tH
    have h1 : ({a} : ZFSet.{u}) ∈ H := t _ h _ (by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl)
    exact ⟨t _ h1 _ (ZFSet.mem_singleton.mpr rfl), right_mem t h⟩
  constructor
  · intro h
    have key : ∀ u : ZFSet.{u}, ∀ o, ZFSet.pair u o ∈ F → o = u.rank.toZFSet ∧ ∀ v ∈ u, rp v ∈ F := by
      intro u
      induction u using ZFSet.inductionOn with
      | _ u ih =>
      intro o m
      obtain ⟨u', -, o1, -, e, h1, h2, h3⟩ := h _ m
      obtain ⟨rfl, rfl⟩ := Tru.pair_iff.mp (prZ.mp e)
      have h1' : ∀ v ∈ u, v.rank.toZFSet ∈ o ∧ rp v ∈ F := fun v hv => by
        obtain ⟨o', ho, k⟩ := h1 v hv
        have k := vlZ.mp k
        obtain ⟨rfl, -⟩ := ih v hv _ k
        exact ⟨ho, k⟩
      refine ⟨?_, fun v hv => (h1' v hv).2⟩
      ext t
      rw [Ordinal.mem_toZFSet_iff]
      constructor
      · intro ht
        obtain ⟨v, hv, o', -, k, l⟩ := h2 t ht
        obtain ⟨rfl, -⟩ := ih v hv _ (vlZ.mp k)
        have lv := ZFSet.rank_lt_of_mem (show v ∈ u from hv)
        rcases l with l | l
        · obtain ⟨a, ha, e⟩ := Ordinal.mem_toZFSet_iff.mp (show t ∈ v.rank.toZFSet from l); exact ⟨a, ha.trans lv, e⟩
        · exact ⟨_, lv, l.symm⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨v, hv, k⟩ := ZFSet.lt_rank_iff.mp ha
        rcases k.lt_or_eq with l | rfl
        · exact h3 _ (h1' v hv).1 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
        · exact (h1' v hv).1
    intro w hw
    obtain ⟨u, -, o, -, e, -⟩ := h w hw
    have e := prZ.mp e
    obtain ⟨rfl, k⟩ := key u o (e ▸ hw)
    exact ⟨u, e, k⟩
  · intro h w hw
    obtain ⟨u, rfl, k⟩ := h w hw
    have p := parts (FH _ hw)
    refine ⟨u, p.1, _, p.2, prZ.mpr rfl, fun v hv => ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr (ZFSet.rank_lt_of_mem hv), vlZ.mpr (k v hv)⟩, fun o' ho => ?_, fun t ht t' ht' => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show o' ∈ u.rank.toZFSet from ho)
      obtain ⟨v, hv, l⟩ := ZFSet.lt_rank_iff.mp ha
      refine ⟨v, hv, _, (parts (FH _ (k v hv))).2, vlZ.mpr (k v hv), ?_⟩
      rcases l.lt_or_eq with l | rfl
      · exact .inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
      · exact .inr rfl
    · obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show t ∈ u.rank.toZFSet from ht)
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (show t' ∈ a.toZFSet from ht')
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hb.trans ha)

section Exists
variable {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet)
include hV

/-- **The rank function on L_d[V]** is in the hierarchy. -/
theorem rank_graph (d : Ordinal.{u}) : ∃ E, ∃ F ∈ Lev V E, ∀ w, w ∈ F ↔ ∃ u ∈ Lev V d, w = rp u := by
  let ν := Order.succ (max (max d.card κ.card) ℵ₀)
  let β := ν.ord
  let μ := (Order.succ β.card).ord
  have ν0 : ℵ₀ < ν := (le_max_right _ _).trans_lt (Order.lt_succ _)
  have dβ : d < β := lt_ord.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _))
  have κβ : κ < β := lt_ord.mpr (((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _))
  have Lβ : Order.IsSuccLimit β := isSuccLimit_ord ν0.le
  have inf : ω ≤ β := by rw [← Cardinal.ord_aleph0]; exact Cardinal.ord_le_ord.mpr ν0.le
  have βμ : β < μ := lt_ord.mpr (Order.lt_succ _)
  have Lμ : Order.IsSuccLimit μ := isSuccLimit_ord (by simpa [β] using ν0.le.trans (Order.le_succ _))
  have mH : lz V β ∈ Lev V μ := lev_mono (Lμ.succ_lt βμ).le (Tru.lz_mem V β)
  have tH : ∀ x ∈ lz V β, ∀ y ∈ x, y ∈ lz V β := (Tru.goo_lz Lβ).tr
  have up {z : ZFSet.{u}} (h : z ∈ Lev V β) : z ∈ Lev V μ := lev_mono βμ.le h
  have small {F : ZFSet.{u}} (h : F ∈ Lev V (Order.succ μ)) (k : ∀ w ∈ F, w ∈ lz V β) : F ∈ Lev V μ := small_part hV inf κβ.le h fun z hz => (Tru.mem_lz V β).mp (k z hz)
  obtain ⟨F, hF, eF⟩ := Dl.cut (V := V) (a := μ) (Q := fun w => w ∈ lz V β ∧ ∃ F' : Lev V μ, (∀ w' : Lev V μ, w'.1 ∈ F'.1 → w'.1 ∈ lz V β) ∧ Rf (ZV V) (lz V β) F'.1 ∧ w ∈ F'.1)
    ((Dl.memc mH 0).and (Df.ex (Q := fun (v : Fin 1 → Lev V μ) (F' : Lev V μ) => (∀ w' : Lev V μ, w'.1 ∈ F'.1 → w'.1 ∈ lz V β) ∧ Rf (ZV V) (lz V β) F'.1 ∧ (v 0).1 ∈ F'.1)
      ((Df.all (Q := fun (v : Fin 2 → Lev V μ) (w' : Lev V μ) => w'.1 ∈ (v 1).1 → w'.1 ∈ lz V β) ((Dl.mem 2 1).imp (Dl.memc mH 2))).and
        ((((((bd_rf.{u+1}.dl (V := V) μ).rename (![2, 1] : Fin 2 → Fin 3)).fix (⟨_, mH⟩ : Lev V μ)).congr fun v => Iff.rfl)).and (Dl.mem 0 1)))))
  have eF' (w) : w ∈ F ↔ ∃ F' ∈ Lev V μ, (∀ w ∈ F', w ∈ lz V β) ∧ RkG F' ∧ w ∈ F' := by
    rw [eF]
    constructor
    · rintro ⟨-, -, ⟨F', m⟩, h1, h2, h3⟩
      have h1 : ∀ w ∈ F', w ∈ lz V β := fun w hw => h1 ⟨w, lev_transitive (V := V) μ _ m _ hw⟩ hw
      exact ⟨F', m, h1, (rf_iff tH h1).mp h2, h3⟩
    · rintro ⟨F', m, h1, h2, h3⟩
      exact ⟨lev_transitive (V := V) μ _ m _ h3, h1 _ h3, ⟨F', m⟩, fun w hw => h1 _ hw, (rf_iff tH h1).mpr h2, h3⟩
  have sF : ∀ w ∈ F, w ∈ lz V β := fun w hw => ((eF w).mp hw).2.1
  have gF : RkG F := fun w hw => by
    obtain ⟨F', m, h1, h2, h3⟩ := (eF' w).mp hw
    obtain ⟨u, e, k⟩ := h2 w h3
    exact ⟨u, e, fun v hv => (eF' _).mpr ⟨F', m, h1, h2, k v hv⟩⟩
  have mF := small hF sF
  have rpβ {u : ZFSet.{u}} (hu : u ∈ Lev V d) : rp u ∈ Lev V β := pair_lim Lβ (lev_mono dβ.le hu) ((ord_mem _ _).mpr ((rank_lt hu).trans dβ))
  have all : ∀ u : ZFSet.{u}, u ∈ Lev V d → rp u ∈ F := by
    intro u
    induction u using ZFSet.inductionOn with
    | _ u ih =>
    intro hu
    have ih v (hv : v ∈ u) := ih v hv (lev_transitive (V := V) d _ hu _ hv)
    obtain ⟨F2, h2, e2⟩ := Dl.cut (V := V) (a := μ) (Q := fun w => w ∈ F ∨ w = rp u) ((Dl.memc mF 0).or (Dl.eqc (up (rpβ hu)) 0))
    have s2 : ∀ w ∈ F2, w ∈ lz V β := fun w hw => by
      rcases ((e2 w).mp hw).2 with h | rfl
      · exact sF w h
      · exact (Tru.mem_lz V β).mpr (rpβ hu)
    have m2 {w} (h : w ∈ F) : w ∈ F2 := (e2 w).mpr ⟨up ((Tru.mem_lz V β).mp (sF w h)), .inl h⟩
    refine (eF' _).mpr ⟨F2, small h2 s2, s2, fun w hw => ?_, (e2 _).mpr ⟨up (rpβ hu), .inr rfl⟩⟩
    rcases ((e2 w).mp hw).2 with h | rfl
    · obtain ⟨u', e, k⟩ := gF w h
      exact ⟨u', e, fun v hv => m2 (k v hv)⟩
    · exact ⟨u, rfl, fun v hv => m2 (ih v hv)⟩
  have md : lz V d ∈ Lev V μ := lev_mono (Lμ.succ_lt (dβ.trans βμ)).le (Tru.lz_mem V d)
  obtain ⟨G, hG, eG⟩ := Dl.cut (V := V) (a := μ) (Q := fun w => w ∈ F ∧ ∃ u o : Lev V μ, u.1 ∈ lz V d ∧ w = ZFSet.pair u.1 o.1) ((Dl.memc mF 0).and
    (Df.ex (Q := fun (v : Fin 1 → Lev V μ) (u : Lev V μ) => ∃ o : Lev V μ, u.1 ∈ lz V d ∧ (v 0).1 = ZFSet.pair u.1 o.1) (Df.ex (Q := fun (v : Fin 2 → Lev V μ) (o : Lev V μ) => (v 1).1 ∈ lz V d ∧ (v 0).1 = ZFSet.pair (v 1).1 o.1)
      ((Dl.memc md 1).and (Dl.pair (lev_transitive (V := V) μ) 0 1 2)))))
  refine ⟨_, G, hG, fun w => (eG w).trans ⟨?_, ?_⟩⟩
  · rintro ⟨-, h, u, o, hu, rfl⟩
    exact ⟨u.1, (Tru.mem_lz V d).mp hu, by rw [rp_eq gF h]; rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨up (rpβ hu), all u hu, ⟨u, up (lev_mono dβ.le hu)⟩, ⟨_, (ord_mem _ _).mpr ((rank_lt hu).trans (dβ.trans βμ))⟩, (Tru.mem_lz V d).mpr hu, rfl⟩

end Exists

end Dis
end LogicUnity.CrossRepo.MainCoitPart
