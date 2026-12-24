import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndMain
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldLos
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLowNormal

/-!
# A function above all functions of a short level

κ is a regular cardinal, V is a family of subsets of κ with κ ∈ V, e < κ⁺ of L[V]. `exists_dom`: **there is g : κ → κ, in L_d[V] for some d < κ⁺ of L[V], that is above each function f ∈ L_e[V] from κ to κ on a
final segment of κ.** (g(ξ) is the least bound of the values f_i(ξ), i < ξ, for a list of L_e[V] of length κ in L[V].)
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Low
open Set Ordinal FirstOrder Cardinal
open Rel Dir Dir.Cld Str Cert
open PlainMeas.Jh (Nice DFn df_mem df_eq hi_L)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-- η is above the values at ξ of the functions with index i < ξ. -/
def Bq (X : Set ZFSet.{u}) (k F ξ η : ZFSet.{u}) : Prop := ∀ i f ζ : X, i.1 ∈ ξ → ζ.1 ∈ k → ZFSet.pair i.1 f.1 ∈ F → ZFSet.pair ξ ζ.1 ∈ f.1 →
  (∀ ζ' : X, ζ'.1 ∈ k → ZFSet.pair ξ ζ'.1 ∈ f.1 → ζ'.1 = ζ.1) → ζ.1 ∈ η

theorem df_bq {V X : Set ZFSet.{u}} (N : Nice V X) {k F : ZFSet.{u}} (hk : k ∈ X) (hF : F ∈ X) : Dl V X 1 fun v => ∃ ξ η : X, ξ.1 ∈ k ∧ η.1 ∈ k ∧ (v 0).1 = ZFSet.pair ξ.1 η.1 ∧ Bq X k F ξ.1 η.1 ∧
    ∀ η' : X, η'.1 ∈ η.1 → ¬ Bq X k F ξ.1 η'.1 := by
  unfold Bq
  dl N

theorem exists_dom {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (T : Bnd.Topd V κ) (r : κ.card.IsRegular) (ek : κ.card.ord = κ) (hc : Closed κ) {e : Ordinal.{u}} (he : e < Bnd.plus V κ) :
    ∃ g ∈ Lev V (Bnd.plus V κ), ∃ G : Ordinal.{u} → Ordinal.{u}, (∀ ξ < κ, G ξ < κ) ∧ (∀ p, p ∈ g ↔ ∃ ξ < κ, p = ZFSet.pair ξ.toZFSet (G ξ).toZFSet) ∧
      ∀ f ∈ Lev V e, (∀ a y y', ZFSet.pair a y ∈ f → ZFSet.pair a y' ∈ f → y = y') → ∃ i < κ, ∀ ξ < κ, i < ξ → ∀ ζ < κ, ZFSet.pair ξ.toZFSet ζ.toZFSet ∈ f → ζ < G ξ := by
  classical
  obtain ⟨d, h1, -, -, -, on, -⟩ := Bnd.exists_onto T hc (E := 1) (x := ∅) (by simpa using (ord_mem (V := V) 1 0).mpr one_pos) he
  obtain ⟨E, F, hF, F1, F2⟩ := on
  -- a level with F, κ and L_e[V]
  let D := max (max E e) (Order.succ κ) + ω
  have LD : Order.IsSuccLimit D := isSuccLimit_add _ isSuccLimit_omega0
  have lD : max (max E e) (Order.succ κ) ≤ D := le_self_add
  have FD' : F ∈ Lev V D := lev_mono (((le_max_left _ _).trans (le_max_left _ _)).trans lD) hF
  have eD : e ≤ D := ((le_max_right _ _).trans (le_max_left _ _)).trans lD
  have κD : κ < D := (Order.lt_succ κ).trans_le ((le_max_right _ _).trans lD)
  have kD : κ.toZFSet ∈ Lev V D := (ord_mem _ _).mpr κD
  have N : Nice V (Lev V D) := (hi_L V).nice LD
  have low {o : Ordinal.{u}} (h : o < κ) : o.toZFSet ∈ Lev V D := (ord_mem _ _).mpr (h.trans κD)
  -- the bound
  let P (ξ η : Ordinal.{u}) : Prop := Bq (Lev V D) κ.toZFSet F ξ.toZFSet η.toZFSet
  have tot (ξ : Ordinal.{u}) (hξ : ξ < κ) : ∃ η < κ, P ξ η := by
    let val (i : ξ.ToType) : Ordinal.{u} := sSup {ζ | ζ < κ ∧ ∃ f, ZFSet.pair (typein (α := ξ.ToType) (· < ·) i).toZFSet f ∈ F ∧ ZFSet.pair ξ.toZFSet ζ.toZFSet ∈ f ∧
      ∀ ζ' < κ, ZFSet.pair ξ.toZFSet ζ'.toZFSet ∈ f → ζ' = ζ}
    have one {i : ξ.ToType} {ζ : Ordinal.{u}} (h : ζ < κ ∧ ∃ f, ZFSet.pair (typein (α := ξ.ToType) (· < ·) i).toZFSet f ∈ F ∧ ZFSet.pair ξ.toZFSet ζ.toZFSet ∈ f ∧
        ∀ ζ' < κ, ZFSet.pair ξ.toZFSet ζ'.toZFSet ∈ f → ζ' = ζ) : val i = ζ := by
      have : {ζ | ζ < κ ∧ ∃ f, ZFSet.pair (typein (α := ξ.ToType) (· < ·) i).toZFSet f ∈ F ∧ ZFSet.pair ξ.toZFSet ζ.toZFSet ∈ f ∧
          ∀ ζ' < κ, ZFSet.pair ξ.toZFSet ζ'.toZFSet ∈ f → ζ' = ζ} = {ζ} := by
        ext ζ'
        constructor
        · rintro ⟨h1, f', h2, h3, h4⟩
          obtain ⟨h5, f, h6, h7, h8⟩ := h
          obtain rfl := F1 _ _ _ h2 h6
          exact h8 _ h1 h3
        · rintro rfl; exact h
      change sSup _ = ζ
      rw [this, csSup_singleton]
    have hv (i) : val i < κ := by
      by_cases ne : ∃ ζ, ζ < κ ∧ ∃ f, ZFSet.pair (typein (α := ξ.ToType) (· < ·) i).toZFSet f ∈ F ∧ ZFSet.pair ξ.toZFSet ζ.toZFSet ∈ f ∧ ∀ ζ' < κ, ZFSet.pair ξ.toZFSet ζ'.toZFSet ∈ f → ζ' = ζ
      · obtain ⟨ζ, h⟩ := ne; rw [one h]; exact h.1
      · have : {ζ | ζ < κ ∧ ∃ f, ZFSet.pair (typein (α := ξ.ToType) (· < ·) i).toZFSet f ∈ F ∧ ZFSet.pair ξ.toZFSet ζ.toZFSet ∈ f ∧
            ∀ ζ' < κ, ZFSet.pair ξ.toZFSet ζ'.toZFSet ∈ f → ζ' = ζ} = ∅ := Set.eq_empty_of_forall_notMem fun ζ h => ne ⟨ζ, h⟩
        change sSup _ < κ
        rw [this, csSup_empty]; exact pos_of_gt hξ
    have sm : #ξ.ToType < κ.cof := by
      have : κ.cof = κ.card := by rw [← ek]; simpa using r.cof_ord
      rw [mk_toType, this]; exact lt_ord.mp (by rw [ek]; exact hξ)
    refine ⟨⨆ i, val i + 1, iSup_add_one_lt_of_lt_cof sm hv, fun i f ζ hi hζ h1 h2 h3 => ?_⟩
    obtain ⟨o, ho, ei⟩ := Ordinal.mem_toZFSet_iff.mp hi
    obtain ⟨z, hz, ez⟩ := Ordinal.mem_toZFSet_iff.mp hζ
    obtain ⟨j, hj⟩ : ∃ j : ξ.ToType, typein (α := ξ.ToType) (· < ·) j = o := typein_surj (α := ξ.ToType) (· < ·) (by rw [type_toType]; exact ho)
    have e : val j = z := one ⟨hz, f.1, by rw [hj, ei]; exact h1, by rw [ez]; exact h2, fun ζ' h k => by
      have := h3 ⟨_, low h⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h) k
      rw [← ez] at this; exact Ordinal.toZFSet_injective this⟩
    rw [← ez, Ordinal.toZFSet_mem_toZFSet_iff]
    refine (lt_add_one z).trans_le ?_
    rw [← e]; exact le_ciSup (f := fun i => val i + 1) (Ordinal.bddAbove_of_small) j
  let G (ξ : Ordinal.{u}) : Ordinal.{u} := sInf {η | P ξ η}
  have G1 {ξ} (h : ξ < κ) : P ξ (G ξ) := by obtain ⟨η, -, k⟩ := tot ξ h; exact csInf_mem (s := {η | P ξ η}) ⟨η, k⟩
  have G2 {ξ} (h : ξ < κ) : G ξ < κ := by obtain ⟨η, l, k⟩ := tot ξ h; exact (csInf_le' (s := {η | P ξ η}) k).trans_lt l
  obtain ⟨g, hg, kg⟩ := Dl.cut (V := V) (a := D) (Q := fun p => ∃ ξ η : Lev V D, ξ.1 ∈ κ.toZFSet ∧ η.1 ∈ κ.toZFSet ∧ p = ZFSet.pair ξ.1 η.1 ∧ Bq (Lev V D) κ.toZFSet F ξ.1 η.1 ∧
    ∀ η' : Lev V D, η'.1 ∈ η.1 → ¬ Bq (Lev V D) κ.toZFSet F ξ.1 η'.1) (df_bq N kD FD')
  have mem (p : ZFSet.{u}) : p ∈ g ↔ ∃ ξ < κ, p = ZFSet.pair ξ.toZFSet (G ξ).toZFSet := by
    rw [kg]
    constructor
    · rintro ⟨-, ⟨x, mx⟩, ⟨y, my⟩, h1, h2, h3, h4, h5⟩
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h1
      obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h2
      refine ⟨ξ, hξ, ?_⟩
      have : G ξ = η := by
        refine le_antisymm (csInf_le' (s := {η | P ξ η}) h4) (not_lt.mp fun l => ?_)
        exact h5 ⟨_, low (l.trans hη)⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) (G1 hξ)
      rw [this]; exact h3
    · rintro ⟨ξ, hξ, rfl⟩
      refine ⟨N.pair (low hξ) (low (G2 hξ)), ⟨_, low hξ⟩, ⟨_, low (G2 hξ)⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ, Ordinal.toZFSet_mem_toZFSet_iff.mpr (G2 hξ), rfl, G1 hξ, fun η' h k => ?_⟩
      obtain ⟨o, ho, eo⟩ := Ordinal.mem_toZFSet_iff.mp h
      rw [← eo] at k
      exact not_lt.mpr (csInf_le' (s := {η | P ξ η}) k) ho
  obtain ⟨d', h2, h3⟩ := Bnd.small_plus T hc hg fun z hz => by
    obtain ⟨ξ, hξ, rfl⟩ := (mem z).mp hz
    exact pair_lim hc.limit ((ord_mem _ _).mpr hξ) ((ord_mem _ _).mpr (G2 hξ))
  refine ⟨g, lev_mono h2.le h3, G, fun ξ => G2, mem, fun f hf fn => ?_⟩
  obtain ⟨i, hi, k⟩ := F2 f (lev_mono h1.le hf)
  refine ⟨i, hi, fun ξ hξ iξ ζ hζ m => ?_⟩
  exact Ordinal.toZFSet_mem_toZFSet_iff.mp (G1 hξ ⟨_, low hi⟩ ⟨f, lev_mono eD hf⟩ ⟨_, low hζ⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr iξ) (Ordinal.toZFSet_mem_toZFSet_iff.mpr hζ) k m fun ζ' _ h => fn _ _ _ h m)

end LogicUnity.CrossRepo.MainCoitPart.Low
