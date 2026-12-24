import LogicUnity.CrossRepo.RoadCrossRootMainCoitMnyHull

/-!
# The ordinal κ⁺ of L[V], and the constants of the recursion

V = `fam U`, U a normal measure on all subsets of κ.
* `OntoL V κ i`: some function in L[V] maps κ onto i. `plusL V κ`: **the least ν > κ such that no function in L[V] maps κ onto ν**, that is, κ⁺ of L[V]. `kap_lt_plus`, `plus_le`: κ < `plusL V κ` ≤ κ⁺.
* `Cst U`: sets that are fixed during the recursion: a long level m, its truth relation T, the traces P0 and the ranks F0. `exists_cst`: they exist.
* `Lis`, `Ptr`: "S is a list of the sets of V that are in some value of f", "P is the set of the traces together with S", as formulas over the levels.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz gc nu ev vt Pg pair_iff Full)
open Sam (fam Sp sp_elm dfS_sub)
open Dis Mix

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Mny

section Plus
variable (V : Set ZFSet.{u}) (κ : Ordinal.{u})

/-- **Some function in L[V] maps κ onto i.** -/
def OntoL (i : Ordinal.{u}) : Prop := ∃ E, ∃ h ∈ Lev V E, (∀ w ∈ h, ∃ a < κ, ∃ j < i, w = ZFSet.pair a.toZFSet j.toZFSet) ∧
  (∀ a < κ, ∃! j, j < i ∧ ZFSet.pair a.toZFSet j.toZFSet ∈ h) ∧ ∀ j < i, ∃ a < κ, ZFSet.pair a.toZFSet j.toZFSet ∈ h

/-- **κ⁺ of L[V].** -/
noncomputable def plusL : Ordinal.{u} := sInf {ν | κ < ν ∧ ¬ OntoL V κ ν}

/-- A partial function from κ onto i. -/
def Ptl (i : Ordinal.{u}) (h : ZFSet.{u}) : Prop := (∀ w ∈ h, ∃ a < κ, ∃ j < i, w = ZFSet.pair a.toZFSet j.toZFSet) ∧
  (∀ a j j' : ZFSet.{u}, ZFSet.pair a j ∈ h → ZFSet.pair a j' ∈ h → j = j') ∧ ∀ j < i, ∃ a < κ, ZFSet.pair a.toZFSet j.toZFSet ∈ h

variable {V κ}

theorem Ptl.card {i : Ordinal.{u}} {h : ZFSet.{u}} (p : Ptl κ i h) : i.card ≤ κ.card := by
  choose f f1 f2 using p.2.2
  have : #(Iio i) ≤ #(Iio κ) := Cardinal.mk_le_of_injective (f := fun j : Iio i => (⟨f j.1 j.2, f1 j.1 j.2⟩ : Iio κ)) fun a b e => by
    have e := congrArg Subtype.val e
    have := p.2.1 _ _ _ (f2 a.1 a.2) (by have := f2 b.1 b.2; rwa [← show f a.1 a.2 = f b.1 b.2 from e] at this)
    exact Subtype.ext (Ordinal.toZFSet_injective this)
  rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal] at this
  exact Cardinal.lift_le.mp this

theorem OntoL.ptl {i : Ordinal.{u}} (o : OntoL V κ i) : ∃ E, ∃ h ∈ Lev V E, Ptl κ i h := by
  obtain ⟨E, h, hh, h1, h2, h3⟩ := o
  refine ⟨E, h, hh, h1, fun a j j' k k' => ?_, h3⟩
  obtain ⟨a0, ha, j0, hj, e⟩ := h1 _ k
  obtain ⟨a1, ha1, j1, hj1, e'⟩ := h1 _ k'
  obtain ⟨rfl, rfl⟩ := pair_iff.mp e
  obtain ⟨e2, rfl⟩ := pair_iff.mp e'
  obtain rfl := Ordinal.toZFSet_injective e2
  rw [(h2 _ ha).unique ⟨hj, k⟩ ⟨hj1, k'⟩]

theorem lt_card {i : Ordinal.{u}} (h : i.card ≤ κ.card) : i < (Order.succ κ.card).ord := lt_ord.mpr (Order.lt_succ_of_le h)

theorem plus_mem : κ < (Order.succ κ.card).ord ∧ ¬ OntoL V κ (Order.succ κ.card).ord :=
  ⟨lt_card le_rfl, fun o => by obtain ⟨E, h, -, p⟩ := o.ptl; exact lt_irrefl _ (lt_card p.card)⟩

theorem kap_lt_plus : κ < plusL V κ := (csInf_mem (s := {ν | κ < ν ∧ ¬ OntoL V κ ν}) ⟨_, plus_mem⟩).1

theorem not_onto_plus : ¬ OntoL V κ (plusL V κ) := (csInf_mem (s := {ν | κ < ν ∧ ¬ OntoL V κ ν}) ⟨_, plus_mem⟩).2

theorem plus_le : plusL V κ ≤ (Order.succ κ.card).ord := csInf_le' (s := {ν | κ < ν ∧ ¬ OntoL V κ ν}) plus_mem

/-- Below κ⁺ of L[V] there is a partial function in L[V] from κ onto i. -/
theorem exists_ptl {i : Ordinal.{u}} (hi : i < plusL V κ) : ∃ E, ∃ h ∈ Lev V E, Ptl κ i h := by
  rcases lt_or_ge κ i with l | l
  · by_contra no
    exact not_lt.mpr (csInf_le' (s := {ν | κ < ν ∧ ¬ OntoL V κ ν}) ⟨l, fun o => no o.ptl⟩) hi
  · obtain ⟨b, Lb, ib, -⟩ := exists_above i i
    have t := lev_transitive (V := V) b
    obtain ⟨h, hh, eh⟩ := Dl.cut (V := V) (a := b) (Q := fun w => ∃ j : Lev V b, j.1 ∈ i.toZFSet ∧ w = ZFSet.pair j.1 j.1)
      (Df.ex (Q := fun (v : Fin 1 → Lev V b) (j : Lev V b) => j.1 ∈ i.toZFSet ∧ (v 0).1 = ZFSet.pair j.1 j.1) ((Dl.memc ((ord_mem _ _).mpr ib) 1).and (Dl.pair t 0 1 1)))
    refine ⟨_, h, hh, fun w hw => ?_, fun a j j' k k' => ?_, fun j hj => ⟨j, hj.trans_le l, (eh _).mpr ?_⟩⟩
    · obtain ⟨-, j, hj, e⟩ := (eh w).mp hw
      obtain ⟨o, ho, eo⟩ := Ordinal.mem_toZFSet_iff.mp hj
      exact ⟨o, ho.trans_le l, o, ho, by rw [eo]; exact e⟩
    · obtain ⟨-, x, -, e⟩ := (eh _).mp k
      obtain ⟨-, x', -, e'⟩ := (eh _).mp k'
      obtain ⟨e1, e2⟩ := pair_iff.mp e
      obtain ⟨e3, e4⟩ := pair_iff.mp e'
      rw [e2, e4, ← e1, ← e3]
    · have mj : j.toZFSet ∈ Lev V b := (ord_mem _ _).mpr (hj.trans ib)
      exact ⟨pair_lim Lb mj mj, ⟨_, mj⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr hj, rfl⟩

end Plus

/-! ### The formulas -/

/-- y is the row a of S, over κ = k. -/
def Row (M : Set ZFSet.{u}) (k S a y : ZFSet.{u}) : Prop := ∀ z : M, z.1 ∈ y ↔ z.1 ∈ k ∧ ZFSet.pair a z.1 ∈ S

theorem uf_row {n : ℕ} (k S a y : Fin n) : UF.{u} n fun V δ v => Row (Lev V δ) (v k).1 (v S).1 (v a).1 (v y).1 :=
  UF.all (Q := fun V δ (v : Fin n → Lev V δ) (z : Lev V δ) => z.1 ∈ (v y).1 ↔ z.1 ∈ (v k).1 ∧ ZFSet.pair (v a).1 z.1 ∈ (v S).1)
    ((UF.mem (Fin.last n) y.castSucc).iff ((UF.mem (Fin.last n) k.castSucc).and (UF.at S.castSucc a.castSucc (Fin.last n))))

/-- S is a list over κ = k of sets of V, with each set of V that is in a value of f. -/
def Lis (V M : Set ZFSet.{u}) (k f S : ZFSet.{u}) : Prop := (∀ s : M, s.1 ∈ S → ∃ a z : M, a.1 ∈ k ∧ z.1 ∈ k ∧ s.1 = ZFSet.pair a.1 z.1) ∧ (∀ a : M, a.1 ∈ k → ∃ r : M, r.1 ∈ V ∧ Row M k S a.1 r.1) ∧
  ∀ y : M, y.1 ∈ V → (∃ l N : M, ZFSet.pair l.1 N.1 ∈ f ∧ y.1 ∈ N.1) → ∃ a : M, a.1 ∈ k ∧ Row M k S a.1 y.1

theorem uf_lis : UF.{u} 3 fun V δ v => Lis V (Lev V δ) (v 0).1 (v 1).1 (v 2).1 := by
  refine UF.and ?_ (UF.and ?_ ?_)
  · exact UF.all (Q := fun V δ (v : Fin 3 → Lev V δ) (s : Lev V δ) => s.1 ∈ (v 2).1 → ∃ a z : Lev V δ, a.1 ∈ (v 0).1 ∧ z.1 ∈ (v 0).1 ∧ s.1 = ZFSet.pair a.1 z.1) ((UF.mem 3 2).imp
      (UF.ex (Q := fun V δ (v : Fin 4 → Lev V δ) (a : Lev V δ) => ∃ z : Lev V δ, a.1 ∈ (v 0).1 ∧ z.1 ∈ (v 0).1 ∧ (v 3).1 = ZFSet.pair a.1 z.1)
        (UF.ex (Q := fun V δ (v : Fin 5 → Lev V δ) (z : Lev V δ) => (v 4).1 ∈ (v 0).1 ∧ z.1 ∈ (v 0).1 ∧ (v 3).1 = ZFSet.pair (v 4).1 z.1) ((UF.mem 4 0).and ((UF.mem 5 0).and (UF.pair 3 4 5))))))
  · exact UF.all (Q := fun V δ (v : Fin 3 → Lev V δ) (a : Lev V δ) => a.1 ∈ (v 0).1 → ∃ r : Lev V δ, r.1 ∈ V ∧ Row (Lev V δ) (v 0).1 (v 2).1 a.1 r.1) ((UF.mem 3 0).imp
      (UF.ex (Q := fun V δ (v : Fin 4 → Lev V δ) (r : Lev V δ) => r.1 ∈ V ∧ Row (Lev V δ) (v 0).1 (v 2).1 (v 3).1 r.1) ((UF.big 4).and (uf_row 0 2 3 4))))
  · refine UF.all (Q := fun V δ (v : Fin 3 → Lev V δ) (y : Lev V δ) => y.1 ∈ V → (∃ l N : Lev V δ, ZFSet.pair l.1 N.1 ∈ (v 1).1 ∧ y.1 ∈ N.1) → ∃ a : Lev V δ, a.1 ∈ (v 0).1 ∧ Row (Lev V δ) (v 0).1 (v 2).1 a.1 y.1) ((UF.big 3).imp (UF.imp ?_ ?_))
    · exact UF.ex (Q := fun V δ (v : Fin 4 → Lev V δ) (l : Lev V δ) => ∃ N : Lev V δ, ZFSet.pair l.1 N.1 ∈ (v 1).1 ∧ (v 3).1 ∈ N.1)
        (UF.ex (Q := fun V δ (v : Fin 5 → Lev V δ) (N : Lev V δ) => ZFSet.pair (v 4).1 N.1 ∈ (v 1).1 ∧ (v 3).1 ∈ N.1) ((UF.at 1 4 5).and (UF.mem 3 5)))
    · exact UF.ex (Q := fun V δ (v : Fin 4 → Lev V δ) (a : Lev V δ) => a.1 ∈ (v 0).1 ∧ Row (Lev V δ) (v 0).1 (v 2).1 a.1 (v 3).1) ((UF.mem 4 0).and (uf_row 0 2 4 3))

/-- P is P0 together with the pairs (rank z, z), z = (∅, s), s ∈ S; the ranks are given by F0. -/
def Ptr (M : Set ZFSet.{u}) (S P0 F0 P : ZFSet.{u}) : Prop := ∀ w : M, w.1 ∈ P ↔ w.1 ∈ P0 ∨ ∃ e s z o : M, e.1 = ∅ ∧ s.1 ∈ S ∧ z.1 = ZFSet.pair e.1 s.1 ∧ ZFSet.pair z.1 o.1 ∈ F0 ∧ w.1 = ZFSet.pair o.1 z.1

theorem uf_ptr : UF.{u} 4 fun V δ v => Ptr (Lev V δ) (v 0).1 (v 1).1 (v 2).1 (v 3).1 := by
  refine UF.all (Q := fun V δ (v : Fin 4 → Lev V δ) (w : Lev V δ) => w.1 ∈ (v 3).1 ↔ w.1 ∈ (v 1).1 ∨ ∃ e s z o : Lev V δ, e.1 = ∅ ∧ s.1 ∈ (v 0).1 ∧ z.1 = ZFSet.pair e.1 s.1 ∧ ZFSet.pair z.1 o.1 ∈ (v 2).1 ∧ w.1 = ZFSet.pair o.1 z.1)
    ((UF.mem 4 3).iff ((UF.mem 4 1).or ?_))
  exact UF.ex (Q := fun V δ (v : Fin 5 → Lev V δ) (e : Lev V δ) => ∃ s z o : Lev V δ, e.1 = ∅ ∧ s.1 ∈ (v 0).1 ∧ z.1 = ZFSet.pair e.1 s.1 ∧ ZFSet.pair z.1 o.1 ∈ (v 2).1 ∧ (v 4).1 = ZFSet.pair o.1 z.1)
    (UF.ex (Q := fun V δ (v : Fin 6 → Lev V δ) (s : Lev V δ) => ∃ z o : Lev V δ, (v 5).1 = ∅ ∧ s.1 ∈ (v 0).1 ∧ z.1 = ZFSet.pair (v 5).1 s.1 ∧ ZFSet.pair z.1 o.1 ∈ (v 2).1 ∧ (v 4).1 = ZFSet.pair o.1 z.1)
      (UF.ex (Q := fun V δ (v : Fin 7 → Lev V δ) (z : Lev V δ) => ∃ o : Lev V δ, (v 5).1 = ∅ ∧ (v 6).1 ∈ (v 0).1 ∧ z.1 = ZFSet.pair (v 5).1 (v 6).1 ∧ ZFSet.pair z.1 o.1 ∈ (v 2).1 ∧ (v 4).1 = ZFSet.pair o.1 z.1)
        (UF.ex (Q := fun V δ (v : Fin 8 → Lev V δ) (o : Lev V δ) => (v 5).1 = ∅ ∧ (v 6).1 ∈ (v 0).1 ∧ (v 7).1 = ZFSet.pair (v 5).1 (v 6).1 ∧ ZFSet.pair (v 7).1 o.1 ∈ (v 2).1 ∧ (v 4).1 = ZFSet.pair o.1 (v 7).1)
          ((UF.empty 5).and ((UF.mem 6 0).and ((UF.pair 7 5 6).and ((UF.at 2 7 8).and (UF.pair 4 8 7))))))))

/-! ### The constants -/

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

/-- One level has all elements of L[V] of rank < κ. -/
theorem exists_low_all : ∃ β, ∀ E, ∀ z ∈ Lev (fam U) E, z.rank < typeLT Ω → z ∈ Lev (fam U) β := by
  classical
  let I := ((ZFSet.vonNeumann (typeLT Ω) : ZFSet.{u}) : Set ZFSet.{u})
  let f (z : I) : Ordinal.{u} := if h : ∃ E, z.1 ∈ Lev (fam U) E then h.choose else 0
  haveI : Small.{u} I := ZFSet.small_coe _
  refine ⟨⨆ z, f z, fun E z hz r => ?_⟩
  have h : ∃ E, z ∈ Lev (fam U) E := ⟨E, hz⟩
  have : f ⟨z, ZFSet.mem_vonNeumann.mpr r⟩ = h.choose := dif_pos h
  exact lev_mono (this ▸ Ordinal.le_iSup f ⟨z, ZFSet.mem_vonNeumann.mpr r⟩) h.choose_spec

/-- **The constants.** -/
structure Cst where
  μ : Cardinal.{u}
  ν : Cardinal.{u}
  β : Ordinal.{u}
  (C T A K0 P0 F0 : ZFSet.{u})
  long : LongC (typeLT Ω) μ.ord
  lim : ∀ x < μ, Order.succ x < μ
  lt : typeLT Ω < μ.ord
  three : (Order.succ (Order.succ (Order.succ (typeLT Ω).card))).ord ≤ μ.ord
  hβ : β < μ.ord
  low : ∀ E, ∀ z ∈ Lev (fam U) E, z.rank < typeLT Ω → z ∈ Lev (fam U) β
  hP0 : P0 ∈ Lev (fam U) μ.ord
  eK0 : ∀ z, z ∈ K0 ↔ KP (fam U) (typeLT Ω) z
  eP0 : ∀ w, w ∈ P0 ↔ ∃ z ∈ K0, w = ZFSet.pair z.rank.toZFSet z
  hF0 : F0 ∈ Lev (fam U) μ.ord
  eF0 : ∀ w, w ∈ F0 ↔ ∃ z ∈ Lev (fam U) β, w = rp z
  full : Full (ZV (fam U)) (fun i => nu i) (lz (fam U) μ.ord) C T
  ν0 : ℵ₀ < ν
  μν : Order.succ μ.ord < ν.ord
  hT : T ∈ Lev (fam U) ν.ord
  hA : A ∈ Lev (fam U) ν.ord
  eA : ∀ x, x ∈ A ↔ x ∈ Lev (fam U) μ.ord ∧ x.rank < typeLT Ω

theorem exists_cst : Nonempty (Cst U) := by
  have hV := (fam_normal U 0).sub
  obtain ⟨β, hβ⟩ := exists_low_all U
  obtain ⟨E0, K0, hK, eK⟩ := exists_K hV (kap_lim U)
  obtain ⟨E1, P0, hP, eP⟩ := exists_ranked hV hK
  obtain ⟨E2, F0, hF, eF⟩ := rank_graph hV β
  obtain ⟨μ, μ0, μs, h1, h2, h3, h4⟩ := exists_big (Order.succ (Order.succ (Order.succ (typeLT Ω).card))).ord β E1 E2
  have κμ : typeLT Ω < μ.ord := (lt_card le_rfl).trans ((Cardinal.ord_lt_ord.mpr ((Order.lt_succ _).trans (Order.lt_succ _))).trans h1)
  have Lμ : Order.IsSuccLimit μ.ord := isSuccLimit_ord μ0.le
  obtain ⟨C, -, T, hT, fT⟩ := Tru.truth_mem (V := fam U) Lμ
  obtain ⟨E3, A, hA, eA⟩ := exists_low U μ.ord
  obtain ⟨ν, ν0, -, k1, k2, -, -⟩ := exists_big (Order.succ (Order.succ μ.ord)) E3 0 0
  exact ⟨⟨μ, ν, β, C, T, A, K0, P0, F0, long_card μ0 μs κμ, μs, κμ, h1.le, h2, hβ, lev_mono h3.le hP, eK, eP, lev_mono h4.le hF, eF, fT, ν0, (Order.lt_succ _).trans k1, lev_mono k1.le hT, lev_mono k2.le hA, eA⟩⟩

end Main
end Mny
end LogicUnity.CrossRepo.MainCoitPart
