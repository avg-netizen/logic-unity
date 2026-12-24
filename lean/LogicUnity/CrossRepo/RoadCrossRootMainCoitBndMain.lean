import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndPlus

/-!
# From which length on levels at κ agree with a measure

U is a normal measure on all subsets of κ, V = `fam U`, μ = `plus V κ` is κ⁺ of L[V], the least ordinal that is not the image of κ under a function in L[V].

`below_plus`: **for every e < μ there is a small level L_d[W] at κ, d > e, that disagrees with V**; it has all sets of V from L_e[V] as large sets. `two_below`: there are two of them that also disagree with each other.

`same_plus`: κ is closed, W is normal on κ at length d ≥ `plus W κ`, W' at length d' ≥ `plus W' κ`. **Then W and W' agree**: all levels are the same, the large sets in them are the same, and the two bounds are the same.
`agree_iff`: **for W normal on κ at length d ≥ μ: W agrees with V on the sets in both levels iff `plus W κ` ≤ d**, that is, iff κ⁺ of L[W] is at most d. `disagree_gap`: so a W of length d ≥ μ that disagrees with V has d < κ⁺ of L[W] ≤ κ⁺.
For the second half neither the size of d nor the well-foundedness of the iterates is used. It is not decided here whether there is such a W with well-founded iterates.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Sam (fam SmL)
open Dis Mix

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Bnd

/-! ### Below the bound -/

section Below
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

include U in
theorem fam_closed : Closed (typeLT Ω) := by
  obtain ⟨θ, -, h, e⟩ := fam_card U
  rw [← e]; exact closed_card h

theorem fam_topd : Topd (fam U) (typeLT Ω) := topd_of (fam_normal U 1) one_pos

/-- **Below μ.** For e < μ a small level at κ of length d > e that disagrees with V = `fam U`. It contains all sets of V that are in L_e[V], as large sets. -/
theorem below_plus {e : Ordinal.{u}} (he : e < plus (fam U) (typeLT Ω)) : ∃ W d y, Bad U W d y ∧ e < d ∧ ∀ z ∈ Lev (fam U) e, z ∈ fam U → z ∈ Lev W d ∧ z ∈ W := by
  have H := fam_topd U
  obtain ⟨d0, h1, κd, -, -, on, -⟩ := exists_onto H (fam_closed U) (E := 1) (x := ∅) (by simpa using (ord_mem (V := fam U) 1 0).mpr one_pos) he
  obtain ⟨S, Sκ, ⟨E, hS⟩, rows, all⟩ := exists_list H (fam_closed U) on
  obtain ⟨W, d, y, b, R⟩ := disagree_list U Sκ hS rows
  have key {z : ZFSet.{u}} (hz : z ∈ Lev (fam U) d0) (h : z ∈ fam U) : z ∈ Lev W d ∧ z ∈ W := by
    obtain ⟨a, ha, rfl⟩ := all z hz h; exact R a ha
  refine ⟨W, d, y, b, h1.trans (not_le.mp fun l => ?_), fun z hz => key (lev_mono h1.le hz)⟩
  have L : Order.IsSuccLimit d := (b.long.ample.closed (pos_of_gt b.small.lt)).limit
  obtain ⟨c1, c2⟩ := b.compl
  exact not_both b.small.normal L b.small.lt b.mem b.big (key (lev_mono l c2) c1).2

/-- **Two small levels of length > e**, e < μ, that disagree with V and with each other. -/
theorem two_below {e : Ordinal.{u}} (he : e < plus (fam U) (typeLT Ω)) : ∃ W d y W' d' y', Bad U W d y ∧ Bad U W' d' y' ∧ e < d ∧ e < d' ∧ Dgr W d W' d' y := by
  have H := fam_topd U
  obtain ⟨W, d, y, b, h, -⟩ := below_plus U he
  obtain ⟨c1, c2⟩ := b.compl
  obtain ⟨a, ha, ma⟩ := small_plus H (fam_closed U) c2 fun z hz => by
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (H.sub _ c1 hz); exact (ord_mem _ _).mpr ho
  obtain ⟨W', d', y', b', h', k⟩ := below_plus U (max_lt he ha)
  obtain ⟨k1, k2⟩ := k _ (lev_mono (le_max_right _ _) ma) c1
  exact ⟨W, d, y, W', d', y', b, b', h, (le_max_left _ _).trans_lt h', b.dgr b' k1 k2⟩

end Below

/-! ### From the bound on -/

/-- The bound depends on the levels only. -/
theorem plus_congr {V V' : Set ZFSet.{u}} {κ : Ordinal.{u}} (h : ∀ d, Lev V d = Lev V' d) : plus V κ = plus V' κ := by
  have (S : Set ZFSet.{u}) : OntoV V κ S ↔ OntoV V' κ S := exists_congr fun E => by rw [h E]
  exact congrArg sInf (Set.ext fun e => not_congr (this _))

/-- **Two W, W' that are normal on κ up to their κ⁺ agree.** -/
theorem same_plus {W W' : Set ZFSet.{u}} {κ d d' : Ordinal.{u}} (hc : Closed κ) (H : NormalAt W κ d) (H' : NormalAt W' κ d') (l : plus W κ ≤ d) (l' : plus W' κ ≤ d') (h0 : 0 < d) (h0' : 0 < d') :
    (∀ a, Lev W a = Lev W' a ∧ ∀ y ∈ Lev W a, y ∈ W ↔ y ∈ W') ∧ plus W κ = plus W' κ := by
  have k := inner_one_measure (normal_plus hc H l h0) (normal_plus hc H' l' h0')
  exact ⟨k, plus_congr fun a => (k a).1⟩

/-- Agreement at a length ≥ κ⁺ of L[V] gives agreement at all lengths. -/
theorem agree_up {W V : Set ZFSet.{u}} {κ d : Ordinal.{u}} (hc : Closed κ) (H : Topd V κ) (sub : ∀ x ∈ W, x ⊆ κ.toZFSet) (l : plus V κ ≤ d) (ag : ∀ x ∈ Lev W d, x ∈ Lev V d → (x ∈ W ↔ x ∈ V)) (a : Ordinal.{u}) :
    Lev W a = Lev V a ∧ ∀ y ∈ Lev W a, y ∈ W ↔ y ∈ V := by
  have e := lev_common ag d le_rfl le_rfl
  have key (b : Ordinal.{u}) (x : ZFSet.{u}) (hx : x ∈ Lev V b) : x ∈ W ↔ x ∈ V := by
    have m (s : x ⊆ κ.toZFSet) : x ∈ Lev V d := lev_mono l (small_sub H hc hx s)
    exact ⟨fun k => (ag x (e ▸ m (sub x k)) (m (sub x k))).mp k, fun k => (ag x (e ▸ m (H.sub x k)) (m (H.sub x k))).mpr k⟩
  have ea := lev_common (d := a) (d' := a) (fun x _ h => key a x h) a le_rfl le_rfl
  exact ⟨ea, fun y hy => key a y (ea ▸ hy)⟩

section Above
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

/-- **From μ on.** W is normal on κ at length d ≥ μ. Then W agrees with V = `fam U` on the common sets iff κ⁺ of L[W] is at most d. -/
theorem agree_iff {W : Set ZFSet.{u}} {d : Ordinal.{u}} (H : NormalAt W (typeLT Ω) d) (l : plus (fam U) (typeLT Ω) ≤ d) :
    (∀ x ∈ Lev W d, x ∈ Lev (fam U) d → (x ∈ W ↔ x ∈ fam U)) ↔ plus W (typeLT Ω) ≤ d := by
  have hc := fam_closed U
  have h0 : 0 < d := (plus_pos (fam_topd U) hc).trans_le l
  constructor
  · intro ag
    rw [plus_congr fun a => (agree_up hc (fam_topd U) H.sub l ag a).1]; exact l
  · intro l' x hx _
    exact ((same_plus hc H (fam_normal U d) l' l h0 h0).1 d).2 x hx

/-- With the bound for W, all levels are the same, and the two bounds too. -/
theorem agree_all {W : Set ZFSet.{u}} {d : Ordinal.{u}} (H : NormalAt W (typeLT Ω) d) (h0 : 0 < d) (l : plus W (typeLT Ω) ≤ d) :
    (∀ a, Lev W a = Lev (fam U) a ∧ ∀ y ∈ Lev W a, y ∈ W ↔ y ∈ fam U) ∧ plus W (typeLT Ω) = plus (fam U) (typeLT Ω) :=
  same_plus (fam_closed U) H (fam_normal U _) l le_rfl h0 (plus_pos (fam_topd U) (fam_closed U))

/-- **The remaining case.** If W of length d ≥ μ disagrees with V, then d < κ⁺ of L[W] ≤ κ⁺. In particular d < κ⁺ and μ < κ⁺. -/
theorem disagree_gap {W : Set ZFSet.{u}} {d : Ordinal.{u}} (H : NormalAt W (typeLT Ω) d) (l : plus (fam U) (typeLT Ω) ≤ d) {y : ZFSet.{u}} (hy : y ∈ Lev W d) (hy' : y ∈ Lev (fam U) d) (k : ¬ (y ∈ W ↔ y ∈ fam U)) :
    d < plus W (typeLT Ω) ∧ plus W (typeLT Ω) ≤ (Order.succ (typeLT Ω).card).ord :=
  ⟨not_le.mp fun l' => k ((agree_iff U H l).mpr l' y hy hy'), plus_le⟩

end Above

end Bnd
end LogicUnity.CrossRepo.MainCoitPart
