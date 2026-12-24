import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysCopy
import Mathlib.Data.DFinsupp.WellFounded

/-!
# The minimal solutions of a system, listed

* `minSol_iff`: `sols S` is a finite list of values, and its members are exactly the minimal solutions of S (point by point).
* `below_min`: below every solution there is a minimal one.
* `solv_iff`: S has a solution iff the list is not empty.
* `minSol_lt`: the minimal solutions lie below ω^(ω^(J+1)), if all numbers j of S are at most J.
-/

namespace LogicUnity.CrossRepo.OrdSys
open Ordinal Cardinal
open LogicUnity.CrossRepo.MainCoitPart (W)
open LogicUnity.CrossRepo.MainMeasCalc (Nm val val_dl)
open LogicUnity.CrossRepo.MainMeasSum (Tm nrm pt pt_eq_iff cmp_iff plus all_named)
open LogicUnity.CrossRepo.MainMeasOt (Onto onto_nat place)
open LogicUnity.CrossRepo.MainMeasPat (Dat nmA pts IsMin mem_words)
open LogicUnity.CrossRepo.MainMeasExp

set_option autoImplicit false

universe u v

/-- **x is a minimal solution of S**: no other solution is below it, point by point. -/
def MinSol (S : Sys) (x : ℕ → Ordinal.{u}) : Prop := Sol S x ∧ ∀ y, Sol S y → (∀ a, y a ≤ x a) → y = x

/-- The terms of a name without their seeds. -/
def bare (v : List (Tm ℕ)) : List (List (List ℕ)) := v.map fun L => L.map Prod.snd

/-- **The list of the minimal solutions.** -/
def sols (S : Sys) : List (List (List (List ℕ))) := (minCop (dat S)).map bare

/-! ### Names without seeds -/

theorem val_sum : ∀ l : List ℕ, val.{u} l = (l.map fun k => (ω : Ordinal.{u}) ^ k).sum
  | [] => rfl
  | k :: l => by rw [List.map_cons, List.sum_cons, ← val_sum l]; rfl

/-- The ordinal of a name below ω^(ω^ω) does not use seeds. -/
theorem ord_bare {X : Type v} [LinearOrder X] {φ : X → Ordinal.{u}} : ∀ {L : Tm X}, ord φ L < ω ^ (ω ^ (ω : Ordinal.{u})) → ord φ L = num (L.map Prod.snd)
  | [], _ => rfl
  | (o, l) :: L, h => by
    have h1 : ω ^ xp φ (o, l) + ord φ L < ω ^ (ω ^ (ω : Ordinal.{u})) := h
    have e : xp φ (o, l) = val l := by
      cases o with
      | none =>
        change ω ^ (ω : Ordinal.{u}) * 0 + val l = val l
        rw [mul_zero, zero_add]
      | some i =>
        have := (opow_lt_opow_iff_right one_lt_omega0).mp ((le_self_add : ω ^ xp φ (some i, l) ≤ _).trans_lt h1)
        have b : ω ^ (ω : Ordinal.{u}) ≤ ω ^ (ω : Ordinal.{u}) * (1 + φ i) + val l :=
          (Ordinal.le_mul_left _ (zero_lt_one.trans_le le_self_add)).trans le_self_add
        exact absurd this (not_lt.mpr b)
    have ih := ord_bare ((le_add_self : ord φ L ≤ ω ^ xp φ (o, l) + _).trans_lt h1)
    change ω ^ xp φ (o, l) + ord φ L = _
    rw [e, ih, val_sum]
    simp only [num, List.map_cons, List.sum_cons]

/-! ### The theorem -/

/-- Small values have names. -/
theorem names {n : ℕ} {y : ℕ → Ordinal.{u}} (hy : ∀ a, y a < ω ^ (ω ^ (ω : Ordinal.{u}))) : ∃ w : List (Tm ℕ), w.length = n ∧ ∀ a < n, ord nat.{u} (nmA w a) = y a := by
  have big (a : ℕ) : y a < ω ^ (ω ^ (ω : Ordinal.{u}) * (1 + ω)) :=
    (hy a).trans_le (opow_le_opow_right omega0_pos (Ordinal.le_mul_left _ (zero_lt_one.trans_le le_self_add)))
  choose v hv using fun a => ord_onto (φ := nat.{u}) onto_nat (big a)
  refine ⟨(List.range n).map v, by simp, fun a ha => ?_⟩
  have : nmA ((List.range n).map v) a = v a := by simp [nmA, List.getD_eq_getElem?_getD, List.getElem?_range ha]
  rw [this, hv]

section
variable {θ : Cardinal.{0}} (r : θ.IsRegular) (h : ℵ₀ < θ)

theorem pt_le_ord (L L' : Tm ℕ) : pt r h L ≤ pt r h L' ↔ ord nat.{u} L ≤ ord nat.{u} L' := by
  rw [← not_lt, ← not_lt, ← cmp_iff, cmp_ord nat_mono.{u}]

/-- A minimal copy is minimal among all solutions, and it is small. -/
theorem copy_min {S : Sys} {v : List (Tm ℕ)} (m : IsMin r h (Cop r h (patx (dat S))) (pts r h (dat S).1 v)) {J : ℕ} (hJ : Upto S J) {y : ℕ → Ordinal.{u}}
    (hy : Sol S y) (le : ∀ a < wd S, y a ≤ ord nat (nmA v a)) : ∀ a < wd S, y a = ord nat (nmA v a) ∧ y a < ω ^ (ω ^ (J+1) : Ordinal.{u}) := by
  obtain ⟨z, hz, l1, l2, -⟩ := pull_down hJ hy
  obtain ⟨w, -, hw⟩ := names (n := wd S) fun a => (l2 a).trans (small J)
  have cw : IsCp (dat S) w := (isCp_ord.{u} S w).mpr (sol_congr (fun a ha => (hw a ha).symm) hz)
  have e := m.2 _ ((isCp_iff r h _ _).mp cw) fun a => (pt_le_ord.{u} r h _ _).mpr (by rw [hw a a.2]; exact (l1 a).trans (le a a.2))
  intro a ha
  have e1 : ord nat.{u} (nmA w a) = ord nat (nmA v a) := (nrm_ord nat_mono _ _).mp ((pt_eq_iff r h _ _).mp (congrFun e ⟨a, ha⟩))
  rw [hw a ha] at e1
  have e2 : y a = z a := le_antisymm (e1 ▸ le a ha) (l1 a)
  exact ⟨e2.trans e1, e2 ▸ l2 a⟩

end

theorem vals_bare {v : List (Tm ℕ)} (H : ∀ a, ord nat.{u} (nmA v a) < ω ^ (ω ^ (ω : Ordinal.{u}))) (a : ℕ) : vals.{u} (bare v) a = ord nat (nmA v a) := by
  rw [ord_bare (H a), vals, bare]
  congr 1
  simp only [nmA, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v[a]? <;> rfl

/-- A minimal solution is small, and 0 at the numbers that are not variables of S. -/
theorem minSol_lt {S : Sys} {J : ℕ} (hJ : Upto S J) {x : ℕ → Ordinal.{u}} (m : MinSol S x) : (∀ a, x a < ω ^ (ω ^ (J+1) : Ordinal.{u})) ∧ ∀ a, wd S ≤ a → x a = 0 := by
  obtain ⟨y, hy, l1, l2, l3⟩ := pull_down hJ m.1
  rw [m.2 y hy l1] at l2 l3
  exact ⟨l2, l3⟩

/-- **The minimal solutions of a system are the members of a finite list**, given by the program `sols`. -/
theorem minSol_iff (S : Sys) (x : ℕ → Ordinal.{u}) : MinSol S x ↔ ∃ v ∈ sols S, x = vals v := by
  have r := isRegular_aleph_one.{0}
  have h := aleph0_lt_aleph_one.{0}
  have out {v : List (Tm ℕ)} (hv : v ∈ minCop (dat S)) {a : ℕ} (ha : wd S ≤ a) : ord nat.{u} (nmA v a) = 0 := by
    have : v.length = wd S := (mem_words.mp (List.mem_filter.mp hv).1).1
    rw [nmA, List.getD_eq_default _ _ (this ▸ ha)]; rfl
  constructor
  · intro m
    obtain ⟨l2, l3⟩ := minSol_lt (upto_bj S) m
    obtain ⟨v, -, hv⟩ := names (n := wd S) fun a => (l2 a).trans (small _)
    have cv : IsCp (dat S) v := (isCp_ord.{u} S v).mpr (sol_congr (fun a ha => (hv a ha).symm) m.1)
    have M : IsMin r h (Cop r h (patx (dat S))) (pts r h (dat S).1 v) := by
      refine ⟨(isCp_iff r h _ _).mp cv, fun p hp le => ?_⟩
      choose w hw using fun a => all_named r h (p a)
      let w' (a : ℕ) : Tm ℕ := if ha : a < wd S then w ⟨a, ha⟩ else []
      have ew (a : Fin (dat S).1) : w' a = w a := dif_pos a.2
      have sw : Sol S fun a => ord nat.{u} (w' a) := (cop_ord r h nat_mono S w').mp (by simpa only [ew, hw] using hp)
      have := m.2 _ sw fun a => by
        by_cases ha : a < wd S
        · rw [← hv a ha]
          refine (pt_le_ord r h _ _).mp ?_
          rw [ew ⟨a, ha⟩, hw]; exact le ⟨a, ha⟩
        · simp only [w', ha, dif_neg, not_false_eq_true]; exact zero_le
      funext a
      rw [← hw a, ← ew a]
      exact (pt_eq_iff r h _ _).mpr ((nrm_ord nat_mono.{u} _ _).mpr ((congrFun this a).trans (hv a a.2).symm))
    obtain ⟨v', hv', e⟩ := (minCop_iff r h (dat S) _).mp M
    have e1 (a : ℕ) : x a = ord nat (nmA v' a) := by
      by_cases ha : a < wd S
      · rw [← hv a ha]; exact (nrm_ord nat_mono _ _).mp ((pt_eq_iff r h _ _).mp (congrFun e ⟨a, ha⟩))
      · rw [out hv' (not_lt.mp ha), l3 a (not_lt.mp ha)]
    refine ⟨bare v', List.mem_map_of_mem hv', funext fun a => ?_⟩
    rw [vals_bare (fun a => e1 a ▸ (l2 a).trans (small _)), e1]
  · rintro ⟨_, hb, rfl⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have M := (minCop_iff r h (dat S) _).mpr ⟨v, hv, rfl⟩
    have sv := (isCp_ord.{u} S v).mp ((isCp_iff r h _ _).mpr M.1)
    have k := copy_min r h M (upto_bj S) sv fun _ _ => le_rfl
    have b (a : ℕ) : ord nat.{u} (nmA v a) < ω ^ (ω ^ (ω : Ordinal.{u})) := by
      by_cases ha : a < wd S
      · exact (k a ha).2.trans (small _)
      · rw [out hv (not_lt.mp ha)]; exact pw_pos' _
    have e : vals.{u} (bare v) = fun a => ord nat (nmA v a) := funext (vals_bare b)
    rw [e]
    refine ⟨sv, fun y hy le => funext fun a => ?_⟩
    by_cases ha : a < wd S
    · exact (copy_min r h M (upto_bj S) hy (fun a _ => le a) a ha).1
    · have := le a
      change y a ≤ ord nat (nmA v a) at this
      rw [out hv (not_lt.mp ha)] at this
      change y a = ord nat (nmA v a)
      rw [out hv (not_lt.mp ha)]; exact nonpos_iff_eq_zero.mp this

/-- **Below every solution there is a minimal one.** -/
theorem below_min {S : Sys} {x : ℕ → Ordinal.{u}} (hx : Sol S x) : ∃ y, MinSol S y ∧ ∀ a, y a ≤ x a := by
  let Q : Set (Fin (wd S) → Ordinal.{u}) := {z | ∃ y, Sol S y ∧ (∀ a, y a ≤ x a) ∧ (∀ a, wd S ≤ a → y a = 0) ∧ ∀ a : Fin (wd S), y a = z a}
  obtain ⟨y0, h0, l0, -, z0⟩ := pull_down (upto_bj S) hx
  obtain ⟨z, ⟨y, hy, l, o, e⟩, H⟩ := (wellFounded_lt (α := Fin (wd S) → Ordinal.{u})).has_min Q ⟨_, y0, h0, l0, z0, fun _ => rfl⟩
  refine ⟨y, ⟨hy, fun y' hy' l' => ?_⟩, l⟩
  have o' (a : ℕ) (ha : wd S ≤ a) : y' a = 0 := nonpos_iff_eq_zero.mp ((l' a).trans (o a ha).le)
  have n := H (fun a => y' a) ⟨y', hy', fun a => (l' a).trans (l a), o', fun _ => rfl⟩
  have le : (fun a : Fin (wd S) => y' a) ≤ z := fun a => (l' a).trans (e a).le
  have eq : (fun a : Fin (wd S) => y' a) = z := (eq_or_lt_of_le le).resolve_right n
  funext a
  by_cases ha : a < wd S
  · exact (congrFun eq ⟨a, ha⟩).trans (e ⟨a, ha⟩).symm
  · rw [o a (not_lt.mp ha), o' a (not_lt.mp ha)]

/-- **A system has a solution iff the list is not empty.** The universe does not matter. -/
theorem solv_iff (S : Sys) : (∃ x : ℕ → Ordinal.{u}, Sol S x) ↔ sols S ≠ [] := by
  constructor
  · rintro ⟨x, hx⟩ e
    obtain ⟨y, m, -⟩ := below_min hx
    obtain ⟨v, hv, -⟩ := (minSol_iff S y).mp m
    rw [e] at hv; exact List.not_mem_nil hv
  · intro ne
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨_, ((minSol_iff S _).mpr ⟨v, hv, rfl⟩).1⟩

end LogicUnity.CrossRepo.OrdSys
