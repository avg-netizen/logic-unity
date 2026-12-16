import LogicUnity.CrossRepo.O12Gain2Nodes

/-! Finite pulse budgets and the exact first child. -/
namespace LogicUnity.CrossRepo.O12Gain2
open Ordinal Order Proofs.N61 O6Gain2 O10Gain2 O11Gain2 O9Gain2
open Gain2KPrimeLower (child)
open Gain2KPrimePath (rootI)
open Gain2KPrimeProduct (r)
open O8Gain2 (feed feedRank)
open scoped Ordinal

noncomputable def charge : ℕ → Cost
  | 0 => root
  | n+1 => spend (charge n) (charge n) 0

noncomputable def budget (n : ℕ) := spend kCost (spend root (charge n) 0) 0

theorem pulseCap (n : ℕ) : Code 0 (charge n) ∧ ∀ k, (dialog k).ok 0 (charge n) (pulse n) := by
  induction n with
  | zero => exact ⟨start _,originCap⟩
  | succ n ih =>
    have t := ih.1.spend ih.1 (c := 0) le_rfl
    refine ⟨t,fun k => (dialog k).join t ?_⟩
    intro a _ pa x _
    have h : Apply (dialog k) request 0 (charge n) (pulse n) := ih.2 (k+1)
    refine ⟨_,pa,fun _ => request (pulse n) (pulse n),?_,fun _ => h le_rfl ih.1 (ih.2 k)⟩
    rw [fan,pulse,Function.iterate_succ_apply',send]; exact .ask (.same _)

theorem pulseSafe (n : ℕ) : Code 0 (budget n) ∧ Safe 0 (budget n) (copy delta (pulse n) K) := by
  obtain ⟨t,h⟩ := pulseCap n
  have d : Apply stemCap copy 0 (charge n) (pulse n) := h 0
  exact ⟨kCode.spend ((start 0).spend t zero_le) zero_le,
    d le_rfl (start 0) deltaCap le_rfl kCode kCap⟩

private def Fits (T : Cost) := ∃ k, ∀ ⦃a⦄, E a → T a < bandTower a k

theorem bandMono (a : O) : Monotone (bandTower a) := by
  apply monotone_nat_of_le_succ; intro i
  exact (right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)

private theorem rootFits : Fits root := by
  refine ⟨1,fun a e => ?_⟩
  have h : a < ω ^ (a+1) := e.symm.trans_lt ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _))
  have l := h.trans_le (right_le_opow _ one_lt_omega0)
  exact isPrincipal_add_omega0_opow _ l l

private theorem Fits.spend0 {T U : Cost} (h : Fits T) (u : Fits U) : Fits (spend T U 0) := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,u⟩ := u
  refine ⟨max i j + 1,fun a e => ?_⟩
  have l := double_lt ((u e).trans_le (bandMono a (le_max_right i j)))
  have m := (h e).trans_le (bandMono a (show i ≤ max i j + 1 by omega))
  have p : IsPrincipal (·+·) (bandTower a (max i j+1)) := isPrincipal_add_omega0_opow _
  unfold spend block
  rw [mul_zero,zero_add]; exact p m (p l l)

theorem finitePulse (n : ℕ) : ∃ k, ∀ ⦃a⦄, E a → Hit a (bandTower a k) →
    ∀ x, ht x < a → ht (copy delta (pulse n) K x) < a := by
  have h : Fits (charge n) := by
    induction n with
    | zero => exact rootFits
    | succ n ih => exact ih.spend0 ih
  have f : Fits kCost := rootFits.spend0 (rootFits.spend0 (rootFits.spend0 rootFits))
  obtain ⟨k,hk⟩ := f.spend0 (rootFits.spend0 h)
  refine ⟨k,fun a e r => strictSafe (pulseSafe n).1 (pulseSafe n).2 e (ep e) ?_⟩
  apply down r ((nextCode (pulseSafe n).1).low e (ep e))
  rw [inc,←succ_eq_add_one]; exact succ_le_of_lt (hk e)

theorem towerPulse (n : ℕ) : ∃ k, ∀ x, ht x < towerMinimum k →
    ht (copy delta (pulse n) K x) < towerMinimum k := by
  obtain ⟨k,h⟩ := finitePulse n
  exact ⟨k,h (towerMinimum_least k).1.1 (towerMinimum_least k).1.2⟩

theorem zeroUpper {a : O} (e : E a) (h : ∀ k, Hit a (bandTower a k)) {x : S} (l : ht x < a) :
    ht (Φ x .z) ≤ a := by
  rw [Φ,head,addNode,send,copy.eq_3,ht]
  apply Ordinal.iSup_le; intro j
  obtain ⟨k,b⟩ := finitePulse (2^j)
  exact (b e (h k) x l).le

theorem first : ht (O10Gain2.seq 1) = howardThreshold := by
  apply le_antisymm _ howardFirst
  change ht (Φ .z .z) ≤ howardThreshold
  rw [Φ,head,addNode,send,copy.eq_3,ht]
  apply Ordinal.iSup_le; intro j
  obtain ⟨k,h⟩ := towerPulse (2^j)
  exact (h .z (ep (towerMinimum_least k).1.1)).le.trans (Ordinal.le_iSup towerMinimum k)

theorem howardE : E howardThreshold := by
  unfold howardThreshold E
  refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
  rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun k => (towerMinimum_least k).1.1.le.trans (Ordinal.le_iSup _ k)

theorem firstFeed : r (rootI (feed 0)) = howardThreshold := by
  rw [feedEq,first,mass,howardE,howardE]

theorem firstChild : r (child 1) = howardThreshold := (feedRank 0).trans firstFeed

#print axioms pulseCap
#print axioms pulseSafe
#print axioms bandMono
#print axioms finitePulse
#print axioms towerPulse
#print axioms zeroUpper
#print axioms first
#print axioms howardE
#print axioms firstFeed
#print axioms firstChild
end LogicUnity.CrossRepo.O12Gain2
