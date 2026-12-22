import LogicUnity.CrossRepo.RoadRankCIterate

namespace LogicUnity.CrossRepo.DotRankNCTIterate

open Ordinal Order
open LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadRankC

private abbrev O := Ordinal.{0}
variable {G : O → O} {α β z : O}

theorem iter_normal_any (α : O) (G : O → O) : IsNormal (iter α G) := by
  by_cases A : α = 0
  · subst α
    rw [iter_zero,largeOn]
    exact isNormal_deriv _
  · rw [iter_pos A]
    exact isNormal_derivFamily _

theorem iter_power_normal (N : IsNormal G) (α : O) (n : ℕ) :
    IsNormal ((iter α)^[n] G) := by
  induction n with
  | zero => exact N
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact iter_normal_any _ _

theorem mem_iter_positive (N : IsNormal G) (A : α ≠ 0) :
    z ∈ Set.range (iter α G) ↔ ∀ β < α, ∀ n : ℕ, (iter β)^[n] G z = z := by
  rw [iter_pos A]
  let f := fun p : Set.Iio α × ℕ => (iter p.1.1)^[p.2] G
  change z ∈ Set.range (derivFamily f) ↔ _
  rw [mem_range_derivFamily (f:=f) (fun p => iter_power_normal N p.1.1 p.2)]
  constructor
  · intro H β B n
    exact H (⟨⟨β,B⟩,n⟩ : Set.Iio α × ℕ)
  · intro H p
    exact H p.1.1 p.1.2 p.2

theorem iter_fixed_of_lt (N : IsNormal G) (L : β < α) (y : O) :
    iter β G (iter α G y) = iter α G y :=
  (mem_iter_positive N (ne_of_gt (zero_le.trans_lt L))).mp ⟨y,rfl⟩ β L 1

theorem iter_succ_general (N : IsNormal G) (β : O) :
    iter (β+1) G = derivFamily (fun n : ℕ => (iter β)^[n] G) := by
  apply (StrictMono.range_inj (iter_normal_any _ _).strictMono
    (isNormal_derivFamily _).strictMono).mp
  ext z
  rw [mem_iter_positive N (by exact ne_of_gt (zero_le.trans_lt (lt_add_one β))),
    mem_range_derivFamily (fun n => iter_power_normal N β n)]
  constructor
  · intro H n
    exact H β (lt_add_one _) n
  · intro H γ L n
    rcases (Order.lt_add_one_iff.mp L).lt_or_eq with E | E
    · exact (mem_iter_positive N (ne_of_gt (zero_le.trans_lt E))).mp
        ⟨z,H 1⟩ γ E n
    · subst γ
      exact H n

theorem iter_lim_general (N : IsNormal G) {b : ℕ → O}
    (L : ∀ n, b n < α) (C : ∀ β < α, ∃ n, β < b n) :
    iter α G = derivFamily (fun n => iter (b n) G) := by
  apply (StrictMono.range_inj (iter_normal_any _ _).strictMono
    (isNormal_derivFamily _).strictMono).mp
  ext z
  rw [mem_iter_positive N (ne_of_gt (zero_le.trans_lt (L 0))),
    mem_range_derivFamily (fun n => iter_normal_any (b n) G)]
  constructor
  · intro H n
    exact H _ (L n) 1
  · intro H β B n
    obtain ⟨k,K⟩ := C β B
    exact (mem_iter_positive N (ne_of_gt (zero_le.trans_lt K))).mp
      ⟨z,H k⟩ β K n

#print axioms iter_normal_any
#print axioms iter_fixed_of_lt
#print axioms iter_succ_general
#print axioms iter_lim_general
end LogicUnity.CrossRepo.DotRankNCTIterate
