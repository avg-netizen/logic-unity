import LogicUnity.CrossRepo.JointPinsCardinalFirstAxis

/-!
# Satisfying every future bound at once

For a point x of sufficiently high cofinality, the images of a
single smaller point can bound any small collection of tests below
the successive shifted copies of x. One more step leaves a wide
new cut for the next choice.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))
local notation "R" => up M


theorem Small.preimage (v : Small F) {f : I → I} (m : StrictMono f) : Small (f ⁻¹' F) := by
  let k (x : f ⁻¹' F) : F := ⟨f x.val,x.property⟩
  exact (mk_le_of_injective (f:=k) (fun _ _ e => Subtype.ext
    (m.injective (congrArg Subtype.val e)))).trans_lt v

theorem Small.nat (f : ℕ → I) : Small (Set.range f) := by
  have l := mk_le_aleph0 (α:=ULift.{u} ℕ)
  have e : Set.range f ⊆ Set.range (fun n : ULift.{u} ℕ => f n.down) := by
    rintro _ ⟨n,rfl⟩
    exact ⟨⟨n⟩,rfl⟩
  exact (Small.range _ (l.trans_lt (lower M))).sub e

theorem Wide.descend (a : Wide x) (b : Small F) (e : ∀ z ∈ F, z < R^[n] x) :
    ∃ y < x, ∀ z ∈ F, z < R^[n] y := by
  induction n generalizing F with
  | zero => exact a F b (fun _ m => e _ m)
  | succ n ih =>
    let S := {t : F × Ω | slice t.1.val t.2 < R^[n] x}
    let f (t : S) := slice t.val.1.val t.val.2
    have h : #(F × Ω) < δ := by
      rw [mk_prod,lift_id,lift_id]
      haveI := infinite_base M
      have t : ℵ₀ ≤ max (#F) (#Ω) := (aleph0_le_mk Ω).trans (le_max_right _ _)
      exact (mul_le_of_le t (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt b (base_lt M))
    obtain ⟨y,l,m⟩ := ih (Small.range f ((mk_set_le _).trans_lt h)) (by
      rintro _ ⟨t,rfl⟩
      exact t.property)
    refine ⟨y,l,fun z k => ?_⟩
    have v := e _ k
    rw [Function.iterate_succ_apply'] at v ⊢
    exact lt_up.mpr (Filter.mem_of_superset (lt_up.mp v) fun i w =>
      m _ (Set.mem_range_self (f:=f) ⟨(⟨z,k⟩,i),w⟩))

theorem Wide.future {G' : ℕ → Set I} (a : Wide x) (b : ∀ n : ℕ, Small (G' n))
    (e : ∀ n : ℕ, ∀ z ∈ G' n, z < R^[n] x) (d : Small F) (u : ∀ y ∈ F, y < x) :
    ∃ y < x, (∀ z ∈ F, z < y) ∧ Wide (R y) ∧ ∀ n : ℕ, ∀ z ∈ G' n, z < R^[n] y := by
  choose f h m using (fun n => a.descend (b n) (e n))
  obtain ⟨y,l,j,k⟩ := Loose.buffer a (d.union (Small.nat f)) (Set.union_subset
    (fun _ v => u _ v) (by rintro _ ⟨i,rfl⟩; exact h i))
    (fun _ g _ s' => s'.trans_lt g)
  exact ⟨y,l,fun _ g => j _ (.inl g),k,fun n z g =>
    (m n z g).trans ((up_strict.iterate n) (j _ (.inr ⟨n,rfl⟩)))⟩

end First
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Small.preimage
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Small.nat
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Wide.descend
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Wide.future
