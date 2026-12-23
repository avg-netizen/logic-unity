import LogicUnity.CrossRepo.DotRecoverFullOrbitRoots
import Mathlib.Logic.Function.Iterate
namespace LogicUnity.CrossRepo.DotRecoverFullRootColors
open Function DotRecoverFullOreAge DotRecoverFullOrbitRoots
variable {K α : Type*} [LinearOrder α] [Nonempty K] [WellFoundedLT α] (A : Action K α)

/-- Successor structure, preserved and reflected by all code
actions. Reflection of successors is essential, and is true of
actual elementary ordinal embeddings, not arbitrary monotone
maps. -/
structure Successors where
  next : α→α
  mono : StrictMono next
  rise : ∀ x,x<next x
  least : ∀ {x y},x<y→next x≤y
  act_next : ∀ a x,A.act a (next x)=next (A.act a x)
  reflect_next : ∀ a x y,A.act a x=next y→∃ v,x=next v

namespace Successors
variable {A}
variable (S : Successors A)

theorem next_root {r : α} (R : Root A r) : Root A (S.next r) := by
  intro y H
  obtain ⟨a,b,E⟩:=H
  rw [S.act_next] at E
  obtain ⟨v,rfl⟩:=S.reflect_next a y (A.act b r) E
  rw [S.act_next] at E
  exact S.mono.monotone (R _ ⟨a,b,S.mono.injective E⟩)

theorem prev_root {r : α} (R : Root A (S.next r)) : Root A r := by
  intro y H
  obtain ⟨a,b,E⟩:=H
  have L : Connected A (S.next y) (S.next r) :=
    ⟨a,b,by rw [S.act_next,S.act_next,E]⟩
  exact S.mono.le_iff_le.mp (R _ L)

/-- Every root has a finite successor color above a root which
is not itself a successor. No infinite descent can occur. -/
theorem root_color (r : α) (R : Root A r) :
    ∃ s n,Root A s ∧ s∉Set.range S.next ∧ S.next^[n] s=r := by
  induction r using (wellFounded_lt (α:=α)).induction with
  | h r IH =>
    by_cases B : r∈Set.range S.next
    · obtain ⟨s,rfl⟩:=B
      obtain ⟨v,n,V,N,E⟩:=IH s (S.rise s) (S.prev_root R)
      exact ⟨v,n+1,V,N,by rw [Function.iterate_succ_apply',E]⟩
    · exact ⟨r,0,R,B,rfl⟩

theorem act_iterate (a : K) (r : α) (n : ℕ) :
    A.act a (S.next^[n] r)=S.next^[n] (A.act a r) := by
  induction n with
  | zero => rfl
  | succ n IH => rw [Function.iterate_succ_apply',S.act_next,IH,Function.iterate_succ_apply']

theorem iterate_root {r : α} (R : Root A r) (n : ℕ) : Root A (S.next^[n] r) := by
  induction n with
  | zero => exact R
  | succ n IH => rw [Function.iterate_succ_apply'];exact S.next_root IH

theorem iterate_strict (r : α) : StrictMono (fun n : ℕ=>S.next^[n] r) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact S.rise _

theorem iterate_below {x y : α} (H : x<y) (N : y∉Set.range S.next) (n : ℕ) :
    S.next^[n] x<y := by
  induction n with
  | zero => exact H
  | succ n IH =>
    rw [Function.iterate_succ_apply']
    exact lt_of_le_of_ne (S.least IH) (fun E=>N ⟨_,E⟩)

theorem nonnext_image {r : α} (R : r∉Set.range S.next) (a : K) :
    A.act a r∉Set.range S.next := by
  rintro ⟨y,E⟩
  obtain ⟨v,V⟩:=S.reflect_next a r y E.symm
  exact R ⟨v,V.symm⟩

/-- Distinct images of a non-successor root are separated by
every finite successor color. Equal images compare exactly by
their color. Thus one root profile generates arbitrarily many
distinct root orbits in a controlled order. -/
theorem color_compare {r : α} (R : r∉Set.range S.next) (a b : K) (n m : ℕ) :
    A.act a (S.next^[n] r)<A.act b (S.next^[m] r) ↔
      A.act a r<A.act b r ∨ A.act a r=A.act b r ∧ n<m := by
  rw [S.act_iterate,S.act_iterate]
  rcases lt_trichotomy (A.act a r) (A.act b r) with L|E|G
  · have H := (S.iterate_below L (S.nonnext_image R b) n).trans_le
      ((S.iterate_strict (A.act b r)).monotone (Nat.zero_le m))
    exact iff_of_true H (Or.inl L)
  · rw [E,(S.iterate_strict _).lt_iff_lt]
    simp
  · have H := (S.iterate_below G (S.nonnext_image R a) m).trans_le
      ((S.iterate_strict (A.act a r)).monotone (Nat.zero_le n))
    exact iff_of_false H.not_gt (by simp [G.not_gt,G.ne'])

/-- The single-root profile is unchanged by the finite color. -/
theorem color_profile {r : α} (R : r∉Set.range S.next) (n : ℕ) (a b : K) :
    A.act a (S.next^[n] r)<A.act b (S.next^[n] r) ↔ A.act a r<A.act b r := by
  rw [S.color_compare R]
  simp

/-- Distinct colors are genuinely in different components when
the base point is a root (not just distinct points). -/
theorem color_components {r : α} (R : Root A r) {n m : ℕ} (N : n≠m) :
    ¬Connected A (S.next^[n] r) (S.next^[m] r) := by
  intro H
  have E := root_unique A (S.iterate_root R n) (S.iterate_root R m) H
  exact N ((S.iterate_strict r).injective E)

#print axioms next_root
#print axioms root_color
#print axioms color_compare
#print axioms color_components
end Successors
end LogicUnity.CrossRepo.DotRecoverFullRootColors
