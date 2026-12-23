import LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex
import LogicUnity.CrossRepo.DotRankWidthUpperLibraryClosure

namespace LogicUnity.CrossRepo.DotRankWidthUpperDynamicLibrary

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product
open RankLinked RoadRankA Order
open PointerCover.Stack Script
open DotRankWidthUpperScriptBounds DotRankWidthUpperScalarClosure
open DotRankWidthUpperJointKernel DotRankWidthUpperLibraryClosure
open DotRankWidthUpperSelfIndex hiding O
open OpusRankWidthMove (Wide WideOp itr itr_large wide_large wide_eps ladder ladder_strict)
open Alexander313.Carlson (coreBound)
noncomputable section

def selfSpec (k : Scheme) : Spec :=
  ((selfOp k.1).op k.2.1,selfEnum k.1 k.2.2)

theorem self_specs_good {S : List Scheme} (G : SoundSchemes S) :
    Good (S.map selfSpec) := by
  intro t T
  obtain ⟨k,K,rfl⟩ := List.mem_map.mp T
  exact (self_works (G k K).1).jumps (G k K).2

theorem self_specs_width {S : List Scheme} {n : ℕ} (N : 6≤n) (W : WideSchemes n S) :
    Fits n (S.map selfSpec) := by
  intro t T
  obtain ⟨k,K,rfl⟩ := List.mem_map.mp T
  have A := self_op_width N (W k K).1
  intro j r M
  rcases List.mem_append.mp M with M|M
  · exact (W k K).2 _ _ M
  · exact A _ _ _ M

/-- Any finite family of supported hierarchies has simultaneous
SELF-INDEXED closure points cofinal in actual ranked linked width n.
There is no fixed bound on the indices below the closure point. -/
theorem dynamic_fixed_cofinal {S : List Scheme} {n : ℕ} (N : 6≤n)
    (G : SoundSchemes S) (W : WideSchemes n S) {u : O} (U : u<linkedSup n) :
    ∃ e∈ranks n, u<e ∧ ω^e=e ∧
      ∀ k∈S,SelfPoint k.1 k.2.2 e := by
  obtain ⟨e,M,A,E,F⟩ := joint_fixed_cofinal N (self_specs_good G) (self_specs_width N W) U
  refine ⟨e,M,A,E,fun k K=>?_⟩
  have C : selfEnum k.1 k.2.2 e=e := F (selfSpec k) (List.mem_map_of_mem K)
  have R : e∈Set.range (selfEnum k.1 k.2.2) := ⟨e,C⟩
  rwa [self_range (G k K).1 (G k K).2] at R

/-- Both the next iteration index AND its argument can be generated
by completely arbitrary previous operations of the same library. -/
inductive DynamicGenerated (S : List Scheme) (u : O) : O→Prop
  | seed {x : O} : x≤u → DynamicGenerated S u x
  | script {s : Script} {ρ : ℕ→O} :
      (∀ i,has i s→DynamicGenerated S u (ρ i)) →
      DynamicGenerated S u (eval ρ s)
  | apply {k : Scheme} {β x : O} : k∈S → DynamicGenerated S u β →
      DynamicGenerated S u x → DynamicGenerated S u (itr k.1 β k.2.2 x)
  | next {k : Scheme} {β x : O} : k∈S → DynamicGenerated S u β →
      DynamicGenerated S u x → DynamicGenerated S u (nextOf (itr k.1 β k.2.2) x)
  | base {k : Scheme} {x : O} : k∈S → DynamicGenerated S u x →
      DynamicGenerated S u (k.2.2 x)

theorem dynamic_generated_lt {S : List Scheme} {u x e : O}
    (G : SoundSchemes S) (U : u<e) (E : ω^e=e)
    (F : ∀ k∈S,SelfPoint k.1 k.2.2 e)
    (P : DynamicGenerated S u x) : x<e := by
  induction P with
  | seed H => exact H.trans_lt U
  | script _ IH => exact script_below_fixed E IH
  | @apply k β x K _ _ IB IX =>
    have M := F k K
    have A : itr k.1 β k.2.2 e=e :=
      (mem_itr (G k K).1 (G k K).2 M.1.ne').mp M.2 β IB 1
    exact ((itr_normal (G k K).1 (G k K).2 β).strictMono IX).trans_eq A
  | @next k β x K _ _ IB IX =>
    have M := F k K
    have A : itr k.1 β k.2.2 e=e :=
      (mem_itr (G k K).1 (G k K).2 M.1.ne').mp M.2 β IB 1
    exact next_below_fixed (itr_normal (G k K).1 (G k K).2 β) E A IX
  | @base k x K _ IX =>
    obtain ⟨a,A⟩ := (F k K).2
    have H : k.2.2 e=e := A ▸ itr_base (G k K).1 (G k K).2 e a
    exact ((G k K).2.normal.strictMono IX).trans_eq H

/-- Even allowing dynamically generated unbounded indices in every
member of a fixed finite supported library does not suffice. A
genuine rank upper scheme must change the library of transformations
itself, not only its indices. -/
theorem dynamic_library_obstruction {S : List Scheme} (G : SoundSchemes S)
    (W : WideSchemes 6 S) {u : O} (U : u<linkedSup 6) :
    ∃ e∈ranks 6, u<e ∧ ∀ x,DynamicGenerated S u x→x<e := by
  obtain ⟨e,M,A,E,F⟩ := dynamic_fixed_cofinal le_rfl G W U
  exact ⟨e,M,A,fun _ P=>dynamic_generated_lt G A E F P⟩

theorem next_same {F : O→O} (N : IsNormal F) {x y : O}
    (L : x≤y) (H : y<nextOf F x) : nextOf F y=nextOf F x :=
  le_antisymm ((next_spec N y).2 ⟨H,(next_spec N x).1.2⟩)
    (next_le N L)

/-- The old Opus ladder was fed from a fixed floor C. Its strictness
makes each step identical to starting at the previous ladder value,
so the new literal self-closing operation attains that exact sup. -/
theorem old_ladder_exact (n : ℕ) :
    ladder n=(selfStep large (fun x : O=>ε_ x))^[n] coreBound := by
  induction n with
  | zero => rfl
  | succ n IH =>
    rw [Function.iterate_succ_apply',←IH]
    have A : coreBound≤ladder n := ladder_strict.monotone (Nat.zero_le n)
    have B := ladder_strict (Nat.lt_succ_self n)
    change ladder n<nextOf (RoadRankC.iter (ladder n) (fun x : O=>ε_ x)) coreBound at B
    rw [←itr_large] at B
    rw [ladder,←itr_large,selfStep,next_same (itr_normal large_works eps_kernel _) A B]

theorem old_ladder_attained : (⨆ n,ladder n)∈ranks 6 := by
  obtain ⟨V,T,W⟩ := core_mem (n:=6) le_rfl
  simp_rw [old_ladder_exact]
  exact ⟨_,self_close_tape large_works eps_kernel T core_power (T.nonempty_eps core_power),
    self_close_width le_rfl (wide_large le_rfl) (wide_eps le_rfl) W⟩

theorem old_ladder_strict_bound : (⨆ n,ladder n)<linkedSup 6 :=
  lt_linkedSup le_rfl old_ladder_attained

#print axioms dynamic_fixed_cofinal
#print axioms dynamic_library_obstruction
#print axioms old_ladder_attained
#print axioms old_ladder_strict_bound

end
end LogicUnity.CrossRepo.DotRankWidthUpperDynamicLibrary
