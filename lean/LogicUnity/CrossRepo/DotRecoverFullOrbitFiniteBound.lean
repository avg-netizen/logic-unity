import Mathlib.Order.Monotone.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.List.Count
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace LogicUnity.CrossRepo.DotRecoverFullOrbitFiniteBound
open Function
open scoped BigOperators
variable {K α : Type*} [LinearOrder α]
variable (f : K→α→α)

def run : α→List K→α
  | x,[] => x
  | x,a::l => run (f a x) l
def Active : α→List K→Prop
  | _,[] => True
  | x,a::l => x<f a x ∧ Active (f a x) l

variable (Mono : ∀ a,Monotone (f a)) (Infl : ∀ a x,x≤f a x)

include Infl in
theorem run_ge (x : α) (l : List K) : x≤run f x l := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons a l IH => exact (Infl a x).trans (IH _)

include Infl in
/-- Removing a factor which fixes the current point preserves
the exact output; the surviving word moves at every step. -/
theorem reduce (x : α) (l : List K) :
    ∃ s,Active f x s ∧ run f x s=run f x l := by
  induction l generalizing x with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons a l IH =>
    obtain ⟨s,S,E⟩:=IH (f a x)
    by_cases H : f a x=x
    · rw [H] at S E
      exact ⟨s,S,by simpa [run,H] using E⟩
    · exact ⟨a::s,⟨lt_of_le_of_ne (Infl a x) (Ne.symm H),S⟩,E⟩

variable [DecidableEq K]
include Mono Infl in
theorem iterate_mono_index (a : K) (x : α) :
    Monotone (fun n=>(f a)^[n] x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact Infl a _
include Mono Infl in
/-- Interspersed inflationary monotone maps cannot suppress the
cumulative growth from repeated occurrences of one map. -/
theorem iterate_count_le (a : K) (x : α) (l : List K) :
    (f a)^[l.count a] x≤run f x l := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons b l IH =>
    by_cases H : b=a
    · subst b
      rw [List.count_cons_self,Function.iterate_succ_apply]
      exact IH _
    · have C : (b::l).count a=l.count a := by simp [List.count_cons,H]
      rw [C]
      exact (((Mono a).iterate _) (Infl b x)).trans (IH _)

include Mono Infl in
/-- Each distinct map can move at most N-1 times along a
bounded active path, if its own Nth iterate overflows the cap
once it has started moving. Uniform in the source point. -/
theorem count_lt (cap : α) (N : ℕ)
    (H : ∀ a x,x<f a x→cap<(f a)^[N] x)
    (a : K) (x : α) (l : List K) (A : Active f x l) (B : run f x l≤cap) (Pos : 0<N) :
    l.count a<N := by
  induction l generalizing x with
  | nil => simpa using Pos
  | cons b l IH =>
    have A' : x<f b x ∧ Active f (f b x) l := A
    by_cases E : b=a
    · subst b
      by_contra! C
      have L := (iterate_mono_index f Mono Infl a x C).trans (iterate_count_le f Mono Infl a x (a::l))
      exact (H a x A'.1).not_ge (L.trans B)
    · have C : (b::l).count a=l.count a := by simp [List.count_cons,E]
      rw [C]
      exact IH _ A'.2 B

variable [Fintype K]
theorem sum_count (l : List K) : (∑ a : K,l.count a)=l.length := by
  classical
  induction l with
  | nil => simp
  | cons a l IH =>
    simp only [List.count_cons,List.length_cons]
    rw [Finset.sum_congr rfl (fun b _=>show (l.count b + if a==b then 1 else 0)=_ from rfl)]
    rw [Finset.sum_add_distrib,IH]
    have E : (∑ b : K, if a==b then 1 else 0)=1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ H
        have H' : a≠b := Ne.symm H
        simp [H']
      · simp
    rw [E]

include Mono Infl in
theorem length_bound (cap : α) (N : ℕ) (H : ∀ a x,x<f a x→cap<(f a)^[N] x)
    (Pos : 0<N) (x : α) (l : List K) (B : run f x l≤cap) :
    ∃ s,s.length≤Fintype.card K*(N-1)∧run f x s=run f x l := by
  obtain ⟨s,A,E⟩:=reduce f Infl x l
  refine ⟨s,?_ ,E⟩
  rw [←sum_count s]
  have V (a : K) : s.count a≤N-1 := by
    have P := count_lt f Mono Infl cap N H a x s A (E.trans_le B) Pos
    omega
  calc
    (∑ a : K,s.count a)≤∑ _ : K,(N-1) := Finset.sum_le_sum fun a _=>V a
    _=Fintype.card K*(N-1) := by simp

/-- Match the two outputs at an inclusive cap. The other
case is that both overflow. -/
def Match (cap x y : α) := x≤cap∨y≤cap→x=y
theorem Match.refl (cap x : α) : Match cap x x := fun _=>rfl
theorem Match.trans {cap x y z : α} (X : Match cap x y) (Y : Match cap y z) : Match cap x z := by
  rintro (L|L)
  · have E:=X (Or.inl L)
    exact E.trans (Y (Or.inl (E▸L)))
  · have E:=Y (Or.inr L)
    exact (X (Or.inr (E.symm▸L))).trans E

include Mono in
theorem run_mono (l : List K) : Monotone (fun x=>run f x l) := by
  induction l with
  | nil => exact monotone_id
  | cons a l IH => exact IH.comp (Mono a)

include Mono Infl in
/-- If a factor occurs more than N times, its FIRST
occurrence can be deleted uniformly at the inclusive cap.
Either it fixed the intermediate point, or the remaining
N copies alone overflow the cap. This is a genuine global
truncated-map equivalence, not a pointwise selection. -/
theorem erase_match (cap : α) (N : ℕ) (H : ∀ a x,x<f a x→cap<(f a)^[N] x)
    (a : K) (l : List K) (C : N<l.count a) (x : α) :
    Match cap (run f x l) (run f x (l.erase a)) := by
  induction l generalizing x with
  | nil => simp at C
  | cons b l IH =>
    by_cases E : b=a
    · subst b
      rw [List.erase_cons_head]
      change Match cap (run f (f a x) l) (run f x l)
      by_cases F : f a x=x
      · rw [F]
        exact Match.refl _ _
      · have G : x<f a x := lt_of_le_of_ne (Infl a x) (Ne.symm F)
        have Count : N≤l.count a := by rw [List.count_cons_self] at C;omega
        have Hot : cap<run f x l :=
          (H a x G).trans_le ((iterate_mono_index f Mono Infl a x Count).trans (iterate_count_le f Mono Infl a x l))
        intro Low
        rcases Low with L|L
        · exact (Hot.not_ge ((run_mono f Mono l (Infl a x)).trans L)).elim
        · exact (Hot.not_ge L).elim
    · have Count : N<l.count a := by simpa [E] using C
      rw [List.erase_cons_tail (by simpa using E)]
      exact IH Count (f b x)

include Mono Infl in
/-- The entire truncated transformation monoid of a finite
pumping-bounded family is generated by a universally finite
list of short words. The same representative works for every
input point, including those that overflow. -/
theorem global_bound (cap : α) (N : ℕ) (H : ∀ a x,x<f a x→cap<(f a)^[N] x)
    (l : List K) : ∃ s,s.length≤Fintype.card K*N∧∀ x,Match cap (run f x l) (run f x s) := by
  classical
  induction l using WellFounded.induction (measure List.length).wf with
  | h l IH =>
    by_cases B : ∀ a,l.count a≤N
    · refine ⟨l,?_ ,fun x=>Match.refl _ _⟩
      rw [←sum_count l]
      calc
        (∑ a : K,l.count a)≤∑ _ : K,N := Finset.sum_le_sum (fun a _=>B a)
        _=Fintype.card K*N := by simp
    · push_neg at B
      obtain ⟨a,B⟩:=B
      have A : a∈l := List.count_pos_iff.mp (Nat.zero_lt_of_lt B)
      have D : (l.erase a).length<l.length := by
        rw [List.length_erase_of_mem A]
        have H : 0<l.length := List.length_pos_of_mem A
        omega
      obtain ⟨s,L,Q⟩:=IH (l.erase a) D
      exact ⟨s,L,fun x=>(erase_match f Mono Infl cap N H a l B x).trans (Q x)⟩

#print axioms erase_match
#print axioms global_bound

#print axioms reduce
#print axioms count_lt
#print axioms length_bound
end LogicUnity.CrossRepo.DotRecoverFullOrbitFiniteBound

