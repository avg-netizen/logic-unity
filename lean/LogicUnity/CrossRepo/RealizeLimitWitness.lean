import LogicUnity.CrossRepo.RealizeLimitPowers
import LogicUnity.CrossRepo.RealizeQiFactors
import Mathlib.Algebra.Free

/-!
# Recovering each finite table from an idempotent on composition lists

The witnesses are nonempty lists of the same pure terms used by the Qi
compiler. Their product concatenates lists. Every critical edge lifts to
a genuine nonprincipal idempotent. Testing a term after this list forgets
exactly the distinctions invisible in the corresponding finite table.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit
open LogicUnity.TrackA LaverFBridge AppDyadicCritical Filter
open RealizeQiFactors (nest factors)

abbrev Stack := FreeSemigroup LTerm

def letters (s : Stack) : List LTerm := s.1 :: s.2

def combine : List LTerm → Point
  | [] => top
  | a :: xs => comp (word a) (combine xs)

def profile (s : Stack) := combine (letters s)

theorem combine_append (xs ys : List LTerm) :
    combine (xs ++ ys) = comp (combine xs) (combine ys) := by
  induction xs with
  | nil => exact (top_comp _).symm
  | cons a xs ih => rw [List.cons_append,combine,combine,ih,assoc]

theorem profile_mul (s t : Stack) : profile (s*t) = comp (profile s) (profile t) :=
  combine_append (letters s) (letters t)

theorem combine_nest (xs : List LTerm) (a : LTerm) :
    word (nest xs a) = app (combine xs) (word a) := by
  induction xs with
  | nil => exact (top_app _).symm
  | cons b xs ih => rw [nest,combine,comp_app,←ih,app_word]

theorem combine_map (xs ys : List LTerm) :
    combine (ys.map (nest xs)) = app (combine xs) (combine ys) := by
  induction ys with
  | nil => exact (app_top _).symm
  | cons b ys ih => rw [List.map_cons,combine,combine,combine_nest,ih,app_comp]

theorem combine_compiler (c : RealizeQiSource.Code) (n : ℕ) :
    (combine (factors c)).val n = RealizeQiComparison.residue n c := by
  induction c with
  | gen => rw [factors,combine,combine,comp_top];rfl
  | app a b f g => rw [factors,combine_map,app_at,f,g];rfl
  | comp a b f g => rw [factors,combine_append,comp_at,f,g];rfl

theorem dense_profile : DenseRange profile := by
  rw [DenseRange,density]
  intro x n
  refine ⟨_,⟨FreeSemigroup.of (sample x n),rfl⟩,?_⟩
  change (comp (word (sample x n)) top).val n = _
  rw [comp_top]
  exact sample_eq _ le_rfl

attribute [local instance] Ultrafilter.semigroup

theorem stack_free {U : Ultrafilter Stack} (e : U * U = U) :
    (U : Filter Stack) ≤ cofinite := by
  rcases U.le_cofinite_or_eq_pure with h|⟨s,h⟩
  · exact h
  · subst U
    have g : (∀ᶠ t in (↑(pure s * pure s : Ultrafilter Stack) : Filter Stack), t = s) := by
      rw [e,Ultrafilter.coe_pure]
      simp
    rw [Ultrafilter.eventually_mul,Ultrafilter.coe_pure] at g
    have v : s*s = s := by simpa using g
    have b := congrArg (fun r : Stack => r.2.length) v
    simp only [FreeSemigroup.tail_mul,List.length_append,List.length_cons] at b
    omega

theorem stack_spectrum (x : Point) :
    (∃ U : Ultrafilter Stack, (U : Filter Stack) ≤ cofinite ∧ U * U = U ∧ lim U profile = x) ↔
    x = top ∨ ∃ k, x = edge k := by
  rw [←idempotents]
  have a := lift_idem profile profile_mul x
  simp only [dense_profile.closure_range,Set.mem_univ,true_and] at a
  rw [←a]
  exact ⟨fun ⟨U,_,e,h⟩ => ⟨U,e,h⟩,fun ⟨U,e,h⟩ => ⟨U,stack_free e,e,h⟩⟩

def along (s : Stack) (w : LTerm) := nest (letters s) w

theorem observed (U : Ultrafilter Stack) (w : LTerm) :
    lim U (fun s => word (along s w)) = app (lim U profile) (word w) := by
  have eq : (fun s => word (along s w)) = (fun s => app (profile s) (word w)) :=
    funext (fun s => combine_nest (letters s) w)
  rw [eq,lim_shared U profile (fun _ => word w) _ cont_app]
  have e : lim U (fun _ => word w) = word w :=
    tendsto_nhds_unique (tends_lim _ _) tendsto_const_nhds
  rw [e]

section Models
variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (E : EmbeddingAlgebra α) (j : E.A)

def agrees (U : Ultrafilter Stack) (a b : LTerm) :=
  ∀ q : Question, ({s | Question.reads E j (along s a) q} ∈ U ↔
    {s | Question.reads E j (along s b) q} ∈ U)

theorem agrees_iff (U : Ultrafilter Stack) (a b : LTerm) :
    agrees E j U a b ↔ app (lim U profile) (word a) = app (lim U profile) (word b) := by
  rw [←observed,←observed]
  have aux (c : LTerm) (q : Question) :
      Question.yes (lim U (fun s => word (along s c))) q = true ↔
        {s | Question.reads E j (along s c) q} ∈ U := by
    change lim U _ ∈ q.set ↔ _
    rw [mem_lim q.clopen]
    simp only [Set.preimage,Question.set,Set.mem_setOf_eq,Question.semantics E j]
  unfold agrees
  simp only [←aux]
  exact ⟨fun e => Question.separate (fun q => Bool.eq_iff_iff.mpr (e q)),
    fun e q => by rw [e]⟩

theorem recover_table (k : ℕ) :
    ∃ U : Ultrafilter Stack, (U : Filter Stack) ≤ cofinite ∧ U * U = U ∧
      ∀ a b : LTerm, agrees E j U a b ↔ evalL k a = evalL k b := by
  obtain ⟨U,f,e,h⟩ := (stack_spectrum (edge k)).mpr (.inr ⟨k,rfl⟩)
  refine ⟨U,f,e,fun a b => ?_⟩
  rw [agrees_iff,h,edge_test]
  rfl

end Models

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.combine_compiler
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.stack_spectrum
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.observed
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.agrees_iff
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.recover_table
