import LogicUnity.CrossRepo.RealizeReplicaComplete
import LogicUnity.CrossRepo.RawCompletionConfluence

/-!
# Comparison for an arbitrary finite normalization

The maps on parents and on the E limits are both read from the steps.
The latter need not be a shift of the tail by a finite constant.
-/

namespace LogicUnity.CrossRepo.RealizeReplica

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega RealizeBranches
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy

variable {a b c d i k m n r t u : ℕ} {f g : ℕ → ℕ} {P Q R : Pat} {T S V : Deck}
open RawNormalizationReduction (CompleteStep Normalizes)
open RawCompletionConfluence (canonical canonical_path canonical_limit)
open RealizeChartSteps (relay)
variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : EmbeddingAlgebra α} {C : ComposeLaws E} {j : E.A} {ks : List ℕ}

def result (P : Pat) (ks : List ℕ) :=
  ks.foldl (fun X i => fullcomp X (i+1)) P

def streamMap : List ℕ → Pat → ℕ → ℕ
  | [], _ => id
  | i :: is, P => streamMap is (fullcomp P (i+1)) ∘ stepMap P i

inductive Allowed : Pat → List ℕ → Prop
  | nil {P : Pat} : Allowed P []
  | cons {P : Pat} {i : ℕ} {ks : List ℕ} (e : i < P.length) (suit : suitable P[i].1 = true)
    (tail : Allowed (fullcomp P (i+1)) ks) : Allowed P (i::ks)

theorem normalization :
    Normalizes P Q ↔ ∃ ks, Allowed P ks ∧ result P ks = Q := by
  constructor
  · intro t
    induction t using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[],.nil,rfl⟩
    | head step _ ih =>
      obtain ⟨ks,s,rfl⟩ := ih
      cases step with
      | atRow i e a => exact ⟨i::ks,.cons e a s,rfl⟩
  · rintro ⟨ks,e,rfl⟩
    induction e with
    | nil => exact .refl
    | cons e a _ ih => exact .head (.atRow _ e a) ih

theorem descending (v : Valid P) (order : ks.Pairwise (· > ·))
    (items : ∀ k ∈ ks, ∃ e : k < P.length, suitable P[k].1 = true) : Allowed P ks := by
  induction ks generalizing P with
  | nil => exact .nil
  | cons k ks ih =>
    obtain ⟨e,t⟩ := items k (by simp)
    obtain ⟨u,keep,len⟩ := fullcomp_post v e t
    refine .cons e t (ih u (List.pairwise_cons.mp order).2 ?_)
    intro i hi
    obtain ⟨b,w⟩ := items i (by simp [hi])
    have l := (List.pairwise_cons.mp order).1 i hi
    have eq := keep.getElem (i:=i) (by rw [List.length_take];omega)
    rw [List.getElem_take] at eq
    exact ⟨b.trans_le len,(congrArg (fun r : Row × ℕ => suitable r.1) eq.symm).trans w⟩

theorem sweep (v : Valid P) : Allowed P (schedule P) := by
  refine descending v (List.Pairwise.sublist (List.filter_sublist ..) List.pairwise_lt_range.reverse) ?_
  intro i e
  obtain ⟨m,t⟩ := List.mem_filter.mp e
  have idx := List.mem_range.mp (List.mem_reverse.mp m)
  exact ⟨idx,by simpa only [List.getD_eq_getElem _ _ idx] using t⟩

namespace Allowed
variable (h : Allowed P ks)
include h

theorem raw : Normalizes P (result P ks) := normalization.mpr ⟨_,h,rfl⟩

theorem parent (v : Valid P) (len : T.2.length = P.length) :
    Carries P.length (result P ks).length (relay ks P) T (finish ks P T) := by
  induction h generalizing T with
  | nil => exact Carries.refl len
  | @cons P i ks e suit _ ih =>
    have c := filled_move T (show i < T.2.length by omega) (requests P i)
    rw [len,←final_length v e suit] at c
    exact c.trans (ih (fullcomp_post v e suit).1 c.len')

theorem realized (v : Realized C j P T) : Realized C j (result P ks) (finish ks P T) := by
  induction h generalizing T with
  | nil => exact v
  | cons e suit _ ih => exact ih (v.complete e suit).1

theorem limit (v : AtLimit C j P T) :
    AtLimit C j (result P ks) (finish ks P T) ∧
    Link P (result P ks) (streamMap ks P) T (finish ks P T) := by
  induction h generalizing T with
  | nil =>
    exact ⟨v,v.ok.valid,v.lim,v.ok.valid,v.lim,fun n => Carries.refl (v.finite n).length⟩
  | @cons P i ks e suit _ ih =>
    have q := step_link v.ok.valid v.lim v.ok.length e suit
    obtain ⟨z,_,small⟩ := v.ok.complete e suit
    have l : Aligned C j (RealizeQiTrace.complete P T i) :=
      fun k b => (small k (by omega)).trans (v.base k b)
    obtain ⟨u,s⟩ := ih ⟨z,q.lim',l⟩
    exact ⟨u,q.trans s⟩

theorem branches (v : Valid P) (l : Raw.case P = .limit) (n : ℕ) :
    Normalizes (child P n) (child (result P ks) n) := by
  obtain ⟨Q,_,e,t⟩ := RawCompleteReduction.normalization_limit v h.raw l (run v l n)
  conv_rhs => rw [child,e]
  exact t

end Allowed

theorem canonical_compare (v : AtLimit C j P T) :
    AtLimit C j (canonical P) (finish (schedule P) P T) ∧
    Link P (canonical P) (streamMap (schedule P) P) T (finish (schedule P) P T) ∧
    ∀ n, child (canonical P) n = canonical (child P n) := by
  obtain ⟨x,c⟩ := (sweep v.ok.valid).limit v
  refine ⟨x,c,fun n => ?_⟩
  rw [child,(canonical_limit v.ok.valid v.lim (run v.ok.valid v.lim n)).2]
  rfl


end LogicUnity.CrossRepo.RealizeReplica

#print axioms LogicUnity.CrossRepo.RealizeReplica.normalization
#print axioms LogicUnity.CrossRepo.RealizeReplica.sweep
#print axioms LogicUnity.CrossRepo.RealizeReplica.Allowed.parent
#print axioms LogicUnity.CrossRepo.RealizeReplica.Allowed.realized
#print axioms LogicUnity.CrossRepo.RealizeReplica.Allowed.limit
#print axioms LogicUnity.CrossRepo.RealizeReplica.Allowed.branches
#print axioms LogicUnity.CrossRepo.RealizeReplica.canonical_compare
