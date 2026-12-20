import LogicUnity.CrossRepo.BOPathSuccessorExact
import LogicUnity.CrossRepo.RankLowerBounds

/-!
# Primitive recursion for Kleene–Brouwer comparison

The witness for a comparison is the first differing address
component, allowing the right address to end at that component.
-/

namespace LogicUnity.CrossRepo.BOPath.Literal
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RankLowerBounds (LitLT litLT_isWellOrder rank_lt_literal_type)
open Order (IsSuccLimit)
variable {c d : O} {f g : List ℕ → O}

open Primrec
open Notation (pathOf number path_number number_path)
variable {X : Type} [Primcodable X]

def difference (i : ℕ) (s : Row × Row) : Prop :=
  s.1.take i=s.2.take i ∧ (s.2.length ≤ i ∨ s.1.getD i 0<s.2.getD i 0)

theorem kb_iff : KB xs ys ↔ ∃ n<xs.length,difference n (xs,ys) := by
  constructor
  · intro k
    induction k with
    | beforeRoot => exact ⟨0,by simp, rfl,Or.inl le_rfl⟩
    | earlier l => exact ⟨0,by simp,rfl,Or.inr l⟩
    | same k ih =>
      obtain ⟨n,l,r⟩ := ih
      refine ⟨n+1,Nat.succ_lt_succ l,?_⟩
      simpa [difference,List.getD] using r
  intro w
  obtain ⟨n,l,r⟩ := w
  induction n generalizing xs ys with
  | zero =>
    cases xs with
    | nil => cases l
    | cons i xs =>
      cases ys with
      | nil => exact .beforeRoot _ _
      | cons j ys => exact .earlier (r.2.resolve_left (by simp))
  | succ n ih =>
    cases xs with
    | nil => cases l
    | cons i xs =>
      cases ys with
      | nil => exact .beforeRoot _ _
      | cons j ys =>
        simp [difference,List.getD] at r
        obtain ⟨⟨rfl,e⟩,t⟩ := r
        exact .same (ih (Nat.lt_of_succ_lt_succ l) (by simpa [difference,List.getD,e] using t))

theorem difference_pr : PrimrecRel difference :=
  (Primrec.eq.comp (list_take.comp fst (fst.comp snd)) (list_take.comp fst (snd.comp snd))).and
    ((nat_le.comp (list_length.comp (snd.comp snd)) fst).or
      (nat_lt.comp ((list_getD 0).comp (fst.comp snd) fst) ((list_getD 0).comp (snd.comp snd) fst)))

theorem kb_pr : PrimrecRel KB := by
  apply (difference_pr.exists_mem_list.comp (list_range.comp (list_length.comp fst))
    Primrec.id).of_eq
  intro s
  simp [kb_iff]

theorem compare_pr : Primrec₂ (fun xs ys=>decide (kbCompare xs ys=.lt)) := by
  letI : DecidableRel KB := fun s t=>decidable_of_iff _ (kb_decision s t)
  exact kb_pr.decide.of_eq fun xs ys=>by simp [kb_decision]

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.kb_iff
#print axioms LogicUnity.CrossRepo.BOPath.Literal.difference_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.kb_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.compare_pr
