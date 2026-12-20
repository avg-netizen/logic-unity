import LogicUnity.CrossRepo.BOPathPrimitiveScan
import LogicUnity.CrossRepo.BOPathCanonical

/-!
# A primitive recursive, duplicate-free presentation

The normalizer uses the numeric address itself as a bound. The input
filter and strict comparison coincide with the executable operations
of the coded order, including their behavior on rejected inputs.
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


open RawCallOrder LogicUnity.Lanes.AstraA Notation

theorem paths : Primrec pathOf := Primrec.ofNat (List ℕ)
theorem numbers : Primrec number := Primrec.encode

theorem live_pr : Primrec live :=
  option_isSome.comp (walks.comp (const Named.bo) paths)

theorem proper_pr : Primrec proper :=
  Primrec.and.comp live_pr (losses.comp (const Named.bo) paths)

theorem lt_pr : Primrec₂ ltCode :=
  earlier_pr (const Named.bo) (paths.comp fst) (paths.comp snd)

theorem same_pr : Primrec₂ same :=
  Primrec.and.comp
    (Primrec.and.comp (live_pr.comp fst) (Primrec.not.comp lt_pr))
    (Primrec.not.comp (lt_pr.comp snd fst))

def search (n : ℕ) := (List.range (n+1)).findIdx fun j => same j n

theorem search_pr : Primrec search :=
  list_findIdx (list_range.comp Primrec.succ) (same_pr.comp snd fst).to₂

theorem search_eq (n : ℕ) (h : live n = true) : search n = reduce n h := by
  have v : reduce n h < (List.range (n+1)).length := by
    rw [List.length_range]
    exact Nat.lt_succ_of_le (reduce_le h)
  apply (List.findIdx_eq v).mpr
  simp only [List.getElem_range]
  exact ⟨Nat.find_spec (witness n h),fun j u =>
    Bool.eq_false_iff.mpr (Nat.find_min (witness n h) u)⟩

theorem canonical_pr : Primrec canonical := by
  apply (Primrec.ite (Primrec.eq.comp live_pr (const true))
    (Primrec.eq.comp search_pr Primrec.id).decide (const false)).of_eq
  intro n
  unfold canonical
  by_cases h : live n = true
  · rw [if_pos h,dif_pos h,search_eq n h]
    rfl
  rw [if_neg h,dif_neg h]

theorem valid_pr : Primrec valid := Primrec.and.comp canonical_pr proper_pr


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.paths
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.live_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.lt_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.search_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.search_eq
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.canonical_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.valid_pr
