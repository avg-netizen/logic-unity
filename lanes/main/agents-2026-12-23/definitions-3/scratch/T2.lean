import PlainArith
import LogicUnity.CrossRepo.RoadCrossRootPlainMoreProof
import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootOpsNormLt

/-! # Names: decision, comparison, canonical names, arithmetic

`total_search`: a search that always ends on a decidable set is a computable function. `namesDecided`, `namesCompared`, `namesCanonical`, `arithKnown`, `heightClosed`. -/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 100000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith

open PlainMain PlainMore
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open PointerCover.Stack
open BOPath.Above.Product (epsStep epsilon_jump)
open scoped Ordinal
open Ordinal
set_option autoImplicit false

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {x y z : O} {i j k : CutAddr} {u v : CNam}

/-- A search that ends on every input in a decidable set, as a computable function. -/
theorem total_search {α σ : Type} [Primcodable α] [Primcodable σ] {p : α → ℕ → Option σ} (h : Computable fun q : α × ℕ => p q.1 q.2) {b : α → Bool} (hb : Computable b)
    {d : α → σ} (hd : Computable d) (yes : ∀ a, b a = true → ∃ n, (p a n).isSome = true) : ∃ f : α → σ, Computable f ∧ ∀ a, b a = true → ∃ n, p a n = some (f a) := by
  have ex : ∀ a, ∃ o : Option σ, (b a = true → ∃ n, p a n = o ∧ o.isSome = true ∧ ∀ m < n, (p a m).isSome = false) ∧ (b a = false → o = none) := fun a => by
    cases e : b a with
    | false => exact ⟨none,fun h => (Bool.false_ne_true h).elim,fun _ => rfl⟩
    | true => exact ⟨p a (Nat.find (yes a e)),fun _ => ⟨_,rfl,Nat.find_spec (yes a e),fun m l => Bool.eq_false_iff.mpr (Nat.find_min (yes a e) l)⟩,fun h => (Bool.false_ne_true h.symm).elim⟩
  choose g hg using ex
  have cg : Computable g := search_comp h hb (fun a e => (hg a).1 e) fun a e => (hg a).2 e
  refine ⟨fun a => (g a).getD (d a),Computable.option_getD cg hd,fun a e => ?_⟩
  obtain ⟨n,q,s,_⟩ := (hg a).1 e
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp s
  refine ⟨n,?_⟩
  change p a n = some ((g a).getD (d a))
  rw [q,ht]; rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith
