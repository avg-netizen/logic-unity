-- Origin: alexander-open-problems-results, module Alexander313.Carlson.PrimitiveFiniteOperations; 82 of 190 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Computability.RE
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.Encodable
import Alexander313.Carlson.PrimitiveFiniteData

/-! # PrimitiveFiniteOperations

11 of the 20 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.PrimitiveFiniteOperations:
`finset_filter`, `finset_image`, `exists_mem`, `forall_mem`, `finset_subset`, `finset_nonempty`,
`finset_union`, `finset_sdiff`, `finset_product`, `finset_range`.
-/

namespace Alexander313.Carlson.PrimitiveFiniteOperations

open Encodable PrimitiveFiniteData

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- Cardinality reads the length of the canonical list. -/
theorem finset_card : Primrec (@Finset.card α) :=
  (Primrec.list_length.comp finsetView_primrec).of_eq length_finsetView

/-- A certified predicate can be filtered over a supplied finite carrier. -/
theorem finset_filter {p : α → β → Prop} [DecidableRel p]
    (hp : PrimrecRel p) :
    Primrec₂ (fun a (s : Finset β) => s.filter (p a)) := by
  letI := Encodable.decidableEqOfEncodable β
  have hflip : PrimrecRel (fun b a => p a b) := hp.comp Primrec.snd Primrec.fst
  refine (list_toFinset.comp
    (hflip.listFilter.comp (finsetView_primrec.comp Primrec.snd) Primrec.fst)).of_eq ?_
  intro q
  ext b
  simp

/-- The image of a supplied finite set under a certified map. -/
theorem finset_image [DecidableEq γ] {f : α → β → γ} (hf : Primrec₂ f) :
    Primrec₂ (fun a (s : Finset β) => s.image (f a)) := by
  refine (list_toFinset.comp
    (Primrec.list_map (finsetView_primrec.comp Primrec.snd)
      (hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).of_eq ?_
  intro q
  ext b
  simp [mem_finsetView]

/-- Bounded existential quantification over a coded finite set. -/
theorem exists_mem {p : α → β → Prop} (hp : PrimrecRel p) :
    PrimrecRel (fun (s : Finset α) b => ∃ a ∈ s, p a b) := by
  refine (hp.exists_mem_list.comp
    (finsetView_primrec.comp Primrec.fst) Primrec.snd).of_eq ?_
  intro q
  simp [mem_finsetView]

/-- Bounded universal quantification over a coded finite set. -/
theorem forall_mem {p : α → β → Prop} (hp : PrimrecRel p) :
    PrimrecRel (fun (s : Finset α) b => ∀ a ∈ s, p a b) := by
  refine (hp.forall_mem_list.comp
    (finsetView_primrec.comp Primrec.fst) Primrec.snd).of_eq ?_
  intro q
  simp [mem_finsetView]

/-- Inclusion is a finite universal membership test. -/
theorem finset_subset : PrimrecRel ((· ⊆ ·) : Finset α → Finset α → Prop) :=
  forall_mem finset_mem

/-- A finite set is nonempty exactly when its cardinality is nonzero. -/
theorem finset_nonempty : PrimrecPred (fun s : Finset α => s.Nonempty) :=
  (Primrec.nat_lt.comp (Primrec.const 0) finset_card).of_eq
    (fun _ => Finset.card_pos)

/-- Union canonicalizes the concatenation of the two element lists. -/
theorem finset_union [DecidableEq α] :
    Primrec₂ ((· ∪ ·) : Finset α → Finset α → Finset α) := by
  refine (list_toFinset.comp (Primrec.list_append.comp
    (finsetView_primrec.comp Primrec.fst)
    (finsetView_primrec.comp Primrec.snd))).of_eq ?_
  intro q
  ext a
  simp

/-- Set difference is the corresponding nonmembership filter. -/
theorem finset_sdiff [DecidableEq α] :
    Primrec₂ ((· \ ·) : Finset α → Finset α → Finset α) := by
  have hp : PrimrecRel (fun (s : Finset α) a => a ∉ s) :=
    finset_mem.not.comp Primrec.snd Primrec.fst
  refine ((finset_filter hp).comp Primrec.snd Primrec.fst).of_eq ?_
  intro q
  ext a
  simp

/-- Cartesian products enumerate and canonicalize all pairs. -/
theorem finset_product :
    Primrec₂ (fun (s : Finset α) (t : Finset β) => s ×ˢ t) := by
  letI := Encodable.decidableEqOfEncodable (α × β)
  have hlist : Primrec (fun q : Finset α × Finset β =>
      (finsetView q.1).flatMap (fun a => (finsetView q.2).map (Prod.mk a))) :=
    Primrec.list_flatMap (finsetView_primrec.comp Primrec.fst)
      (Primrec.list_map (finsetView_primrec.comp (Primrec.snd.comp Primrec.fst))
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂
  refine (list_toFinset.comp hlist).of_eq ?_
  intro q
  ext ab
  rcases ab with ⟨a, b⟩
  simp [mem_finsetView]

/-- Initial natural-number intervals retain their existing finite-set codes. -/
theorem finset_range : Primrec Finset.range := by
  refine (list_toFinset.comp Primrec.list_range).of_eq ?_
  intro n
  ext a
  simp

end Alexander313.Carlson.PrimitiveFiniteOperations
