import LogicUnity.CrossRepo.PointerCoverParseWqo

/-!
# Transport of literal tapes between independently supported bases
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
variable {s v : Events} {e : Event} {kids : Fin d → Mixed} {xs : List ℕ}
variable {B D : Pat} {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}

/-- On a recognized input, read at the first block and print at the
second. Both blocks and the input tape are finite. -/
def carry (B D U : Pat) := (source B U).tape (extendBase D)

theorem carry_out (k : Product.Segment S) :
    carry B (S 5) U = (source B U).tape S := ((stored k).tape _).symm

theorem carry_in (g : Product.Segment T) (k : Product.Segment S)
    (a : InLanguage T U) : InLanguage S (carry (T 5) (S 5) U) :=
  ⟨_,(source_tape g a).1,(carry_out k).symm⟩

theorem carry_self (g : Product.Segment T) (a : InLanguage T U) :
    carry (T 5) (T 5) U = U :=
  (carry_out g).trans (source_tape g a).2

theorem carry_compare (g : Jumps T F) (k : Jumps S G)
    (a : InLanguage T U) (b : InLanguage T V) :
    compareTapes (S 5) (S 5) (carry (T 5) (S 5) U) (carry (T 5) (S 5) V) =
    compareTapes (T 5) (T 5) U V := by
  rw [carry_out k.toSegment,carry_out k.toSegment,
    compare_recovery k k (source_tape g.toSegment a).1 (source_tape g.toSegment b).1]
  exact (compare_iff.mpr
    ⟨_,_,source_spec g.toSegment a,source_spec g.toSegment b,rfl⟩).symm

theorem carry_comp (g : Product.Segment T) (k : Jumps S G) (l : Jumps L F)
    (a : InLanguage T U) :
    compareTapes (L 5) (L 5) (carry (S 5) (L 5) (carry (T 5) (S 5) U))
      (carry (T 5) (L 5) U) = some .eq := by
  have b := carry_in g k.toSegment a
  have t := source_spec k.toSegment b
  have m := (source_tape g a).1
  rw [carry_out k.toSegment] at t
  rw [carry_out l.toSegment,carry_out l.toSegment,
    compare_recovery l l (source_tape k.toSegment b).1 m,carry_out k.toSegment,recovery k m t]

theorem carry_onto (g : Jumps T F) (k : Jumps S G) (v : InLanguage S V) :
    ∃ U, InLanguage T U ∧ compareTapes (S 5) (S 5) (carry (T 5) (S 5) U) V = some .eq := by
  have h := carry_comp k.toSegment g k v
  rw [carry_self k.toSegment v] at h
  exact ⟨_,carry_in k.toSegment g.toSegment v,h⟩

theorem carry_ge (g : Jumps T F) (k : Jumps S G) (j : F ≤ G)
    (a : InLanguage T U) (u : HasRankRaw U x)
    (v : HasRankRaw (carry (T 5) (S 5) U) y) : x ≤ y := by
  rw [carry_out k.toSegment] at v
  rw [← unique g (source_spec g.toSegment a) u,
    hasRankRaw_unique v (Mixed.literal k _ (source_tape g.toSegment a).1).2]
  exact Four.base g k j _

#print axioms carry_self
#print axioms carry_compare
#print axioms carry_comp
#print axioms carry_onto
#print axioms carry_ge

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
