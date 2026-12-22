import LogicUnity.CrossRepo.PointerCoverParsePrune

/-!
# Recover a realization with the least possible nesting at its raw rank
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
open Script
variable {a b c : Four}

/-- Return the least nesting bound and a literal representative. -/
def leastSource (B U : Pat) : Option (ℕ × Mixed) :=
  (decode B U).map fun p => (p.grade - 1,reduce p)

theorem least_domain (g : Product.Segment T) :
    (leastSource (T 5) U).isSome = true ↔ InLanguage T U := by
  rw [leastSource,Option.isSome_map,decode_spec g]

theorem least_spec (g : Jumps T F) (u : leastSource (T 5) U = some (n,p)) :
    p.legal ∧ p.tape T = U ∧ Bounded n p ∧
    ∀ q : Mixed, p.rank F ≤ q.rank F → n ≤ q.depth := by
  obtain ⟨r,h,e⟩ := Option.map_eq_some_iff.mp u
  obtain ⟨v,f⟩ := decoded g.toSegment h
  cases e
  have l : (reduce r).legal := prune_legal (trim_legal v)
  refine ⟨l,(reduce_tape _ _).trans f,reduce_bounded v (by omega),?_⟩
  have eq : (reduce r).rank F = r.rank F := by
    apply (cmp_eq_iff g _ _).mp
    exact same_tape g g l v (reduce_tape _ _)
  intro q k
  rw [eq] at k
  exact (Nat.sub_le_sub_right (grade_mono g k) 1).trans (cost_lower q)

theorem least_exact (g : Jumps T F) (u : leastSource (T 5) U = some (n,p)) :
    p.depth = n ∧ HasRankRaw U (p.rank F) ∧
      ∀ m, (∃ q : Mixed, q.legal ∧ q.tape T = U ∧ Bounded m q) ↔ n ≤ m := by
  obtain ⟨v,f,l,h⟩ := least_spec g u
  have t : p.depth = n := le_antisymm l.depth (h _ le_rfl)
  have a := (Mixed.literal g p v).2
  rw [f] at a
  refine ⟨t,a,fun m => ⟨?_,?_⟩⟩
  · rintro ⟨q,k,b,c⟩
    have y := (Mixed.literal g q k).2
    rw [b] at y
    exact (h q (hasRankRaw_unique a y).le).trans c.depth
  intro r
  exact ⟨prune p,prune_legal v,by rw [Mixed.tape,prune_rows];exact f,
    prune_bounded (t.trans_le r)⟩

theorem least_cut (g : Jumps T F) (u : leastSource (T 5) U = some (n,p))
    (a : HasRankRaw U x) (m : ℕ) :
    n ≤ m ↔ x < ceilingAt (stage F m) := by
  obtain ⟨r,h,e⟩ := Option.map_eq_some_iff.mp u
  cases e
  rw [← unique g h a,first_bound g]
  omega

def within (B U : Pat) (m : ℕ) := (decode B U).any fun p => decide (p.grade ≤ m+1)

theorem within_spec (g : Jumps T F) (m : ℕ) :
    within (T 5) U m = true ↔ ∃ q : Mixed, q.legal ∧ q.tape T = U ∧ Bounded m q := by
  unfold within
  cases h : decode (T 5) U with
  | none =>
    simp only [Option.any_none,Bool.false_eq_true,false_iff]
    rintro ⟨q,k,f,_⟩
    exact (decode_none g.toSegment _).mp h ⟨q,k,f⟩
  | some p =>
    have b : leastSource (T 5) U = some (p.grade-1,reduce p) := by rw [leastSource,h];rfl
    rw [(least_exact g b).2.2 m,Option.any_some,decide_eq_true_eq]
    omega

#print axioms least_domain
#print axioms least_spec
#print axioms least_exact
#print axioms least_cut
#print axioms within_spec

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
