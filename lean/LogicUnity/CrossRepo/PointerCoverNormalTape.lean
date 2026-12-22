import LogicUnity.CrossRepo.PointerCoverNormalOptimal

/-!
# Canonical literal tapes are a decidable set of unique rank representatives
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
open Script
variable {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}
variable {u v a b c e : Expr} {s t : Cnf} {f g : NONote}
open TransfiniteVeblenCodeSem (Diag FixAll sec_fix sec_zero_coef base_fix_of_sec)
open Alexander313.Carlson (coreBound)
variable {a' b' : Expr} {m : ℕ}
variable {B D E : Pat}

def emitTape (B : Pat) (p : Mixed) := (canonical p).tape (Parse.extendBase B)

def rewriteTape (B D U : Pat) : Option Pat := (Parse.decode B U).map (emitTape D)

def standard (B U : Pat) := rewriteTape B B U = some U

instance (B U : Pat) : Decidable (standard B U) := inferInstanceAs
  (Decidable (rewriteTape B B U = some U))

theorem emit_out (g : Product.Segment T) (p : Mixed) :
    emitTape (T 5) p = (canonical p).tape T := ((Parse.stored g).tape _).symm

theorem rewrite_out (g : Jumps T F) (l : p.legal) (B : Pat) :
    rewriteTape (T 5) B (p.tape T) = some (emitTape B p) := by
  obtain ⟨q,a⟩ := Option.isSome_iff_exists.mp (Parse.accepted g.toSegment l)
  have k : canonical q = canonical p := congrArg (realize 0)
    (form_cmp.mpr (Parse.recovery g l a))
  exact Option.map_eq_some_iff.mpr ⟨q,a,by rw [emitTape,k];rfl⟩

theorem rewrite_eq (g : Jumps T F) (l : p.legal) :
    rewriteTape (T 5) (T 5) (p.tape T) = some ((canonical p).tape T) := by
  rw [rewrite_out g l,emit_out g.toSegment]

theorem standard_emit (g : Jumps T F) (l : p.legal) : standard (T 5) (emitTape (T 5) p) := by
  rw [standard,emit_out g.toSegment,rewrite_eq g (canonical_legal l),canonical_twice l]

theorem standard_source (g : Jumps T F) (l : standard (T 5) U) :
    ∃ p : Mixed, p.legal ∧ p.tape T = U ∧ canonical p = p := by
  obtain ⟨p,a,b⟩ := Option.map_eq_some_iff.mp l
  have u := (Parse.decoded g.toSegment a).1
  exact ⟨canonical p,canonical_legal u,(emit_out g.toSegment p).symm.trans b,canonical_twice u⟩

theorem standard_exists (g : Jumps T F) (l : Parse.InLanguage T U) (a : HasRankRaw U x) :
    ∃ V, rewriteTape (T 5) (T 5) U = some V ∧ standard (T 5) V ∧ Valid V ∧ HasRankRaw V x := by
  obtain ⟨p,k,rfl⟩ := l
  have v := standard_emit g k
  rw [emit_out g.toSegment] at v
  have b := Mixed.literal g _ (canonical_legal k)
  rw [canonical_rank g k,← hasRankRaw_unique a (Mixed.literal g p k).2] at b
  exact ⟨_,rewrite_eq g k,v,b⟩

theorem standard_unique (g : Jumps T F) (l : standard (T 5) U) (r : standard (T 5) V)
    (a : HasRankRaw U x) (b : HasRankRaw V x) : U = V := by
  obtain ⟨p,h,rfl,f⟩ := standard_source g l
  obtain ⟨q,k,rfl,w⟩ := standard_source g r
  have y := hasRankRaw_unique (Mixed.literal g p h).2 a
  have z := hasRankRaw_unique (Mixed.literal g q k).2 b
  have t := (canonical_iff g h k).mpr (y.trans z.symm)
  rw [f,w] at t
  rw [t]

#print axioms rewrite_out
#print axioms standard_emit
#print axioms standard_source
#print axioms standard_exists
#print axioms standard_unique

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
