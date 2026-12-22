import LogicUnity.CrossRepo.PointerCoverParseBase

/-!
# Membership in the literal language from two finite inputs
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

def InLanguage (T : ℕ → Pat) (U : Pat) := ∃ p : Mixed, p.legal ∧ p.tape T = U

/-- B is the base step at position 5. The input U includes the stem. -/
def decode (B U : Pat) : Option Mixed :=
  if U.take stem.length = stem then readRows (extendBase B) (U.drop stem.length)
  else none

theorem decoded (g : Product.Segment T) (h : decode (T 5) U = some p) :
    p.legal ∧ p.tape T = U := by
  unfold decode at h
  split at h
  · rename_i u
    obtain ⟨v,r⟩ := readRows_sound _ h
    refine ⟨v,?_⟩
    rw [(stored g).tape p,Mixed.tape,r]
    simpa only [u] using List.take_append_drop stem.length U
  contradiction

theorem accepted (g : Product.Segment T) (v : p.legal) :
    (decode (T 5) (p.tape T)).isSome = true := by
  rw [decode,Mixed.tape,List.take_left,if_pos rfl,List.drop_left,
    readRows_spec ((stored g).segment g)]
  exact ⟨p,v,((stored g).rows p).symm⟩

theorem decode_spec (g : Product.Segment T) (U : Pat) :
    (decode (T 5) U).isSome = true ↔ InLanguage T U := by
  constructor
  · intro h
    obtain ⟨p,u⟩ := Option.isSome_iff_exists.mp h
    exact ⟨p,decoded g u⟩
  rintro ⟨p,u,rfl⟩
  exact accepted g u

theorem decode_none (g : Product.Segment T) (U : Pat) :
    decode (T 5) U = none ↔ ¬ InLanguage T U := by
  rw [← decode_spec g]
  cases decode (T 5) U <;> simp

theorem literal (g : Jumps T F) (h : decode (T 5) U = some p) :
    Valid U ∧ HasRankRaw U (p.rank F) := by
  obtain ⟨v,rfl⟩ := decoded g.toSegment h
  exact Mixed.literal g p v

theorem unique (g : Jumps T F) (h : decode (T 5) U = some p) (l : HasRankRaw U x) :
    p.rank F = x := hasRankRaw_unique (literal g h).2 l

theorem recovery (g : Jumps T F) (f : p.legal) (h : decode (T 5) (p.tape T) = some q) :
    q.cmp p = .eq := (cmp_eq_iff g _ _).mpr (unique g h (Mixed.literal g p f).2)

/-- Even in the presence of two compilations without a common base
step, their ranks agree at every supported base if the jump functions
agree at the given bases. -/
theorem same_tape (g : Jumps T F) (k : Jumps S F) (u : p.legal) (v : q.legal)
    (h : p.tape T = q.tape S) : p.cmp q = .eq := by
  have l := (Mixed.literal g p u).2
  rw [h] at l
  exact (cmp_eq_iff g _ _).mpr (hasRankRaw_unique l (Mixed.literal k q v).2)

#print axioms decoded
#print axioms decode_spec
#print axioms decode_none
#print axioms literal
#print axioms unique
#print axioms recovery
#print axioms same_tape

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
