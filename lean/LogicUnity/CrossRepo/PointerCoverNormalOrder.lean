import LogicUnity.CrossRepo.PointerCoverNormalTape

/-!
# A well-order on a decidable subset of the literal tapes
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

/-- No quotient or rank certificates in the data type. -/
abbrev Code (B : Pat) := { U : Pat // standard B U }

def unpack (u : Code B) := canonical (Parse.source B u.val)

def pack (g : Jumps T F) (p : Mixed) (h : p.legal) : Code (T 5) :=
  ⟨_,standard_emit g h⟩

theorem unpack_data (g : Jumps T F) (u : Code (T 5)) :
    (unpack u).legal ∧ (unpack u).tape T = u.val ∧ canonical (unpack u) = unpack u := by
  obtain ⟨p,l,m,f⟩ := standard_source g u.property
  have a := Parse.source_spec g.toSegment (U := u.val) ⟨p,l,m⟩
  have z := Parse.decoded g.toSegment a
  have t := (Parse.same_tape g g z.1 l (z.2.trans m.symm))
  have b : unpack u = p := (congrArg (realize 0) (form_cmp.mpr t)).trans f
  rw [b]
  exact ⟨l,m,f⟩

theorem unpack_pack (g : Jumps T F) (p : Mixed) (l : p.legal) :
    unpack (pack g p l) = canonical p := by
  obtain ⟨v,e,b⟩ := unpack_data g (pack g p l)
  have k : (unpack (pack g p l)).tape T = (canonical p).tape T :=
    e.trans (emit_out g.toSegment p)
  have t := Parse.same_tape g g v (canonical_legal l) k
  exact b.symm.trans ((congrArg (realize 0) (form_cmp.mpr t)).trans (canonical_twice l))

theorem pack_unpack (g : Jumps T F) (u : Code (T 5)) :
    pack g (unpack u) (unpack_data g u).1 = u := by
  apply Subtype.ext
  change emitTape (T 5) (unpack u) = u.val
  rw [emit_out g.toSegment,(unpack_data g u).2.2,(unpack_data g u).2.1]

noncomputable def value (F : K → K) (u : Code B) := (unpack u).rank F

theorem represents (g : Jumps T F) (u : Code (T 5)) :
    Valid u.val ∧ HasRankRaw u.val (value F u) := by
  obtain ⟨l,r,_⟩ := unpack_data g u
  have y := Mixed.literal g (unpack u) l
  rw [r] at y
  exact y

theorem value_injective (g : Jumps T F) :
    Function.Injective (value (B := T 5) F) := by
  intro u v h
  have y := (represents g u).2
  rw [h] at y
  exact Subtype.ext (standard_unique g u.property v.property y (represents g v).2)

def before (u v : Code B) := (unpack u).cmp (unpack v) = .lt

instance (B : Pat) : DecidableRel (before (B := B)) :=
  fun _ _ => inferInstanceAs (Decidable ((unpack _).cmp (unpack _) = .lt))

theorem before_iff (g : Jumps T F) (u v : Code (T 5)) :
    before u v ↔ value F u < value F v := cmp_lt_iff g _ _

theorem wellOrder (g : Jumps T F) : IsWellOrder (Code (T 5)) before := by
  have eq : before (B := T 5) = Function.onFun (· < ·) (value F) := by
    funext u v
    exact propext (before_iff g u v)
  rw [eq]
  exact Function.Injective.isWellOrder _ (value_injective g)

/-- At the concrete epsilon base this is an unconditional well-order. -/
abbrev QiCode := Code (epsStep 5)

instance qiWellOrder : IsWellOrder QiCode before := wellOrder epsilon_jump

#print axioms unpack_data
#print axioms unpack_pack
#print axioms pack_unpack
#print axioms represents
#print axioms value_injective
#print axioms before_iff
#print axioms wellOrder
#print axioms qiWellOrder

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
