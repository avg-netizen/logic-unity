import LogicUnity.CrossRepo.PointerCoverNormalTidy

/-!
# One effective expression for each rank, independent of diagram and base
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

theorem tidy_fixed (h : Jumps T F) (l : u.WF F) (a : Clean F u) : tidy u = u :=
  unique h (tidy_spec h l).1 a (tidy_spec h l).2.2

theorem tidy_twice (h : Jumps T F) (l : u.WF F) : tidy (tidy u) = tidy u :=
  tidy_fixed h (tidy_spec h l).2.1 (tidy_spec h l).1

/-- A single effective description for the rank, including all base
changes. The root stage is zero. -/
def form (p : Mixed) := tidy (p.toExpr 0)

theorem form_data (h : Jumps T F) (p : Mixed) :
    Clean F (form p) ∧ (form p).WF F ∧ (form p).val F = p.rank F := by
  obtain ⟨a,b⟩ := toExpr_spec h p 0
  obtain ⟨l,r,w⟩ := tidy_spec h a
  exact ⟨l,r,w.trans b⟩

theorem form_iff (h : Jumps T F) : form p = form q ↔ p.rank F = q.rank F := by
  obtain ⟨a,_,u⟩ := form_data h p
  obtain ⟨b,_,v⟩ := form_data h q
  rw [← u,← v]
  exact ⟨congrArg (Expr.val F),unique h a b⟩

theorem form_cmp : form p = form q ↔ p.cmp q = .eq :=
  (form_iff epsilon_jump).trans (cmp_eq_iff epsilon_jump p q).symm

def describe (B U : Pat) := (Parse.decode B U).map form

theorem describe_out (h : Jumps T F) (v : p.legal) :
    describe (T 5) (p.tape T) = some (form p) := by
  obtain ⟨q,k⟩ := Option.isSome_iff_exists.mp (Parse.accepted h.toSegment v)
  exact Option.map_eq_some_iff.mpr ⟨q,k,form_cmp.mpr (Parse.recovery h v k)⟩

theorem describe_in (h : Jumps T F) (l : describe (T 5) U = some u) :
    Valid U ∧ HasRankRaw U (u.val F) ∧ Clean F u ∧ u.WF F := by
  obtain ⟨p,a,rfl⟩ := Option.map_eq_some_iff.mp l
  obtain ⟨m,n,j⟩ := form_data h p
  rw [j]
  exact ⟨(Parse.literal h a).1,(Parse.literal h a).2,m,n⟩

theorem describe_iff (h : Jumps T F) (k : Jumps S F)
    (l : describe (T 5) U = some u) (r : describe (S 5) V = some v)
    (a : HasRankRaw U x) (b : HasRankRaw V y) :
    u = v ↔ x = y := by
  obtain ⟨_,m,c,_⟩ := describe_in h l
  obtain ⟨_,n,d,_⟩ := describe_in k r
  rw [← hasRankRaw_unique m a,← hasRankRaw_unique n b]
  exact ⟨congrArg (Expr.val F),unique h c d⟩

theorem describe_carry (h : Jumps T F) (k : Jumps S G)
    (a : Parse.InLanguage T U) :
    describe (S 5) (Parse.carry (T 5) (S 5) U) = describe (T 5) U := by
  obtain ⟨r,l,z⟩ := a
  rw [Parse.carry_out k.toSegment,describe_out k
    (Parse.source_tape h.toSegment (U := U) ⟨r,l,z⟩).1]
  rw [describe,Parse.source_spec h.toSegment (show Parse.InLanguage T U from ⟨r,l,z⟩)]
  rfl

#print axioms tidy_twice
#print axioms form_data
#print axioms form_iff
#print axioms form_cmp
#print axioms describe_iff
#print axioms describe_carry

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
