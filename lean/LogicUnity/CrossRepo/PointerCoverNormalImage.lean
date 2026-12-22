import LogicUnity.CrossRepo.PointerCoverNormalSource

/-!
# Exact intrinsic characterization of the rank descriptions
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

theorem printed (h : Jumps T F) (u : Printable 0 e) (a : Clean F e) :
    form (realize 0 e) = e := by
  obtain ⟨m,_,l⟩ := form_data h (realize 0 e)
  exact unique h m a (l.trans (realize_spec h u).2)

theorem form_range (h : Jumps T F) (e : Expr) :
    (∃ p : Mixed, p.legal ∧ form p = e) ↔ Printable 0 e ∧ Clean F e := by
  constructor
  · rintro ⟨p,k,rfl⟩
    exact ⟨form_printable k,(form_data h p).1⟩
  rintro ⟨u,a⟩
  exact ⟨_,(realize_spec h u).1,printed h u a⟩

theorem describe_range (h : Jumps T F) (e : Expr) :
    (∃ U, describe (T 5) U = some e) ↔ Printable 0 e ∧ Clean F e := by
  rw [← form_range h]
  constructor
  · rintro ⟨U,v⟩
    obtain ⟨p,k,rfl⟩ := Option.map_eq_some_iff.mp v
    exact ⟨p,(Parse.decoded h.toSegment k).1,rfl⟩
  rintro ⟨p,v,rfl⟩
  exact ⟨_,describe_out h v⟩

def canonical (p : Mixed) := realize 0 (form p)

theorem canonical_legal (l : p.legal) : (canonical p).legal :=
  (realize_spec epsilon_jump (form_printable l)).1

theorem canonical_form (l : p.legal) : form (canonical p) = form p :=
  printed epsilon_jump (form_printable l) (form_data epsilon_jump p).1

theorem canonical_rank (h : Jumps T F) (l : p.legal) : (canonical p).rank F = p.rank F :=
  (form_iff h).mp (canonical_form l)

theorem canonical_twice (v : p.legal) : canonical (canonical p) = canonical p :=
  congrArg (realize 0) (canonical_form v)

theorem canonical_iff (h : Jumps T F) (u : p.legal) (v : q.legal) :
    canonical p = canonical q ↔ p.rank F = q.rank F := by
  constructor
  · intro a
    rw [← canonical_rank h u,← canonical_rank h v,a]
  exact fun a => congrArg (realize 0) ((form_iff h).mpr a)

theorem canonical_tape (h : Jumps T F) (u : p.legal) (v : q.legal) :
    (canonical p).tape T = (canonical q).tape T ↔ p.rank F = q.rank F := by
  constructor
  · intro e
    rw [← canonical_rank h u,← canonical_rank h v]
    exact (cmp_eq_iff h _ _).mp (Parse.same_tape h h (canonical_legal u) (canonical_legal v) e)
  exact fun e => congrArg (Mixed.tape T) ((canonical_iff h u v).mpr e)

#print axioms form_range
#print axioms describe_range
#print axioms canonical_rank
#print axioms canonical_twice
#print axioms canonical_iff
#print axioms canonical_tape

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
