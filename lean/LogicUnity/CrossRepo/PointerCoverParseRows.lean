import LogicUnity.CrossRepo.PointerCoverParseMove
import LogicUnity.CrossRepo.PointerCoverParseBound

/-!
# An executable decision procedure for the full mixed row language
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
variable {α : Type} {x : α}
variable {R : Reader}

/-- Evaluate the preceding base once at each slot. Direct expansion of
nested largeRows duplicates all the calls to the preceding base. -/
@[noinline] def raiseBlock (B : Pat) (j : ℕ) := largeRows (fun _ => B) j

def nextBase (T : ℕ → Pat) (j : ℕ) := raiseBlock (T j) j

theorem nextBase_eq (T : ℕ → Pat) : nextBase T = largeRows T := by
  funext j
  rfl

def descend : ℕ → (ℕ → Pat) → Reader
  | 0, _, P => if P = factorRows then some .seed else none
  | n+1, T, P =>
    if P = factorRows then some .seed
    else if P.take 5 = factorRows ∧ (T 5).length + 19 ≤ P.length then
      readMove T (descend n T) P <|> (descend n (nextBase T) P).map Mixed.raise
    else none

theorem descend_seed (T : ℕ → Pat) (n : ℕ) :
    descend n T factorRows = some .seed := by
  cases n <;> simp [descend]

theorem descend_sound (n : ℕ) (T : ℕ → Pat) : Sound T (descend n T) := by
  induction n generalizing T with
  | zero =>
    intro P p h
    rw [descend] at h
    split at h
    · cases h
      exact ⟨True.intro,by rw [Mixed.rows];exact (by assumption : P = factorRows).symm⟩
    contradiction
  | succ n ih =>
    intro P p h
    rw [descend] at h
    split at h
    · cases h
      exact ⟨True.intro,by rw [Mixed.rows];exact (by assumption : P = factorRows).symm⟩
    split at h
    · rw [nextBase_eq,Option.orElse_eq_some] at h
      rcases h with a|⟨_,a⟩
      · exact readMove_sound (ih T) a
      obtain ⟨q,v,rfl⟩ := Option.map_eq_some_iff.mp a
      exact ih (largeRows T) v
    contradiction

theorem descend_complete (n : ℕ) (g : Product.Segment T) :
    Through T (descend n T) ((T 5).length + 18 + n) := by
  induction n generalizing T with
  | zero =>
    rintro _ b ⟨p,_,rfl⟩
    by_cases a : p.rows T = factorRows
    · rw [a,descend_seed];rfl
    have e := beyond g p a
    omega
  | succ n ih =>
    rintro _ b ⟨p,f,rfl⟩
    by_cases a : p.rows T = factorRows
    · rw [a,descend_seed];rfl
    rw [descend,if_neg a,if_pos ⟨prefix_take T p,beyond g p a⟩,nextBase_eq,either]
    cases p with
    | seed => exact (a rfl).elim
    | raise p =>
      right
      rw [Option.isSome_map,Mixed.rows]
      apply ih (T := largeRows T) g.movePosition.cap _ ⟨p,f,rfl⟩
      rw [Mixed.rows] at b
      rw [large_length]
      omega
    | move p q d kids w =>
      left
      rw [following_eq] at b ⊢
      obtain ⟨u,v,k,l⟩ := f
      exact readMove_complete (descend_sound n T) (ih g) ⟨p,u,rfl⟩ ⟨q,v,rfl⟩
        (events_proper k l) b

def readRows (T : ℕ → Pat) (P : Pat) : Option Mixed :=
  descend (P.length - ((T 5).length + 18)) T P

theorem readRows_sound (T : ℕ → Pat) : Sound T (readRows T) :=
  fun _ _ h => descend_sound _ T h

theorem readRows_spec (g : Product.Segment T) (P : Pat) :
    (readRows T P).isSome = true ↔ HasRows T P := by
  constructor
  · intro h
    obtain ⟨p,u⟩ := Option.isSome_iff_exists.mp h
    exact ⟨p,readRows_sound T u⟩
  exact fun v => descend_complete _ g (by omega) v

#print axioms nextBase_eq
#print axioms descend_sound
#print axioms descend_complete
#print axioms readRows_spec

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
