import LogicUnity.CrossRepo.PointerCoverParseLine

/-!
# Verified parser for an arbitrary suffix of mixed child and link events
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

/-- A child may be represented by a different source with the same rows.
The state for the next letter depends only on the consumed length. -/
def readStream (R : Reader) (L : ℕ → Pat) (o : ℕ) : ℕ → List ℕ → Pat → Option Events
  | 0, _, U => if U = [] then some [] else none
  | n+1, xs, U =>
    if U = [] then some []
    else readLine R L o xs U fun e V =>
      (readStream R L o n (xs++[U.length-V.length]) V).map (e :: ·)

theorem readStream_nil (R : Reader) (L : ℕ → Pat) (o n : ℕ) (xs : List ℕ) :
    readStream R L o n xs [] = some [] := by
  cases n <;> simp [readStream]

theorem readStream_sound (u : Sound T R) (h : readStream R L o n xs U = some s) :
    proper xs.length s ∧ stream T L o xs s = U := by
  induction n generalizing xs s U with
  | zero =>
    rw [readStream] at h
    split at h <;> simp_all [proper,stream]
  | succ n ih =>
    rw [readStream] at h
    split at h
    · simp_all [proper,stream]
    obtain ⟨e,V,g,r,m⟩ := readLine_sound u h
    obtain ⟨t,a,b⟩ := Option.map_eq_some_iff.mp m
    obtain ⟨c,d⟩ := ih a
    subst s U
    simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel] at c d
    exact ⟨⟨g,c⟩,by rw [stream,d]⟩

theorem readStream_complete (u : Sound T R) (v : Through T R n)
    (h : proper xs.length s) (b : (stream T L o xs s).length ≤ n) :
    (readStream R L o n xs (stream T L o xs s)).isSome = true := by
  induction s generalizing n xs with
  | nil => rw [stream,readStream_nil]; rfl
  | cons e s ih =>
    have j := line_pos T L o xs e
    rw [stream,List.length_append] at b
    have z : stream T L o xs (e::s) ≠ [] := by
      intro a
      have c := congrArg List.length a
      rw [stream,List.length_append,List.length_nil] at c
      omega
    cases n with
    | zero => omega
    | succ n =>
      rw [proper] at h
      rw [readStream,if_neg z,stream]
      apply readLine_complete u v h.1 (by omega)
      intro a _
      simp only [List.length_append,Nat.add_sub_cancel,Option.isSome_map]
      exact ih (v.cut (Nat.le_succ n)) (by simpa using h.2) (by omega)

#print axioms readStream_sound
#print axioms readStream_complete

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
