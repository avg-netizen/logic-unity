import LogicUnity.CrossRepo.PointerCoverParseReader

/-!
# Recovering a prior letter or a relocated child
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

def readLine (R : Reader) (L : ℕ → Pat) (o : ℕ) (xs : List ℕ) (U : Pat)
    (c : Event → Pat → Option α) : Option α :=
  ((List.range xs.length).findSome? fun i =>
    if U.take 1 = [nodeRow (o+(xs.take i).sum) (o+xs.sum)] then
      c (.link i) (U.drop 1)
    else none) <|>
  (Placement.child L o xs).read R U (fun p W => c (.kid p) W)

variable {c : Event → Pat → Option α}

theorem line_pos (T L : ℕ → Pat) (o : ℕ) (xs : List ℕ) (e : Event) :
    0 < (line T L o xs e).length := by
  cases e with
  | link i => exact Nat.zero_lt_one
  | kid p =>
    rw [line_kid_len]
    suffices h : 0 < (p.rows T).length by omega
    induction p generalizing T with
    | seed => change 0 < factorRows.length; decide
    | raise p ih => exact ih (largeRows T)
    | move p q d kids w _ _ _ =>
      rw [following_eq]
      simp only [assemble,List.length_append,start_len]
      omega

theorem readLine_sound (u : Sound T R) (h : readLine R L o xs U c = some x) :
    ∃ e V, legalEvent xs.length e ∧ U = line T L o xs e ++ V ∧ c e V = some x := by
  rw [readLine,Option.orElse_eq_some] at h
  rcases h with d|⟨_,d⟩
  · obtain ⟨i,l,m⟩ := found d
    split at m
    · rename_i z
      exact ⟨.link i,_,l,by rw [line,← z,List.take_append_drop],m⟩
    contradiction
  obtain ⟨p,V,g,w,r⟩ := Placement.read_sound u d
  rw [Placement.child_out] at w
  exact ⟨.kid p,V,g,w,r⟩

theorem readLine_complete (u : Sound T R) (v : Through T R n)
    (h : legalEvent xs.length e) (b : (line T L o xs e).length ≤ n)
    (t : ∀ a, line T L o xs a = line T L o xs e → (c a V).isSome = true) :
    (readLine R L o xs (line T L o xs e ++ V) c).isSome = true := by
  rw [readLine,either]
  cases e with
  | link i =>
    left
    apply List.findSome?_isSome_iff.mpr
    refine ⟨i,List.mem_range.mpr h,?_⟩
    simpa [line] using t (.link i) rfl
  | kid p =>
    right
    rw [line_kid_len] at b
    obtain ⟨q,m,_,r⟩ := Through.get u v (P := p.rows T) (by omega) ⟨p,h,rfl⟩
    rw [← Placement.child_out]
    apply Placement.read_complete _ m
    exact t (.kid q) (by rw [line,line,r])

#print axioms line_pos
#print axioms readLine_sound
#print axioms readLine_complete

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
