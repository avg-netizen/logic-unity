import LogicUnity.CrossRepo.PointerCoverParseLabels

/-!
# Reading an unknown length payload and checking the inverse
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

abbrev Reader := Pat → Option Mixed

/-- An oracle can be incomplete while remaining sound. -/
def Sound (T : ℕ → Pat) (R : Reader) :=
  ∀ ⦃P p⦄, R P = some p → p.legal ∧ p.rows T = P

def HasRows (T : ℕ → Pat) (P : Pat) := ∃ p : Mixed, p.legal ∧ p.rows T = P

def Through (T : ℕ → Pat) (R : Reader) (n : ℕ) :=
  ∀ ⦃P⦄, P.length ≤ n → HasRows T P → (R P).isSome = true

variable {R : Reader}

theorem Through.get (u : Sound T R) (v : Through T R n) (h : P.length ≤ n)
    (a : HasRows T P) : ∃ p, R P = some p ∧ p.legal ∧ p.rows T = P := by
  obtain ⟨p,l⟩ := Option.isSome_iff_exists.mp (v h a)
  exact ⟨p,l,u l⟩

theorem Through.cut (v : Through T R n) (h : k ≤ n) : Through T R k :=
  fun _ b => v (b.trans h)

theorem found {f : ℕ → Option α} (h : (List.range n).findSome? f = some x) :
    ∃ i, i < n ∧ f i = some x := by
  obtain ⟨u,i,v,a,b,_⟩ := List.findSome?_eq_some_iff.mp h
  exact ⟨i,List.mem_range.mp (a.symm ▸ (by simp : i ∈ u ++ i::v)),b⟩

theorem either {a b : Option α} : (a <|> b).isSome = true ↔
    a.isSome = true ∨ b.isSome = true := by
  cases a <;> simp

/-- The continuation checks the whole remaining suffix. This is important
when the payload can itself be extended to another legal payload. -/
def Placement.read (a : Placement) (R : Reader) (U : Pat)
    (cont : Mixed → Pat → Option α) : Option α :=
  if U.take a.fixed.length = a.fixed then
    let W := U.drop a.fixed.length
    (List.range (W.length+1)).findSome? fun n =>
      let Q := a.back (W.take n)
      if a.send Q = W.take n then
        (R Q).bind (fun p => cont p (W.drop n))
      else none
  else none

variable {a : Placement} {cont : Mixed → Pat → Option α}

theorem Placement.read_sound (u : Sound T R) (h : a.read R U cont = some x) :
    ∃ p V, p.legal ∧ U = a.out (p.rows T) ++ V ∧ cont p V = some x := by
  unfold read at h
  split at h
  · rename_i eq
    obtain ⟨i,_,m⟩ := found h
    dsimp only at m
    split at m
    · rename_i e
      obtain ⟨p,l,r⟩ := Option.bind_eq_some_iff.mp m
      obtain ⟨g,t⟩ := u l
      refine ⟨p,_,g,?_,r⟩
      rw [out,t,e,List.append_assoc,List.take_append_drop]
      simpa only [eq] using (List.take_append_drop a.fixed.length U).symm
    contradiction
  contradiction

theorem Placement.read_complete (a : Placement) (h : R Q = some p)
    (v : (cont p V).isSome = true) :
    (a.read R (a.out Q ++ V) cont).isSome = true := by
  simp only [read,out,List.append_assoc,List.take_left,if_true,List.drop_left]
  apply List.findSome?_isSome_iff.mpr
  refine ⟨(a.send Q).length,List.mem_range.mpr (by simp),?_⟩
  simpa only [List.take_left,List.drop_left,a.left,if_true,h,Option.bind_some] using v

#print axioms Through.get
#print axioms Placement.read_sound
#print axioms Placement.read_complete

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
