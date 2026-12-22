import LogicUnity.CrossRepo.PointerCoverParseTrace

/-!
# Printing an event trace yields the identical sequence of raw rows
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

/-- xs records the lengths of *all* previous emissions, including
single-row links. The address of a link depends on its whole prefix. -/
def line (T L : ℕ → Pat) (o : ℕ) (xs : List ℕ) : Event → Pat
  | .kid p => liftAt o xs.sum (placed L (p.rows T) o)
  | .link i => [nodeRow (o+(xs.take i).sum) (o+xs.sum)]

def stream (T L : ℕ → Pat) (o : ℕ) (xs : List ℕ) : Events → Pat
  | [] => []
  | e::s =>
    let r := line T L o xs e
    r ++ stream T L o (xs++[r.length]) s

def data (T L : ℕ → Pat) (o : ℕ) (kids : Fin d → Mixed) :=
  fun i => placed L (fill [] (fun j => (kids j).rows T) i) o

def sizes (T L : ℕ → Pat) (o : ℕ) (kids : Fin d → Mixed) (w : Word) :=
  w.map (cost (data T L o kids) d)

theorem size_line (T L : ℕ → Pat) (o : ℕ) (kids : Fin d → Mixed) (w : Word) (i : ℕ) :
    line T L o (sizes T L o kids w) (event kids i) =
      emit o (data T L o kids) d w i := by
  by_cases h : i < d
  · simp [event,h,line,emit,sizes,width,data,fill]
  simp [event,h,line,emit,sizes,width,addr,List.map_take]

theorem stream_eq (T L : ℕ → Pat) (o : ℕ) (kids : Fin d → Mixed) (u w : Word) :
    stream T L o (sizes T L o kids u) (events kids w) =
      write o (data T L o kids) d u w := by
  induction w generalizing u with
  | nil => rfl
  | cons i w ih =>
    rw [events,List.map_cons,stream,size_line,write]
    simp only [emit_len]
    simpa only [sizes,List.map_append,List.map_cons,List.map_nil,events] using
      congrArg (fun z => emit o (data T L o kids) d u i ++ z) (ih (u++[i]))

def firstRows (T : ℕ → Pat) (P Q : Pat) := P ++ baseStep T P Q (slot P)

def assemble (T : ℕ → Pat) (P Q : Pat) (s : Events) :=
  let L := baseStep T P Q
  let U := firstRows T P Q
  U ++ stream T L (slot U) [] s

theorem following_eq (T : ℕ → Pat) (p q : Mixed) (kids : Fin d → Mixed) (w : Word) :
    Mixed.rows T (.move p q d kids w) =
      assemble T (p.rows T) (q.rows T) (events kids w) := by
  have h := stream_eq T (baseStep T (p.rows T) (q.rows T))
    (slot (firstRows T (p.rows T) (q.rows T))) kids [] w
  exact congrArg (fun v => firstRows T (p.rows T) (q.rows T) ++ v) h.symm

theorem pack_rows (T : ℕ → Pat) (p q : Mixed) (s : Events) :
    (pack p q s).rows T = assemble T (p.rows T) (q.rows T) s := by
  rw [pack,following_eq,events_spell]

theorem repack (T : ℕ → Pat) (p q : Mixed) (kids : Fin d → Mixed) (w : Word) :
    (pack p q (events kids w)).rows T = Mixed.rows T (.move p q d kids w) := by
  rw [pack_rows,following_eq]

#print axioms stream_eq
#print axioms following_eq
#print axioms pack_rows
#print axioms repack

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
