import LogicUnity.CrossRepo.PointerCoverParseStream

/-!
# Reading both moving positions and the word from raw rows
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

def finish (T : ℕ → Pat) (R : Reader) (p q : Mixed) (V : Pat) : Option Mixed :=
  let L := baseStep T (p.rows T) (q.rows T)
  let o := slot (firstRows T (p.rows T) (q.rows T))
  (readStream R L o V.length [] V).map (pack p q)

/-- Check the mandatory initial rows before recursing on a split. -/
def readMove (T : ℕ → Pat) (R : Reader) (U : Pat) : Option Mixed :=
  (List.range U.length).findSome? fun i =>
    let P := U.take i
    let a := Placement.start T P
    if U.take a.fixed.length = a.fixed then
      (R P).bind (fun p => a.read R U (finish T R p))
    else none

theorem readMove_sound (u : Sound T R) : Sound T (readMove T R) := by
  intro U t h
  obtain ⟨i,_,y⟩ := found h
  dsimp only at y
  split at y
  · obtain ⟨p,b,c⟩ := Option.bind_eq_some_iff.mp y
    obtain ⟨g,z⟩ := u b
    obtain ⟨q,V,f,w,a⟩ := Placement.read_sound u c
    rw [Placement.start_out,← z] at w
    obtain ⟨s,r,d⟩ := Option.map_eq_some_iff.mp a
    obtain ⟨l,m⟩ := readStream_sound u r
    subst t
    exact ⟨pack_legal g f l,(pack_rows T p q s).trans (by rw [assemble,m,← w])⟩
  contradiction

theorem readMove_complete (u : Sound T R) (v : Through T R n)
    (g : HasRows T P) (f : HasRows T Q) (h : proper 0 s)
    (b : (assemble T P Q s).length ≤ n+1) :
    (readMove T R (assemble T P Q s)).isSome = true := by
  let V := stream T (baseStep T P Q) (slot (firstRows T P Q)) [] s
  change (firstRows T P Q ++ V).length ≤ _ at b
  rw [List.length_append,start_len] at b
  obtain ⟨p,y,_,z⟩ := Through.get u v (P := P) (by omega) g
  obtain ⟨q,l,_,j⟩ := Through.get u v (P := Q) (by omega) f
  have r : (assemble T P Q s).take P.length = P := by
    rw [assemble,firstRows,List.append_assoc,List.take_left]
  have a : (assemble T P Q s).take (Placement.start T P).fixed.length =
      (Placement.start T P).fixed := by
    rw [assemble,← Placement.start_out,Placement.out,List.append_assoc,List.take_left]
  rw [readMove,List.findSome?_isSome_iff]
  refine ⟨P.length,List.mem_range.mpr ?_,?_⟩
  · rw [assemble,List.length_append,start_len]; omega
  dsimp only
  rw [r,if_pos a,y,Option.bind_some,assemble,← Placement.start_out]
  apply Placement.read_complete _ l
  simp only [finish,Option.isSome_map,z,j,Placement.start_out]
  exact readStream_complete (xs := []) (s := s) (L := baseStep T P Q)
    (o := slot (firstRows T P Q)) u (v.cut (show V.length ≤ n by omega)) h le_rfl

#print axioms readMove_sound
#print axioms readMove_complete

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
