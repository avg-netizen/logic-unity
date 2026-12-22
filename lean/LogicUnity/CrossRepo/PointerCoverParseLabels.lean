import LogicUnity.CrossRepo.PointerCoverParsePrint

/-!
# Invert the row relocations of the mixed compiler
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

def unshift (o n i : ℕ) := if i < o then i else i-n

def unjump (n i : ℕ) := if i < 3 then i else if i < 4+n then 3 else i-n

theorem unshift_sh (o n i : ℕ) : unshift o n (sh o n i) = i := by
  unfold unshift sh
  split_ifs <;> omega

theorem unjump_jump (p n i : ℕ) : unjump n (jump p n i) = i := by
  unfold unjump jump sh
  split_ifs <;> omega

def rename (f : ℕ → ℕ) (P : Pat) : Pat := P.map (mapRow f)

theorem rename_left {f g : ℕ → ℕ} (h : ∀ i, f (g i) = i) (P : Pat) :
    rename f (rename g P) = P := by
  simp only [rename,List.map_map]
  have e : mapRow f ∘ mapRow g = id := by
    funext x
    simp [mapRow,Function.comp_def,h]
  rw [e,List.map_id]

/-- A payload follows a fixed prefix. Decoding is total. The parser
checks the forward image too, rejecting labels outside the image. -/
structure Placement where
  fixed : Pat
  send : Pat → Pat
  back : Pat → Pat
  left : ∀ P, back (send P) = P
  len : ∀ P, (send P).length = P.length

def Placement.plain : Placement := ⟨[],id,id,fun _ => rfl,fun _ => rfl⟩

def Placement.start (T : ℕ → Pat) (P : Pat) : Placement :=
  let j := slot P
  let k := j + (T j).length
  let n := k - 4 + (atBlock P j k).length
  ⟨firstRows T P [],relabel (k-3) n,rename (unjump n),
    fun Q => rename_left (unjump_jump (k-3) n) Q,fun _ => List.length_map ..⟩

def Placement.child (L : ℕ → Pat) (o : ℕ) (xs : List ℕ) : Placement :=
  let n := o - 4 + (L o).length
  ⟨liftAt o xs.sum (L o),fun P => liftAt o xs.sum (relabel (o-3) n P),
    fun Q => rename (unjump n) (rename (unshift o xs.sum) Q),by
      intro P
      have h := rename_left (unshift_sh o xs.sum) (relabel (o-3) n P)
      exact (congrArg (rename (unjump n)) h).trans (rename_left (unjump_jump (o-3) n) P),
    fun P => (lift_len ..).trans (List.length_map ..)⟩

def Placement.out (a : Placement) (P : Pat) := a.fixed ++ a.send P

theorem Placement.start_out (T : ℕ → Pat) (P Q : Pat) :
    (start T P).out Q = firstRows T P Q := by
  simp [out,start,firstRows,baseStep,inscribe,Product.attach,writeAt,placed,relabel]

theorem Placement.child_out (T L : ℕ → Pat) (o : ℕ) (xs : List ℕ) (p : Mixed) :
    (child L o xs).out (p.rows T) = line T L o xs (.kid p) := by
  simp [out,child,line,placed,lift_append]

theorem start_len (T : ℕ → Pat) (P Q : Pat) :
    (firstRows T P Q).length = P.length + (T (slot P)).length + (4 + P.length) + Q.length := by
  simp [firstRows,baseStep,inscribe,Product.attach,writeAt,placed,relabel,atBlock,extendBy,
    pairAt,arityPair]
  omega

theorem line_kid_len (T L : ℕ → Pat) (o : ℕ) (xs : List ℕ) (p : Mixed) :
    (line T L o xs (.kid p)).length = (L o).length + (p.rows T).length := by
  simp [line,placed,relabel]

#print axioms unjump_jump
#print axioms Placement.start_out
#print axioms Placement.child_out
#print axioms start_len
#print axioms line_kid_len

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
