import LogicUnity.CrossRepo.ReflectionSignedForestCheck

/-! An executable interval parser with an independent checked
acceptance test. A returned chart is sound and pointwise least. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SignedForestSolver

open Ordinal Order TwoScaleAllocator TwoScaleInitial SignedForestCheck
abbrev O := Ordinal.{0}

abbrev RawPairs := List (ℕ × ℕ)

def firstEnd (ps : RawPairs) (i hi : ℕ) : Option ℕ :=
  (ps.find? (fun p => decide (p.1=i ∧ i+1 < p.2 ∧ p.2 < hi))).map Prod.snd

def hasChild (ps : RawPairs) (i j : ℕ) : Bool :=
  ps.any (fun p => decide (i < p.1 ∧ p.1 < p.2 ∧ p.2 < j))

def following (ps : RawPairs) (j : ℕ) : RawPairs :=
  ps.filter (fun p => decide (j<p.1))

def interior (ps : RawPairs) (i j : ℕ) : RawPairs :=
  ps.filter (fun p => decide (i<p.1 ∧ p.2<j))

def parseFlat (hi : ℕ) : ℕ → RawPairs → ℕ → List Flat
  | 0,_,_ => []
  | fuel+1,ps,i =>
    if i < hi then
      match firstEnd ps i hi with
      | none => .free :: parseFlat hi fuel ps (i+1)
      | some j => .pair (j-i-2) :: parseFlat hi fuel (following ps j) (j+1)
    else []

def parseBlocks (hi : ℕ) : ℕ → RawPairs → ℕ → List Block
  | 0,_,_ => []
  | fuel+1,ps,i =>
    if i < hi then
      match firstEnd ps i hi with
      | none => .flat .free :: parseBlocks hi fuel ps (i+1)
      | some j =>
        let b := if hasChild ps i j then
          Block.long (parseFlat j (j-i-1) (interior ps i j) (i+1))
          else Block.flat (.pair (j-i-2))
        b :: parseBlocks hi fuel (following ps j) (j+1)
    else []

def parse {n : ℕ} (ls : List (Literal n)) : List Block :=
  parseBlocks n n ((positives ls).map (fun p => (p.1.val,p.2.val))) 0

structure Solution (n : ℕ) where
  plan : List Block
  width : n=(start plan).pts.length

def resize {n m : ℕ} (eq : n=m) (lit : Literal n) : Literal m :=
  ⟨lit.pins.map (Fin.cast eq),lit.step,lit.sign⟩

@[simp] theorem resize_refl {n : ℕ} (lit : Literal n) : resize rfl lit=lit := by
  cases lit
  simp [resize,Fin.cast_refl]

def solve {n : ℕ} (ls : List (Literal n)) : Option (Solution n) :=
  let p := parse ls
  if width : n=(start p).pts.length then
    if check p (ls.map (resize width)) then some ⟨p,width⟩ else none
  else none

noncomputable def Solution.points {n : ℕ} (s : Solution n) : Fin n → O :=
  fun i => LeastFiniteCoords.ordinal ((start s.plan).pts.get (Fin.cast s.width i))

def Accepts {n : ℕ} (s : Solution n) (ls : List (Literal n)) : Prop :=
  check s.plan (ls.map (resize s.width))=true

theorem solve_accepted {n : ℕ} {ls : List (Literal n)} {s : Solution n}
    (found : solve ls=some s) : Accepts s ls := by
  dsimp only [solve] at found
  split at found
  · split at found
    · simp only [Option.some.injEq] at found
      subst s
      assumption
    · cases found
  · cases found

theorem accepted_sound {n : ℕ} {ls : List (Literal n)} {s : Solution n}
    (good : Accepts s ls) : Satisfies s.points ls := by
  rcases s with ⟨p,eq⟩
  subst n
  change check p (ls.map (resize rfl))=true at good
  have dropCast : ls.map (resize rfl)=ls := by
    rw [show resize (rfl : (start p).pts.length=(start p).pts.length)=id from
      funext resize_refl,List.map_id]
  have h : check p ls=true := by rwa [dropCast] at good
  intro lit lm
  have ok := (check_parts h).2.2 lit lm
  change Fact (lit.pins.map (fun i => LeastFiniteCoords.ordinal ((start p).pts.get (Fin.cast rfl i)))) lit.step ↔ _
  simpa [Fin.cast_refl,actual] using ok

theorem accepted_least {n : ℕ} {ls : List (Literal n)} {s : Solution n}
    (good : Accepts s ls) (C : LeastSignedSupport.Chart n) (real : Satisfies C.points ls) :
    ∀ i, s.points i ≤ C.points i := by
  rcases s with ⟨p,eq⟩
  subst n
  change check p (ls.map (resize rfl))=true at good
  have dropCast : ls.map (resize rfl)=ls := by
    rw [show resize (rfl : (start p).pts.length=(start p).pts.length)=id from
      funext resize_refl,List.map_id]
  have h : check p ls=true := by rwa [dropCast] at good
  intro i
  simpa [Solution.points,Fin.cast_refl,actual] using check_least h C real i

theorem solve_sound_and_least {n : ℕ} {ls : List (Literal n)} {s : Solution n}
    (found : solve ls=some s) :
    Satisfies s.points ls ∧
      ∀ C : LeastSignedSupport.Chart n, Satisfies C.points ls → ∀ i, s.points i ≤ C.points i :=
  ⟨accepted_sound (solve_accepted found),accepted_least (solve_accepted found)⟩

def nestedInput : List (Literal 5) :=
  [⟨[0,2,4],2,true⟩,⟨[1,2,3],2,true⟩,⟨[0,2,3],2,false⟩]

theorem nested_output :
    (solve nestedInput).map (fun s => (start s.plan).pts) =
      some [⟨1,0,0⟩,⟨1,1,0⟩,⟨1,1,1⟩,⟨1,2,0⟩,⟨2,0,0⟩] := by decide

def crossingInput : List (Literal 5) :=
  [⟨[0,1,3],2,true⟩,⟨[1,2,4],2,true⟩]

theorem crossing_rejected : solve crossingInput=none := by decide

def conflictInput : List (Literal 3) :=
  [⟨[0,1,2],2,true⟩,⟨[0,1,2],2,false⟩]

theorem conflict_rejected : solve conflictInput=none := by decide

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SignedForestSolver

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SignedForestSolver.solve_sound_and_least
