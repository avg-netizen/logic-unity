import LogicUnity.CrossRepo.RoadCrossRootEpsTabAll
import LogicUnity.CrossRepo.RoadCrossRootMainComp
/-!
# CROSS-ROOT: the table of blocks from C on is computable

`RoadCrossRootEpsTab` first decodes a number to a tree of steps and then evaluates the tree. Here the evaluators run on the numbers (`posE`, `baseE`, `stepE`, `runE`, and the tests `posB`, `baseB`, `stepB`). `tabE_eq`: the result is the same table at the plain ε-jump, and **`epsTab_computable`** says that it is `Computable` in the sense of mathlib. **`epsTab_spec`** collects the three facts.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

def patN (n : ℕ) : Pat := (Encodable.decode (α := Pat) n).getD []
def digN (n : ℕ) : Digits := (Encodable.decode (α := Digits) n).getD []

def posE : ℕ → ℕ → ℕ → ℕ → Pat
  | 0,_,j,k => pairAt j k
  | f+1,n,j,k => if n = 0 then pairAt j k else extendBy (patN (n-1).unpair.1) (posE f (n-1).unpair.2) j k
def baseE : ℕ → ℕ → ℕ → Pat
  | 0,_,j => epsStep j
  | f+1,n,j =>
    if n%5 = 0 then epsStep j else if n%5 = 1 then epsStep j
    else if n%5 = 2 then Product.attach (posE f (n/5).unpair.1) (baseE f (n/5).unpair.2) j
    else if n%5 = 3 then inscribe (posE f (n/5).unpair.1) (patN (n/5).unpair.2.unpair.1) (baseE f (n/5).unpair.2.unpair.2) j
    else largeRows (baseE f (n/5)) j
def stepE (f : ℕ) (U : Pat) (n : ℕ) : Pat :=
  if n%4 = 0 then Product.sequence U (feed (baseE f (n/4).unpair.1) (slot U)) (n/4).unpair.2
  else if n%4 = 1 then emitDigits (baseE f (n/4).unpair.1) U (digN (n/4).unpair.2)
  else if n%4 = 2 then Product.sequence U (Product.withReader (posE f (n/4).unpair.1) (baseE f (n/4).unpair.2.unpair.1) (slot U)) (n/4).unpair.2.unpair.2
  else Product.sequence U (movePosition (baseE f (n/4).unpair.1) (slot U)) (n/4).unpair.2
def runE (f : ℕ) : List ℕ → Pat → Pat
  | [],U => U
  | c::cs,U => runE f cs (stepE f U c)

/-- The tests; `b` is the budget of the search, `f` the depth of decoding. -/
def blkB (b : ℕ) (V : Pat) : Bool := V.all formOK && (endpointE epsStep b (stem++V)).isSome
def posB (b : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | f+1,n => if n = 0 then true else blkB b (patN (n-1).unpair.1) && posB b f (n-1).unpair.2
def baseB (b : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | f+1,n =>
    if n%5 = 0 then true else if n%5 = 1 then true
    else if n%5 = 2 then posB b f (n/5).unpair.1 && baseB b f (n/5).unpair.2
    else if n%5 = 3 then posB b f (n/5).unpair.1 && blkB b (patN (n/5).unpair.2.unpair.1) && baseB b f (n/5).unpair.2.unpair.2
    else baseB b f (n/5)
def stepB (b f n : ℕ) : Bool :=
  if n%4 = 0 then baseB b f (n/4).unpair.1
  else if n%4 = 1 then baseB b f (n/4).unpair.1 && digitsOk epsStep b (digN (n/4).unpair.2)
  else if n%4 = 2 then posB b f (n/4).unpair.1 && baseB b f (n/4).unpair.2.unpair.1
  else baseB b f (n/4).unpair.1
def lstN (n : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) n).getD []
/-- **The table, on numbers.** -/
def tabE (k : ℕ) : Pat :=
  if (lstN k.unpair.2).all (stepB k.unpair.1 k.unpair.1) && (endpointE epsStep k.unpair.1 (stem++Product.advance (runE k.unpair.1 (lstN k.unpair.2) factorRows))).isSome
  then runE k.unpair.1 (lstN k.unpair.2) factorRows else rootZero

/-! ## The same table -/

theorem posE_eq : ∀ f n, evalPos (decodePos f n) = posE f n
  | 0,_ => rfl
  | f+1,n => by
    funext j k
    by_cases h : n = 0
    · simp [decodePos,posE,h,evalPos]
    · simp only [decodePos,posE,if_neg h,evalPos,posE_eq f]; rfl
theorem baseE_eq : ∀ f n, evalBase epsStep (decodeBase f n) = baseE f n
  | 0,_ => rfl
  | f+1,n => by
    funext j
    simp only [decodeBase,baseE]
    split_ifs <;> simp only [evalBase,posE_eq f,baseE_eq f,patN]
theorem posB_eq (b : ℕ) : ∀ f n, posOk epsStep b (decodePos f n) = posB b f n
  | 0,_ => rfl
  | f+1,n => by
    by_cases h : n = 0
    · simp [decodePos,posB,h,posOk]
    · simp only [decodePos,posB,if_neg h,posOk,posB_eq b f]; rfl
theorem baseB_eq (b : ℕ) : ∀ f n, baseOk epsStep b (decodeBase f n) = baseB b f n
  | 0,_ => rfl
  | f+1,n => by
    simp only [decodeBase,baseB]
    split_ifs <;> simp only [baseOk,posB_eq b f,baseB_eq b f,patN,blkB,blockOk]
theorem stepE_eq (f : ℕ) (U : Pat) (n : ℕ) : evalStep epsStep U (decodeEpsStep f n) = stepE f U n := by
  simp only [decodeEpsStep,stepE]
  split_ifs <;> simp only [evalStep,posE_eq,baseE_eq,digN]
theorem stepB_eq (b f n : ℕ) : stepOk epsStep b (decodeEpsStep f n) = stepB b f n := by
  simp only [decodeEpsStep,stepB]
  split_ifs <;> simp only [stepOk,posB_eq,baseB_eq,digN]
theorem runE_eq (f : ℕ) : ∀ cs U, runProgFrom epsStep U (cs.map (decodeEpsStep f)) = runE f cs U
  | [],_ => rfl
  | c::cs,U => by rw [List.map_cons,runProgFrom,runE,stepE_eq,runE_eq f cs]
theorem tabE_eq : aboveCoreTab epsStep = tabE := by
  funext k
  have h : progOk epsStep k.unpair.1 (decodeProg k.unpair.1 k.unpair.2) = (lstN k.unpair.2).all (stepB k.unpair.1 k.unpair.1) := by
    rw [progOk,decodeProg,List.all_map]
    exact congrArg (List.all _) (funext fun c => stepB_eq _ _ c)
  have e : runProg epsStep (decodeProg k.unpair.1 k.unpair.2) = runE k.unpair.1 (lstN k.unpair.2) factorRows := runE_eq _ _ _
  simp only [aboveCoreTab,tabE,h,e]

/-! ## Computable -/

@[rcomp] theorem c_patN : Computable fun p : ℕ => patN p := by comp
@[rcomp] theorem c_digN : Computable fun p : ℕ => digN p := by comp
@[rcomp] theorem c_lstN : Computable fun p : ℕ => lstN p := by comp
@[rcomp] theorem c_posE : Computable fun p : ℕ × ℕ × ℕ × ℕ => posE p.1 p.2.1 p.2.2.1 p.2.2.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_baseE : Computable fun p : ℕ × ℕ × ℕ => baseE p.1 p.2.1 p.2.2 := by comp_rec fun p => p.1
@[rcomp] theorem c_stepE : Computable fun p : ℕ × Pat × ℕ => stepE p.1 p.2.1 p.2.2 := by comp
@[rcomp] theorem c_runE : Computable fun p : ℕ × List ℕ × Pat => runE p.1 p.2.1 p.2.2 := by comp_rec fun p => p.2.1.length
@[rcomp] theorem c_blkB : Computable fun p : ℕ × Pat => blkB p.1 p.2 := by comp
@[rcomp] theorem c_posB : Computable fun p : ℕ × ℕ × ℕ => posB p.1 p.2.1 p.2.2 := by comp_rec fun p => p.2.1
@[rcomp] theorem c_baseB : Computable fun p : ℕ × ℕ × ℕ => baseB p.1 p.2.1 p.2.2 := by comp_rec fun p => p.2.1
@[rcomp] theorem c_stepB : Computable fun p : ℕ × ℕ × ℕ => stepB p.1 p.2.1 p.2.2 := by comp
theorem tabE_computable : Computable tabE := by
  have h : Computable fun p : ℕ => tabE p := by comp
  exact h

/-- **The table is computable.** -/
theorem epsTab_computable : Computable (aboveCoreTab epsStep) := tabE_eq ▸ tabE_computable

/-- **A computable table of blocks from C to H.** Every entry is a block of epsilon rank whose ε-jump lies in the cone of the chain, and every epsilon number from C on and below H is the rank of an entry. -/
theorem epsTab_spec : Computable (aboveCoreTab epsStep) ∧ AtomsOk epsStep (aboveCoreTab epsStep) ∧
    ∀ a, coreBound ≤ ε_ a → ε_ a < height εF → ∃ k, Block (aboveCoreTab epsStep k) (ε_ a) :=
  ⟨epsTab_computable,epsTab_all⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.tabE_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.epsTab_spec
