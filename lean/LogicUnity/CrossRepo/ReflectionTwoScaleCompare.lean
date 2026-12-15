import LogicUnity.CrossRepo.ReflectionNativeTwoScaleWQO
import LogicUnity.CrossRepo.ReflectionFirstLongCover

/-! Executable exact covers over the full two-scale range, by way
of the verified signed normal form rather than ordinal search. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleCompare

open ExactTerminalCover FirstLongCover LeastSignedSupport
open TwoScaleAllocator TwoScaleInitial SignedForestCheck SignedForestSolver
open NativeTwoScaleWQO

def packedLayout (B : Pack) : Layout B.pts.length := compile (hit B)

private theorem middle {n : ℕ} {xs : List (Fin n)} {a c : Fin n}
    (inc : xs.Pairwise (· < ·)) (len : 3 ≤ xs.length)
    (ha : xs.head?=some a) (hc : xs.getLast?=some c) :
    ∃ b, a < b ∧ b < c := by
  have h1 : xs[0]?=some a := by rwa [←List.head?_eq_getElem?]
  have h2 : xs[xs.length-1]?=some c := by rwa [←List.getLast?_eq_getElem?]
  have eq1 : xs[0]'(by omega)=a := (List.getElem?_eq_some_iff.mp h1).2
  have eq2 : xs[xs.length-1]'(by omega)=c := (List.getElem?_eq_some_iff.mp h2).2
  refine ⟨xs[1]'(by omega),?_,?_⟩
  · rw [←eq1]
    exact List.pairwise_iff_getElem.mp inc 0 1 (by omega) (by omega) (by omega)
  · rw [←eq2]
    exact List.pairwise_iff_getElem.mp inc 1 (xs.length-1) (by omega) (by omega) (by omega)

theorem row_iff_forced (B : Pack) (xs : List (Fin B.pts.length)) (l : ℕ) :
    RowFact (packedLayout B) xs l ↔ Forced (req B) xs l := by
  simp only [RowFact,Forced,packedLayout,mem_compile,hit_iff]
  constructor
  · rintro ⟨inc,len,step,a,c,ha,hc,m,_⟩
    exact ⟨inc,len,step,a,c,ha,hc,m⟩
  · rintro ⟨inc,len,step,a,c,ha,hc,m⟩
    exact ⟨inc,len,step,a,c,ha,hc,m,middle inc (by omega) ha hc⟩

theorem row_iff_native (plan : List TwoScaleAllocator.Block) (xs : List (Fin (start plan).pts.length)) (l : ℕ) :
    RowFact (packedLayout (start plan)) xs l ↔
      Fact (xs.map (actual (start_valid plan)).points) l :=
  (row_iff_forced _ _ _).trans (start_signed _ _ _).symm

theorem cover_plans (p q : List TwoScaleAllocator.Block) :
    coverExact (packedLayout (start p)) (packedLayout (start q))=true ↔
      Cover (actual (start_valid p)) (actual (start_valid q)) := by
  rw [coverExact_all_rows]
  constructor
  · rintro ⟨f,mono,h⟩
    exact ⟨f,mono,fun xs l => (row_iff_native p xs l).symm.trans ((h xs l).trans (row_iff_native q _ _))⟩
  · rintro ⟨f,mono,h⟩
    exact ⟨f,mono,fun xs l => (row_iff_native p xs l).trans ((h xs l).trans (row_iff_native q _ _).symm)⟩

def compareSolutions {n m : ℕ} (A : Solution n) (B : Solution m) : Bool :=
  coverExact (packedLayout (start A.plan)) (packedLayout (start B.plan))

theorem compare_solutions {n m : ℕ} (A : Solution n) (B : Solution m) :
    compareSolutions A B=true ↔ Cover (SignedForestComplete.Solution.chart A) (SignedForestComplete.Solution.chart B) := by
  rcases A with ⟨p,pe⟩
  rcases B with ⟨q,qe⟩
  subst n m
  exact cover_plans p q

def compareSigned {n m : ℕ} (A : List (Literal n)) (B : List (Literal m)) : Option Bool := do
  let x ← solve A
  let y ← solve B
  pure (compareSolutions x y)

theorem compare_signed {n m : ℕ} {A : List (Literal n)} {B : List (Literal m)}
    {x : Solution n} {y : Solution m}
    (sx : solve A=some x) (sy : solve B=some y) :
    compareSigned A B=some true ↔ Cover (SignedForestComplete.Solution.chart x) (SignedForestComplete.Solution.chart y) := by
  simpa [compareSigned,sx,sy] using compare_solutions x y

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleCompare

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleCompare.compare_signed
