import LogicUnity.CrossRepo.ReflectionDiagramOrbit
import LogicUnity.CrossRepo.ReflectionFullStars

/-! A concrete nonforest continuation of the three-window construction.
Every starter row has at most three consecutive source pins. Its
actual M call inserts two points and gives a row with five source
pins, not a standalone illustrative interpolation. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open ReflectionCertificates.FullStars ReflectionCompletion

def windowCaller : Pat := oneEdge ++ [([2,3,4,5,6],2)]

def windowCopied : Pat := oneEdge ++ [([0,1,4,5,6],2)]

def windowCompleted : Pat := oneEdge ++
  [([0,1,2,4,5,6],3),([0,1,2,3,4,5,6,7],4),([0,1,2,3,4,5,6,7,8],4)]

theorem windowCaller_valid : Valid windowCaller := valid_iff_syntax.mpr (by decide)
theorem windowCaller_case : Raw.case windowCaller = .M := by decide
theorem windowCaller_copy : copied windowCaller = some windowCopied := by decide
theorem windowCaller_chain : fullcomp windowCopied 5 = comp windowCopied 5 [2,3] := by decide
theorem windowCaller_moves : M windowCaller = some windowCompleted := by decide

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

theorem windowCaller_cert {X : ℕ → Ω} (inc : StrictMono X)
    (W : ∀ i ≤ 6, Strip X i 1 (i+2) true) : Cert system windowCaller X := by
  let f : LogicUnity.TrackA.F := .snoc .nil (.snoc .nil .nil)
  have forest : pat f = oneEdge := by decide
  have bound : (pat f).length+1 = 5 := by decide
  have forestCert := full_forest_of_windows inc f (fun i hi => W i (by rw [bound] at hi; omega))
  rw [forest] at forestCert
  refine ⟨fun i j ij _ => inc ij,?_⟩
  intro r hr
  rcases List.mem_append.mp hr with before | caller
  · exact forestCert.rows r before
  · obtain rfl := List.mem_singleton.mp caller
    exact fact_of_three_windows inc W (xs := [2,3,4,5,6]) (l := 2)
      (a := 2) (p := 4) (q := 5) (r := 6) (by decide) (by decide) rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide)

theorem windowCompleted_cert {X : ℕ → Ω} (inc : StrictMono X)
    (W : ∀ i ≤ 6, Strip X i 1 (i+2) true) :
    ∃ θ, Cert system windowCompleted θ ∧ θ 8 < X 6 := by
  exact cert_M imageSystem windowCaller_valid windowCaller_moves (windowCaller_cert inc W)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.windowCompleted_cert
