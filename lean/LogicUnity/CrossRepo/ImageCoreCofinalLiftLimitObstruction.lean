import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPins

/-!
# One fixed obstruction to a coherent high diagram

When cofinal signed copying fails, a single finite high support
works for every coherent positive limit. After choosing the limit,
the offending triple or positive extension test stays the same
for all further finite enlargements and low requirements.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

open Filter
variable {U : Ultrafilter (Ω → Ω)}
open ImageCoreHighLossCompression ImageCoreEscapeBandAndSignedLimit

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

def Defect (U : Ultrafilter (Ω → Ω)) (G : Finset Ω) :=
  (∃ y ∈ G, ∃ z ∈ G, ExtraSign U [D,y,z] 1 ∧
    ((Pin D y ∧ ∀ᶠ f in U.toFilter, Width reg 1 (f D) (f y)) ∨
      (¬Pin D y ∧ TraceGain D y U))) ∨
  (∃ xs c l, (∀ x ∈ xs ++ [c], x ∈ G ∧ D < x) ∧
    ExtraSign U (xs ++ [c]) l ∧ Unexpected D c U xs l)

theorem Coherent.defect (h : Coherent D U) (t : HighLoss D F G) : Defect reg U G := by
  obtain ⟨xs,l,sub,v⟩ := h.loss t
  by_cases i : D ∈ xs
  · have sh := h.shape v.2
    obtain ⟨j,u,rfl'⟩ := List.mem_iff_getElem.mp i
    have eq := le_antisymm (t.2.1 _ (sub _ (List.getElem_mem (n:=0) (by omega))))
      (low_of_at sh.1 u (Nat.zero_le _) rfl'.le)
    have hd : xs.head? = some D := by
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),eq]
    obtain ⟨y,j,z,k,e⟩ := h.root (sparse_of_stopped ((least_blocks reg).stopped reg)) sub hd v
    exact .inl ⟨y,j,z,k,e,h.triple reg e⟩
  have a (x) (m : x ∈ xs) := (t.2.1 _ (sub _ m)).lt_of_ne (fun e => i (e.symm ▸ m))
  obtain ⟨ys,c,rfl,w⟩ := h.internal_extra reg a v
  exact .inr ⟨ys,c,l,fun _ j => ⟨sub _ j,a _ j⟩,v,w⟩

theorem limit_obstruction (v : ¬ CofinalSignedCopy reg D) :
    ∃ b < D, ∃ G, HighLoss D {b} G ∧ (∃ U, Coherent D U) ∧
      ∀ U, Coherent D U → Defect reg U G := by
  rw [cofinalSignedCopy_iff_not_highLoss_singleton reg] at v
  push Not at v
  obtain ⟨b,j,G,_,k⟩ := v
  exact ⟨b,j,G,k,coherent_iff.mp (leastPosCoreI_posCoreI reg),fun _ h => h.defect reg k⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.defect
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.limit_obstruction
