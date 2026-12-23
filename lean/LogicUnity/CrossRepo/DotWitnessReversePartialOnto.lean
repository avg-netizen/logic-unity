import LogicUnity.CrossRepo.DotWitnessReverseAtomicVerdict
import LogicUnity.CrossRepo.RawCompletionLocality
import LogicUnity.CrossRepo.RealizeCompletionFiber

namespace LogicUnity.CrossRepo.DotWitnessReversePartialOnto

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RealizeCompletion
open AppSemanticCompletion AppMixedSuffix RealizeQiSource RealizeTapeRecognition RealizeTapePointwise RoadmapFront
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables RealizeQiLeast ReflectionCompletion
open JointPinsRoom.Full.Critical (extend extend_strict)
open DotWitnessReversePartialCut

variable {P : Pat} {k : ℕ} {S : Row}
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

private theorem cut_eq_comp (C : Cut P k S) (Live : S ≠ []) :
    cutTape P k S = comp P (k+1) S := by
  have SortedEq : S.insertionSort (·≤·)=S := List.Pairwise.insertionSort_eq (C.ord.imp le_of_lt)
  rw [RawCompletionLocality.splice_relation _ (List.getElem?_eq_getElem C.fit) Live,SortedEq,
    cut_shape C]
  rfl

theorem lift_exists (H : Leveled) (C : Cut P k S) (Live : S ≠ []) {xs : List ℕ}
    (X : Admitted P xs) :
    ∃ ys, Admitted (cutTape P k S) ys ∧ cutProject P k S.length ys = xs := by
  have RF := loaded_rows H X
  have SortedEq : S.insertionSort (·≤·)=S := List.Pairwise.insertionSort_eq (C.ord.imp le_of_lt)
  let D := compData (initial H).act (extend xs) (wordsAt H P xs) (k+1) S
  have Q := realize_comp_exact C.valid RF (extend_strict X)
    (i:=k+1) (by omega) C.fit (r:=P[k]'C.fit) (by simp) C.suit S
    (by rw [SortedEq]; exact C.ord) (by rw [SortedEq]; exact C.window)
  change StrictMono D.1 ∧ Valid (comp P (k+1) S) ∧ Rows (initial H) D.1 (comp P (k+1) S) D.2 ∧ _ at Q
  rw [← cut_eq_comp C Live] at Q
  let ys := sample ((cutTape P k S).length+2) D.1
  have Y : Admitted (cutTape P k S) ys := sampled Q.2.1 (fun _ _ L _ => Q.1 L) (support_of_rows Q.2.2.1)
  obtain ⟨w,Hit⟩ : ∃ w, (wordsAt H P xs)[k]? = some w := by
    rw [List.getElem?_eq_getElem (C.fit.trans_eq RF.length_eq)]
    exact ⟨_,rfl⟩
  have Data (i : ℕ) : D.1 (bump (k+1) S.length i) = extend xs i := by
    have L : S.length ≠ 0 := fun E => Live (List.length_eq_zero_iff.mp E)
    dsimp [D]
    simp only [compData,SortedEq,if_neg L,Nat.add_sub_cancel,Hit]
    exact compPts_bump _ _ _ _ _
  refine ⟨ys,Y,?_⟩
  unfold cutProject
  apply ext_read (by simp [sample,X.length])
  intro i I
  rw [read_sample (by simpa [sample] using I),Function.comp_apply]
  have L : i < P.length+2 := by simpa [sample] using I
  have B : bump (k+1) S.length i < (cutTape P k S).length+2 := by
    rw [(cut_valid C).2]
    unfold bump
    split <;> omega
  change read (sample ((cutTape P k S).length+2) D.1) (bump (k+1) S.length i) = _
  rw [read_sample B,Data,extend_at X.length (by omega)]

theorem project_mono (C : Cut P k S) {ys zs : List ℕ}
    (Y : Admitted (cutTape P k S) ys) (_Z : Admitted (cutTape P k S) zs) (L : ys ⊑ zs) :
    cutProject P k S.length ys ⊑ cutProject P k S.length zs := by
  apply (pointwise_iff (show (cutProject P k S.length ys).length =
    (cutProject P k S.length zs).length by simp [cutProject,sample])).mpr
  intro i I
  have J : i<P.length+2 := by simpa [cutProject,sample] using I
  have B : bump (k+1) S.length i < ys.length := by
    rw [Y.length,(cut_valid C).2]
    unfold bump
    split <;> omega
  change read (sample (P.length+2) (read ys ∘ bump (k+1) S.length)) i ≤
    read (sample (P.length+2) (read zs ∘ bump (k+1) S.length)) i
  rw [read_sample J,read_sample J]
  exact (pointwise_iff L.length_eq).mp L _ B

/-- A minimal admitted old chart survives at least one minimal lift for
every permitted partial cut. This is onto, not universal reverse projection. -/
theorem cut_front_onto (H : Leveled) (C : Cut P k S) (Live : S ≠ []) {xs : List ℕ}
    (X : xs ∈ front H P) :
    ∃ y ∈ front H (cutTape P k S), cutProject P k S.length y = xs := by
  have A := (exact_front H).mp X
  obtain ⟨z,Z,E⟩ := lift_exists H C Live A.1
  obtain ⟨y,Y,L⟩ := front_below H Z
  have Y' := ((exact_front H).mp Y).1
  have K := project_mono C Y' Z L
  rw [E] at K
  exact ⟨y,Y,A.2 _ (cut_projected H C Y') K⟩

#print axioms lift_exists
#print axioms cut_front_onto

end LogicUnity.CrossRepo.DotWitnessReversePartialOnto

