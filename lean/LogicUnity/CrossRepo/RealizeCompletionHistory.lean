import LogicUnity.CrossRepo.RealizeCompletionPreselect
import Mathlib.Data.List.NodupEquivFin

/-!
# Every cut of the execution has the prescribed projection

The preselected initial list is literally a subsequence of the
final solver output. The prefix at any cut is recovered by
projecting the final chart back through the remaining suffix.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)


variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}
variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    {C : ComposeLaws E} {j : E.A} {D F G : Deck} {i : ℕ} {ks : List ℕ}
local notation "observe" => RealizeQiTrace.interpret C j

open JointPinsRoom.Full.Critical (load)
variable {ws : List LTerm}

theorem carry_strict (P : Pat) (k : ℕ) : StrictMono (carry P k) := by
  intro a b h
  unfold carry
  split <;> split <;> omega

theorem keep_length {β : Type*} (P : Pat) (k : ℕ) (ws : List β) (z : β) :
    (keepWords P k ws z).length = P.length := by simp [keepWords]

theorem Step.subsequence (s : Step P k) (l : ws.length = (target P k).length) :
    List.Sublist (keepWords P k ws .gen) ws := by
  let f : Fin (keepWords P k ws .gen).length → Fin ws.length := fun i =>
    ⟨carry P k i,(s.carry_lt (i.isLt.trans_eq (keep_length ..))).trans_eq l.symm⟩
  have h : StrictMono f := fun _ _ b => carry_strict P k b
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
  refine ⟨OrderEmbedding.ofStrictMono f h,?_⟩
  intro i
  change (keepWords P k ws .gen)[i.val] = ws[carry P k i]'(f i).isLt
  simp only [keepWords,List.getElem_map,List.getElem_range]
  exact List.getD_eq_getElem _ _ (f i).isLt

theorem preselect_shape (v : Valid P) (l : allowed P ks)
    (n : ws.length = (endTape P ks).length) :
    (preselect P ks ws).length = P.length ∧ List.Sublist (preselect P ks ws) ws := by
  induction ks generalizing P with
  | nil => exact ⟨n,List.Sublist.refl _⟩
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,q⟩,t⟩ := l
    obtain ⟨sz,d⟩ := ih (P:=target P k) (fullcomp_post v b q).1 t n
    rw [preselect]
    split
    · rename_i e
      exact ⟨sz.trans (congrArg List.length (empty_step b e).1),d⟩
    · rename_i e
      exact ⟨keep_length ..,((Step.mk v b q e).subsequence sz).trans d⟩

theorem sourceWords_shape (v : Valid P) (l : allowed P ks) (ys : List ℕ) :
    (sourceWords P ks ys).length = P.length ∧
      List.Sublist (sourceWords P ks ys) (output (endTape P ks) ys) :=
  preselect_shape v l (by simp [output])

theorem load_values (H : Leveled) (xs : List ℕ) (ws : List LTerm) :
    numbers H (load xs ws) = extend xs := by
  rw [←attained,read_load]
  exact funext fun _ => initial_gamma _ _

theorem prefix_values (H : Leveled) {as bs : List ℕ} (v : Valid P)
    (l : allowed P (as++bs)) (a : Admitted (endTape P (as++bs)) ys) :
    numbers H (RealizeQiTrace.finish as P
      (load (projectAll P (as++bs) ys) (sourceWords P (as++bs) ys))) =
      extend (projectAll (endTape P as) bs ys) := by
  obtain ⟨u,w⟩ := (allowed_append P as bs).mp l
  have h := (at_cut v l (loaded (ops H) (root H) a)).points
  have a' : Admitted (endTape (endTape P as) bs) ys := by rwa [←end_append]
  rw [deck,backwards_load H v l a,backwards_load H (allowed_valid v u) w a',
    attained,attained,load_values] at h
  exact h

theorem prefix_chart (H : Leveled) {as bs : List ℕ} (v : Valid P)
    (l : allowed P (as++bs)) (a : Admitted (endTape P (as++bs)) ys) :
    sample ((endTape P as).length+2)
      (numbers H (RealizeQiTrace.finish as P
        (load (projectAll P (as++bs) ys) (sourceWords P (as++bs) ys)))) =
      projectAll (endTape P as) bs ys := by
  rw [prefix_values H v l a]
  obtain ⟨u,w⟩ := (allowed_append P as bs).mp l
  exact extend_sample (project_admitted H (allowed_valid v u) w (by rwa [←end_append]))

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.sourceWords_shape
#print axioms LogicUnity.CrossRepo.RealizeCompletion.prefix_values
#print axioms LogicUnity.CrossRepo.RealizeCompletion.prefix_chart
