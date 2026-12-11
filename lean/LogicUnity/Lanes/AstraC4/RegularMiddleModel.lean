import LogicUnity.Lanes.AstraC4.MiddlePairCore
import LogicUnity.Lanes.AstraC4.RegularMiddleSharedData

/-! The binary-regular residual uses one affine model across all three
trits. Every retained mixed tail coefficient is common to the trits. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private noncomputable def regularMiddleValue (I : MatrixInterp 4) : RegularMiddleKey → ℝ
  | .tagged c key => singletonAffineCoeff I [tritSym c] key
  | .shared s l r => singletonAffineCoeff I [tritSym 0] (.tail s l r)

theorem strict_regular_middle_shared_model (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {r : Rule} (hs : I.StrictlyOrients r)
    (first last : Fin 1 ↪ Fin 4) (middle : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range middle)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0)
    (hFirst : leading I .t (first 0) (first 0) = leading I .f (first 0) (first 0))
    (hLast : leading I .t (last 0) (last 0) = leading I .f (last 0) (last 0))
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)
    (k j : ℕ) :
    PadModelFor I (k+j) 1 (fun _ => true) (regularMiddleTerms k j) (regularMiddleWord k) := by
  refine ⟨regularMiddleValue I, ?_⟩
  intro e hp _ _
  let c := e.trits.headD 0
  change I.eval (singletonAffineWord k [tritSym c] e) 0 4 = _
  rw [regular_middle_pair_joint_affine_eval I hw h00 hs first last middle order o hc hf ht hFirst hLast persistent k j c e hp]
  unfold regularMiddleTerms valueOfTerms
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rcases t with ⟨key,w⟩
  change (w : ℝ) * singletonAffineCoeff I [tritSym c] key =
    (w : ℝ) * regularMiddleValue I (regularMiddleKey c key)
  cases key with
  | offset l r => rfl
  | tail s l r =>
    by_cases h : 1 ≤ l.count true ∧ 1 ≤ r.count true
    · rw [regularMiddleKey, if_pos h]
      congr 1
      exact regular_middle_pair_mixed_tail_agree I hw h00 hs first last middle order o hc hf ht hFirst hLast persistent
        c 0 l r h.1 h.2 (binWord s ++ [.rmark]) [.rmark]
    · rw [regularMiddleKey, if_neg h]; rfl

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.strict_regular_middle_shared_model
