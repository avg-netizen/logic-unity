import LogicUnity.CrossRepo.RealizeCompletionConverse

namespace LogicUnity.CrossRepo.DotWitnessReversePinned

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LaverFBridge AppRibbonCopy RawBLPWellFormed RawOrderedCopy
open AppDyadicCritical (Leveled)
open RealizeQiUniversality RealizeAbstractTables RealizeTapeRecognition
open RealizeCompletion RoadmapFront
open RealizeTapePointwise (pointwise_iff read_pos)

local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys us zs : List ℕ} {H : Leveled}

theorem map_le_on {I : List ℕ} {f g : ℕ → ℕ} (h : ∀ i ∈ I, f i ≤ g i) :
    I.map f ⊑ I.map g := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp,?_⟩
  intro i a b
  have ai : i < I.length := by simpa using a
  change (I.map f)[i] ≤ (I.map g)[i]
  simpa only [List.getElem_map] using h I[i] (List.getElem_mem ai)

def PinAgreement (s : Step P k) (xs ys : List ℕ) : Prop :=
  ∀ i ∈ (P[k]'s.fit).1, read xs i = read ys i

/-- Only the row pins need to agree. The old requests themselves may get
strictly smaller: the same *actual* word then returns smaller replies. -/
theorem lower_requests_same_word (s : Step P k) (Y : Admitted P ys)
    (le : ys ⊑ xs) (keep : PinAgreement s xs ys) (F : s.Feasible H xs us) :
    ∃ vs, s.Feasible H ys vs ∧ vs ⊑ us := by
  obtain ⟨w,A,E⟩ := F
  let vs := ((ask P k).map (read ys)).map ((initial H).act w)
  have pins : (P[k]'s.fit).1.map (read xs) = (P[k]'s.fit).1.map (read ys) :=
    List.map_congr_left keep
  refine ⟨vs,⟨w,pins ▸ A,rfl⟩,?_⟩
  unfold vs
  rw [←E,List.map_map,List.map_map]
  apply map_le_on
  intro i Ii
  have I : i < ys.length := by rw [Y.length]; have := s.request_lt Ii; omega
  exact ((initial H).act_strictMono w).monotone ((pointwise_iff le.length_eq).mp le i I)

/-- Every strictly smaller admitted source of an escaping reply must
lower an actual pin of the active row. Moving only other coordinates,
even all the request coordinates, cannot account for an escape. -/
theorem escape_moves_pin (s : Step P k) (Y : Admitted P ys)
    (le : ys ⊑ xs) (ne : ys ≠ xs) (F : s.Escapes H xs us) :
    ∃ i ∈ (P[k]'s.fit).1, read ys i < read xs i := by
  by_contra! N
  have A : PinAgreement s xs ys := by
    intro i mem
    have b := (s.valid.rows k s.fit).entry_le mem
    have h := s.fit
    have I : i < ys.length := by rw [Y.length]; omega
    exact le_antisymm (N i mem) ((pointwise_iff le.length_eq).mp le i I)
  obtain ⟨vs,g,d⟩ := lower_requests_same_word s Y le A F.1
  exact F.2 _ Y le ne vs g d

theorem no_smaller_pin_fiber_of_minimal (s : Step P k) (M : zs ∈ front H (target P k))
    (Y : Admitted P ys) (le : ys ⊑ project P k zs) (keep : PinAgreement s (project P k zs) ys) :
    ys = project P k zs := by
  by_contra N
  obtain ⟨i,I,L⟩ := escape_moves_pin s Y le N (s.escape_of_minimal M)
  exact L.ne (keep i I).symm

#print axioms lower_requests_same_word
#print axioms escape_moves_pin
#print axioms no_smaller_pin_fiber_of_minimal
end LogicUnity.CrossRepo.DotWitnessReversePinned
