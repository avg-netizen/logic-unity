import LogicUnity.CrossRepo.JointPinsIntervalCharts

/-!
# Raising the last value along reach preserves both signs

The change acts on any finite support. It leaves everything
except the maximum alone and gives an exact copy on every row.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg
variable (u : Supply Ω)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsStageOneParamThreshold (E_lower_param)
variable {F G : Finset Ω} {f g : Ω → Ω} {z : Ω} {t : Ω}

open JointPinsSlidingDichotomy JointPinsParamClosureEquiv JointPinsStageOneParamThreshold
open JointPinsLaneTwoSidedPin


def OrderOn (F : Finset Ω) (f : Ω → Ω) :=
  ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y

omit [WellFoundedLT Ω] in
theorem OrderOn.top (m : OrderOn F f) (l : ∀ x ∈ F, x ≤ t) (r : f t ≤ b) :
    OrderOn F (Function.update f t b) := by
  intro x i y j e
  rw [Function.update_of_ne (e.trans_le (l y j)).ne]
  rcases (l y j).lt_or_eq with s|rfl
  · rw [Function.update_of_ne s.ne]
    exact m _ i _ j e
  rw [Function.update_self]
  exact (m _ i _ j e).trans_le r

omit [WellFoundedLT Ω] in
theorem OrderOn.shape (m : OrderOn F f) (v : On F n x y) (h : Shape n (f ∘ x) (f ∘ y)) :
    Shape n x y := by
  have u {r s} (i : r ∈ F) (j : s ∈ F) (b : f r < f s) : r < s := by
    by_contra! k
    rcases k.eq_or_lt with rfl|e
    · exact (lt_irrefl _ b)
    exact (m _ j _ i e).not_gt b
  exact ⟨fun i j l t => u (v _ (l.trans_le t).le).1 (v _ t).1 (h.left i j l t),
    fun i j l t => u (v _ (l.trans_le t).le).2 (v _ t).2 (h.right i j l t),
    fun i t => le_of_not_gt fun g => (m _ (v _ t).2 _ (v _ t).1 g).not_ge (h.le i t)⟩

theorem At.source (h : E n x y) : At n x y (x n) (y n) := by
  simpa [At] using h

omit [WellFoundedLT Ω] in
theorem coincide (l : ∀ i < n, x i ≠ t) :
    ∀ i ≤ n, (Function.update f t b ∘ x) i =
      Function.update (f ∘ x) n (Function.update f t b (x n)) i := by
  intro i j
  rcases j.eq_or_lt with rfl|e
  · simp
  simp [e.ne,l i e]

theorem top_iff (m : OrderOn F f) (l : ∀ z ∈ F, z ≤ t) (v : On F n x y)
    (w : Reach (f t) b) :
    E n (Function.update f t b ∘ x) (Function.update f t b ∘ y) ↔ E n (f ∘ x) (f ∘ y) := by
  have k : f t ≤ b := w.shape.le 0 le_rfl
  by_cases sh : Shape n x y
  case neg =>
    exact iff_of_false (fun a => sh ((m.top l k).shape v a.shape)) (fun a => sh (m.shape v a.shape))
  have r (i) (g : i < n) : y i < t := (sh.right _ _ g le_rfl).trans_le (l _ (v _ le_rfl).2)
  have u (i) (g : i < n) : x i < t := (sh.le _ g.le).trans_lt (r i g)
  have a := coincide (f:=f) (b:=b) (fun _ g => (u _ g).ne)
  have d := coincide (f:=f) (b:=b) (fun _ g => (r _ g).ne)
  have j := (sh.le n le_rfl).trans (l _ (v _ le_rfl).2)
  let L := Function.update f t b
  have bridge : E n (L ∘ x) (L ∘ y) ↔ At n (f ∘ x) (f ∘ y) (L (x n)) (L (y n)) :=
    ⟨fun h => h.congr a d,fun h => E.congr h (fun _ i => (a _ i).symm) (fun _ i => (d _ i).symm)⟩
  rw [bridge]
  have w1 : At n (f ∘ x) (f ∘ y) (f (x n)) (f (y n)) ↔ E n (f ∘ x) (f ∘ y) := by
    change At n (f ∘ x) (f ∘ y) ((f ∘ x) n) ((f ∘ y) n) ↔ _
    simp only [At,Function.update_eq_self]
  refine Iff.trans ?_ w1
  rcases (l _ (v _ le_rfl).2).lt_or_eq with s|s
  · simp only [L,Function.update_of_ne s.ne,Function.update_of_ne ((sh.le _ le_rfl).trans_lt s).ne]
  rw [s,show L t = b from Function.update_self ..]
  rcases j.lt_or_eq with t1|t1
  · rw [show L (x n) = f (x n) from Function.update_of_ne t1.ne _ _]
    have t2 (h : E n (f ∘ x) (Function.update (f ∘ y) n b)) :
        E n (f ∘ x) (f ∘ y) := by
      have g := h.weaken (e:=f (x n)) (c:=f t) le_rfl
        (m _ (v _ le_rfl).1 _ (s ▸ (v _ le_rfl).2) t1).le (by simpa using k)
        (fun i e => by
          rw [Function.update_of_ne e.ne]
          exact m _ (v _ e.le).2 _ (s ▸ (v _ le_rfl).2) (r _ e)) (.inr rfl)
      have hx : Function.update (f ∘ x) n (f (x n)) = (f ∘ x) := Function.update_eq_self ..
      have hy : Function.update (f ∘ y) n (f t) = (f ∘ y) := by
        rw [←s];exact Function.update_eq_self ..
      rwa [hx,Function.update_idem,hy] at g
    rw [←s,w1]
    have h1 : Function.update (f ∘ x) n (f (x n)) = (f ∘ x) := Function.update_eq_self ..
    unfold At
    rw [h1]
    exact ⟨t2,fun h => h.lift (by simpa only [Function.comp_apply,s] using w)⟩
  rw [t1,show L t = b from Function.update_self ..]
  rcases Nat.eq_zero_or_pos n with rfl|e
  · have q (z : Ω) : At 0 (f ∘ x) (f ∘ y) z z := by
      have u : E 0 (fun _ => z) (fun _ => z) := E.refl (by omega)
      exact u.congr (by intro i t;interval_cases i;simp) (by intro i t;interval_cases i;simp)
    exact iff_of_true (q _) (q _)
  let G := (Finset.range n).image (f ∘ x) ∪ (Finset.range n).image (f ∘ y)
  have low : ∀ z ∈ G, z < f t := by
    intro z i
    have h : t ∈ F := s ▸ (v _ le_rfl).2
    rcases Finset.mem_union.mp i with i|i
    · obtain ⟨a,e,rfl⟩ := Finset.mem_image.mp i
      have d := Finset.mem_range.mp e
      exact m _ (v _ d.le).1 _ h (u _ d)
    obtain ⟨a,e,rfl⟩ := Finset.mem_image.mp i
    have d := Finset.mem_range.mp e
    exact m _ (v _ d.le).2 _ h (r _ d)
  exact interval_type w low k le_rfl le_rfl n _ _ e (fun i a =>
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr a)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr a))⟩)


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.OrderOn.top
#print axioms LogicUnity.CrossRepo.JointPinsRoom.OrderOn.shape
#print axioms LogicUnity.CrossRepo.JointPinsRoom.At.source
#print axioms LogicUnity.CrossRepo.JointPinsRoom.coincide
#print axioms LogicUnity.CrossRepo.JointPinsRoom.top_iff
