import LogicUnity.CrossRepo.JointPinsClosureFiniteMotion

/-!
# Moving the last proper source back to the rigid point

For a finite successor movement we can keep the entire input row
and all other sources while changing the moved source to the rigid
point. The corresponding finite tests allow the reset of their top
along a reach. In particular this preserves all earlier moving pairs.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsFiniteGapRigidity
variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

omit [WellFoundedLT Ω] in
theorem last_index (e : Shape n x y) (_j : i < n) (w : y i ⋖ y n)
    (g : s ≤ n) (h : y s < y n) (d : s ≠ i) : s < i := by
  have s' := g.lt_of_ne fun z => h.ne (congrArg _ z)
  exact lt_of_not_ge fun l => w.2 (e.right _ _ (l.lt_of_ne d.symm) g)
    (e.right _ _ s' le_rfl)

theorem compress_at (e : E n x y) (j : i < n) (w : y i ⋖ y n)
    (R : Reach q (x i)) (L : ∀ s < i, x s < q)
    (V : Compresses (Response n x y E E) (y n) q (y i)) :
    E n (Function.update x i q) y := by
  classical
  have r : q ≤ x i := R.shape.le 0 le_rfl
  refine unfold_E.mpr ⟨⟨update_inc e.shape.left r L,e.shape.right,?_⟩,?_⟩
  · intro s h
    by_cases g : s = i
    · rw [g,Function.update_self]
      exact r.trans (e.shape.le _ j.le)
    rw [Function.update_of_ne g]
    exact e.shape.le _ h
  intro F low
  obtain ⟨B,f,H,Y,D⟩ := V (insert (y i) F) (by
    intro z h
    exact (Finset.mem_insert.mp h).elim (fun d => d.trans_lt w.lt) (low z))
  have Z : F ⊆ B := fun _ h => Y (Finset.mem_insert_of_mem h)
  have J := H.pin i j.le (Y (Finset.mem_insert_self _ _))
  have h (z) (m : z ∈ F) := w.le_of_lt (low _ m)
  have O : OrderOn F (Function.update f (y i) q) := by
    intro z u v d g
    have b := g.trans_le (h _ d)
    rw [Function.update_of_ne b.ne]
    rcases (h _ d).eq_or_lt with rfl|k
    · rw [Function.update_self]
      exact D _ (Finset.mem_insert_of_mem u) b
    rw [Function.update_of_ne k.ne]
    exact H.mono _ (Z u) _ (Z d) g
  have k : q < x n := r.trans_lt (e.shape.left _ _ j le_rfl)
  refine ⟨Function.update f (y i) q,O,?_,?_,?_,?_⟩
  · intro z m v
    have l : Function.update x i q 0 ≤ x 0 := by
      by_cases u : 0 = i
      · subst i
        simpa using r
      rw [Function.update_of_ne u]
    have b := v.trans_le l
    have t := (e.shape.le 0 (Nat.zero_le _)).trans (show y 0 ≤ y i by
      rcases (Nat.zero_le i).eq_or_lt with s|s
      exacts [(congrArg y s).le,(e.shape.right _ _ s j.le).le])
    exact (Function.update_of_ne (b.trans_le t).ne _ _).trans (H.fix _ (Z m) b)
  · intro s g m
    by_cases d : s = i
    · simp [d]
    have u := last_index e.shape j w g (low _ m) d
    rw [Function.update_of_ne (e.shape.right _ _ u j.le).ne,Function.update_of_ne d]
    exact H.pin _ g (Z m)
  · intro z m
    rw [Function.update_of_ne j.ne']
    rcases (h _ m).eq_or_lt with g|g
    · rw [g,Function.update_self]
      exact k
    rw [Function.update_of_ne g.ne]
    exact H.bound _ (Z m)
  intro r X Y' a m
  have R' : Reach (Function.update f (y i) q (y i)) (f (y i)) := by
    rwa [Function.update_self,J]
  apply (top_iff O h m R').mp
  rw [Function.update_idem,Function.update_eq_self]
  exact H.keep _ _ _ a (fun _ g => ⟨Z (m _ g).1,Z (m _ g).2⟩)

include hreg in
theorem move_to_rigid (e : E n x y) (j : i < n) (k : x i < y i)
    (I : InputRigid (o) q) (R : Reach q (x i)) (U : IterSucc m q (x i)) :
    E n (Function.update x i q) y := by
  obtain ⟨w,_,V,L⟩ := finite_motion hreg e j k I R U
  exact compress_at e j w R L V

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.compress_at
