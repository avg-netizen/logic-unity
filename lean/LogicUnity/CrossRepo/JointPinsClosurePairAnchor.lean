import LogicUnity.CrossRepo.JointPinsClosureResetTerminal

/-!
# A single successor under a fixed pair at its predecessor

The reset induction only needs predecessor-closed supports. In the
induction step the auxiliary row already has a proper fixed pair
at q, forcing its successor to be fixed wherever it occurs.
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


variable {F : Finset Ω} {i : ℕ}

structure PairAnchor (q p : Ω) : Prop where
  next : q ⋖ p
  fix : ∀ n (x y : ℕ → Ω), E n x y → ∀ i < n, x i = p → y i = p →
    ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ f q = q

def ClosedReset (q p a : Ω) := ∀ r F f, PosCopy a r F f → ClosePred F →
  q ∈ F → p ∈ F → f q = q → PosCopy a r F (Function.update f p p)

theorem PairAnchor.anchor (D : PairAnchor q p) (e : E n x y)
    (j : i < n) (k : x i = p) (l : y i = p) :
    ∃ d, (d = q ∨ d = p) ∧ E n (Function.update x i d) (Function.update y i d) ∧
      ∃ t < n, Function.update x i d t = q ∧ Function.update y i d t = q := by
  classical
  have g := l.symm.trans_lt (e.shape.right _ _ j le_rfl)
  by_cases H : ∃ t < i, y t = q
  · obtain ⟨t,h,a⟩ := H
    obtain ⟨f,V,Z⟩ := D.fix _ _ _ e _ j k l {q} (by simpa using D.next.lt.trans g)
    have b := (V.pin _ (h.le.trans j.le) (by simp [a])).symm.trans ((congrArg _ a).trans Z)
    have U : Function.update x i p = x := k ▸ Function.update_eq_self ..
    have W : Function.update y i p = y := l ▸ Function.update_eq_self ..
    exact ⟨p,.inr rfl,by rwa [U,W],t,h.trans j,by rwa [U],by rwa [W]⟩
  have L (t) (h : t < i) := (D.next.le_of_lt
    ((e.shape.right _ _ h j.le).trans_eq l)).lt_of_ne fun v => H ⟨_,h,v⟩
  refine ⟨q,.inl rfl,?_,i,j,Function.update_self ..,Function.update_self ..⟩
  refine unfold_E.mpr ⟨⟨update_inc e.shape.left (D.next.le.trans_eq k.symm)
    (fun _ h => (e.shape.le _ (h.le.trans j.le)).trans_lt (L _ h)),
    update_inc e.shape.right (D.next.le.trans_eq l.symm) L,?_⟩,?_⟩
  · intro r h
    by_cases u : r = i
    · simp [u]
    rw [Function.update_of_ne u,Function.update_of_ne u]
    exact e.shape.le _ h
  intro F low
  rw [Function.update_of_ne j.ne'] at low
  obtain ⟨f,V,Z⟩ := D.fix _ _ _ e _ j k l F low
  refine ⟨f,V.mono,?_,?_,?_,V.keep⟩
  · intro z m h
    by_cases u : 0 = i
    · subst i
      rw [Function.update_self] at h
      exact V.fix _ m (h.trans_le (D.next.le.trans_eq k.symm))
    rw [Function.update_of_ne u] at h
    exact V.fix _ m h
  · intro t h m
    by_cases u : t = i
    · subst t; simpa using Z
    rw [Function.update_of_ne u] at m ⊢
    rw [Function.update_of_ne u]
    exact V.pin _ h m
  rw [Function.update_of_ne j.ne']
  exact V.bound

theorem PairAnchor.response (D : PairAnchor q p) (e : E n x y)
    (j : i < n) (X : x i = q) (Y : y i = q) (g : p < y n)
    (J : ClosedReset q p (x n)) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ f p = p := by
  classical
  obtain ⟨B,L,C',U⟩ := close_test (insert q (insert p F))
  have Q : q ∈ B := L (by simp)
  have P : p ∈ B := L (by simp)
  have I : F ⊆ B := fun _ m => L (by simp [m])
  obtain ⟨f,H⟩ := e.respond B (by
    intro z m
    obtain ⟨r,k,u⟩ := U _ m
    refine u.trans_lt ?_
    simp only [Finset.mem_insert] at k
    rcases k with rfl|rfl|k
    exacts [D.next.lt.trans g,g,low _ k])
  have K := H.pin _ j.le (show y i ∈ B from Y.symm ▸ Q)
  rw [Y,X] at K
  have W := (J (x 0) _ f ⟨H.mono,H.fix,H.bound,H.keep⟩ C' Q P K).restrict I
  refine ⟨_,⟨W.mono,W.fix,?_,W.bound,W.keep⟩,Function.update_self ..⟩
  intro z h m
  by_cases d : y z = p
  · have Z := (H.pin z h (I m)).symm.trans (congrArg f d)
    have t := H.mono _ Q _ P D.next.lt
    have r := le_of_not_gt (D.next.2 (K.ge.trans_lt t))
    rw [d,Function.update_self]
    exact le_antisymm (r.trans_eq Z.symm) ((e.shape.le _ h).trans_eq d)
  exact (Function.update_of_ne d _ _).trans (H.pin _ h (I m))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PairAnchor.response
