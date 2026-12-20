import LogicUnity.CrossRepo.JointPinsClosureSingleAnchor

/-!
# A single-point reset without a reach hypothesis

The copied row with an anchor provides a response fixing the
distinguished point by induction. At the initial pair we may
need to fix one extra predecessor, which the anchor already fixes.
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


variable {i : ℕ} {r : Ω} {F : Finset Ω} {f : Ω → Ω}

theorem SinglePoint.proper (D : SinglePoint q p) (J : ∀ v < a, OneReset q p v)
    (e : E n x y) (M : On F n x y)
    (H : PosCopy a r F f) (Q : q ∈ F) (P : p ∈ F) (Z : f q = q)
    (j : i < n) (k : x i = p) (l : y i = p) :
    E n (Function.update f p p ∘ x) (Function.update f p p ∘ y) := by
  classical
  obtain ⟨d,u,A,t,s,X,Y⟩ := D.anchor e j k l
  have m : d ∈ F := u.elim (fun h => h.symm ▸ Q) (fun h => h.symm ▸ P)
  have W := H.keep _ _ _ A (by
    intro z h
    by_cases b : z = i
    · simp [b,m]
    rw [Function.update_of_ne b,Function.update_of_ne b]
    exact M _ h)
  have g := le_of_not_gt (D.next.2 (Z.ge.trans_lt (H.mono _ Q _ P D.next.lt)))
  have y' : (f ∘ Function.update y i d) n = f (y n) := by simp [j.ne']
  have x' : (f ∘ Function.update x i d) n = f (x n) := by simp [j.ne']
  have h := g.trans_lt (H.mono _ P _ (M _ le_rfl).2
    (l.symm.trans_lt (e.shape.right _ _ j le_rfl)))
  have V (B : Finset Ω) := D.response (F:=B) W s ((congrArg f X).trans Z) ((congrArg f Y).trans Z)
    (h.trans_eq y'.symm) (J _ (x'.trans_lt (H.bound _ (M _ le_rfl).1)))
  have O := update_order D.next H.mono Q P Z
  have L {m' : ℕ} {z : ℕ → Ω} (inc : ∀ u v, u < v → v ≤ n → z u < z v)
      (a : z i = p) (u : m' ≤ n) (v : m' ≠ i) :
      (Function.update f p p ∘ z) m' = (f ∘ Function.update z i d) m' := by
    rw [← update_at_unique inc j.le a u,Function.update_of_ne v]
    simp [v]
  refine unfold_E.mpr ⟨image_shape e.shape O M,?_⟩
  intro B low
  rw [L e.shape.right l le_rfl j.ne'] at low
  obtain ⟨g',K,T⟩ := V B low
  refine ⟨g',K.mono,?_,?_,?_,K.keep⟩
  · intro z b h
    by_cases d' : 0 = i
    · subst i
      rw [← update_at_unique e.shape.left j.le k (Nat.zero_le _),Function.update_self] at h
      have v : q ≤ f d := u.elim (fun e => by rw [e,Z]) (fun e => by rw [e]; exact D.next.le.trans g)
      rcases (D.next.le_of_lt h).eq_or_lt with rfl|r
      · have U := K.pin _ s.le (by simp [Y,Z,b])
        simpa [X,Y,Z] using U
      exact K.fix _ b (by simpa using r.trans_le v)
    rw [L e.shape.left k (Nat.zero_le _) d'] at h
    exact K.fix _ b h
  · intro z b m
    by_cases d' : z = i
    · subst z
      simpa [k,l] using T
    rw [L e.shape.right l b d'] at m
    rw [L e.shape.right l b d',L e.shape.left k b d']
    exact K.pin _ b m
  rw [L e.shape.left k le_rfl j.ne']
  exact K.bound

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.SinglePoint.proper
