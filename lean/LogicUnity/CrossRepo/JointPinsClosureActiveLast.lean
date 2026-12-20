import LogicUnity.CrossRepo.JointPinsClosureActiveOutput

/-!
# Terminal substitutions on the active interval

Unchanged proper coordinates let the terminal input be weakened.
Equal active roofs can first be dropped to the base and then raised
back to their original height.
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


variable {r z' : Ω} {F : Finset Ω} {f : Ω → Ω}

def OutsideActive (z q : Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∀ i < n, ¬ActivePin z q (x i) ∧ ¬ActivePin z q (y i)

theorem RootMap.active_le (B : RootMap q a r F f) (z : Ω) (m : b ∈ F) :
    activeReset z q f b ≤ f b := by
  by_cases X : ActivePin z q b
  · exact (active_in X).le.trans (B.lower m X.1)
  exact (active_out X).le

theorem RootMap.last_active (B : RootMap q a r F f)
    (e : E n x y) (M : On F n x y) (O : OutsideActive z' q n x y)
    (U : E n (Function.update (f ∘ x) n (activeReset z' q f (x n))) (f ∘ y)) :
    E n (activeReset z' q f ∘ x) (activeReset z' q f ∘ y) := by
  have V := image_shape e.shape (active_order z' B) M
  have W := U.weaken le_rfl ((Function.update_self ..).le.trans (V.le _ le_rfl))
    (B.active_le z' (M _ le_rfl).2)
    (fun i h => (active_out (O i h).2).symm.trans_lt (V.right _ _ h le_rfl)) (.inr rfl)
  rw [Function.update_eq_self] at W
  refine W.congr ?_ ?_ <;> intro i h <;> rcases h.eq_or_lt with rfl|h
  · exact Function.update_self ..
  · rw [Function.update_of_ne h.ne]
    exact (active_out (O _ h).1).symm
  · exact Function.update_self ..
  rw [Function.update_of_ne h.ne]
  exact (active_out (O _ h).2).symm

theorem ActiveCopy.equal_last (B : ActiveCopy (o) q p d c r F f)
    (D : OpenSlide (o) q p a) (e : E n x y) (M : On F n x y)
    (O : OutsideActive (o) q n x y) (U : ActivePin (o) q (y n))
    (X : x n = y n) :
    E n (activeReset (o) q f ∘ x) (activeReset (o) q f ∘ y) := by
  classical
  have L (i) (h : i < n) : y i < q :=
    lt_of_not_ge fun u => (O _ h).2 (U.lower u (e.shape.right _ _ h le_rfl).le)
  have E' := U.1.drop e X rfl L
  let x' := Function.update x n q
  let y' := Function.update y n q
  have V : On F n x' y' := by
    intro i h
    rcases h.eq_or_lt with rfl|h
    · simp [x',y',B.root]
    simp only [x',y',Function.update_of_ne h.ne]
    exact M _ h.le
  have K := B.copy.keep _ _ _ E' V
  have T : (f ∘ y') n = q := by simp [y',B.fixed]
  have W := D.terminal hreg U.1 _ _ _ K T.le
  have H (z : Ω) (m : z ∈ F) (l : z < q) :
      Function.update id q (y n) (f z) = f z :=
    Function.update_of_ne ((B.copy.mono _ m _ B.root l).trans_eq B.fixed).ne _ _
  refine W.congr ?_ ?_
  · intro i h
    rcases h.eq_or_lt with rfl|h
    · simp [B.fixed,X,active_in U]
    simp only [Function.comp_apply,Function.update_of_ne h.ne]
    exact (H _ (M _ h.le).1 ((e.shape.le _ h.le).trans_lt (L _ h))).trans
      (active_out (O _ h).1).symm
  intro i h
  rcases h.eq_or_lt with rfl|h
  · simp [B.fixed,active_in U]
  simp only [Function.comp_apply,Function.update_of_ne h.ne]
  exact (H _ (M _ h.le).2 (L _ h)).trans (active_out (O _ h).2).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootMap.last_active
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ActiveCopy.equal_last
