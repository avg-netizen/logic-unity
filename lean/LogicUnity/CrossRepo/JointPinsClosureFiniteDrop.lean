import LogicUnity.CrossRepo.JointPinsClosureOpenEdge

/-!
# Lowering an unoccupied finite terminal segment

When no proper input lies in the finite segment from q up to
the common roof, both roofs can be lowered to q. In a response,
testing the predecessor forces every lower image strictly below it.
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
variable {F : Finset Ω} {f : Ω → Ω}

theorem drop_roof (e : E n x y) (u : q ⋖ p)
    (X : x n = p) (Y : y n = p) (D : ∀ i < n, y i < q) :
    At n x y q q := by
  classical
  refine unfold_E.mpr ⟨⟨update_inc e.shape.left (u.le.trans_eq X.symm)
    (fun i h => (e.shape.le _ h.le).trans_lt (D i h)),
    update_inc e.shape.right (u.le.trans_eq Y.symm) D,?_⟩,?_⟩
  · intro i h
    rcases h.eq_or_lt with rfl|h
    · simp
    rw [Function.update_of_ne h.ne,Function.update_of_ne h.ne]
    exact e.shape.le _ h.le
  intro F low
  rw [Function.update_self] at low
  let B := insert q F
  have Q : q ∈ B := Finset.mem_insert_self _ _
  have S' : F ⊆ B := Finset.subset_insert _ _
  obtain ⟨f,H⟩ := e.respond B (by
    intro z k
    rcases Finset.mem_insert.mp k with rfl|k
    exacts [u.lt.trans_eq Y.symm,(low _ k).trans (u.lt.trans_eq Y.symm)])
  refine ⟨f,fun _ m _ k => H.mono _ (S' m) _ (S' k),?_,?_,?_,
    fun _ _ _ e V => H.keep _ _ _ e (fun _ h => ⟨S' (V _ h).1,S' (V _ h).2⟩)⟩
  · intro z m h
    apply H.fix _ (S' m)
    by_cases k : 0 = n
    · subst n
      rw [Function.update_self] at h
      exact h.trans (u.lt.trans_eq X.symm)
    rwa [Function.update_of_ne k] at h
  · intro i k m
    rcases k.eq_or_lt with rfl|k
    · rw [Function.update_self] at m
      exact (lt_irrefl _ (low _ m)).elim
    rw [Function.update_of_ne k.ne] at m ⊢
    rw [Function.update_of_ne k.ne]
    exact H.pin _ k.le (S' m)
  intro z m
  rw [Function.update_self]
  exact (H.mono _ (S' m) _ Q (low _ m)).trans_le (u.le_of_lt ((H.bound _ Q).trans_eq X))

theorem FiniteLayer.drop (u : FiniteLayer q p) (e : E n x y)
    (X : x n = p) (Y : y n = p) (D : ∀ i < n, y i < q) :
    At n x y q q := by
  obtain ⟨m,t⟩ := u
  induction m generalizing x y p with
  | zero =>
    obtain rfl := iterSucc_zero.mp t
    have A : Function.update x n q = x := X ▸ Function.update_eq_self ..
    have B : Function.update y n q = y := Y ▸ Function.update_eq_self ..
    simpa only [At,A,B] using e
  | succ m ih =>
    obtain ⟨r,h,w⟩ := t
    have K := drop_roof e w X Y (fun _ l => (D _ l).trans_le (iterSucc_le h))
    have V := ih K (Function.update_self ..) (Function.update_self ..)
      (fun _ l => (Function.update_of_ne l.ne r y).trans_lt (D _ l)) h
    simpa only [At,Function.update_idem] using V

theorem FiniteLayer.top (u : FiniteLayer q p) (e : E n x y)
    (M : On F n x y) (H : PosCopy b c F f) (L : ∀ z ∈ F, z ≤ t)
    (U : ∀ z ∈ F, z < t → f z < q) (K : f t = p) :
    E n (Function.update f t q ∘ x) (Function.update f t q ∘ y) := by
  have R := H.keep _ _ _ e M
  have G (i) (h : i < n) := (e.shape.right _ _ h le_rfl).trans_le (L _ (M _ le_rfl).2)
  have J (i) (h : i < n) := (e.shape.le _ h.le).trans_lt (G i h)
  have B (i) (h : i < n) := U _ (M _ h.le).2 (G i h)
  have X : x n ≤ y n := e.shape.le _ le_rfl
  rcases (L _ (M _ le_rfl).2).eq_or_lt with W|W
  case inr =>
    refine R.congr ?_ ?_
    · intro i h
      rcases h.eq_or_lt with rfl|h
      exacts [(Function.update_of_ne (X.trans_lt W).ne _ _).symm,
        (Function.update_of_ne (J _ h).ne _ _).symm]
    intro i h
    rcases h.eq_or_lt with rfl|h
    exacts [(Function.update_of_ne W.ne _ _).symm,(Function.update_of_ne (G _ h).ne _ _).symm]
  have V : (f ∘ y) n = p := (congrArg f W).trans K
  have Y (i) (h : i ≤ n) :
      Function.update (f ∘ y) n q i = (Function.update f t q ∘ y) i := by
    rcases h.eq_or_lt with rfl|h
    · simp [W]
    simp [h.ne,(G i h).ne]
  rcases (X.trans_eq W).eq_or_lt with Z|Z
  case inr =>
    have D := R.weaken le_rfl (U _ (M _ le_rfl).1 Z).le
      (u.le.trans_eq V.symm) (fun _ h => B _ h) (.inr rfl)
    rw [Function.update_eq_self] at D
    refine D.congr ?_ Y
    intro i h
    rcases h.eq_or_lt with rfl|h
    exacts [(Function.update_of_ne Z.ne _ _).symm,(Function.update_of_ne (J _ h).ne _ _).symm]
  have T (i) (h : i ≤ n) :
      Function.update (f ∘ x) n q i = (Function.update f t q ∘ x) i := by
    rcases h.eq_or_lt with rfl|h
    · simp [Z]
    simp [h.ne,(J i h).ne]
  exact E.congr (u.drop R ((congrArg f Z).trans K) V B) T Y

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteLayer.top
