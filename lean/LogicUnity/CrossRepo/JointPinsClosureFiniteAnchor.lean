import LogicUnity.CrossRepo.JointPinsClosureBased

/-!
# Replacing a fixed finite pin by the rigid point

A spare position before the roof forces q to stay above or at
itself. A fixed finite pin bounds q from above as well, so the
first such pin can be replaced by q.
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
variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ} {r : Ω}

def LongRigid (z q : Ω) := InputRigid z q ∧ ∀ a, FiniteLayer q a → Reach q a

def AnchorThrough (q c : Ω) := ∀ n (x y : ℕ → Ω), E n x y → y n < c →
  ∀ i < n, y i = q → FixThrough q n x y

omit [WellFoundedLT Ω] in
theorem steps_upper (D : FiniteLayer q b) (H : OrderOn F f)
    (V : ∀ z, q ≤ z → z ≤ b → z ∈ F) (K : f b ≤ b) : f q ≤ q := by
  obtain ⟨m,I⟩ := D
  induction m generalizing b with
  | zero =>
    obtain rfl := iterSucc_zero.mp I
    exact K
  | succ m ih =>
    obtain ⟨r,j,s⟩ := I
    have l := iterSucc_le j
    have h := H _ (V _ l s.le) _ (V _ (l.trans s.le) le_rfl) s.lt
    exact ih (fun _ t u => V _ t (u.trans s.le)) (s.le_of_lt (h.trans_le K)) j

include hreg in
theorem finite_response (e : E n x y) (j : i < n) (v : y i < r) (w : r < y n)
    (D : LongRigid (o) q) (U : FiniteLayer q (y i)) (k : x i = y i)
    (low : ∀ z ∈ F, z < y n) : ∃ f, Response n x y E E F f ∧ f q = q := by
  classical
  have L : Marked (Response n x y E E) (y n) q q := by
    rcases (botElem_le hreg q).eq_or_lt with rfl|u
    · exact ⟨∅,by simp,fun _ _ _ _ => botElem_le hreg _⟩
    have R : Reach q (x i) := k.symm ▸ D.2 _ U
    exact (row_system hreg e j u R).interior hreg D.1 v w
  obtain ⟨A,h,K⟩ := L
  obtain ⟨m,I⟩ := U
  have B := finite_interval I
  let G := F ∪ (A ∪ B.toFinset)
  have P : F ⊆ G := Finset.subset_union_left
  have Y (z) (l : q ≤ z) (u : z ≤ y i) : z ∈ G :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (B.mem_toFinset.mpr ⟨l,u⟩))
  obtain ⟨f,H⟩ := e.respond G (by
    intro z a
    simp only [G,Finset.mem_union] at a
    rcases a with a|a|a
    exacts [low _ a,h _ a,(B.mem_toFinset.mp a).2.trans_lt (v.trans w)])
  have X := H.pin i j.le (Y _ (iterSucc_le I) le_rfl)
  have R : PosCopy (x n) (x 0) G f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have T := R.restrict P
  exact ⟨f,⟨T.mono,T.fix,fun _ h j => H.pin _ h (P j),T.bound,T.keep⟩,
    le_antisymm (steps_upper ⟨m,I⟩ H.mono Y (X.trans k).le)
      (K _ _ H (fun _ j => by simp [G,j]))⟩

include hreg in
theorem finite_anchor (e : E n x y) (j : i < n) (v : y i < r) (w : r < y n)
    (D : LongRigid (o) q) (U : FiniteLayer q (y i)) (k : x i = y i)
    (P : ∀ s < i, y s < q) :
    E n (Function.update x i q) (Function.update y i q) := by
  have m := U.le.trans_eq k.symm
  refine unfold_E.mpr ⟨⟨update_inc e.shape.left m
    (fun _ t => (e.shape.le _ (t.le.trans j.le)).trans_lt (P _ t)),
    update_inc e.shape.right U.le P,?_⟩,?_⟩
  · intro s h
    by_cases z : s = i
    · simp [z]
    rw [Function.update_of_ne z,Function.update_of_ne z]
    exact e.shape.le _ h
  intro F low
  rw [Function.update_of_ne j.ne'] at low
  obtain ⟨f,H,Z⟩ := finite_response hreg e j v w D U k low
  refine ⟨f,H.mono,?_,?_,?_,H.keep⟩
  · intro z b u
    by_cases t : 0 = i
    · subst i
      rw [Function.update_self] at u
      exact H.fix _ b (u.trans_le m)
    rw [Function.update_of_ne t] at u
    exact H.fix _ b u
  · intro s h b
    by_cases z : s = i
    · subst s; simpa using Z
    rw [Function.update_of_ne z] at b ⊢
    rw [Function.update_of_ne z]
    exact H.pin _ h b
  rw [Function.update_of_ne j.ne']
  exact H.bound

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.finite_anchor
