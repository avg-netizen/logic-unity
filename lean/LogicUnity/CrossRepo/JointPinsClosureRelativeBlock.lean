import LogicUnity.CrossRepo.JointPinsClosureRootBlock

/-!
# Finite tests that rely only on the nearest earlier start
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}

/-- The last strict predecessor reaching j. -/
structure ReachParent (p j : Ω) : Prop where
  lt : p < j
  reach : Reach p j
  gap : ∀ x, p < x → x < j → ¬Reach x j

/-- The finite test uses only that the image of p is at least p. -/
def RelativeBlock (p j l : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z ≤ l) ∧
    ∀ F, A ⊆ F → ∀ s a f, PosCopy s a F f → p ≤ f p → j ≤ f j

theorem RelativeBlock.base (p : Ω) : RelativeBlock p p p :=
  ⟨∅,by simp,fun _ _ _ _ _ _ => id⟩

theorem RelativeBlock.enlarge (H : RelativeBlock p j l) (g : l ≤ k) :
    RelativeBlock p j k := by
  obtain ⟨A,B,T⟩ := H
  exact ⟨A,fun _ m => (B _ m).trans g,T⟩

theorem RelativeBlock.trans (H : RelativeBlock p j l) (G : RelativeBlock j k l) :
    RelativeBlock p k l := by
  classical
  obtain ⟨A,L,T⟩ := H
  obtain ⟨B,M,U⟩ := G
  refine ⟨A ∪ B,fun _ m => (Finset.mem_union.mp m).elim (L _) (M _),?_⟩
  intro F I s r f P h
  exact U _ (fun _ b => I (Finset.mem_union_right _ b)) _ _ _ P
    (T _ (fun _ a => I (Finset.mem_union_left _ a)) _ _ _ P h)

theorem RelativeBlock.after (H : RelativeBlock p j l) (G : BlockThrough d u p l) :
    BlockThrough d u j l := by
  classical
  obtain ⟨A,L,T⟩ := H
  obtain ⟨B,M,U⟩ := G
  refine ⟨A ∪ B,fun _ m => (Finset.mem_union.mp m).elim (L _) (M _),?_⟩
  intro F I s f P h v
  exact T _ (fun _ a => I (Finset.mem_union_left _ a)) _ _ _ P
    (U _ (fun _ b => I (Finset.mem_union_right _ b)) _ _ P h v)

theorem RelativeBlock.next (H : RelativeBlock p j l) (K : j ⋖ k) (g : k ≤ l) :
    RelativeBlock p k l := by
  classical
  obtain ⟨A,B,T⟩ := H
  refine ⟨insert j (insert k A),?_,?_⟩
  · intro z m
    simp only [Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [K.le.trans g,g,B _ m]
  intro F I b a f P X
  have R := T _ (fun _ m => I (by simp [m])) _ _ _ P X
  exact le_of_not_gt (K.2 (R.trans_lt
    (P.mono _ (I (by simp)) _ (I (by simp)) K.lt)))

theorem relative_lower (N : ¬RelativeBlock p j l) (W : ∀ z ∈ F, z ≤ l) :
    ∃ s a f, PosCopy s a F f ∧ p ≤ f p ∧ f j < j := by
  by_contra! H
  refine N ⟨F,W,?_⟩
  intro G I s a f P X
  exact H _ _ _ (P.restrict I) X

def TestedBefore (p j : Ω) :=
  ∀ x, p ≤ x → x < j → ∃ y, y < j ∧ RelativeBlock p x y

theorem TestedBefore.fixed (T : TestedBefore p j) (e : E n x y)
    (L : FixThrough p n x y) (Y : j ≤ y n) (s : i ≤ n) (h : p ≤ x i) (w : x i < j) :
    x i = y i := by
  classical
  refine (e.shape.le _ s).eq_or_lt.resolve_right ?_
  intro b
  obtain ⟨_,q,A,B,M⟩ := T _ h w
  let F := insert p (insert (x i) (A ∪ ({y i} : Finset Ω).filter (· < y n)))
  have J : p ∈ F := by simp [F]
  have X : x i ∈ F := by simp [F]
  obtain ⟨f,P,K⟩ := L F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_union,Finset.mem_filter] at m
    rcases m with rfl|rfl|m|m
    exacts [h.trans_lt (w.trans_le Y),w.trans_le Y,(B _ m).trans_lt (q.trans_le Y),m.2])
  have H : PosCopy (x n) (x 0) F f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have Z := M _ (fun _ m => by simp [F,m]) _ _ _ H (K _ J le_rfl).ge
  rcases s.eq_or_lt with rfl|s
  · exact Z.not_gt (P.bound _ X)
  have U : y i ∈ F := by simp [F,e.shape.right _ _ s le_rfl]
  exact Z.not_gt ((P.mono _ X _ U b).trans_eq (P.pin _ s.le U))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeBlock.base
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeBlock.enlarge
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeBlock.trans
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeBlock.after
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeBlock.next
#print axioms LogicUnity.CrossRepo.JointPinsClosure.relative_lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TestedBefore.fixed
