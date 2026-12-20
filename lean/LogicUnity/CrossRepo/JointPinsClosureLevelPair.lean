import LogicUnity.CrossRepo.JointPinsClosureSuccessorRecurrent

/-!
# Sliding at a successor of an absolute level

Every occurrence of that successor is a fixed pair. At a terminal
occurrence the level test fixes its predecessor, so the entire row
is fixed by exclusion of earlier movement before a fixed anchor.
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


open JointPinsSuccInsertInduction (CanSlideUp insertAt insertAt_lt insertAt_self)
variable {F : Finset Ω} {i : ℕ}

include hreg in
theorem level_pair (L : Level q) (w : q ⋖ p) (e : E n x y) (j : i ≤ n) :
    x i = p ↔ y i = p := by
  constructor
  · intro X
    exact le_antisymm (le_of_not_gt fun k =>
      X.le.not_gt (Level.above (successor_level hreg L w) e j k))
      (X.ge.trans (e.shape.le _ j))
  intro Y
  exact le_antisymm ((e.shape.le _ j).trans_eq Y)
    (le_of_not_gt (w.2 (Level.above L e j (w.lt.trans_eq Y.symm))))

theorem level_fix_bounded (L : Level q) (w : q ⋖ p)
    (e : E n x y) (h : p ≤ y n)
    (b : x n = p ∨ ∃ i < n, x i = p ∧ y i = p)
    (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ f q = q := by
  classical
  obtain ⟨A,Q,M,J⟩ := L.test (z:=x 0) (x n)
  let G := A ∪ (F ∪ ({p} : Finset Ω).filter (· < y n))
  have a : A ⊆ G := Finset.subset_union_left
  have d : F ⊆ G := fun _ m => Finset.mem_union_right _ (Finset.mem_union_left _ m)
  obtain ⟨f,H⟩ := e.respond G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_filter] at m
    rcases m with m|m|m
    exacts [(M _ m).trans_lt (w.lt.trans_le h),low _ m,m.2])
  have K : PosCopy (x n) (x 0) G f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have V := K.restrict d
  refine ⟨_,⟨V.mono,V.fix,fun _ t j => H.pin _ t (d j),V.bound,V.keep⟩,
    le_antisymm (w.le_of_lt ?_) (J _ a _ K)⟩
  rcases b with r|⟨i,j,X,Y⟩
  · exact (H.bound _ (a Q)).trans_eq r
  have t := Y.symm.trans_lt (e.shape.right _ _ j le_rfl)
  have P : p ∈ G := by simp [G,t]
  exact (H.mono _ (a Q) _ P w.lt).trans_eq
    ((congrArg f Y.symm).trans ((H.pin _ j.le (Y.symm ▸ P)).trans X))

include hreg in
theorem level_terminal (L : Level q) (w : q ⋖ p) (A : CanSlideUp a p)
    (e : E n x y) (h : y n = p) : ∀ i ≤ n, x i = y i := by
  classical
  have X := (level_pair hreg L w e le_rfl).mpr h
  intro i j
  rcases j.eq_or_lt with rfl|j
  · exact X.trans h.symm
  have D (r) (k : r < n) := w.le_of_lt ((e.shape.right _ _ k le_rfl).trans_eq h)
  by_cases U : ∃ r < n, y r = q
  · obtain ⟨r,k,Y⟩ := U
    have Z : x r = q := by
      obtain ⟨f,H,V⟩ := level_fix_bounded L w e h.ge (.inl X)
        (F:={q}) (by simpa using w.lt.trans_eq h.symm)
      exact (H.pin _ k.le (by simp [Y])).symm.trans ((congrArg _ Y).trans V)
    rcases lt_trichotomy i r with s|rfl|s
    · exact slide_before A w e s k Z Y
    · exact Z.trans Y.symm
    exact ((D i j).not_gt (Y.symm.trans_lt (e.shape.right _ _ s j.le))).elim
  have P (r) (k : r < n) := (D _ k).lt_of_ne fun z => U ⟨r,k,z⟩
  have B := insert_last e (Nat.zero_lt_of_lt j) (w.lt.trans_eq X.symm)
    (fun _ k => (e.shape.le _ k.le).trans_lt (P _ k)) le_rfl
    (w.lt.trans_eq h.symm) (fun F low => by
      obtain ⟨f,H,V⟩ := level_fix_bounded L w e h.ge (.inl X) low
      exact ⟨f,H,fun _ => V⟩)
  have R := slide_before A w B j (Nat.lt_succ_self n) (insertAt_self ..) (insertAt_self ..)
  rwa [insertAt_lt j,insertAt_lt j] at R

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.level_terminal
