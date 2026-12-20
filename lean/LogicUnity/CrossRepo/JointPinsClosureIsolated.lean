import LogicUnity.CrossRepo.JointPinsClosureGuard

/-!
# Pins next to an initial reach

Suppose q has a finite lower test and reaches a least top t.
A proper movement from its successor cannot jump over t. Inside the
interval, keeping a reach from q in the finite response blocks a
movement to or from the successor. The terminal case is slightly
different and is dealt with separately.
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


open JointPinsCoreHardWalls (Min1E)
variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

structure StartReach (z q p t : Ω) : Prop where
  next : q ⋖ p
  end_le : p ≤ t
  lvl : Level t
  guarded : ∃ A, FloorTest q A
  high : Reach q t
  rigid : InputRigid z q

include hreg in
theorem StartReach.guard (T : StartReach (o) q p t) (e : E n x y)
    (j : i < n) (u : q < y i) (v : y i ≤ t) (l : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ q ≤ f q := by
  classical
  have R := T.high.lower u.le v
  have B : q ≤ x i := by
    rcases (e.shape.le _ j.le).eq_or_lt with g|g
    · exact u.le.trans_eq g.symm
    exact incoming_floor hreg T.rigid R
      (descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
        (e.shape.right _ _ j le_rfl) g)
  have d := e.shape.right _ _ j le_rfl
  obtain ⟨D,J⟩ := T.guarded
  let A := insert q (insert (y i) (D ∪ F))
  have Q : q ∈ A := by simp [A]
  have Y : y i ∈ A := by simp [A]
  have z : D ⊆ A := fun _ m => by simp [A,m]
  have sub : F ⊆ A := fun _ m => by simp [A,m]
  obtain ⟨f,H⟩ := e.respond A (by
    intro r m
    simp only [A,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|m|m
    · exact u.trans d
    · exact d
    · exact (J.1 _ m).trans_lt (u.trans d)
    exact l _ m)
  have K : PosCopy (x n) (x 0) A f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have U := K.restrict sub
  exact ⟨f,⟨U.mono,U.fix,fun _ j k => H.pin _ j (sub k),U.bound,U.keep⟩,
    J.floor e H z Q Y R (B.trans_eq (H.pin _ j.le Y).symm)⟩

include hreg in
theorem StartReach.above (T : StartReach (o) q p t) (e : E n x y)
    (j : i < n) (u : q < y i) (v : y i ≤ t) : q < x i := by
  classical
  have d := e.shape.right _ _ j le_rfl
  obtain ⟨f,H,K⟩ := T.guard hreg e j u v (F:={q,y i}) (by
    intro r m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    exacts [u.trans d,d])
  exact K.trans_lt ((H.mono _ (by simp) _ (by simp) u).trans_eq (H.pin _ j.le (by simp)))

include hreg in
theorem StartReach.proper (T : StartReach (o) q p t) (e : E n x y)
    (j : i < n) : x i = p ↔ y i = p := by
  classical
  have w := T.next
  constructor
  · intro d
    have h := d.ge.trans (e.shape.le _ j.le)
    rcases h.eq_or_lt with r|r
    · exact r.symm
    have v : y i ≤ t := le_of_not_gt fun g =>
      (d.le.trans T.end_le).not_gt (Level.above T.lvl e j.le g)
    have B := e.shape.right _ _ j le_rfl
    obtain ⟨f,G,U⟩ := T.guard hreg e j (w.lt.trans r) v (F:={q,p,y i}) (by
      intro z a
      simp only [Finset.mem_insert,Finset.mem_singleton] at a
      rcases a with rfl|rfl|rfl
      exacts [(w.lt.trans r).trans B,r.trans B,B])
    have k := (G.pin _ j.le (by simp)).trans d
    exact (w.2 (U.trans_lt (G.mono _ (by simp) _ (by simp) w.lt))
      ((G.mono _ (by simp) _ (by simp) r).trans_eq k)).elim
  intro h
  exact le_antisymm ((e.shape.le _ j.le).trans_eq h)
    (le_of_not_gt (w.2 (T.above hreg e j (w.lt.trans_eq h.symm) (h.le.trans T.end_le))))

include hreg in
theorem StartReach.lower (T : StartReach (o) q p t) (e : E n x y)
    (h : x n = p) (u : p < y n) : ∀ i < n, y i < q := by
  classical
  have v : y n ≤ t := le_of_not_gt fun d =>
    (h.le.trans T.end_le).not_gt (Level.above T.lvl e le_rfl d)
  intro i j
  have xq := T.next.le_of_lt ((e.shape.left _ _ j le_rfl).trans_eq h)
  by_contra! yi
  rcases yi.eq_or_lt with r|r
  · have W : x i = q := by
      rcases (e.shape.le _ j.le).eq_or_lt with z|z
      · exact z.trans r.symm
      have M := descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
        (e.shape.right _ _ j le_rfl) z
      rw [← r] at M
      exact (T.rigid _ _ M).elim
    obtain ⟨f,H⟩ := e.respond {q,p} (by
      intro z m
      rcases Finset.mem_insert.mp m with rfl|m
      · exact T.next.lt.trans u
      rw [Finset.mem_singleton.mp m]
      exact u)
    have G := (H.pin i j.le (by simp [←r])).trans W
    rw [←r] at G
    exact T.next.2 (G.ge.trans_lt (H.mono _ (by simp) _ (by simp) T.next.lt))
      ((H.bound _ (by simp)).trans_eq h)
  exact xq.not_gt (T.above hreg e j r ((e.shape.right _ _ j le_rfl).le.trans v))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.proper
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.lower
