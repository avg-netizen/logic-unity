import LogicUnity.CrossRepo.JointPinsClosureShorten
import LogicUnity.CrossRepo.JointPinsQFreeResetReduction

/-!
# Resetting one successor in an arbitrary test

The proper occurrence case only needs permission to lower one
fixed interior coordinate in the copied row. Every terminal case
follows from the initial reach.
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


open JointPinsSuccInsertInduction (E_lower_roof)
variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

def InsertAt (q p d : Ω) (n : ℕ) (x y : ℕ → Ω) : Prop :=
  ∀ i < n, p ≤ x i → x i < d → x i = y i → (∀ j < i, y j ≤ q) →
    E n (Function.update x i p) (Function.update y i p)

omit [WellFoundedLT Ω] in
theorem update_at_unique (inc : ∀ j k, j < k → k ≤ n → x j < x k)
    (j : i ≤ n) (k : x i = p) (u : s ≤ n) :
    Function.update (f ∘ x) i p s = (Function.update f p p ∘ x) s := by
  rcases lt_trichotomy s i with v|rfl|v
  · simp [v.ne,((inc _ _ v j).trans_eq k).ne]
  · simp [k]
  simp [v.ne', (k.symm.trans_lt (inc _ _ v u)).ne']

theorem StartReach.keep (T : StartReach (o) q p t) (e : E n x y) (m : On F n x y)
    (H : PosCopy a b F f) (Q : q ∈ F) (P : p ∈ F) (fq : f q = q) (fp : f p < d)
    (I : InsertAt q p d n (f ∘ x) (f ∘ y)) :
    E n (Function.update f p p ∘ x) (Function.update f p p ∘ y) := by
  classical
  have W := H.keep _ _ _ e m
  have U : p ≤ f p := le_of_not_gt (T.next.2
    (fq.ge.trans_lt (H.mono _ Q _ P T.next.lt)))
  have low (z) (g : z ∈ F) (h : z ≤ q) : f z ≤ q :=
    h.eq_or_lt.elim (fun r => (congrArg f r).le.trans fq.le)
      fun r => (H.mono _ g _ Q r).le.trans fq.le
  have R (z) (g : z ∈ F) (h : p ≤ z) (v : z ≤ t) : Reach q (f z) := by
    have K : Reach (f q) (f z) := H.keep _ _ _ (T.high.lower (T.next.le.trans h) v)
      (fun _ _ => ⟨Q,g⟩)
    rwa [fq] at K
  by_cases B : ∃ i < n, y i = p
  · obtain ⟨i,j,h⟩ := B
    have X := (T.proper hreg e j).mpr h
    have K := I i j (by simp [X,U]) (by simpa [X] using fp) (by simp [X,h])
      (fun k l => low _ (m _ (l.le.trans j.le)).2
        (T.next.le_of_lt ((e.shape.right _ _ l j.le).trans_eq h)))
    exact K.congr (fun _ u => update_at_unique e.shape.left j.le X u)
      (fun _ u => update_at_unique e.shape.right j.le h u)
  have Y (i) (j : i < n) : y i ≠ p := fun d => B ⟨i,j,d⟩
  have X (i) (j : i < n) : x i ≠ p := fun h => Y i j ((T.proper hreg e j).mp h)
  by_cases y' : y n = p
  · have K (i) (j : i < n) : (f ∘ y) i < p :=
      (low _ (m i j.le).2 (T.next.le_of_lt
        ((e.shape.right _ _ j le_rfl).trans_eq y'))).trans_lt T.next.lt
    by_cases x' : x n = p
    · have V := R _ (m _ le_rfl).2 y'.ge (y'.le.trans T.end_le)
      have J : At n (f ∘ x) (f ∘ y) p p := shorten_equal T.next W V (by simp [x',U]) K (by
        intro i j u
        rcases (W.shape.le _ j.le).eq_or_lt with l|l
        · exact l.trans u
        have N := descend hreg W (JointPinsCoreHardWalls.reach_refl _) j
          (W.shape.right _ _ j le_rfl) l
        rw [u] at N
        exact (T.rigid _ _ N).elim)
      exact E.congr J (fun _ u => update_at_unique e.shape.left le_rfl x' u)
        (fun _ u => update_at_unique e.shape.right le_rfl y' u)
    have a' := T.next.le_of_lt (((e.shape.le _ le_rfl).trans_eq y').lt_of_ne x')
    have D := E_lower_roof W ((low _ (m _ le_rfl).1 a').trans T.next.le)
      (by simp [y',U]) K
    refine D.congr ?_ (fun _ u => update_at_unique e.shape.right le_rfl y' u)
    intro i j
    rcases j.eq_or_lt with rfl|j
    · simp [x']
    simp [X i j]
  by_cases x' : x n = p
  · have a' := (x'.ge.trans (e.shape.le _ le_rfl)).lt_of_ne (Ne.symm y')
    have L := T.lower hreg e x' a'
    have v : y n ≤ t := le_of_not_gt fun d =>
      (x'.le.trans T.end_le).not_gt (Level.above T.lvl e le_rfl d)
    have V := R _ (m _ le_rfl).2 a'.le v
    have pos : 0 < n := by
      by_contra! h
      obtain rfl := Nat.eq_zero_of_le_zero h
      have E' : Reach p (y 0) := e.congr
        (fun i j => by interval_cases i; exact x') (fun i j => by interval_cases i; rfl)
      exact JointPinsQFreeResetReduction.not_reach_of_covBy_lt T.next a' E'
    have l (i) (j : i < n) : (f ∘ y) i < q :=
      (H.mono _ (m _ j.le).2 _ Q (L _ j)).trans_eq fq
    have u : p ≤ (f ∘ x) n := by simpa [x'] using U
    have D := shorten_terminal W pos V (T.next.le.trans u) l T.next.le
      (u.trans (W.shape.le _ le_rfl)) le_rfl
    refine E.congr D (fun _ b => update_at_unique e.shape.left le_rfl x' b) ?_
    intro i j
    rcases j.eq_or_lt with rfl|j
    · simp [y']
    simp [j.ne,Y i j]
  refine W.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp [x']
  · simp [X i j]
  · simp [y']
  simp [Y i j]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.keep
