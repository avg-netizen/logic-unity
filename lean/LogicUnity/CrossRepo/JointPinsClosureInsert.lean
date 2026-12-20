import LogicUnity.CrossRepo.JointPinsClosureReset

/-!
# Lowering a fixed pin to a successor along a reach with finite predecessor sets

With a finite lower test at q and finitely many reach predecessors above q,
a response fixing r can be required to fix q. This allows a well-founded
induction to replace an interior r by the successor of q.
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


variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

def FewFrom (q d : Ω) : Prop :=
  ∀ r, q < r → r < d → Reach q r ∧ (Between q r).Finite

omit [WellFoundedLT Ω] in
theorem update_order (w : q ⋖ p) (M : OrderOn F f) (Q : q ∈ F) (P : p ∈ F)
    (fq : f q = q) : OrderOn F (Function.update f p p) := by
  have fp := fq.ge.trans_lt (M _ Q _ P w.lt)
  have g := le_of_not_gt (w.2 fp)
  intro x i y j l
  by_cases h : x = p
  · subst x
    rw [Function.update_self,Function.update_of_ne l.ne']
    exact g.trans_lt (M _ P _ j l)
  rw [Function.update_of_ne h]
  by_cases k : y = p
  · subst y
    rw [Function.update_self]
    rcases (w.le_of_lt l).eq_or_lt with rfl|t
    · exact fq.trans_lt w.lt
    exact (M _ i _ Q t).trans (fq.trans_lt w.lt)
  rw [Function.update_of_ne k]
  exact M _ i _ j l

omit [WellFoundedLT Ω] in
theorem update_inc (inc : ∀ u v, u < v → v ≤ n → x u < x v)
    (h : p ≤ x i) (w : ∀ j < i, x j < p) :
    ∀ u v, u < v → v ≤ n → Function.update x i p u < Function.update x i p v := by
  intro u v j l
  by_cases d : v = i
  · subst v
    rw [Function.update_self,Function.update_of_ne j.ne]
    exact w _ j
  rw [Function.update_of_ne d]
  by_cases e : u = i
  · subst u
    rw [Function.update_self]
    exact h.trans_lt (inc _ _ j l)
  rw [Function.update_of_ne e]
  exact inc _ _ j l

theorem StartReach.insertBefore (T : StartReach (o) q p t) (L : FewFrom q d)
    (e : E n x y) : InsertAt q p d n x y := by
  classical
  suffices main : ∀ a, ∀ n (x y : ℕ → Ω), E n x y → y n = a → InsertAt q p d n x y
      from main _ _ _ _ e rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro n x y e g i j pr rd eq w
    subst a
    have yp (k) (h : k < i) := (w _ h).trans_lt T.next.lt
    have xp (k) (h : k < i) := (e.shape.le _ (h.le.trans j.le)).trans_lt (yp _ h)
    refine unfold_E.mpr ⟨⟨update_inc e.shape.left pr xp,
      update_inc e.shape.right (pr.trans_eq eq) yp,?_⟩,?_⟩
    · intro k u
      by_cases h : k = i
      · simp [h]
      rw [Function.update_of_ne h,Function.update_of_ne h]
      exact e.shape.le _ u
    intro F low
    rw [Function.update_of_ne j.ne'] at low
    have yb := e.shape.right _ _ j le_rfl
    have py := pr.trans_eq eq
    have qy := T.next.lt.trans_le py
    obtain ⟨U,D⟩ := L _ qy (eq.ge.trans_lt rd)
    obtain ⟨N,J⟩ := T.guarded
    let A := insert q (insert p (insert (y i) (F ∪ N ∪ D.toFinset)))
    have B : F ⊆ A := fun _ m => by simp [A,m]
    have Q : q ∈ A := by simp [A]
    have P : p ∈ A := by simp [A]
    have R : y i ∈ A := by simp [A]
    have X : N ⊆ A := fun _ m => by simp [A,m]
    have Y : D.toFinset ⊆ A := fun _ m => by simp [A,m]
    obtain ⟨f,H⟩ := e.respond A (by
      intro z m
      simp only [A,Finset.mem_insert,Finset.mem_union] at m
      rcases m with rfl|rfl|rfl|(m|m)|m
      · exact qy.trans yb
      · exact py.trans_lt yb
      · exact yb
      · exact low _ m
      · exact (J.1 _ m).trans_lt (qy.trans yb)
      exact (D.mem_toFinset.mp m).2.1.trans yb)
    have V : PosCopy (x n) (x 0) A f := ⟨H.mono,H.fix,H.bound,H.keep⟩
    have fr := (H.pin _ j.le R).trans eq
    have fq : f q = q := le_antisymm (between_ceiling D U qy V Y Q R fr)
      (J.floor e H X Q R U (qy.le.trans_eq fr.symm))
    have fp : f p < d := by
      rcases py.eq_or_lt with m|m
      · exact (congrArg f m).trans_lt (fr.trans_lt (eq.ge.trans_lt rd))
      exact (H.mono _ P _ R m).trans (fr.trans_lt (eq.ge.trans_lt rd))
    have mo := update_order T.next V.mono Q P fq
    refine ⟨Function.update f p p,fun _ m _ k => mo _ (B m) _ (B k),?_,?_,?_,?_⟩
    · intro z m h
      by_cases Z : z = p
      · simp [Z]
      rw [Function.update_of_ne Z]
      exact H.fix z (B m) (h.trans_le (by
        by_cases z : 0 = i
        · subst i; simpa using pr
        rw [Function.update_of_ne z]))
    · intro k u m
      by_cases z : k = i
      · subst k; simp
      rw [Function.update_of_ne z] at m ⊢
      have h : y k ≠ p := by
        rcases lt_or_gt_of_ne z with l|l
        · exact (yp _ l).ne
        exact (py.trans_lt (e.shape.right _ _ l u)).ne'
      rw [Function.update_of_ne h,Function.update_of_ne z]
      exact H.pin _ u (B m)
    · intro z m
      rw [Function.update_of_ne j.ne']
      by_cases z' : z = p
      · subst z; simpa using pr.trans_lt (e.shape.left _ _ j le_rfl)
      rw [Function.update_of_ne z']
      exact H.bound _ (B m)
    intro m X Y W g
    have mem : On A m X Y := fun _ k => ⟨B (g _ k).1,B (g _ k).2⟩
    refine T.keep hreg W mem V Q P fq fp ?_
    exact ih _ ((H.bound _ (mem _ le_rfl).2).trans_le (e.shape.le _ le_rfl)) m _ _
      (H.keep _ _ _ W mem) rfl

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.insertBefore
