import LogicUnity.CrossRepo.JointPinsClosureSiblingPins

/-!
# Tests for a pinned child and for the lower start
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

include hreg in
/-- The response need not fix the start. Its image reaches the
output, which is enough to keep the pinned input above itself. -/
theorem SiblingPins.mark (X : SiblingPins p) (T : DirectPin p v k) (h : p < v)
    (K : v ⋖ k) (e : E n x y) (s : i < n) (g : v ≤ x i)
    (R : Reach p (y i)) (W : k < y n) (M : Marked (Response n x y E E) (y n) p p) :
    Marked (Response n x y E E) (y n) v v := by
  classical
  obtain ⟨G,L,Y⟩ := M
  obtain ⟨A₀,A₁,A₂⟩ := X.last.stamp hreg T h K
  let F' := {p,v,y i} ∪ (G ∪ A₀)
  refine ⟨F',?_,?_⟩
  · intro a m
    simp only [F',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m|m
    exacts [h.trans (K.lt.trans W),K.lt.trans W,e.shape.right _ _ s le_rfl,L _ m,(A₁ _ m).trans_lt W]
  intro F f P I
  apply le_of_not_gt
  intro fv
  have A := X.parent T h
  have P' : PosCopy (x n) (x 0) F f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have p' : p ∈ F := I (by simp [F'])
  have v' : v ∈ F := I (by simp [F'])
  have i' : y i ∈ F := I (by simp [F'])
  have fp := Y _ _ P (fun _ m => I (by simp [F',m]))
  have fR : Reach (f p) (f (y i)) := P.keep _ _ _ R (fun _ _ => ⟨p',i'⟩)
  rw [P.pin _ s.le i'] at fR
  have H := P.mono _ p' _ v' h
  rcases fp.eq_or_lt with a|a
  · exact fv.not_ge (A₂ (fun _ m => I (by simp [F',m])) P' a.symm)
  exact A.gap _ a (H.trans fv) (fR.lower (H.trans fv).le g)

theorem EarlierSiblings.stop_active (N : EarlierSiblings (o) d j)
    (U : QuietObstruction q d t δ) (B : j ≤ t) (G : d ≤ p)
    (M : AnyMotion (o) d v) (g : p < v) (X : v < j) (W : j ≤ c)
    (Z : j < c ∨ ¬Step j) : ChainStop d p v c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  have b := le_of_not_gt (K.2 X)
  have l := b.eq_or_lt.elim (fun e => e.trans_lt (Z.resolve_right (fun r => r ⟨_,e ▸ K⟩)))
    (fun h => h.trans_le W)
  have z := G.trans_lt g
  have h := K.lt.trans l
  have T := QuietObstruction.direct hreg U (M.choose_spec.trim K) (b.trans B)
  have A (a) (q : p < a) (R : Reach a v) :=
    (ChainActive.before hreg (Or.inr M) R (G.trans q.le)).resolve_left (G.trans_lt q).ne'
  by_cases I : ∃ u, p < u ∧ u < v ∧ Reach u v
  · obtain ⟨u,s,r,Y⟩ := I
    refine ⟨{d,u,v,k},?_,?_⟩
    · intro a m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl
      exacts [z.trans h,r.trans h,h,l]
    intro F s' f J P R
    apply le_of_not_gt
    intro q
    have D : d ∈ F := J (by simp)
    have U' : u ∈ F := J (by simp)
    have V : v ∈ F := J (by simp)
    have E := N _ ((reach_le R).trans_lt X) (A _ q R)
    have X := E.parent (T.map P D V (J (by simp))) (P.mono _ D _ V z)
    exact X.gap _ (P.mono _ D _ U' (G.trans_lt s)) (P.mono _ U' _ V r)
      (P.keep _ _ _ Y (fun _ _ => ⟨U',V⟩))
  refine ⟨{d,v,k},?_,?_⟩
  · intro a m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    exacts [z.trans h,h,l]
  intro F s' f J P R
  apply le_of_not_gt
  intro q
  have D : d ∈ F := J (by simp)
  have V : v ∈ F := J (by simp)
  have Q := (T.map P D V (J (by simp))).cofinal (P.mono _ D _ V z)
  obtain ⟨u,s,r,Y⟩ := Q _ q
  exact I ⟨_,s,r.trans_le (reach_le R),reach_trans Y R⟩

structure SpineEscape (z d p w k : Ω) : Prop where
  step : w ⋖ k
  active : AnyMotion z d w
  site : w = p ∨ ReachParent p w ∧ DirectPin p w k

def SpineRow (z d p t δ : Ω) :=
  ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → y n < δ → i < n →
    p ≤ y i → y i ≤ t → Reach p (y i) → Marked (Response n x y E E) (y n) d d →
      (Marked (Response n x y E E) (y n) p p ∧ ∀ m ≤ n, x m ≤ p → x m = y m) ∨
      SpineEscape z d p (y i) (y n)

theorem RowGuard.spine_row (D : RowGuard d p t δ) (z : Ω) :
    SpineRow z d p t δ :=
  fun {_ _ _ _} e V s g v R M => Or.inl (D e V s g v R M)

theorem SpineRow.ordinary (D : SpineRow (o) d p t δ)
    (N : ¬AnyMotion (o) d p) (g : d < p) : RowGuard d p t δ := by
  intro n x y i e V s b v R M
  apply (D e V s b v R M).resolve_right
  intro X
  exact N ((ChainActive.before hreg (Or.inr X.active) R g.le).resolve_left g.ne')

#print axioms SiblingPins.mark
#print axioms EarlierSiblings.stop_active
#print axioms SpineRow.ordinary

end LogicUnity.CrossRepo.JointPinsClosure
