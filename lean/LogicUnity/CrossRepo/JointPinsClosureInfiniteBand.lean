import LogicUnity.CrossRepo.JointPinsClosureFiniteBound

/-!
# The new reach maximum is beyond every finite successor

A finite maximum would give a proper cut at that point or, if that
point moves, at its successor. Marking d also marks the new start
whenever the proper input is within the new reach.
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
variable {r δ : Ω} {i : ℕ}

theorem ProperBand.new_mark (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (e : E n x y)
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c)
    (W : Marked (Response n x y E E) (y n) d d) :
    Marked (Response n x y E E) (y n) a a := by
  classical
  obtain ⟨A,V,K⟩ := W
  have z := g.trans (e.shape.le _ j.le)
  have r := e.shape.right _ _ j le_rfl
  have t' := z.trans_lt r
  refine ⟨insert d (insert a (insert (y i) A)),?_,?_⟩
  · intro u m
    simp only [Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|m
    exacts [B.first.lt.trans t',t',r,V _ m]
  intro F f H I
  have D : d ∈ F := I (by simp)
  have X : a ∈ F := I (by simp)
  have Y : y i ∈ F := I (by simp)
  have h := (K _ _ H (fun _ m => I (by simp [m]))).trans_lt
    (H.mono _ D _ X B.first.lt)
  have R : Reach (f a) (f (y i)) := H.keep _ _ _
    (Reach.lower B.top.1 z l) (fun _ _ => ⟨X,Y⟩)
  rw [H.pin _ j.le Y] at R
  exact le_of_not_gt fun u =>
    (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg B.first U).zero _ h u
      (R.lower u.le g)

theorem ProperBand.finite_touch (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (e : E n x y) (v : y n < δ)
    (j : i < n) (g : a ≤ x i) (l : x i ≤ c) (A : FiniteLayer a (x i))
    (W : Marked (Response n x y E E) (y n) d d) :
    x i = y i ∧ FixThrough d n x y := by
  have J := B.first.fixed_finite hreg U e v j A (l.trans B.high) W
  have Y := J.pin_level e j B.level l
  exact ⟨marked_finite e (B.new_mark hreg U e j g Y W) j.le A,J⟩

theorem ProperBand.infinite (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) : ¬FiniteLayer a c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro A
  have g := B.step.lt.trans_le B.low
  have J (n) (x y : ℕ → Ω) (e : E n x y) (k : c < y n) (v : y n < δ)
      (i) (j : i < n) (X : d ≤ x i) (l : x i ≤ c)
      (W : Marked (Response n x y E E) (y n) d d) :
      x i = y i ∧ FixThrough d n x y := by
    rcases lt_or_ge (x i) a with l'|l'
    · exact B.first.hold hreg e (g.trans k).le v j X l' W
    exact B.finite_touch hreg U e v j l' l (A.lower l' l) W
  by_cases N : AnyMotion (o) d c
  case neg =>
    exact g.asymm (B.first.upper _ ⟨B.first.lt.trans g,B.high,B.level,N,J⟩)
  obtain ⟨u,M⟩ := N
  obtain ⟨r,w⟩ := exists_covBy_of_noMaxOrder c
  have h := B.high.lt_of_ne fun z => U.no_top hreg (z ▸ M)
  have K := le_of_not_gt (w.2 h)
  have H : ¬AnyMotion (o) d r := by
    rintro ⟨_,T⟩
    exact M.1.ne (U.quiet_at hreg T K _ _ _ (M.trim w).2 rfl 1 (by decide) U.limit.1.le)
  apply (g.trans w.lt).asymm
  refine B.first.upper r ⟨B.first.lt.trans (g.trans w.lt),K,B.level.next w,H,?_⟩
  intro n x y e k v i j X l W
  rcases l.eq_or_lt with z|z
  · have T := B.first.fixed_finite hreg U e v j (z.symm ▸ A.next w) (l.trans K) W
    exact ⟨le_antisymm (e.shape.le _ j.le) ((T.pin_level e j (B.level.next w) l).trans_eq z.symm),T⟩
  exact J _ _ _ e (w.lt.trans k) v _ j X (w.le_of_lt z) W

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.new_mark
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.infinite
