import LogicUnity.CrossRepo.JointPinsClosureSingleLevel

/-!
# A lower test with a sharp support bound

The first high output r is below t. Fixing the single parameter q,
no test through t forces r to stay up, but one through the successor
of t does. If r itself stays fixed, this test forces both final points
to stay fixed.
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


variable {r v δ : Ω}

theorem HighPair.no_test (H : HighPair q t b r v) : ¬LowerTest q r t := by
  classical
  rintro ⟨A,L,T⟩
  let F := insert r (insert v A)
  have X : r ∈ F := by simp [F]
  have Y : v ∈ F := by simp [F]
  obtain ⟨f,G,fq,fy,_⟩ := high_response H.motion H.test H.age H.low H.step.lt (F:=F) (by
    intro z m
    simp only [F,Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [H.motion.1.trans H.motion.hi,H.motion.hi,(L _ m).trans_lt H.step.lt])
  exact (T _ (fun _ m => by simp [F,m]) _ _ _ G fq).not_gt
    ((G.mono _ X _ Y H.motion.1).trans_eq fy)

theorem FirstHigh.test_support (H : FirstHigh q t b r v) (L : LowerTest q t t) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ b) ∧
      ∀ F, A ⊆ F → ∀ a d f, PosCopy a d F f → f q = q →
        r ≤ f r ∧ (f r ≤ r → f t = t ∧ f b = b) := by
  classical
  obtain ⟨B,l,J⟩ := L
  let A := insert q (insert r (insert v (insert t (insert b B))))
  refine ⟨A,?_,?_⟩
  · intro z m
    simp only [A,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|m
    exacts [H.motion.lo.le.trans (H.motion.1.trans H.motion.hi).le,
      (H.motion.1.trans H.motion.hi).le,H.motion.hi.le,H.step.le,le_rfl,
      (l _ m).trans H.step.le]
  intro F I a d f P Z
  have Q : q ∈ F := I (by simp [A])
  have X : r ∈ F := I (by simp [A])
  have Y : v ∈ F := I (by simp [A])
  have T : t ∈ F := I (by simp [A])
  have B' : b ∈ F := I (by simp [A])
  rcases lt_or_ge r (f r) with k|k
  · exact ⟨k.le,fun h => (k.not_ge h).elim⟩
  have U := H.left_age.map P Q X T
  rw [Z] at U
  have R := J _ (fun _ m => I (by simp [A,m])) _ _ _ P Z
  have V := le_antisymm (H.test.blocks U (k.trans (H.motion.1.trans H.low).le)) R
  obtain ⟨fr,fb⟩ := H.ceiling P Q X Y T B' Z V k
  exact ⟨fr.ge,fun _ => ⟨V,fb⟩⟩

theorem FirstHigh.exact_test (H : FirstHigh q t b r v) (L : LowerTest q t t) :
    ¬LowerTest q r t ∧ LowerTest q r b := by
  obtain ⟨A,l,K⟩ := H.test_support L
  exact ⟨H.no_test,A,l,fun _ m _ _ _ P Z => (K _ m _ _ _ P Z).1⟩

include hreg in
theorem RestartObstruction.delayed (U : RestartObstruction q d t δ) (w : t ⋖ b) :
    ∃ r v, FirstHigh q t b r v ∧ d < r ∧ ¬LowerTest q r t ∧ LowerTest q r b := by
  obtain ⟨x,y,H⟩ := U.minimal.high_pair hreg U.mixed w
  obtain ⟨r,v,P⟩ := H.minimize
  have V := U.room le_rfl w
  have G := U.base.single hreg P.test U.base.lt w V
  have D : d < r := by
    by_contra! k
    have Z := U.quiet hreg P.motion.2 (U.lt.trans w.lt).le V (i:=1) (by decide)
      P.motion.lo.le
    rcases k.eq_or_lt with e|e
    · have J := U.limit.rigid hreg U.lt U.base.bound
      have R : Reach d r := by rw [e]; exact JointPinsCoreHardWalls.reach_refl _
      exact ((finite_motion hreg P.motion.2 (i:=1) (by decide) P.motion.1 J R
        (JointPinsFiniteGapRigidity.iterSucc_zero.mpr e.symm)).1.2 P.low w.lt).elim
    exact P.motion.1.ne (Z e)
  exact ⟨r,v,P,D,P.exact_test G⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstHigh.exact_test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RestartObstruction.delayed
