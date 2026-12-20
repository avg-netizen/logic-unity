import LogicUnity.CrossRepo.JointPinsClosureTestedEndBand

/-!
# Fixing every proper output through the tested endpoint

The guard excludes every increase of the old start. Its prefix
level at the band maximum puts the input in the same band, where
the test at the output now applies.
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


theorem TestedEndBand.high (D : TestedEndBand hreg q d a p c t δ b r) : r ≤ t :=
  le_of_not_gt (D.step.2 ((D.low.trans D.band.high).lt_of_ne fun z =>
    D.stuck.no_top hreg (z ▸ D.motion)))

theorem TestedEndBand.hold (D : TestedEndBand hreg q d a p c t δ b r)
    (e : E n x y) (k : r < y n) (v : y n < δ) (j : i < n)
    (g : d ≤ x i) (l : x i ≤ r)
    (M : Marked (Response n x y E E) (y n) d d) :
    x i = y i ∧ FixThrough d n x y := by
  classical
  have B := D.band
  have U := D.stuck
  have Z := (D.le hreg).trans_lt k
  rcases lt_or_ge (x i) a with L|L
  · exact B.first.hold hreg e Z.le v j g L M
  have Y := g.trans (e.shape.le _ j.le)
  have H := U.base.proper _ _ _ e v _ j (U.limit.1.le.trans g) (l.trans (D.high hreg))
  have W : FixThrough d n x y := by
    intro F low
    obtain ⟨A,V,T⟩ := D.guard hreg
    let G := insert d (insert a (insert (y i) (A ∪ F)))
    have D' : d ∈ G := by simp [G]
    have X : a ∈ G := by simp [G]
    have P : y i ∈ G := by simp [G]
    have I : F ⊆ G := fun _ m => by simp [G,m]
    obtain ⟨f,Q,R,fd⟩ := U.local_respond e v j Y H M G (by
      intro z m
      simp only [G,Finset.mem_insert,Finset.mem_union] at m
      rcases m with rfl|rfl|rfl|m|m
      exacts [D.first.1.trans Z,Z,e.shape.right _ _ j le_rfl,(V _ m).trans_lt k,low _ m])
    have fx := Q.pin _ j.le P
    have h := L.trans (e.shape.le _ j.le)
    have fa : f a ≤ c := by
      rcases h.eq_or_lt with z|z
      · exact ((congrArg f z).trans fx).le.trans
          (((e.shape.le _ j.le).trans_eq z.symm).trans (D.start.le.trans D.low))
      exact (D.step.le_of_lt (((R.mono _ X _ P z).trans_eq fx).trans_le l)).trans D.low
    have J : Reach (f d) (f (y i)) := R.keep _ _ _
      ((U.limit.reach hreg U.lt.le).2.lower Y H) (fun _ _ => ⟨D',P⟩)
    rw [fx] at J
    have W := fd.eq_or_lt.resolve_right (by
      intro s
      have w := le_of_not_gt fun z =>
        (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg B.first U).zero
          _ s z (J.lower z.le L)
      exact ((T _ (fun _ m => by simp [G,m]) _ _ R (.inl fa)).2 w).not_ge
        ((show f d ≤ x i from J.shape.le 0 le_rfl).trans l))
    have S' := R.restrict I
    refine ⟨f,⟨S'.mono,fun _ m => Q.fix _ (I m),fun _ j m => Q.pin _ j (I m),
      S'.bound,S'.keep⟩,?_⟩
    intro z m u
    rcases u.eq_or_lt with rfl|u
    exacts [W.symm,S'.fix _ m u]
  refine ⟨?_,W⟩
  rcases le_or_gt (x i) c with z|z
  · have y' := W.pin_level e j B.level z
    exact (D.tests _ L l).pin e k j.le (B.new_mark hreg U e j L y' M)
  have u := le_antisymm l (le_of_not_gt (D.step.2 (D.low.trans_lt z)))
  have R := le_antisymm D.low (D.step.le_of_lt (z.trans_le l))
  have X := B.level.next (show c ⋖ r from R ▸ D.step)
  exact le_antisymm (e.shape.le _ j.le) ((W.pin_level e j X l).trans_eq u.symm)

theorem TestedEndBand.below (D : TestedEndBand hreg q d a p c t δ b r) : r < c := by
  by_contra! h
  have s := D.start.trans D.step.lt
  have N : ¬AnyMotion (o) d r := by
    rintro ⟨_,T⟩
    exact D.motion.1.ne (D.stuck.quiet_at hreg T (D.high hreg) _ _ _ D.motion.2 rfl 1
      (by decide) D.stuck.limit.1.le)
  have L : PrefixLevel d r := by
    rcases h.eq_or_lt with z|z
    · exact z.symm ▸ D.band.level
    have R := le_antisymm D.low (D.step.le_of_lt z)
    exact D.band.level.next (R ▸ D.step)
  exact s.asymm (D.band.first.upper _ ⟨D.first.1.trans s,D.high hreg,L,N,
    fun _ _ _ e k v _ j => D.hold hreg e k v j⟩)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TestedEndBand.hold
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TestedEndBand.below
