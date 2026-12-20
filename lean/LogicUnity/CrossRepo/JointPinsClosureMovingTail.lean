import LogicUnity.CrossRepo.JointPinsClosureMovingGuard

/-!
# Persistence of the level and fixed pins along the finite tail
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

variable (D : MovingInterval hreg q d a p c t δ b r u w v)
include D

theorem MovingInterval.tail_level (L : FiniteLayer v j) : PrefixLevel a j := by
  obtain ⟨n,N⟩ := L
  induction n generalizing j with
  | zero =>
    obtain rfl := iterSucc_zero.mp N
    exact D.level
  | succ n ih =>
    obtain ⟨_,s,h⟩ := N
    exact (ih s).next h

theorem MovingInterval.tail_block (g : v < t) (L : FiniteLayer v j) : NoOver a j := by
  intro l x y M h k
  have X : v < x := lt_of_not_ge fun s => D.blocks hreg g _ _ _ M s (L.le.trans_lt k)
  exact M.1.not_ge ((D.tail_level hreg (L.lower X.le h)).blocks (age_motion M) le_rfl)

theorem MovingInterval.guard_hold {m' : Ω} (lower' : v ≤ s') (upper' : s' ≤ t)
    (wide : ∀ z < s', z ≤ c) (block : NoOver a s')
    (guard : ∃ W : Finset Ω, (∀ z ∈ W, z ≤ s') ∧
      ∀ F, W ⊆ F → ∀ s f, PosCopy s d F f → f a ≤ c ∨ f m' ≤ c →
        (f d = d → f a ≤ a) ∧ (a ≤ f d → s' < f d))
    (e : E n x y) (k : s' < y n) (bound : y n < δ) (j : i < n)
    (g : d ≤ x i) (l : x i ≤ s')
    (M : Marked (Response n x y E E) (y n) d d) :
    x i = y i ∧ FixThrough d n x y := by
  classical
  have B := D.band
  have U := D.stuck
  have Z := (((D.start hreg).le.trans (D.step.le.trans D.age.le)).trans lower').trans_lt k
  rcases lt_or_ge (x i) a with L|L
  · exact B.first.hold hreg e Z.le bound j g L M
  have Y := g.trans (e.shape.le _ j.le)
  have H := U.base.proper _ _ _ e bound _ j (U.limit.1.le.trans g) (l.trans upper')
  have W : FixThrough d n x y := by
    intro F low
    obtain ⟨A,V,T⟩ := guard
    let G := insert d (insert a (insert (y i) (A ∪ F)))
    have D' : d ∈ G := by simp [G]
    have X : a ∈ G := by simp [G]
    have P : y i ∈ G := by simp [G]
    have I : F ⊆ G := fun _ m => by simp [G,m]
    obtain ⟨f,Q,R,fd⟩ := U.local_respond e bound j Y H M G (by
      intro z m
      simp only [G,Finset.mem_insert,Finset.mem_union] at m
      rcases m with rfl|rfl|rfl|m|m
      exacts [D.first.1.trans Z,Z,e.shape.right _ _ j le_rfl,(V _ m).trans_lt k,low _ m])
    have fx := Q.pin _ j.le P
    have h := L.trans (e.shape.le _ j.le)
    have fa : f a ≤ c := by
      rcases h.eq_or_lt with z|z
      · exact ((congrArg f z).trans fx).le.trans
          (((e.shape.le _ j.le).trans_eq z.symm).trans ((D.start hreg).le.trans D.low))
      exact wide _ (((R.mono _ X _ P z).trans_eq fx).trans_le l)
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
    rcases lt_or_ge (x i) b with f|f
    · exact (B.finite_touch hreg U e bound j L z
        ((D.layer.all _ f).resolve_left L.not_gt) M).1
    have T := B.post_promote hreg U D.prior D.first D.next D.layer.lt
      e bound (((D.r_le hreg).trans (D.age.le.trans lower')).trans_lt k) j L (f.trans (e.shape.le _ j.le)) y' W
    exact (e.shape.le _ j.le).eq_or_lt.resolve_right fun m =>
      block _ _ _ (T.relative_motion e j (D.layer.lt.trans_le f) m) l k
  have R : c ⋖ s' := ⟨z.trans_le l,fun _ h g => h.not_ge (wide _ g)⟩
  have p := le_antisymm l (le_of_not_gt (R.2 z))
  exact le_antisymm (e.shape.le _ j.le) ((W.pin_level e j (B.level.next R) l).trans_eq p.symm)

theorem MovingInterval.tail_hold (C' : v ≤ c) (S' : FiniteLayer v s')
    (U'' : s' < t) (wide : ∀ z < s', z ≤ c)
    (e : E n x y) (k : s' < y n) (bound : y n < δ) (j : i < n)
    (g : d ≤ x i) (l : x i ≤ s')
    (M : Marked (Response n x y E E) (y n) d d) :
    x i = y i ∧ FixThrough d n x y :=
  D.guard_hold hreg S'.le U''.le wide (D.tail_block hreg (S'.le.trans_lt U'') S')
    (D.extend_guard hreg C' S' D.motion le_rfl D.low (D.age.le.trans S'.le)) e k bound j g l M

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.tail_level
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.tail_block
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.guard_hold
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.tail_hold
