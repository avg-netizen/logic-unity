import LogicUnity.CrossRepo.JointPinsClosureShieldedSingle

/-!
# A displacement of the original start must reach the new input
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
variable {u' w' edge : Ω}
variable (D : ShieldedExit hreg q d a p c t δ b r u w v u' w' edge)
include D

theorem ShieldedExit.displaced (T : f d ≠ a)
    (fd : d ≤ f d) (R : Reach (f d) j) (z : u ≤ j) :
    f d = d ∨ u ≤ f d := by
  rcases fd.eq_or_lt with h|h
  · exact .inl h.symm
  have G := D.start hreg
  have a' := le_of_not_gt fun p' =>
    (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg D.band.first D.stuck).zero
      _ h p' (R.lower p'.le (G.le.trans z))
  have k := a'.lt_of_ne (Ne.symm T)
  exact .inr (le_of_not_gt fun t => D.no_age hreg t ((R.lower t.le z).param k))

theorem ShieldedExit.guarded (e : E n x y) (V : y n < δ)
    (h : w' < y n) (s : i < n) (g : d ≤ y i) (k : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (L : FiniteLayer v j) (F : Finset Ω) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ d ≤ f d ∧
      (f u ≤ j → f u ≤ c → f d ≠ a) := by
  classical
  obtain ⟨A,P,T⟩ := D.guard L
  obtain ⟨f,H,Q,m⟩ := D.stuck.local_respond e V s g k M (F ∪ A) (by
    intro z b
    exact (Finset.mem_union.mp b).elim (low _) fun i =>
      (P _ i).trans_lt h)
  have I : F ⊆ F ∪ A := Finset.subset_union_left
  have R := Q.restrict I
  exact ⟨f,⟨R.mono,fun _ i => H.fix _ (I i),fun _ p i => H.pin _ p (I i),R.bound,R.keep⟩,
    R,m,fun r l => (T _ Finset.subset_union_right _ _ Q (le_min r l)).2⟩

theorem ShieldedExit.low_touch (e : E n x y) (V : y n < δ)
    (h : u ≤ y n) (s : i < n) (g : d ≤ x i) (k : x i < u)
    (M : Marked (Response n x y E E) (y n) d d) :
    x i = y i ∧ FixThrough d n x y := by
  obtain ⟨_,l,_,z,T,_⟩ := D.shields _ k
  exact T.hold e (z.trans_le h) V s g l M

theorem ShieldedExit.first_block (e : E n x y) (V : y n < δ)
    (h : w' < y n) (s : i < n) (g : u ≤ x i) (k : x i ≤ w') (b : y i ≤ v)
    (M : Marked (Response n x y E E) (y n) d d) : FixThrough d n x y := by
  classical
  have Y := g.trans (e.shape.le _ s.le)
  have H := b.trans (D.upper hreg)
  have K := (D.wide hreg).trans_lt h
  rcases D.past _ _ g h with ⟨A',B',L⟩|⟨_,_,_,L⟩
  case inr => exact L e rfl V s rfl M
  intro F low
  let G := {o,d,a,p,u,w,y i} ∪ (A' ∪ F)
  have O : o ∈ G := by simp [G]
  have X : d ∈ G := by simp [G]
  have A : a ∈ G := by simp [G]
  have U : u ∈ G := by simp [G]
  have W : w ∈ G := by simp [G]
  have I : y i ∈ G := by simp [G]
  have J : F ⊆ G := fun _ i => by simp [G,i]
  have Z := D.step.lt.trans K
  obtain ⟨f,Q,P,fd,T⟩ := D.guarded hreg e V h s (D.motion.1.le.trans Y) H M (FiniteLayer.base _) G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [D.first.lo.trans (D.motion.1.trans Z),D.motion.1.trans Z,(D.start hreg).trans Z,
      (le_of_not_gt (D.band.step.2 (D.start hreg))).trans_lt Z,Z,K,e.shape.right _ _ s le_rfl,B' _ m,low _ m])
  have R : Reach (f d) (f (y i)) := P.keep _ _ _
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower (D.motion.1.le.trans Y) H)
      (fun _ _ => ⟨X,I⟩)
  have E := Q.pin _ s.le I
  rw [E] at R
  have b' := (Y.eq_or_lt.elim (fun t => (congrArg f t).le)
    (fun t => (P.mono _ U _ I t).le)).trans_eq E
  have m := b'.trans ((e.shape.le _ s.le).trans b)
  have T := (D.displaced hreg (T m (m.trans D.inside)) fd R g).resolve_right
    fun t => (b'.trans k).not_gt
      ((L (fun _ m => by simp [G,m]) P O X A (by simp [G]) U W m b' t R).trans_lt (P.mono _ X _ U D.motion.1))
  have C' := P.restrict J
  refine ⟨f,⟨C'.mono,fun _ m => Q.fix _ (J m),fun _ j m => Q.pin _ j (J m),
    C'.bound,C'.keep⟩,?_⟩
  intro z m l
  rcases l.eq_or_lt with rfl|l
  exacts [T,C'.fix _ m l]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.displaced
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.low_touch
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.first_block
