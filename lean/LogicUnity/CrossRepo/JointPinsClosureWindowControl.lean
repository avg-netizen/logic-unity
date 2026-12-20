import LogicUnity.CrossRepo.JointPinsClosureWindowPast

/-!
# At a limit within the interval, marked replies preserve both lower bounds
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
variable {u' w' : Ω}
variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

omit D in
def Avoids (d a p u w v j : Ω) :=
  ∀ ⦃s F f⦄, PosCopy s d F f → o ∈ F → d ∈ F → a ∈ F → p ∈ F → u ∈ F → w ∈ F →
    f u ≤ v → u ≤ f d → j ≤ f d

omit D in
/-- A finite support excluding displacement only for a specified output x. -/
def StopsAt (d a p u w x h : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z < h) ∧
    ∀ ⦃l F f⦄, A ⊆ F → PosCopy l d F f → o ∈ F → d ∈ F → a ∈ F → p ∈ F → u ∈ F → w ∈ F →
      f u ≤ x → u ≤ f d → Reach (f d) x → False

theorem ShieldedWindow.control_test (e : E n x y)
    (k : w < y n) (V : y n < δ) (z : y i ≤ v)
    (T : ∃ r, r < y n ∧ InputGuard d a u r (x i))
    (C' : StopsAt hreg d a p u w (x i) (y n))
    (s : i < n) (g : u ≤ x i) (M : Marked (Response n x y E E) (y n) d d)
    (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ f d = d ∧ u ≤ f u := by
  classical
  have y' := e.shape.right _ _ s le_rfl
  have X' := e.shape.le i s.le
  have m := g.trans X'
  obtain ⟨r,p',A,B,J⟩ := T
  obtain ⟨A',B',J'⟩ := C'
  let G := {o,d,a,p,u,w,y i} ∪ (A ∪ (A' ∪ F))
  have O : o ∈ G := by simp [G]
  have X : d ∈ G := by simp [G]
  have Y : a ∈ G := by simp [G]
  have U : u ∈ G := by simp [G]
  have W : w ∈ G := by simp [G]
  have I : y i ∈ G := by simp [G]
  have T : F ⊆ G := fun _ m => by simp [G,m]
  have Z := D.step.lt.trans k
  have yb := z.trans (D.upper hreg)
  have b' := D.motion.1.le.trans m
  obtain ⟨f,H,P,fd⟩ := D.stuck.local_respond e V s b' yb M G (by
    intro x b
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at b
    rcases b with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|b|b|b
    exacts [D.first.lo.trans (D.motion.1.trans Z),D.motion.1.trans Z,(D.start hreg).trans Z,
      (le_of_not_gt (D.band.step.2 (D.start hreg))).trans_lt Z,Z,k,y',(B _ b).trans_lt p',B' _ b,low _ b])
  have pin := H.pin _ s.le I
  have fu := (m.eq_or_lt.elim (fun e => (congrArg f e).le)
    (fun g => (P.mono _ U _ I g).le)).trans_eq pin
  have R : Reach (f d) (f (y i)) := P.keep _ _ _
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower b' yb) (fun _ _ => ⟨X,I⟩)
  have R' : Reach (f a) (f (y i)) := P.keep _ _ _
    (Reach.lower D.band.top.1 ((D.start hreg).le.trans m) (z.trans D.inside))
    (fun _ _ => ⟨Y,I⟩)
  have R'' : Reach (f u) (f (y i)) := P.keep _ _ _
    ((D.reach hreg).lower m z) (fun _ _ => ⟨U,I⟩)
  rw [pin] at R R' R''
  have E := (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg D.band.first D.stuck).zero
  have a' := D.start hreg
  have d' : f d = d := by
    refine le_antisymm (le_of_not_gt ?_) fd
    intro m'
    have h := le_of_not_gt fun t => E _ m' t (R.lower t.le (a'.le.trans g))
    have b := h.lt_of_ne (Ne.symm (J _ (fun _ m => by simp [G,m]) _ _ P fu).2)
    have t := le_of_not_gt fun q => D.no_age hreg q ((R.lower q.le g).param b)
    exact J' (fun _ m => by simp [G,m]) P O X Y (by simp [G]) U W fu t R
  have a'' := le_of_not_gt fun t => E _ (fd.trans_lt (P.mono _ X _ Y D.first.1)) t
    (R'.lower t.le (a'.le.trans g))
  have b := le_of_not_gt fun t => D.no_age hreg t
    ((R''.lower t.le g).param (a''.trans_lt (P.mono _ Y _ U a')))
  have Q := P.restrict T
  exact ⟨f,⟨Q.mono,fun _ i => H.fix _ (T i),fun _ p i => H.pin _ p (T i),Q.bound,Q.keep⟩,
    Q,d',b⟩

theorem ShieldedWindow.control_on (e : E n x y)
    (k : w < y n) (V : y n < δ) (z : y i ≤ v)
    (T : ∃ r, r < y n ∧ InputGuard d a u r (x i))
    (C' : Avoids hreg d a p u w v j) (xj : x i ≤ j)
    (s : i < n) (g : u ≤ x i) (M : Marked (Response n x y E E) (y n) d d)
    (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ f d = d ∧ u ≤ f u := by
  refine D.control_test hreg e k V z T ⟨∅,by simp,?_⟩ s g M low
  intro l G f _ P O X Y B U W fu t _
  exact (C' P O X Y B U W (fu.trans ((e.shape.le _ s.le).trans z)) t).not_gt
    ((P.mono _ X _ U D.motion.1).trans_le (fu.trans xj))

theorem ShieldedWindow.control_to (e : E n x y)
    (k : w < y n) (V : y n ≤ v) (L : ∀ z < y n, AnyMotion (o) d z → ∃ p, z < p ∧ p < y n)
    (C' : Avoids hreg d a p u w v j) (xj : x i ≤ j)
    (s : i < n) (g : u ≤ x i) (M : Marked (Response n x y E E) (y n) d d)
    (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ f d = d ∧ u ≤ f u := by
  have W := e.shape.right _ _ s le_rfl
  exact D.control_on hreg e k (V.trans_lt (D.bound hreg)) (W.le.trans V)
    (D.guarded_before hreg k V L ((e.shape.le _ s.le).trans_lt W)) C' xj s g M low

theorem ShieldedWindow.control_before (e : E n x y)
    (k : w < y n) (V : y n ≤ v) (L : ∀ z < y n, AnyMotion (o) d z → ∃ p, z < p ∧ p < y n)
    (C' : ∀ z, u < z → z < y n → ¬Step z → EndsNext z ∨ AnyMotion (o) d z)
    (s : i < n) (g : u ≤ x i) (M : Marked (Response n x y E E) (y n) d d)
    (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ f d = d ∧ u ≤ f u := by
  refine D.control_to hreg e k V L ?_
    ((e.shape.le _ s.le).trans (e.shape.right _ _ s le_rfl).le) s g M low
  intro s' F f P O X A _ U W m t
  obtain ⟨x',N⟩ := D.skips hreg P O X A U W m t
  exact le_of_not_gt fun h => (C' _ x' h (D.skip_step hreg P X U)).elim N
    (D.skip_mover hreg P O X A U W m t)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.control_test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.control_on
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.control_to
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.control_before
