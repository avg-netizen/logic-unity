import LogicUnity.CrossRepo.JointPinsClosureMovingHold

/-!
# Minimizing the output of a marked movement

A shifted response would transport an earlier descent to a
strictly smaller marked movement. This forces the response to
fix the old start even when the output has intermediate reaches.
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


variable {P : Ω → Ω → Prop} {z' w δ' : Ω}

def MarkedMove (d w t δ : Ω) :=
  ∃ n x y i, E n x y ∧ y n < δ ∧ i < n ∧ x i = w ∧
    x i < y i ∧ y i ≤ t ∧ Marked (Response n x y E E) (y n) d d

def BeforeMarked (d a w t δ : Ω) :=
  ∀ z, a ≤ z → z < w → ¬MarkedMove d z t δ

theorem BeforeMarked.hold (J : BeforeMarked d a w t δ)
    (e : E n x y) (v : y n < δ) (j : i < n)
    (g : a ≤ x i) (k : x i < w) (l : y i ≤ t)
    (W : Marked (Response n x y E E) (y n) d d) : x i = y i :=
  (e.shape.le _ j.le).eq_or_lt.resolve_right fun h =>
    J _ g k ⟨_,_,_,_,e,v,j,rfl,h,l,W⟩

theorem ProperBand.first_shift (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (V : BeforeMarked d a w t δ')
    (N : Motion (o) r z' b) (g : a < z') (l : b ≤ c) (u : r < δ')
    (k : z' < w) (T : Reach z' b) : False := by
  have y := M.1.trans g
  have H := row_system hreg N.2 (i := 1) (by decide) M.lo
    ((U.limit.reach hreg U.lt.le).2.lower y.le ((N.1.le.trans l).trans B.high))
  have R := (H.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_right
    (fun m => B.motion_clear hreg U K M ⟨_,m.2⟩ l g N.1 T)
  exact V _ g.le k ⟨_,_,_,1,N.2,u,by decide,rfl,N.1,l.trans B.high,R⟩

theorem ProperBand.first_fixed (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (N : Motion (o) r d b) (h : a < b)
    (V : BeforeMarked d a w t δ')
    (e : E n x y) (v : y n < δ) (v' : x n ≤ δ' ∨ r ≤ y i ∧ x i < δ') (u : r < y n)
    (j : i < n) (l : b ≤ x i) (k : x i ≤ c) (m : x i ≤ w)
    (W : Marked (Response n x y E E) (y n) d d) : FixThrough d n x y := by
  classical
  have y' := l.trans (e.shape.le _ j.le)
  have x' := N.1.trans_le l
  have Y := N.1.trans_le y'
  have z := e.shape.right _ _ j le_rfl
  have H := U.base.proper _ _ _ e v _ j (U.limit.1.trans x').le (k.trans B.high)
  intro F low
  let G := insert (o) (insert d (insert a (insert b (insert r (insert (y i) F)))))
  have O : o ∈ G := by simp [G]
  have D : d ∈ G := by simp [G]
  have A : a ∈ G := by simp [G]
  have B' : b ∈ G := by simp [G]
  have S' : r ∈ G := by simp [G]
  have P' : y i ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G,m]
  obtain ⟨f,Q,R,fd⟩ := U.local_respond e v j Y.le H W G (by
    intro w m
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|m
    exacts [M.lo.trans (Y.trans z),Y.trans z,h.trans (y'.trans_lt z),
      y'.trans_lt z,u,z,low _ m])
  have E' := Q.pin _ j.le P'
  have J : Reach (f d) (f (y i)) := R.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower Y.le H) (fun _ _ => ⟨D,P'⟩)
  rw [E'] at J
  have fb : f b ≤ f (y i) := y'.eq_or_lt.elim (fun w => (congrArg f w).le)
    (fun w => (R.mono _ B' _ P' w).le)
  have L := B.post_guard hreg U K M N h l k R O D A B' S' fd
    ((fb.trans_eq E').trans k) J
  have Z : f d = d := by
    refine (L.resolve_right ?_).1
    intro X
    have D' := N.map R O D B' S'
    rw [R.fix _ O M.lo] at D'
    have L' : f r < δ' := by
      rcases v' with l|⟨w,s⟩
      · exact (R.bound _ S').trans_le l
      have h : f r ≤ f (y i) := w.eq_or_lt.elim (fun e => (congrArg f e).le)
        (fun e => (R.mono _ S' _ P' e).le)
      exact (h.trans_eq E').trans_lt s
    exact B.first_shift hreg U K M V D' (h.trans X.1) ((fb.trans_eq E').trans k)
      L'
      (((R.mono _ D _ P' Y).trans_eq E').trans_le m) (J.lower D'.1.le (fb.trans_eq E'))
  have S' := R.restrict I
  refine ⟨f,⟨S'.mono,fun _ m => Q.fix _ (I m),fun _ j m => Q.pin _ j (I m),
    S'.bound,S'.keep⟩,?_⟩
  intro z m g
  rcases g.eq_or_lt with rfl|g
  exacts [Z,S'.fix _ m g]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.first_shift
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.first_fixed
