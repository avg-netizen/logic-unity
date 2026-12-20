import LogicUnity.CrossRepo.JointPinsClosureReflectLevel

/-!
# A marked response at a short-motion threshold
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


variable {P : Ω → Ω → Prop} {w : Ω}

theorem ProperBand.short_fixed (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (D' : ShortMotions a w) (l' : w ≤ t) (k' : ∀ z < w, z ≤ c)
    (width : ∀ z < x n, z ≤ w)
    (e : E n x y) (v : y n < δ) (u : r < y n)
    (j : i < n) (l : b ≤ x i) (k : x i ≤ c)
    (W : Marked (Response n x y E E) (y n) d d) : FixThrough d n x y := by
  classical
  have h := L.lt
  have y' := l.trans (e.shape.le _ j.le)
  have x' := N.1.trans_le l
  have Y := N.1.trans_le y'
  have z := e.shape.right _ _ j le_rfl
  have H := U.base.proper _ _ _ e v _ j (U.limit.1.trans x').le (k.trans B.high)
  intro F low
  have pb := (le_of_not_gt (B.step.2 h)).lt_of_ne (by
    intro h
    exact M.1.ne (U.quiet_at hreg N ((l.trans k).trans B.high)
      _ _ _ M.2 h 1 (by decide) U.limit.1.le))
  let G := insert (o) (insert d (insert a (insert p (insert b (insert r (insert (y i) F))))))
  have O : o ∈ G := by simp [G]
  have D : d ∈ G := by simp [G]
  have P0 : p ∈ G := by simp [G]
  have A : a ∈ G := by simp [G]
  have B' : b ∈ G := by simp [G]
  have T : r ∈ G := by simp [G]
  have P' : y i ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G,m]
  obtain ⟨f,Q,R,fd⟩ := U.local_respond e v j Y.le H W G (by
    intro w m
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|m
    exacts [M.lo.trans (Y.trans z),Y.trans z,h.trans (y'.trans_lt z),pb.trans (y'.trans_lt z),
      y'.trans_lt z,u,z,low _ m])
  have E' := Q.pin _ j.le P'
  have J : Reach (f d) (f (y i)) := R.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower Y.le H) (fun _ _ => ⟨D,P'⟩)
  rw [E'] at J
  have fb : f b ≤ f (y i) := y'.eq_or_lt.elim (fun w => (congrArg f w).le)
    (fun w => (R.mono _ B' _ P' w).le)
  have L' := B.post_guard hreg U K M N h l k R O D A B' T fd
    ((fb.trans_eq E').trans k) J
  have Z := (L'.resolve_right (by
    intro D
    have M' := M.map R O (by simp [G]) A P0
    rw [R.fix _ O M.lo] at M'
    have G' : Reach (f a) (f b) := R.keep _ _ _
      (Reach.lower B.top.1 h.le (l.trans k)) (fun _ _ => ⟨A,B'⟩)
    exact B.no_shift_inside hreg U K M L N D' l' k'
      ⟨_,_,_,_,h.trans D.1,M',J.lower M'.1.le
        ((R.mono _ A _ B' h).le.trans (fb.trans_eq E')),R.mono _ P0 _ B' pb,
        (R.mono _ B' _ T N.hi).trans_le (width _ (R.bound _ T)),G'⟩)).1
  have S' := R.restrict I
  refine ⟨f,⟨S'.mono,fun _ m => Q.fix _ (I m),fun _ j m => Q.pin _ j (I m),
    S'.bound,S'.keep⟩,?_⟩
  intro z m g
  rcases g.eq_or_lt with rfl|g
  exacts [Z,S'.fix _ m g]


end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.short_fixed
