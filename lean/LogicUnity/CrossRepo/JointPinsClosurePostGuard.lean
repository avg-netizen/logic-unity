import LogicUnity.CrossRepo.JointPinsClosurePastLimit

/-!
# A guard at any earlier moving input

For a row carrying an output at or above the input, any marked
response either fixes the old start or moves it past that input.
The separation argument here requires no tests on the interval.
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


variable {P : Ω → Ω → Prop} {u s' : Ω}

theorem ProperBand.post_guard (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (N : Motion (o) r d b)
    (h : a < b) (l : b ≤ u) (v : u ≤ c)
    (H : PosCopy s' d F f) (O : o ∈ F) (D : d ∈ F) (A : a ∈ F)
    (Y : b ∈ F) (Z : r ∈ F) (s : d ≤ f d) (k : f b ≤ c)
    (R : Reach (f d) u) :
    (f d = d ∧ f a ≤ a) ∨ (b < f d ∧ ¬AnyMotion (o) d (f d)) := by
  classical
  have G := B.motion_guard hreg U K M N (l.trans v) h H O D A Y Z k
  rcases s.eq_or_lt with s|s
  · exact .inl ⟨s.symm,G.1 s.symm⟩
  have y := le_of_not_gt fun x =>
    (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg B.first U).zero
      _ s x (R.lower x.le (h.le.trans l))
  have w := y.lt_of_ne (Ne.symm G.2.1)
  have Q : ¬AnyMotion (o) d (f d) := by
    intro V
    have W := N.map H O D Y Z
    rw [H.fix _ O M.lo] at W
    have T : Reach (f a) (f b) := H.keep _ _ _
      (Reach.lower B.top.1 h.le (l.trans v)) (fun _ _ => ⟨A,Y⟩)
    exact B.motion_clear hreg U K M (moves_chain hreg V ⟨_,W⟩) k
      (w.trans (H.mono _ D _ A M.1)) (H.mono _ A _ Y h) T
  exact .inr ⟨(le_of_not_gt (fun z =>
    B.motion_clear hreg U K M ⟨_,N⟩ (l.trans v) w z (R.lower z.le l))).lt_of_ne
      (fun e => Q ⟨_,e ▸ N⟩),Q⟩

theorem ProperBand.post_fixed (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (N : Motion (o) r d b) (h : a < b)
    (e : E n x y) (v : y n < δ) (u : r < y n)
    (j : i < n) (l : b ≤ x i) (k : x i ≤ c)
    (W : Marked (Response n x y E E) (y n) d d)
    (clear : ∀ z, b < z → z < x i → ¬Reach z (x i)) : FixThrough d n x y := by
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
  have T : r ∈ G := by simp [G]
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
  have L := B.post_guard hreg U K M N h l k R O D A B' T fd
    ((fb.trans_eq E').trans k) J
  have Z := (L.resolve_right (fun s =>
    clear _ s.1 ((R.mono _ D _ P' Y).trans_eq E') J)).1
  have S' := R.restrict I
  refine ⟨f,⟨S'.mono,fun _ m => Q.fix _ (I m),fun _ j m => Q.pin _ j (I m),
    S'.bound,S'.keep⟩,?_⟩
  intro z m g
  rcases g.eq_or_lt with rfl|g
  exacts [Z,S'.fix _ m g]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.post_guard
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.post_fixed
