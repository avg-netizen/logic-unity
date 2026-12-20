import LogicUnity.CrossRepo.JointPinsClosureLimitLiftable

/-!
# Earlier motions reflected into a prior passage

An input above the start lowers that start into the interval of
a prior passage. All earlier motions in the finite support then
have their roofs mapped at most to the threshold of this passage.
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


variable {u w : Ω} {P : Ω → Ω → Prop}

theorem Passage.motion_bound (V : Passage b a r t δ)
    (M : Motion (o) u b w) (v : u < t) : u ≤ r :=
  le_of_not_gt fun g => V.le.not_gt (V.over M.2 g (v.trans V.restart.bound)
    (i := 1) (by decide) le_rfl M.1 (M.hi.trans v).le)

theorem ProperBand.reflect (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (N : Motion (o) u d r) (g : a < r) (k : r ≤ c)
    (F : Finset Ω) (L : ∀ z ∈ F, z ≤ r) :
    ∃ A R f, Passage (f d) A R t δ ∧ f d < A ∧ P A R ∧ R < d ∧
      A ≤ f a ∧ f p ≤ R ∧ Reach (f a) d ∧
      PosCopy u (o) F f ∧ f (o) = (o) ∧ f r = d ∧
      ∀ z s, Motion (o) s d z → s ≤ r → z ∈ F → s ∈ F → f s ≤ R := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p',w'⟩ := exists_covBy_of_noMaxOrder d
  have T := (U.limit.reach hreg U.lt.le).2
  have v := le_of_not_gt (B.step.2 g)
  let G := {o,d,a,p,r} ∪ F
  obtain ⟨f,H,fo,fr,l,j,W⟩ := motion_response_above hreg
    (U.limit.rigid hreg U.lt U.base.bound) w' (T.lower N.1.le (k.trans B.high))
    N U.limit.1 G (by
      intro z m
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl|rfl)|m
      exacts [N.lo.trans (N.1.trans N.hi),N.1.trans N.hi,g.trans N.hi,
        v.trans_lt N.hi,N.hi,(L _ m).trans_lt N.hi])
  have O : o ∈ G := by simp [G]
  have D : d ∈ G := by simp [G]
  have X : a ∈ G := by simp [G]
  have Y : p ∈ G := by simp [G]
  have Z : r ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G,m]
  have bound (s) (h : s ≤ r) (m : s ∈ G) : f s ≤ d :=
    h.eq_or_lt.elim (fun b => ((congrArg f b).trans fr).le)
      (fun b => ((H.mono _ m _ Z b).trans_eq fr).le)
  obtain ⟨A,R,w,V,Q,J,_,z⟩ := K _ l.le j (JointPinsCoreHardWalls.reach_trans W T)
  have pull (x s) (B' : Motion (o) s d x) (h : s ≤ r) (m : x ∈ G) (n : s ∈ G) :
      f s ≤ R := by
    have C' := B'.map H O D m n
    rw [fo] at C'
    exact V.motion_bound hreg C' ((bound _ h n).trans_lt U.lt)
  have s := pull _ _ M v X Y
  have A' : Reach (f a) (f r) :=
    H.keep _ _ _ (Reach.lower B.top.1 g.le k) (fun _ _ => ⟨X,Z⟩)
  rw [fr] at A'
  have h := H.mono _ D _ X M.1
  have Y' := H.mono _ X _ Y M.hi
  have w' := J.past.trans z
  have h' := V.le.lt_of_ne (fun b => by
    have C' := A'.param h
    rw [b] at C'
    exact w'.not_ge (V.restart.start.blocks C' (Y'.le.trans s)))
  exact ⟨A,R,f,V,h',Q.resolve_left h'.ne,w',
    le_of_not_gt fun m => V.gap _ h m (JointPinsCoreHardWalls.reach_trans A' T),
    s,A',H.restrict I,fo,fr,fun _ _ M g h l => pull _ _ M g (I h) (I l)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.reflect
