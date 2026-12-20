import LogicUnity.CrossRepo.JointPinsClosureNet

/-!
# Extending a reach from a limit of relative levels

If a test through a reached point cannot guard the starting value,
the whole test can be copied strictly below that value. Passing
through the lower relative levels then gives one further reach.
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


variable {r : Ω}

theorem StartReach.net_next (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q c) (nz : o < q)
    (N : LevelNet q d c) (g : q < d) (v : d ≤ t)
    (R : Reach d a) (w : a ⋖ b) (u : b ≤ c)
    (J : ¬LowerTest q d a) : Reach d b := by
  classical
  have h : d ≤ a := R.shape.le 0 le_rfl
  refine T.net_transfer hreg L Q nz N v u ?_
  unfold LowerTest at J
  push Not at J
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j k h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact g
  · intro i j k d
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact g.trans_le (h.trans w.le)
  · intro i j
    interval_cases i
    exacts [le_rfl,h.trans w.le]
  intro F low
  let G := insert q (insert d (insert a F))
  have U : F ⊆ G := fun _ m => by simp [G,m]
  have Z : q ∈ G := by simp [G]
  have P : d ∈ G := by simp [G]
  have B : a ∈ G := by simp [G]
  have M : ∀ z ∈ G, z ≤ a := by
    intro z m
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|m
    exacts [g.le.trans h,h,le_rfl,w.le_of_lt (low _ m)]
  obtain ⟨W,A,x,y,f,H,k,s⟩ := J G M
  have V : Reach (f d) (f a) := H.keep _ _ _ R (fun _ _ => ⟨A P,A B⟩)
  have i := k.ge.trans_lt (H.mono _ (A Z) _ (A P) g)
  have l : f a < d :=
    lt_of_not_ge fun m => N.clear hreg i s (V.lower s.le m)
  have E' : PosCopy d y G f := by
    have X := H.restrict A
    refine ⟨X.mono,X.fix,?_,X.keep⟩
    intro z m
    rcases (M z m).eq_or_lt with h|h
    · exact (congrArg f h).trans_lt l
    exact (X.mono _ m _ B h).trans l
  have D := quiet_copy hreg L Q nz E'
    (fun _ m => ((M _ m).trans_lt w.lt).trans_le u) g.le
    ((h.trans w.le).trans u) (by
      intro z m r
      rcases r.eq_or_lt with r|r
      · subst z; exact k.ge
      exact k.ge.trans (E'.mono _ Z _ m r).le)
  have K := D.restrict U
  refine ⟨_,K.mono,K.fix,?_,K.bound,K.keep⟩
  intro i j m
  interval_cases i
  · exact (show resetAt q f q = f q from if_neg (lt_irrefl q)).trans k
  exact (lt_irrefl b (low _ m)).elim

theorem StartReach.net_top (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q S) (nz : o < q)
    (N : LevelNet q d S) (g : q < d) (v : d ≤ t)
    (R : Reach d t) : LowerTest q d t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,w⟩ := exists_covBy_of_noMaxOrder t
  have k : t < S := by
    obtain ⟨_,_,J⟩ := T.lvl
    exact leastTop_lt_stageOne hreg J
  by_contra h
  have W := T.net_next hreg L Q nz N g v R w (le_of_not_gt (w.2 k)) h
  exact v.not_gt (Level.above T.lvl W le_rfl w.lt)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.net_next
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.net_top
