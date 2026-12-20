import LogicUnity.CrossRepo.JointPinsClosureProperCap

/-!
# The supremum of all response cuts

This supremum is strictly below the common endpoint and
still has a supply of motions from above each lower cut.
The definition only asks for fixed responses on marked rows.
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



variable {δ : Ω}

theorem ProperCut.later (B : ProperCut (o) d b t δ) (U : RestartObstruction q d t δ) :
    ∃ r, b < r ∧ r ≤ t ∧ AnyMotion (o) d r := by
  classical
  by_contra! N
  have g := U.limit.1
  obtain ⟨A,J⟩ := U.base.out
  refine U.stuck b ⟨U.lt,B.low.le,B.strict hreg U,B.level,?_,
    U.base.bound,⟨(U.limit.reach hreg U.lt.le).2,?_⟩,?_,?_,insert q A,?_,?_⟩
  · intro n x y e u v i j a l
    have k := u.trans_le (e.shape.le _ le_rfl)
    have R := U.base.proper _ _ _ e v _ j (g.trans a).le (l.trans B.high)
    have M := B.mark_cap hreg U N e v k j (a.le.trans (e.shape.le _ j.le)) R
    exact (B.hold _ _ _ e k v _ j a.le l M).1
  · intro z r
    exact U.base.top.2 (JointPinsCoreHardWalls.reach_trans
      (Reach.lower U.base.top.1 g.le U.lt.le) r)
  · intro n x y e v i j l
    exact U.base.proper _ _ _ e v _ j (g.le.trans l)
  · intro n x y e v i j l u z
    exact B.fixed_cap hreg U N e v z j l u
  · intro z m
    exact (Finset.mem_insert.mp m).elim (fun u => u.le.trans g.le) (fun v => (J.1 _ v).trans g.le)
  intro n x y e v h z s
  obtain ⟨n',l,V⟩ := J.2 _ _ _ e v (g.trans h) z s
  refine ⟨n',fun _ m => (l _ m).trans g,?_⟩
  intro F a f Z m K _ _ j
  have Q := Z (Finset.mem_insert_self _ _)
  exact V _ _ _ (fun _ z => Z (Finset.mem_insert_of_mem z)) m
    ⟨K.mono,fun _ m h => K.fix _ m (h.trans g),K.bound,K.keep⟩ Q (K.fix _ Q g) j

structure ProperEnd (z d a t c : Ω) : Prop where
  lt : d < a
  bound : a < t
  below : ∀ r < a, ∃ b, r < b ∧ b < a ∧ ProperCut z d b t c
  upper : ∀ b, ProperCut z d b t c → b < a

theorem RestartObstruction.proper_end (U : RestartObstruction q d t δ) :
    ∃ a, ProperEnd (o) d a t δ := by
  let B := {z | ∀ b, ProperCut (o) d b t δ → b ≤ z}
  obtain ⟨a,G,M⟩ := (@wellFounded_lt Ω _ _).has_min B ⟨t,fun _ h => h.high⟩
  have strict (b) (A : ProperCut (o) d b t δ) : b < a := by
    obtain ⟨p,w,K⟩ := A.next hreg U
    exact w.trans_le (G p K)
  obtain ⟨b,J⟩ := U.first_cut hreg
  refine ⟨a,J.low.trans (strict _ J),?_,?_,strict⟩
  · have D := U.moving
    unfold FixedBetween at D
    push Not at D
    obtain ⟨n,x,y,e,l,v,i,j,g,z,k⟩ := D
    have u := U.base.proper _ _ _ e v _ j (U.limit.1.trans g).le z
    have m := (e.shape.le _ j.le).lt_of_ne k
    obtain ⟨s,_⟩ := U.minimal.local_lower hreg U.base e l v j (U.limit.1.trans g) m u
    have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
      ((U.limit.reach hreg U.lt.le).2.lower g.le z)
    have w := W.interior hreg (U.limit.rigid hreg U.lt U.base.bound) s
      (l.trans_le (e.shape.le _ le_rfl))
    have A : x i ∈ B := fun b H =>
      (lt_of_not_ge fun r => k (H.hold _ _ _ e (H.high.trans_lt
        (l.trans_le (e.shape.le _ le_rfl))) v _ j g.le r w).1).le
    exact (le_of_not_gt (M _ A)).trans_lt (m.trans s)
  intro z k
  have N : ¬∀ b, ProperCut (o) d b t δ → b ≤ z := fun u => M _ u k
  push Not at N
  obtain ⟨b,A,u⟩ := N
  exact ⟨_,u,strict b A,A⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperCut.later
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RestartObstruction.proper_end
