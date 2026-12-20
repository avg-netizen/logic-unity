import LogicUnity.CrossRepo.JointPinsClosureFirstBlock

/-!
# First point beyond all jointly tested initial segments

If the tests fail to close a reach interval, there is a first point
beyond them. It starts a strict reach to its next relative level and
that reach contains every finite successor of the point.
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


open JointPinsFiniteGapRigidity
open JointPinsSlideOneMarkAndMotionBridge (reachMaxE reachMaxE_isGreatest)

structure Frontier (q d t : Ω) : Prop where
  low : q < d
  high : d ≤ t
  net : ∀ z < d, ∃ a, z < a ∧ a < d ∧ q < a ∧ AllTests q a
  none : ∀ b, d ≤ b → b ≤ t → ¬ AllTests q b

include hreg in
theorem frontier_exists (g : q < t) (B : ¬ AllTests q t) :
    ∃ d, Frontier q d t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let U := {z | q ≤ z ∧ ∀ b, z ≤ b → b ≤ t → ¬ AllTests q b}
  have top : t ∈ U := ⟨g.le,fun _ u v => (le_antisymm u v) ▸ B⟩
  obtain ⟨d,⟨k,D⟩,M⟩ := (@wellFounded_lt Ω _ _).has_min U ⟨_,top⟩
  have s := le_of_not_gt (M _ top)
  have r := k.lt_of_ne fun e => D q e.ge g.le
    (fun _ h l => (h.not_ge l).elim)
  refine ⟨d,r,s,?_,D⟩
  intro z v
  have n := max_lt v r
  have w : max z q ∉ U := fun h => M _ h n
  have j : ¬∀ b, max z q ≤ b → b ≤ t → ¬ AllTests q b :=
    fun h => w ⟨le_max_right _ _,h⟩
  push Not at j
  obtain ⟨b,l,u,H⟩ := j
  have h : b < d := lt_of_not_ge fun y => D _ y u H
  obtain ⟨a,K⟩ := exists_covBy_of_noMaxOrder b
  have R := H.next ((le_max_right _ _).trans l) K
  have m : a < d := (le_of_not_gt (K.2 h)).lt_of_ne fun e =>
    D _ e.ge (e.le.trans s) R
  have Z := max_lt_iff.mp (l.trans_lt K.lt)
  exact ⟨a,Z.1,m,Z.2,R⟩

theorem Frontier.level_net (H : Frontier q d t) (T : StartReach (o) q p t)
    (A : Aligned q t c) : LevelNet q d c := by
  intro z j
  obtain ⟨a,l,u,g,Y⟩ := H.net z j
  exact ⟨a,l.le,g,u,(Y _ g le_rfl).to_level g.le,
    T.tested_between hreg A (u.le.trans H.high) Y⟩

theorem Frontier.strict (H : Frontier q d t) (a : Ω) (h : q < a) (l : a < d) :
    LowerTest q a d := by
  obtain ⟨b,g,k,_,J⟩ := H.net a l
  exact (J _ h g.le).raise k.le

theorem Frontier.finite_test (H : Frontier q d t)
    (I : IterSucc n d a) (P : LowerTest q d a) : AllTests q a := by
  intro z g u
  rcases lt_or_ge z d with l|l
  · exact (H.strict _ g l).raise (iterSucc_le I)
  have r : ∀ m b, IterSucc m d b → b ≤ a →
      ∀ z, d ≤ z → z ≤ b → LowerTest q z a := by
    intro m
    induction m with
    | zero =>
      intro b i _ z j k
      obtain rfl := iterSucc_zero.mp i
      rwa [le_antisymm k j]
    | succ m ih =>
      rintro b ⟨x,i,w⟩ v z h j
      rcases j.eq_or_lt with rfl|j
      · exact (ih _ i (w.le.trans v) _ (iterSucc_le i) le_rfl).push w v
      exact ih _ i (w.le.trans v) _ h (w.le_of_lt j)
  exact r _ _ I le_rfl z l u

theorem Frontier.long (H : Frontier q d t) (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q S) (nz : o < q)
    (I : IterSucc n d a) : a < reachMaxE hreg d := by
  have l : t < S := by
    obtain ⟨_,_,J⟩ := T.lvl
    exact leastTop_lt_stageOne hreg J
  have J := reachMaxE_isGreatest hreg (H.high.trans_lt l)
  have g : d ≤ reachMaxE hreg d := J.1.shape.le 0 le_rfl
  have v : reachMaxE hreg d ≤ t :=
    le_of_not_gt fun k => H.high.not_gt (Level.above T.lvl J.1 le_rfl k)
  have Y := T.net_guard hreg L Q nz (H.level_net hreg T (T.aligned hreg L Q nz))
    H.low H.high
  induction n generalizing a with
  | zero =>
    obtain rfl := iterSucc_zero.mp I
    exact g.lt_of_ne fun e => H.none _ g v
      (H.finite_test (iterSucc_zero.mpr e) Y)
  | succ n ih =>
    obtain ⟨b,i,w⟩ := I
    refine (le_of_not_gt (w.2 (ih i))).lt_of_ne ?_
    intro e
    subst a
    exact H.none _ g v (H.finite_test (n:=n+1) ⟨_,i,w⟩ Y)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.frontier_exists
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Frontier.long
