import LogicUnity.CrossRepo.JointPinsClosureLocal

/-!
# The first return of a pair of moving points

If a motion absent at a least top returns at some higher roof,
the first return is a limit which is not reached from below.
The motion itself precludes closure at that limit with the input
as parameter. The output fails one-mark closure throughout the
preceding interval.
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


open JointPinsCoreHardWalls (Min1E)

theorem drop_last (M : Motion d b p q) (w : a ⋖ b) (l : q < a) :
    Motion d a p q := by
  classical
  refine ⟨M.1,unfold_E.mpr ⟨trip_shape M.lo M.1.le l,?_⟩⟩
  intro F low
  change ∀ z ∈ F, z < a at low
  let A := insert a F
  have s : F ⊆ A := Finset.subset_insert _ _
  have u : a ∈ A := Finset.mem_insert_self _ _
  obtain ⟨f,R⟩ := M.2.respond A (by
    intro z h
    rcases Finset.mem_insert.mp h with rfl|j
    exacts [w.lt,(low _ j).trans w.lt])
  refine ⟨f,fun _ i _ j => R.mono _ (s i) _ (s j),fun _ i => R.fix _ (s i),?_,
    fun _ j => (R.mono _ (s j) _ u (low _ j)).trans_le (w.le_of_lt (R.bound _ u)),
    fun _ _ _ e g => R.keep _ _ _ e (fun _ h => ⟨s (g _ h).1,s (g _ h).2⟩)⟩
  intro i j k
  interval_cases i
  · exact R.pin 0 (by decide) (s k)
  · exact R.pin 1 (by decide) (s k)
  exact (lt_irrefl a (low _ k)).elim

structure ReturnsAt (v a b p q : Ω) : Prop where
  start : Level a
  low : q < a
  up : a < b
  move : Motion v b p q
  none : ∀ c, a ≤ c → c < b → ¬Motion v c p q

theorem ReturnsAt.limit (H : ReturnsAt d a b p q) :
    ∀ z < b, ∃ w, z < w ∧ w < b := by
  intro z l
  rcases lt_or_ge z a with u|u
  · exact ⟨a,u,H.up⟩
  by_contra! h
  exact H.none z u l (drop_last H.move ⟨l,fun _ g j => j.not_ge (h _ g)⟩ (H.low.trans_le u))

include hreg in
theorem ReturnsAt.minimal (H : ReturnsAt (o) a b p q) : Min1E b := by
  intro z k R
  have u : a < z := Level.above H.start R le_rfl H.up
  exact H.none z u.le k (descend hreg H.move.2 R (i:=1) (by decide)
    (H.low.trans u) H.move.1)

include hreg in
theorem ReturnsAt.unmarked (H : ReturnsAt (o) a b p q)
    (l : a ≤ c) (u : c < b) : ¬ OneMark c p := by
  intro J
  exact H.none c l u (lower_mark hreg H.move J (H.low.trans_le l) u.le)

include hreg in
theorem ReturnsAt.blocks (H : ReturnsAt (o) a b p q) (u : b < c) : ¬ Age q b c := by
  classical
  intro A
  let F := ({o,p,q,b} : Finset Ω)
  obtain ⟨f,G,U⟩ := Level.response H.start A (H.up.trans u) (F:=F) (by
    intro z h
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    exacts [H.move.lo.trans (H.move.1.trans (H.move.hi.trans u)),
      H.move.1.trans (H.move.hi.trans u),H.move.hi.trans u,u])
  have B : PosCopy b q F f := ⟨G.mono,G.fix,G.bound,G.keep⟩
  have m : q ∈ F := by simp [F]
  have k : b ∈ F := by simp [F]
  have W := H.move.map B (by simp [F]) (by simp [F]) m k
  have Q : f q = q := G.pin 0 (by decide) m
  rw [Q,B.fix _ (by simp [F]) H.move.1,
    B.fix _ (by simp [F]) (H.move.lo.trans H.move.1)] at W
  exact H.none _ (U _ k H.up).le (B.bound _ k) W

theorem ReturnsAt.not_recurrent (H : ReturnsAt d a b p q) : ¬ Recurrent b := by
  intro R
  obtain ⟨c,u,k,M⟩ := H.move.repeats R H.up
  exact H.none _ k.le u M

theorem first_return (M : Motion d t p q) (L : Level a) (l : q < a)
    (h : a < t) (N : ¬ Motion d a p q) :
    ∃ b ≤ t, ReturnsAt d a b p q := by
  obtain ⟨b,⟨k,V⟩,J⟩ := (@wellFounded_lt Ω _ _).has_min
    {z | a < z ∧ Motion d z p q} ⟨t,h,M⟩
  refine ⟨b,le_of_not_gt (J _ ⟨h,M⟩),L,l,k,V,?_⟩
  intro c w u T
  rcases w.eq_or_lt with rfl|w
  · exact N T
  exact J _ ⟨w,T⟩ u

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.first_return
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReturnsAt.blocks
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReturnsAt.minimal
