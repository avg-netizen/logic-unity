import LogicUnity.CrossRepo.JointPinsClosureExactDelay

/-!
# The finite interval that must move together

Starting at q and its successor, continue as long as every successive
input admits a motion to q. Moving rows with active input have active
roof. This allows restoration to stop at the first missing motion.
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


variable {r z' : Ω} {i : ℕ} {f : Ω → Ω}

def ActivePin (z q b : Ω) :=
  FiniteLayer q b ∧ ∀ r, q < r → r < b → AnyMotion z q r

theorem ActivePin.root (z q : Ω) : ActivePin z q q :=
  ⟨.base q,fun _ l h => (l.not_ge h.le).elim⟩

theorem ActivePin.first (z : Ω) (u : q ⋖ p) : ActivePin z q p :=
  ⟨(FiniteLayer.base q).next u,fun _ l h => (u.2 l h).elim⟩

theorem ActivePin.lower (U : ActivePin z' q b) (l : q ≤ c) (h : c ≤ b) :
    ActivePin z' q c :=
  ⟨U.1.lower l h,fun _ d g => U.2 _ d (g.trans_le h)⟩

theorem ActivePin.next (U : ActivePin z' q b) (M : AnyMotion z' q b)
    (w : b ⋖ c) : ActivePin z' q c := by
  refine ⟨U.1.next w,?_⟩
  intro r l h
  rcases (w.le_of_lt h).eq_or_lt with rfl|k
  · exact M
  exact U.2 _ l k

theorem ActivePin.moving (U : ActivePin (o) q (y i)) (T : MovingTail hreg q n x y i)
    (e : E n x y) :
    ActivePin (o) q (x i) ∧ ActivePin (o) q (x n) ∧ ActivePin (o) q (y n) := by
  have V := U.next ⟨_,T.bottom⟩ T.step
  exact ⟨U.lower T.source.le T.moves.le,
    V.lower (T.source.le.trans (e.shape.left _ _ T.index le_rfl).le)
      (e.shape.le _ le_rfl),V⟩

noncomputable def activeReset (z q : Ω) (f : Ω → Ω) (b : Ω) :=
  open Classical in if ActivePin z q b then b else f b

theorem active_in (U : ActivePin z' q b) : activeReset z' q f b = b := if_pos U

theorem active_out (U : ¬ActivePin z' q b) : activeReset z' q f b = f b := if_neg U

theorem active_before (z : Ω) (h : b < q) : activeReset z q f b = f b :=
  active_out (fun V => h.not_ge V.1.le)

theorem active_order (z : Ω) {F : Finset Ω} (B : RootMap q a r F f) :
    OrderOn F (activeReset z q f) := by
  intro s j t k g
  by_cases U : ActivePin z q t
  · rw [active_in U]
    rcases lt_or_ge s q with l|l
    · rw [active_before _ l]
      exact ((B.copy.mono _ j _ B.root l).trans_eq B.fixed).trans_le U.1.le
    rw [active_in (U.lower l g.le)]
    exact g
  rw [active_out U]
  by_cases V : ActivePin z q s
  · rw [active_in V]
    exact (B.lower j V.1).trans_lt (B.copy.mono _ j _ k g)
  rw [active_out V]
  exact B.copy.mono _ j _ k g

theorem active_bound (z : Ω) {F : Finset Ω} (B : RootMap q a r F f)
    (h : b ∈ F) : activeReset z q f b < a := by
  by_cases K : ActivePin z q b
  · rw [active_in K]
    exact (B.lower h K.1).trans_lt (B.copy.bound _ h)
  rw [active_out K]
  exact B.copy.bound _ h

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ActivePin.moving
#print axioms LogicUnity.CrossRepo.JointPinsClosure.active_order
