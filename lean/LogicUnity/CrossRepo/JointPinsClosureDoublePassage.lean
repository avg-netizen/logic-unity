import LogicUnity.CrossRepo.JointPinsClosureFirstUnpassed

/-!
# Restart with at most one intermediate common start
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

structure DoublePassage (d a r t δ : Ω) : Prop where
  le : d ≤ a
  restart : RestartRegion a r t δ
  middle : ∀ z, d < z → z < a → Reach z t →
    Passage z a r t δ ∧ a ⋖ r ∧ ∀ j < a, ¬Age z j a
  quiet : ∀ n (x y : ℕ → Ω), E n x y → r < y n → y n < δ →
    ∀ i < n, d ≤ x i → x i < a → x i = y i

def Doubled (d t δ : Ω) := ∃ a r, DoublePassage d a r t δ

def PriorDoubles (q d t δ : Ω) :=
  ∀ z, q ≤ z → z < d → Reach z t →
    ∃ a r w, DoublePassage z a r t δ ∧
      RestartChild a r w t t δ ∧ Region w t δ ∧ w < d

theorem Passage.double (T : Passage d a r t δ) : DoublePassage d a r t δ :=
  ⟨T.le,T.restart,fun _ g k R => (T.gap _ g k R).elim,T.quiet⟩

theorem Doubled.of_restart (T : RestartRegion d r t δ) : Doubled d t δ :=
  ⟨_,_,(Passage.refl T).double⟩

theorem Doubled.of_passable (T : Passable P d t δ) : Doubled d t δ := by
  obtain ⟨_,_,H,_⟩ := T
  exact ⟨_,_,H.double⟩

theorem DoublePassage.over (J : DoublePassage d a r t δ) (e : E n x y)
    (k : r < y n) (v : y n < δ) (j : i < n)
    (g : d ≤ x i) (l : x i < y i) (u : y i ≤ t) : a < x i := by
  rcases lt_trichotomy (x i) a with z|z|z
  · exact (l.ne (J.quiet _ _ _ e k v _ j g z)).elim
  · exact J.restart.over e v j (z.symm.trans_lt l) u k
  exact z

include hreg in
theorem DoublePassage.advance (J : DoublePassage d a r t δ) (K : MinimalMixed t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ)
    (j : i < n) (g : d ≤ x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ w, RestartChild a r w t t δ ∧ Region w t δ ∧ w < x i :=
  K.local_restart hreg J.restart e h v j
    (J.over e ((J.restart.upper.trans h).trans_le (e.shape.le _ le_rfl)) v j g l u) l u

include hreg in
theorem DoublePassage.before (J : DoublePassage d a r t δ)
    (N : RestartChild a r w t t δ) (R : Region w t δ) (V : Reach u t)
    (g : d < u) (H : ¬Doubled u t δ) : w < u := by
  have z := (le_of_not_gt fun s => H ⟨_,_,(J.middle _ g s V).1.double⟩).lt_of_ne
    fun m => H (.of_restart (m ▸ J.restart))
  refine (le_of_not_gt fun l =>
    N.net.clear hreg z l (V.lower l.le N.high.le)).lt_of_ne ?_
  intro m
  exact H (.of_restart (m ▸ R.restart))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.DoublePassage.advance
#print axioms LogicUnity.CrossRepo.JointPinsClosure.DoublePassage.before
