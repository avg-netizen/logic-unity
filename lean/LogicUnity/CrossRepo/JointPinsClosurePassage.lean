import LogicUnity.CrossRepo.JointPinsClosureFiniteEndAdvance

/-!
# Passing a common reach start

The restart need not occur at the given start itself. It suffices
to reach another start with no intermediate common point and to
keep the intervening proper outputs fixed above the threshold.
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

variable {w u : Ω} {P : Ω → Ω → Prop}

structure Passage (d a r t δ : Ω) : Prop where
  le : d ≤ a
  restart : RestartRegion a r t δ
  gap : ∀ z, d < z → z < a → ¬Reach z t
  quiet : ∀ n (x y : ℕ → Ω), E n x y → r < y n → y n < δ →
    ∀ i < n, d ≤ x i → x i < a → x i = y i

def Passable (P : Ω → Ω → Prop) (d t δ : Ω) :=
  ∃ a r, Passage d a r t δ ∧ (d = a ∨ P a r)

def PriorPassages (P : Ω → Ω → Prop) (q d t δ : Ω) :=
  ∀ z, q ≤ z → z < d → Reach z t →
    ∃ a r w, Passage z a r t δ ∧ (z = a ∨ P a r) ∧
      RestartChild a r w t t δ ∧ Region w t δ ∧ w < d

theorem Passage.refl (J : RestartRegion a r t δ) : Passage a a r t δ :=
  ⟨le_rfl,J,fun _ g l => (g.asymm l).elim,fun _ _ _ _ _ _ _ _ g l => (l.not_ge g).elim⟩

theorem Passage.over (J : Passage d a r t δ) (e : E n x y)
    (k : r < y n) (v : y n < δ) (j : i < n)
    (g : d ≤ x i) (l : x i < y i) (u : y i ≤ t) : a < x i := by
  rcases lt_trichotomy (x i) a with z|z|z
  · exact (l.ne (J.quiet _ _ _ e k v _ j g z)).elim
  · exact J.restart.over e v j (z.symm.trans_lt l) u k
  exact z

include hreg in
theorem Passage.advance (J : Passage d a r t δ) (K : MinimalMixed t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ)
    (j : i < n) (g : d ≤ x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ w, RestartChild a r w t t δ ∧ Region w t δ ∧ w < x i :=
  K.local_restart hreg J.restart e h v j
    (J.over e ((J.restart.upper.trans h).trans_le (e.shape.le _ le_rfl)) v j g l u) l u

include hreg in
theorem Passage.before (J : Passage d a r t δ)
    (N : RestartChild a r w t t δ) (R : Region w t δ) (V : Reach u t)
    (g : d < u) (H : ∀ b, ¬RestartRegion u b t δ) : w < u := by
  have z := (le_of_not_gt fun s => J.gap _ g s V).lt_of_ne
    fun m => H _ (m ▸ J.restart)
  refine (le_of_not_gt fun l =>
    N.net.clear hreg z l (V.lower l.le N.high.le)).lt_of_ne ?_
  intro m
  exact H _ (m ▸ R.restart)

theorem FiniteEndBand.passage (D : FiniteEndBand hreg q d a p t t δ b r)
    (J : LeastObstructionBound δ) : Passage d a r t δ := by
  refine ⟨D.first.1.le,D.restart hreg J,?_,?_⟩
  · intro z h v R
    exact (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg D.band.first D.stuck).zero
      _ h v (R.lower v.le D.band.first.bound.le)
  intro n x y e k v i j g l
  have V := D.stuck.base.proper _ _ _ e v _ j (D.stuck.limit.1.le.trans g)
    (l.trans D.band.first.bound).le
  exact (D.touch hreg e v k j g (l.le.trans (D.layer_top hreg).le) V).1

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Passage.advance
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteEndBand.passage
