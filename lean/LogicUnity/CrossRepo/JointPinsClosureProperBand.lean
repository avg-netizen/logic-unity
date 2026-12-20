import LogicUnity.CrossRepo.JointPinsClosureProperTransfer

/-!
# The reach interval starting at the supremum

Its endpoint has a lower test with the old parameter.
Within the interval no higher point can move either to
the old parameter or to the supremum. In particular the
old parameter is marked on every row carrying a proper
input in the interval above the supremum.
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



variable {r : Ω} {i : ℕ}

structure ProperBand (z d a p c t s : Ω) : Prop where
  first : ProperEnd z d a t s
  step : a ⋖ p
  low : p ≤ c
  high : c ≤ t
  top : IsGreatest {x | Reach a x} c
  level : PrefixLevel d c

variable {δ : Ω}

theorem ProperEnd.band (L : ProperEnd (o) d a t δ) (U : RestartObstruction q d t δ) :
    ∃ p c, ProperBand (o) d a p c t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder a
  have R := (next_iff w).mpr (L.recurrent hreg U)
  have A := Reach.lower U.base.top.1 (U.limit.1.trans L.lt).le L.bound.le
  obtain ⟨c,H⟩ := (JointPinsCoreHardWalls.not_core_iff_exists_lh a).mp
    (fun Z => U.base.bound.not_ge (U.base.top.2 (JointPinsCoreHardWalls.reach_trans A
      (Z _ (L.bound.trans U.base.bound)))))
  have g := H.2 R
  have K : c ≤ t := U.base.top.2 (JointPinsCoreHardWalls.reach_trans
    A H.1)
  refine ⟨p,_,L,w,g,K,H,?_⟩
  obtain ⟨z,v⟩ := exists_covBy_of_noMaxOrder c
  have h := U.room K v
  refine (prefix_level_iff ((L.lt.trans w.lt).trans_le g) v).mpr ?_
  intro A
  exact v.lt.not_ge (H.2 (L.transfer hreg U (E.comp (H.1.param L.lt) A) h))

theorem ProperBand.no_move (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (h : a < r) (k : r ≤ c) :
    ¬AnyMotion (o) d r := by
  rintro ⟨u,N⟩
  exact U.no_incoming hreg N (k.trans B.high) B.first.lt h (Reach.lower B.top.1 h.le k)

theorem ProperBand.still (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (k : r ≤ c) :
    ¬AnyMotion (o) a r := by
  rintro ⟨u,N⟩
  exact B.no_move hreg U N.1 k (moves_chain hreg
    ⟨_,B.first.motion hreg U B.step⟩ ⟨_,N⟩)

theorem ProperBand.mark (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (k : p < y n) (v : y n < δ) (j : i < n) (g : d ≤ y i) (l : y i ≤ c) :
    Marked (Response n x y E E) (y n) d d := by
  have X := U.limit.floor e v j g (l.trans B.high)
  have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
    ((U.limit.reach hreg U.lt.le).2.lower X ((e.shape.le _ j.le).trans (l.trans B.high)))
  refine (W.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_right ?_
  rintro ⟨w,N⟩
  exact B.no_move hreg U (B.step.lt.trans_le (w.le_of_lt k)) l ⟨_,N⟩

theorem ProperBand.floor (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (k : p < y n) (v : y n < δ) (j : i < n) (g : a ≤ y i) (l : y i ≤ c) :
    a ≤ x i := by
  have L := B.first.lt.le.trans g
  have M := B.mark hreg U e k v j L l
  have X := U.limit.floor e v j L (l.trans B.high)
  exact le_of_not_gt fun h => h.not_ge
    (g.trans_eq (B.first.hold hreg e (B.step.lt.trans k).le v j X h M).1.symm)

theorem ProperBand.over (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (v : y n < δ) (j : i < n) (g : a < y i) (l : y i ≤ c) : a < x i := by
  have k := (le_of_not_gt (B.step.2 g)).trans_lt (e.shape.right _ _ j le_rfl)
  refine (B.floor hreg U e k v j g.le l).lt_of_ne ?_
  intro h
  have V := descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
    (e.shape.right _ _ j le_rfl) (h.symm.trans_lt g)
  exact B.still hreg U l ⟨_,h.symm ▸ V⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperEnd.band
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.over
