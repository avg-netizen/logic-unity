import LogicUnity.CrossRepo.JointPinsClosureFiniteBelow

/-!
# A last moving input of finite reach permits the restart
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

theorem ShieldedWindow.successor_exit (D : ShieldedWindow hreg q d a p c t δ b r u w v)
    (A : LowerBases hreg q d a p c t δ b r u w v j) (B : FiniteBelow u j)
    (M : Motion (o) k d j) (G : u < j) (V : j ≤ v) (S' : Step j)
    (J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ j) :
    ShieldedExit hreg q d a p c t δ b r u w v j k := by
  have L := D.stuck.immediate hreg M
  have U := V.trans D.inside
  have Z (z) (g : u < z) (h : z < j) (R : Reach z j) : False :=
    g.ne' (D.unique ⟨_,M⟩ U (D.start hreg) G ((D.reach hreg).lower G.le V)
      ((D.start hreg).trans g) h R)
  have T (z) (g : u ≤ z) (h : z < j) := (A.blocks hreg B Z g h).through
  obtain ⟨s,Y⟩ := S'
  have P := (T _ (Y.le_of_lt G) Y.lt).next Y le_rfl
  have Q := D.band.pre_guard hreg
    (D.band.pair_guard hreg D.first D.unique M (D.start hreg) G U
      ((D.reach hreg).lower G.le V))
    (D.start hreg) G.le U M.hi.le
  refine D.exit_from_blocks G.le M V (fun H => J _ H) ((P.level D.motion.1 G.le).next L)
    ?_ ?_ ?_ le_rfl (.inl ⟨rfl,fun g => T _ g⟩)
  · intro z g h
    rcases (L.le_of_lt h).eq_or_lt with rfl|p
    · exact P.enlarge L.le
    exact (T _ g p).enlarge L.le
  · intro z _
    obtain ⟨F,W,I⟩ := Q
    exact ⟨F,W,fun _ H _ _ R m => I _ H _ _ R (m.trans (min_le_right _ _))⟩
  intro l F f P' O X Y' _
  refine D.past_limits hreg ?_ P' O X Y'
  intro z g h N
  rcases g.eq_or_lt with rfl|g
  · exact ⟨_,D.motion⟩
  rcases (L.le_of_lt h).eq_or_lt with rfl|p
  · exact (N ⟨_,Y⟩).elim
  exact (A _ g p N).active

theorem MovingBase.finite_exit (D : MovingBase hreg q d a p c t δ b r u w v j)
    (A : LowerBases hreg q d a p c t δ b r u w v j)
    (B : ¬∀ n, ReachSpan n j) (M : Motion (o) k d j)
    (J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ j) :
    ∃ l, ShieldedExit hreg q d a p c t δ b r u w v j l k := by
  obtain ⟨l,g,T,G,X⟩ := D.finite_block hreg A B
  have V := D.capped hreg G.1
  have p := D.roof.lt
  refine ⟨l,D.later_exit hreg p M J (le_of_not_gt ((D.stuck.immediate hreg M).2 g))
    V ((X.finite T le_rfl).level D.motion.1 (p.le.trans g.le)) ?_ ?_⟩
  · intro z h a
    rcases lt_or_ge z j with k|k
    · exact (D.tested _ h k).enlarge g.le
    exact X.finite (T.lower k a.le) a.le
  intro z h a N
  rcases h.eq_or_lt with rfl|h
  · exact ⟨_,D.motion⟩
  exact D.limits hreg (fun _ i s R => (A _ i s R).active) T h a.le N

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.successor_exit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingBase.finite_exit
