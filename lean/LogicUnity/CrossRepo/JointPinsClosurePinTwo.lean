import LogicUnity.CrossRepo.JointPinsClosurePinSingle

/-!
# Two moving inputs prevent displacement of the base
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
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

/-- If the image of d rose above p and still reached v, it would
be a moving start. Two earlier movements then map to distinct pins
at that same start. A first moving v has a separate cofinality test. -/
theorem EarlierSingle.stop_active (N : EarlierSingle (o) d j)
    (U : QuietObstruction q d t δ) (B : j ≤ t) (G : d ≤ p)
    (M : AnyMotion (o) d v) (g : p < v) (X : v < j) (W : j ≤ c)
    (Z : j < c ∨ ¬Step j) : ChainStop d p v c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  have b := le_of_not_gt (K.2 X)
  have l := b.eq_or_lt.elim (fun e => e.trans_lt (Z.resolve_right (fun r => r ⟨_,e ▸ K⟩)))
    (fun h => h.trans_le W)
  have z := G.trans_lt g
  have h := K.lt.trans l
  have T := QuietObstruction.direct hreg U (M.choose_spec.trim K) (b.trans B)
  have A (a) (q : p < a) (R : Reach a v) :=
    (ChainActive.before hreg (Or.inr M) R (G.trans q.le)).resolve_left (G.trans_lt q).ne'
  by_cases I : ∃ u, p < u ∧ u < v ∧ AnyMotion (o) d u
  · obtain ⟨u,s,r,Y⟩ := I
    obtain ⟨w,L⟩ := exists_covBy_of_noMaxOrder u
    have r' := le_of_not_gt (L.2 r)
    have T' := QuietObstruction.direct hreg U (Y.choose_spec.trim L) (r'.trans (X.le.trans B))
    refine ⟨{d,u,w,v,k},?_,?_⟩
    · intro a m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl|rfl
      exacts [z.trans h,r.trans h,r'.trans_lt h,h,l]
    intro F s' f J P R
    apply le_of_not_gt
    intro q
    have D : d ∈ F := J (by simp)
    have U' : u ∈ F := J (by simp)
    have V : v ∈ F := J (by simp)
    have E := N _ ((reach_le R).trans_lt X) (A _ q R)
    exact (P.mono _ U' _ V r).ne
      (E (T'.map P D U' (J (by simp))) (P.mono _ D _ U' (G.trans_lt s))
        (T.map P D V (J (by simp))) (P.mono _ D _ V z))
  refine ⟨{d,v,k},?_,?_⟩
  · intro a m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    exacts [z.trans h,h,l]
  intro F s' f J P R
  apply le_of_not_gt
  intro q
  have D : d ∈ F := J (by simp)
  have V : v ∈ F := J (by simp)
  have Q := (T.map P D V (J (by simp))).cofinal (P.mono _ D _ V z)
  obtain ⟨u,s,r,Y⟩ := Q _ q
  exact I ⟨_,s,r.trans_le (reach_le R),A _ s (reach_trans Y R)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierSingle.stop_active
