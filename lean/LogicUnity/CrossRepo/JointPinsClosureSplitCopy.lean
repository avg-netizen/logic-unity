import LogicUnity.CrossRepo.JointPinsClosureUniversal

/-!
# The unmarked case when restoring a split cut

If the lower endpoint can move down, there is exactly one
proper upper input, immediately before the roof. The map fixes
the endpoint, so the motion required by the universal row lemma
persists. This is the case in which a lower and an upper entry
of the same proper pair can fall on opposite sides of the cut.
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



variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ}

structure SplitCopy (z d b t a : Ω) (F : Finset Ω) (f : Ω → Ω) : Prop where
  copy : PosCopy a d F f
  start : d ∈ F
  base : z ∈ F
  cut : b ∈ F
  fixed : f d = d
  raised : b ≤ f b
  src : ∀ w ∈ F, w ≤ t
  dst : ∀ w ∈ F, f w ≤ t

def SplitRestore (z d b t a : Ω) :=
  ∀ F f, SplitCopy z d b t a F f → PosCopy a b F (restoreThrough b f)

theorem SplitCopy.exceptional (P : SplitCopy (o) d b t a F f)
    (B : SplitCut (o) d b t) (U : TowerBoundary q d t S)
    (e : E n x y) (m : On F n x y) (k : b < y n)
    (j : i < n) (g : d ≤ y i)
    (N : ¬Marked (Response n x y E E) (y n) d d) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have Y := P.src _ (m _ le_rfl).2
  have v := Y.trans_lt U.base.bound
  have R := (U.limit.reach hreg U.lt.le).2
  have nz := (botElem_le hreg _).trans_lt U.limit.1
  have J (s) (l : s < n) (g : d ≤ y s) :=
    U.limit.floor e v l g (P.src _ (m _ l.le).2)
  have I := U.limit.rigid hreg U.lt U.base.bound
  have Z (s) (l : s < n) (g : d ≤ y s) :=
    row_system hreg e l nz (R.lower (J _ l g)
      ((e.shape.le _ l.le).trans (P.src _ (m _ l.le).2)))
  obtain ⟨w,A⟩ := ((Z _ j g).dichotomy hreg I).resolve_left N
  have b' : b < y i := lt_of_not_ge fun u => N (B.mark hreg U e k Y j g u)
  have low : x 0 ≤ d := by
    by_contra! h
    exact N ⟨{d},by simpa using B.low.trans k,fun _ _ G H =>
      (G.fix _ (H (Finset.mem_singleton_self _)) h).ge⟩
  have M := A.map P.copy P.base P.start (m _ j.le).2 (m _ le_rfl).2
  rw [P.copy.fix _ P.base nz,P.fixed] at M
  have O := restore_order P.copy.mono P.cut P.raised
  have s := image_shape e.shape O m
  have W (r) (h : b < r) : restoreThrough b f r = f r := if_neg h.not_ge
  have V : Motion (o) ((restoreThrough b f ∘ y) n) d ((restoreThrough b f ∘ y) i) := by
    simpa only [Function.comp_apply,W _ k,W _ b'] using M
  have D : d ≤ restoreThrough b f (x i) := by
    rcases le_or_gt (x i) b with z|z
    · exact (J _ j g).trans_eq (show restoreThrough b f (x i) = x i from if_pos z).symm
    rw [W _ z]
    exact B.low.le.trans (P.raised.trans (P.copy.mono _ P.cut _ (m _ j.le).1 z).le)
  refine U.universal hreg s V ((W _ k).le.trans (P.dst _ (m _ le_rfl).2)) j D
    ((show restoreThrough b f (x 0) = x 0 from if_pos (low.trans B.low.le)).le.trans low) ?_
  intro r l v'
  have p := lt_of_not_ge fun t => w.2 (e.shape.right _ _ (t.lt_of_ne v'.symm) l.le)
    (e.shape.right _ _ l le_rfl)
  have h : y r < d := lt_of_not_ge fun h => N ((Z _ l h).interior hreg I
    (e.shape.right _ _ p j.le) (e.shape.right _ _ j le_rfl))
  have J' := U.limit.prior e v j g (P.src _ (m _ j.le).2) p h
  exact ⟨congrArg _ J',(show restoreThrough b f (y r) = y r from if_pos
    (h.le.trans B.low.le)).trans_lt h⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.SplitCopy.exceptional
