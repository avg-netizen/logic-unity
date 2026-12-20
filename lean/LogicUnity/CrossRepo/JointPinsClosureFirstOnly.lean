import LogicUnity.CrossRepo.JointPinsClosureFirstLimit

/-!
# Exactly one moving input to the first limiting start

A movement to d from above its successor would copy the motion
from that successor as well. The image of d must be an earlier
common start and hence a region, which forbids the copied motion.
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

theorem FirstLimit.high (H : FirstLimit q d t S) : Reach d t :=
  (H.limit.reach hreg H.lt.le).2

theorem FirstLimit.rigid (H : FirstLimit q d t S) : InputRigid (o) d :=
  H.limit.rigid hreg H.lt H.base.bound

theorem FirstLimit.only (H : FirstLimit q d t S)
    (w : d ⋖ p) (N : Motion (o) a d r) (k : r ≤ t) : r = p := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine (le_of_not_gt (w.2 N.1)).eq_or_lt.resolve_right ?_ |>.symm
  intro z
  obtain ⟨s,h⟩ := exists_covBy_of_noMaxOrder p
  obtain ⟨u,v⟩ := exists_covBy_of_noMaxOrder r
  have l := k.trans_lt H.base.bound
  have U := (le_of_not_gt (v.2 l)).lt_of_ne fun e =>
    JointPinsStageTwoTest.stageOne_not_covBy hreg r (e ▸ v)
  have B := le_of_not_gt (h.2 z)
  have M := H.limit.first_move hreg (z.le.trans k) H.base.bound w h
  let F := ({o,q,d,p,s,r} : Finset Ω)
  have Q : q ∈ F := by simp [F]
  have D : d ∈ F := by simp [F]
  have P : p ∈ F := by simp [F]
  have Y : r ∈ F := by simp [F]
  have A := N.trim v
  have g := H.limit.1
  obtain ⟨f,G,J⟩ := H.base.fixed _ _ _ A.2 U 1 (by decide)
    (g.trans N.1).le k F (by
      intro b m
      change b < u
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl
      exacts [N.lo.trans (N.1.trans v.lt),g.trans (N.1.trans v.lt),N.1.trans v.lt,
        z.trans v.lt,B.trans_lt v.lt,v.lt])
  have R : PosCopy u (o) F f := ⟨G.mono,G.fix,G.bound,G.keep⟩
  have fr : f r = d := G.pin 1 (by decide) Y
  have fd := (G.mono _ D _ Y N.1).trans_eq fr
  have fq := (J _ Q le_rfl).ge.trans_lt (G.mono _ Q _ D g)
  have W : Reach (f d) (f r) :=
    G.keep _ _ _ ((H.high hreg).lower N.1.le k) (fun _ _ => ⟨D,Y⟩)
  rw [fr] at W
  have T := H.below _ fq fd W
  have L := M.map R (by simp [F]) D P (by simp [F])
  have d' := (G.mono _ P _ Y z).trans_eq fr
  exact lt_irrefl (f d) (T.over L.2 ((R.bound _ (by simp [F])).trans U)
    (i:=1) (by decide) L.1 (d'.le.trans H.lt.le))

theorem FirstLimit.exact (H : FirstLimit q d t S)
    (w : d ⋖ p) (k : r ≤ t) :
    AnyMotion (o) d r ↔ r = p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  constructor
  · rintro ⟨a,M⟩
    exact H.only hreg w M k
  rintro rfl
  obtain ⟨s,h⟩ := exists_covBy_of_noMaxOrder r
  exact ⟨s,H.limit.first_move hreg k H.base.bound w h⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FirstLimit.exact
