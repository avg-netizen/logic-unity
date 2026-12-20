import LogicUnity.CrossRepo.JointPinsClosureMissing

/-!
# Relative separation of successive inputs at a tower boundary

When two inputs move to the same boundary, the first cannot
have even parameterized reach to the second. The later motion
maps the earlier one inside an earlier restart interval, where
the restart's own lower test separates the two. In particular
no intermediate point can reach a moving input.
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



variable {r v : Ω}

variable {δ : Ω}

theorem TowerBoundary.separate (U : TowerBoundary q d t δ)
    (N : Motion (o) a d r) (k : r ≤ t)
    (M : AnyMotion (o) d b) (l : b < r) : ¬Age d b r := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro A
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder d
  obtain ⟨s,h⟩ := exists_covBy_of_noMaxOrder b
  obtain ⟨v,M⟩ := M
  have P := M.trim h
  have z := le_of_not_gt (h.2 l)
  have R := (U.limit.reach hreg U.lt.le).2
  let F := ({o,d,b,s,r} : Finset Ω)
  obtain ⟨f,H,fo,fr,g,j,W⟩ := motion_response_above hreg
    (U.limit.rigid hreg U.lt U.base.bound) w (R.lower N.1.le k) N U.limit.1 F (by
      intro x m
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl|rfl
      exacts [N.lo.trans (N.1.trans N.hi),N.1.trans N.hi,l.trans N.hi,z.trans_lt N.hi,N.hi])
  have D : d ∈ F := by simp [F]
  have B : b ∈ F := by simp [F]
  have Y : r ∈ F := by simp [F]
  have T : s ∈ F := by simp [F]
  obtain ⟨c,u,J,cu,ud,_,_⟩ := U.next _ g.le j (JointPinsCoreHardWalls.reach_trans W R)
  have Z := A.map H D B Y
  rw [fr] at Z
  have V := P.map H (by simp [F]) D B T
  rw [fo] at V
  have v' : f b < d := (H.mono _ B _ Y l).trans_eq fr
  have s' : f s ≤ d := z.eq_or_lt.elim (fun m => ((congrArg f m).trans fr).le)
    (fun m => ((H.mono _ T _ Y m).trans_eq fr).le)
  have h' : f b < c := lt_of_not_ge fun h =>
    lt_irrefl _ (J.over V.2 (s'.trans_lt (U.lt.trans U.base.bound)) (i:=1)
      (by decide) V.1 (v'.trans U.lt).le (h.trans_lt V.hi))
  have A' := J.start.blocks Z h'.le
  exact (cu.trans_le ud).not_ge A'

theorem TowerBoundary.no_incoming (U : TowerBoundary q d t δ)
    (N : Motion (o) a d r) (k : r ≤ t)
    (g : d < b) (l : b < r) : ¬Reach b r := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro R
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder b
  exact U.separate hreg N k ⟨p,pull_reach hreg N R g w⟩ l (R.param g)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TowerBoundary.separate
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TowerBoundary.no_incoming
