import LogicUnity.CrossRepo.JointPinsClosureBandTerminal

/-!
# Restoring copies whose old start has risen inside the new interval

A displacement of the old start by at least the new successor
provides its own anchor. Restoration through that successor is
then possible throughout the new reach interval.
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



variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω} {r : Ω}

variable {δ : Ω}

theorem ProperBand.restore (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (H : PosCopy r d F f)
    (D : d ∈ F) (P : p ∈ F) (fd : p ≤ f d)
    (src : ∀ z ∈ F, z ≤ c) (dst : ∀ z ∈ F, f z ≤ c) :
    PosCopy r p F (restoreThrough p f) := by
  have l := B.first.lt.trans B.step.lt
  have g := fd.trans_lt (H.mono _ D _ P l)
  have h := g.trans (H.bound _ P)
  refine ⟨restore_order H.mono P g.le,fun _ _ z => if_pos z.le,?_,?_⟩
  · intro z m
    rcases le_or_gt z p with u|u
    · exact (show restoreThrough p f z = z from if_pos u).trans_lt (u.trans_lt h)
    exact (show restoreThrough p f z = f z from if_neg u.not_ge).trans_lt (H.bound _ m)
  intro n x y e m
  rcases le_or_gt (y n) p with k|k
  · have Y (i) (j : i ≤ n) : y i ≤ p := j.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans k) (fun z => (e.shape.right _ _ z le_rfl).le.trans k)
    exact e.congr (fun _ j => (show restoreThrough p f _ = _ from
      if_pos ((e.shape.le _ j).trans (Y _ j))).symm)
      (fun _ j => (show restoreThrough p f _ = _ from if_pos (Y _ j)).symm)
  have V := src _ (m _ le_rfl).2
  have v := (V.trans B.high).trans_lt U.base.bound
  by_cases C' : d ≤ x n ∧ x n ≤ p
  · exact B.last hreg U e k V C'.2 C'.1
      (g.trans (H.mono _ P _ (m _ le_rfl).2 k)) (dst _ (m _ le_rfl).2)
  by_cases W : ∃ i < n, d ≤ x i ∧ x i ≤ p
  · obtain ⟨i,j,u,w⟩ := W
    have J := e.shape.left _ _ j le_rfl
    have X : p < x n := lt_of_not_ge fun s => C' ⟨u.trans J.le,s⟩
    have Y := src _ (m _ j.le).2
    have T := (B.touch hreg U e v k j u w Y).2
    have L0 : x 0 ≤ p := (Nat.zero_le i).eq_or_lt.elim
      (fun t => (congrArg x t).le.trans w)
      (fun t => (e.shape.left _ _ t j.le).le.trans w)
    refine mapped_suffix hreg H e m T D P l.le g.le X L0 ?_
      (fun _ _ _ e A B _ _ => through_head e (A.trans B.symm) (fd.trans_eq A.symm))
    intro s z r
    rcases lt_or_ge (y s) d with s'|s'
    · have a' : s < i := by
        by_contra! t
        rcases t.eq_or_lt with rfl|t
        exacts [s'.not_ge (u.trans (e.shape.le _ z.le)),
          s'.not_ge ((u.trans (e.shape.le _ j.le)).trans (e.shape.right _ _ t z.le).le)]
      exact U.limit.prior e v j (u.trans (e.shape.le _ j.le)) (Y.trans B.high) a' s'
    have l' := src _ (m _ z.le).2
    exact (B.touch hreg U e v k z (U.limit.floor e v z s' (l'.trans B.high)) r l').1
  push Not at W
  have J (z) (m : z ∈ F) (h : z ≤ p → z < d) : f z = restoreThrough p f z := by
    by_cases g : z ≤ p
    · exact (H.fix _ m (h g)).trans (show restoreThrough p f z = z from if_pos g).symm
    exact (show restoreThrough p f z = f z from if_neg g).symm
  refine (H.keep _ _ _ e m).congr ?_ ?_
  · intro i j
    refine J _ (m _ j).1 ?_
    intro h
    rcases j.eq_or_lt with rfl|j
    exacts [lt_of_not_ge fun t => C' ⟨t,h⟩,lt_of_not_ge fun t => h.not_gt (W _ j t)]
  intro i j
  refine J _ (m _ j).2 ?_
  intro h
  have j' := j.lt_of_ne fun r => k.not_ge (r ▸ h)
  exact lt_of_not_ge fun t => ((e.shape.le _ j).trans h).not_gt
    (W _ j' (U.limit.floor e v j' t ((src _ (m _ j).2).trans B.high)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.restore
