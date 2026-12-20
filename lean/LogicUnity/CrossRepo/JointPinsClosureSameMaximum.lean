import LogicUnity.CrossRepo.JointPinsClosureBandLater

/-!
# Restoration when the new reach interval has the same maximum

Tests ending above the common endpoint use the original
exterior condition. Internal tests use the previous restoration,
and an anchor above the successor deals with a changed prefix
whose suffix reaches beyond the common endpoint.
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



variable {F : Finset Ω} {f : Ω → Ω}

variable {δ : Ω}

theorem ProperBand.restore_all (B : ProperBand (o) d a p t t δ)
    (U : RestartObstruction q d t δ) (P : WideCopy (o) q d p t δ c F f)
    (fd : p ≤ f d) : PosCopy c p F (restoreThrough p f) := by
  classical
  have l := B.first.lt.trans B.step.lt
  have h := P.raised.trans_lt (P.copy.bound _ P.cut)
  refine ⟨restore_order P.copy.mono P.cut P.raised,fun _ _ h => if_pos h.le,?_,?_⟩
  · intro z m
    rcases le_or_gt z p with u|u
    · exact (show restoreThrough p f z = z from if_pos u).trans_lt (u.trans_lt h)
    exact (show restoreThrough p f z = f z from if_neg u.not_ge).trans_lt (P.copy.bound _ m)
  intro n x y e m
  rcases le_or_gt (y n) t with k|k
  · let G := F.filter (· ≤ t)
    have K : G ⊆ F := Finset.filter_subset _ _
    have J (z) (i : z ∈ G) : z ≤ t := (Finset.mem_filter.mp i).2
    have D : d ∈ G := Finset.mem_filter.mpr ⟨P.start,U.lt.le⟩
    have E : p ∈ G := Finset.mem_filter.mpr ⟨P.cut,B.low⟩
    have A := B.restore hreg U (P.copy.restrict K) D E fd J
      (fun _ i => P.bounded hreg U.toTowerBoundary (K i) (J _ i))
    refine A.keep _ _ _ e ?_
    intro i j
    have V := j.eq_or_lt.elim (fun h => (congrArg y h).le.trans k)
      (fun h => (e.shape.right _ _ h le_rfl).le.trans k)
    exact ⟨Finset.mem_filter.mpr ⟨(m _ j).1,(e.shape.le _ j).trans V⟩,
      Finset.mem_filter.mpr ⟨(m _ j).2,V⟩⟩
  have v := P.src _ (m _ le_rfl).2
  have w := B.low.trans_lt k
  by_cases C' : d ≤ x n ∧ x n ≤ p
  · obtain ⟨A,J,R⟩ := P.out
    obtain ⟨_,L,T⟩ := J.2 _ _ _ e v (U.limit.1.trans_le C'.1) (C'.2.trans B.low) k
    have H : PosCopy c q F f := ⟨P.copy.mono,
      fun _ i h => P.copy.fix _ i (h.trans U.limit.1),P.copy.bound,P.copy.keep⟩
    have D := T _ _ _ R m H P.old (P.copy.fix _ P.old U.limit.1)
      ((C'.2.trans P.raised).trans (P.copy.mono _ P.cut _ (m _ le_rfl).2 w).le)
    have Y (i) (j : i < n) := ((L _ j).trans (U.limit.1.trans l)).le
    refine E.congr D ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
    · simp [restoreThrough,C'.2]
    · simp [restoreThrough,j.ne,(e.shape.le _ j.le).trans (Y _ j)]
    · simp [restoreThrough,w.not_ge]
    simp [restoreThrough,j.ne,Y _ j]
  have V (i) (j : i < n) (g : d ≤ x i) (r : x i ≤ p) :=
    U.base.proper _ _ _ e v _ j (U.limit.1.le.trans g) (r.trans B.low)
  by_cases W : ∃ i < n, d ≤ x i ∧ x i ≤ p
  · obtain ⟨i,j,u,z⟩ := W
    have J := e.shape.left _ _ j le_rfl
    have X : p < x n := lt_of_not_ge fun s => C' ⟨u.trans J.le,s⟩
    have Y := V _ j u z
    have T := (B.touch hreg U e v w j u z Y).2
    have L0 : x 0 ≤ p := (Nat.zero_le i).eq_or_lt.elim
      (fun t => (congrArg x t).le.trans z)
      (fun t => (e.shape.left _ _ t j.le).le.trans z)
    refine mapped_suffix hreg P.copy e m T P.start P.cut l.le P.raised X L0 ?_
      (fun _ _ _ e A B _ _ => through_head e (A.trans B.symm) (fd.trans_eq A.symm))
    intro s j' r
    rcases lt_or_ge (x s) d with t'|t'
    · have a' : s < i := by
        by_contra! t
        rcases t.eq_or_lt with rfl|t
        exacts [t'.not_ge u,t'.not_ge (u.trans (e.shape.left _ _ t j'.le).le)]
      have y' := (e.shape.right _ _ a' j.le).le.trans Y
      exact U.limit.prior e v j (u.trans (e.shape.le _ j.le)) Y a'
        (lt_of_not_ge fun h => t'.not_ge (U.limit.floor e v j' h y'))
    exact (B.touch hreg U e v w j' t' r (V _ j' t' r)).1
  push Not at W
  have J (z) (m : z ∈ F) (h : z ≤ p → z < d) : f z = restoreThrough p f z := by
    by_cases g : z ≤ p
    · exact (P.copy.fix _ m (h g)).trans (show restoreThrough p f z = z from if_pos g).symm
    exact (show restoreThrough p f z = f z from if_neg g).symm
  refine (P.copy.keep _ _ _ e m).congr ?_ ?_
  · intro i j
    refine J _ (m _ j).1 ?_
    intro h
    rcases j.eq_or_lt with rfl|j
    exacts [lt_of_not_ge fun t => C' ⟨t,h⟩,lt_of_not_ge fun t => h.not_gt (W _ j t)]
  intro i j
  refine J _ (m _ j).2 ?_
  intro h
  have j' := j.lt_of_ne fun r => w.not_ge (r ▸ h)
  exact lt_of_not_ge fun t => ((e.shape.le _ j).trans h).not_gt
    (W _ j' (U.limit.floor e v j' t (h.trans B.low)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.restore_all
