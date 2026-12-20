import LogicUnity.CrossRepo.JointPinsClosureBandCopy

/-!
# Fixed responses when the new endpoint is below the old one

A test just above the new endpoint forces the old parameter
to stay fixed. When that test is unavailable the whole support
lies in the interval, where the separate restoration applies.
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



variable {i : ℕ}

variable {δ : Ω}

theorem ProperBand.fixed (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (h : c < t) (e : E n x y)
    (k : c < y n) (v : y n < δ) (j : i < n) (g : a ≤ x i) (l : y i ≤ c) :
    FixThrough d n x y := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro F low
  obtain ⟨r,w⟩ := exists_covBy_of_noMaxOrder c
  let G := insert d (insert p (insert c (insert (y i) (F ∪ ({r} : Finset Ω).filter (· < y n)))))
  have D : d ∈ G := by simp [G]
  have P : p ∈ G := by simp [G]
  have H : c ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ i => by simp [G,i]
  have w' := B.first.lt.trans B.step.lt
  have K := B.low.trans_lt k
  have V : ∀ z ∈ G, z < y n := by
    intro z m
    simp only [G,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|rfl|m|m
    exacts [w'.trans K,K,k,l.trans_lt k,low _ m,(Finset.mem_filter.mp m).2]
  obtain ⟨f,T,Q,fc,fd⟩ := B.response hreg U e k v j g l G V
  rcases fd with ⟨fd,_⟩|fd
  · have R := Q.restrict Z
    refine ⟨f,⟨R.mono,fun _ i => T.fix _ (Z i),fun _ h i => T.pin _ h (Z i),R.bound,R.keep⟩,?_⟩
    intro z i s
    rcases s.eq_or_lt with rfl|s
    exacts [fd,R.fix _ i s]
  have u : y n ≤ r := by
    by_contra! z
    have R : r ∈ G := by simp [G,z]
    have M : Reach (f d) (f r) := T.keep _ _ _
      ((U.limit.reach hreg U.lt.le).2.lower ((w'.trans_le B.low).trans w.lt).le
        (le_of_not_gt (w.2 h))) (fun _ _ => ⟨D,R⟩)
    have f' := ((T.mono _ D _ H (w'.trans_le B.low)).trans_eq fc).le
    exact (fc.ge.trans_lt (T.mono _ H _ R w.lt)).not_ge (B.top.2
      (JointPinsCoreHardWalls.reach_trans (Reach.lower B.top.1 (B.step.le.trans fd) f') M))
  have m (z) (i : z ∈ G) : z ≤ c := w.le_of_lt ((V _ i).trans_le u)
  have J := (B.restore hreg U Q D P fd m (by
    intro z i
    rcases (m _ i).eq_or_lt with r|r
    exacts [((congrArg f r).trans fc).le,((Q.mono _ i _ H r).trans_eq fc).le])).restrict Z
  refine ⟨_,⟨J.mono,?_,?_,J.bound,J.keep⟩,fun _ _ u => if_pos (u.trans w'.le)⟩
  · intro z i r
    by_cases h : z ≤ p
    · exact if_pos h
    exact (show restoreThrough p f z = f z from if_neg h).trans (T.fix _ (Z i) r)
  intro r i m
  by_cases b : y r ≤ p
  · rw [show restoreThrough p f (y r) = y r from if_pos b]
    rcases lt_or_ge (y r) d with r'|r'
    · exact (Q.fix _ (Z m) r').symm.trans (T.pin _ i (Z m))
    have j' := i.lt_of_ne fun s => K.not_ge (s ▸ b)
    have f' := U.limit.floor e v j' r' (b.trans (B.low.trans B.high))
    exact (B.touch hreg U e v K j' f' ((e.shape.le _ i).trans b) (b.trans B.low)).1.symm
  exact (show restoreThrough p f (y r) = f (y r) from if_neg b).trans (T.pin _ i (Z m))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.fixed
