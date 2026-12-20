import LogicUnity.CrossRepo.JointPinsClosureBandMotion

/-!
# Relative fixing on every roof through the next point

The marked row argument fixes through the new start on
every test internal to the reach interval. The same proof
works at the next roof, which is where the mixed motion occurs.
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



variable {i : ℕ} {r : Ω}

variable {δ : Ω}

theorem ProperBand.root_fixed (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (w : c ⋖ r) (e : E n x y)
    (k : p < y n) (v : y n < δ) (u : y n ≤ r)
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c) :
    FixThrough d n x y := by
  classical
  intro F low
  let G := insert (o) (insert d (insert a (insert p (insert (y i) F))))
  have O : o ∈ G := by simp [G]
  have D : d ∈ G := by simp [G]
  have P : p ∈ G := by simp [G]
  have A : a ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ i => by simp [G,i]
  have a' := B.step.lt.trans k
  have V : ∀ z ∈ G, z < y n := by
    intro z m
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|m
    exacts [(botElem_le hreg _).trans_lt k,B.first.lt.trans a',a',k,e.shape.right _ _ j le_rfl,low _ m]
  have L := B.first.lt.le.trans (g.trans (e.shape.le _ j.le))
  have M := B.mark hreg U e k v j L l
  obtain ⟨f,T,Q,fd⟩ := U.local_respond e v j L (l.trans B.high) M G V
  rcases fd.eq_or_lt with fd|fd
  · have R := Q.restrict Z
    refine ⟨f,⟨R.mono,fun _ i => T.fix _ (Z i),fun _ h i => T.pin _ h (Z i),R.bound,R.keep⟩,?_⟩
    intro z i s
    rcases s.eq_or_lt with rfl|s
    exacts [fd.symm,R.fix _ i s]
  have R : Reach (f d) (f (y i)) := T.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower L (l.trans B.high)) (fun _ _ => ⟨D,Y⟩)
  rw [T.pin _ j.le Y] at R
  have W : ∀ z ∈ G, f z ≤ c := fun _ m =>
    w.le_of_lt (((Q.bound _ m).trans_le (e.shape.le _ le_rfl)).trans_le u)
  have h := le_of_not_gt fun h => (B.first.liftable hreg U).zero _ fd h (R.lower h.le g)
  have X := h.lt_of_ne (by
    intro s
    have N := (B.first.motion hreg U B.step).map Q O D A P
    rw [Q.fix _ O ((botElem_le hreg _).trans_lt U.limit.1),← s] at N
    exact B.still hreg U (W _ A) ⟨_,N⟩)
  have J := (B.restore hreg U Q D P (le_of_not_gt (B.step.2 X))
    (fun _ m => w.le_of_lt ((V _ m).trans_le u)) W).restrict Z
  refine ⟨_,⟨J.mono,?_,?_,J.bound,J.keep⟩,fun _ _ u => if_pos
    (u.trans (B.first.lt.trans B.step.lt).le)⟩
  · intro z i r
    by_cases h : z ≤ p
    · exact if_pos h
    exact (show restoreThrough p f z = f z from if_neg h).trans (T.fix _ (Z i) r)
  intro r i m
  by_cases b : y r ≤ p
  · rw [show restoreThrough p f (y r) = y r from if_pos b]
    rcases lt_or_ge (y r) d with r'|r'
    · exact (Q.fix _ (Z m) r').symm.trans (T.pin _ i (Z m))
    have j' := i.lt_of_ne fun s => k.not_ge (s ▸ b)
    have f' := U.limit.floor e v j' r' (b.trans (B.low.trans B.high))
    exact (B.touch hreg U e v k j' f' ((e.shape.le _ i).trans b) (b.trans B.low)).1.symm
  exact (show restoreThrough p f (y r) = f (y r) from if_neg b).trans (T.pin _ i (Z m))

theorem ProperBand.local_fixed (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (w : c ⋖ r) (e : E n x y)
    (k : p < y n) (v : y n < δ) (u : y n ≤ r)
    (j : i < n) (g : a ≤ y i) (l : y i ≤ c) :
    FixThrough a n x y := by
  have X := B.floor hreg U e k v j g l
  exact B.promote hreg U e v k j X l (B.root_fixed hreg U w e k v u j X l)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.local_fixed
