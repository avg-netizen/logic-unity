import LogicUnity.CrossRepo.JointPinsClosureFiniteEndResponse

/-!
# Fixing every prefix through the new start

For a low roof restoration stays inside the band. Above the successor
of the new maximum a further point of the old reach rules out any
upward displacement of the old start.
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

variable {s' : Ω}

theorem FiniteEndBand.far_fixed (D : FiniteEndBand hreg q d a p c t δ b r)
    (w : c ⋖ s') (h : c < t) (e : E n x y) (k : s' < y n) (v : y n < δ)
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c) : FixThrough d n x y := by
  classical
  have B := D.band
  have U := D.stuck
  intro F low
  let G := insert d (insert c (insert s' F))
  have D0 : d ∈ G := by simp [G]
  have H : c ∈ G := by simp [G]
  have R : s' ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ i => by simp [G,i]
  have w' := D.motion.1.trans (D.step.lt.trans D.below)
  obtain ⟨f,T,Q,fc,fd⟩ := D.response hreg e (w.lt.trans k) v j g l G (by
    intro z m
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|m
    exacts [w'.trans (w.lt.trans k),w.lt.trans k,k,low _ m])
  rcases fd with fd|fd
  · have V := Q.restrict Z
    refine ⟨f,⟨V.mono,fun _ i => T.fix _ (Z i),fun _ h i => T.pin _ h (Z i),V.bound,V.keep⟩,?_⟩
    intro z i s
    rcases s.eq_or_lt with rfl|s
    exacts [fd,V.fix _ i s]
  have M : Reach (f d) (f s') := T.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (w'.trans w.lt).le
      (le_of_not_gt (w.2 h))) (fun _ _ => ⟨D0,R⟩)
  have f' := ((T.mono _ D0 _ H w').trans_eq fc).le
  have X := (D.layer_top hreg).le.trans fd.le
  exact ((fc.ge.trans_lt (T.mono _ H _ R w.lt)).not_ge (B.top.2
    (JointPinsCoreHardWalls.reach_trans (Reach.lower B.top.1 X f') M))).elim

theorem FiniteEndBand.near_fixed (D : FiniteEndBand hreg q d a p c t δ b r)
    (w : c ⋖ s') (e : E n x y) (k : r < y n) (v : y n < δ) (u : y n ≤ s')
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c) : FixThrough d n x y := by
  classical
  have B := D.band
  have U := D.stuck
  intro F low
  obtain ⟨W,L',J'⟩ := D.guard hreg
  let G := insert d (insert b (insert r (insert (y i) (W ∪ F))))
  have D0 : d ∈ G := by simp [G]
  have B0 : b ∈ G := by simp [G]
  have P : r ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ i => by simp [G,i]
  have V : ∀ z ∈ G, z < y n := by
    intro z m
    simp only [G,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|rfl|m|m
    exacts [D.motion.1.trans (D.step.lt.trans k),D.step.lt.trans k,k,
      e.shape.right _ _ j le_rfl,(L' _ m).trans_lt k,low _ m]
  have L := B.first.lt.le.trans (g.trans (e.shape.le _ j.le))
  have M := D.mark hreg e k v j L l
  obtain ⟨f,T,Q,fd⟩ := U.local_respond e v j L (l.trans B.high) M G V
  rcases fd.eq_or_lt with fd|fd
  · have R := Q.restrict Z
    refine ⟨f,⟨R.mono,fun _ i => T.fix _ (Z i),fun _ h i => T.pin _ h (Z i),R.bound,R.keep⟩,?_⟩
    intro z i s
    rcases s.eq_or_lt with rfl|s
    exacts [fd.symm,R.fix _ i s]
  have R : Reach (f d) (f (y i)) := T.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower L (l.trans B.high)) (fun _ _ => ⟨D0,Y⟩)
  rw [T.pin _ j.le Y] at R
  have W (z) (m : z ∈ G) : f z ≤ c :=
    w.le_of_lt (((Q.bound _ m).trans_le (e.shape.le _ le_rfl)).trans_le u)
  have h := le_of_not_gt fun h =>
    (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg B.first U).zero _ fd h (R.lower h.le g)
  have X := (J' _ (fun _ m => by simp [G,m]) _ _ Q (W _ B0)).2 h
  have J := (D.restore hreg Q D0 P X.le
    (fun _ m => w.le_of_lt ((V _ m).trans_le u)) W).restrict Z
  refine ⟨_,⟨J.mono,?_,?_,J.bound,J.keep⟩,fun _ _ u => if_pos
    (u.trans (D.motion.1.trans D.step.lt).le)⟩
  · intro z i u'
    by_cases h : z ≤ r
    · exact if_pos h
    exact (show restoreThrough r f z = f z from if_neg h).trans (T.fix _ (Z i) u')
  intro u' i m
  by_cases b : y u' ≤ r
  · rw [show restoreThrough r f (y u') = y u' from if_pos b]
    rcases lt_or_ge (y u') d with u''|u''
    · exact (Q.fix _ (Z m) u'').symm.trans (T.pin _ i (Z m))
    have j' := i.lt_of_ne fun s => k.not_ge (s ▸ b)
    have f' := U.limit.floor e v j' u'' (b.trans (D.below.le.trans B.high))
    exact (D.touch hreg e v k j' f' ((e.shape.le _ i).trans b) (b.trans D.below.le)).1.symm
  exact (show restoreThrough r f (y u') = f (y u') from if_neg b).trans (T.pin _ i (Z m))


theorem FiniteEndBand.fixed (D : FiniteEndBand hreg q d a p c t δ b r)
    (w : c ⋖ s') (e : E n x y) (k : r < y n) (v : y n < δ)
    (h : y n ≤ s' ∨ c < t) (j : i < n) (g : a ≤ y i) (l : y i ≤ c) :
    FixThrough a n x y := by
  have X := D.floor hreg e k v j g l
  refine D.promote hreg e v k j X l ?_
  rcases le_or_gt (y n) s' with z|z
  · exact D.near_fixed hreg w e k v z j X l
  exact D.far_fixed hreg w (h.resolve_left z.not_ge) e z v j X l

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteEndBand.fixed
