import LogicUnity.CrossRepo.JointPinsClosureWideKeep

/-!
# Restoration through a response cut

This form admits arbitrary supports below the ambient bound. The
induction is on the target of a copy. On a mapped suffix
the first coordinate fixes the lower endpoint, allowing
the smaller instance to promote that fixed prefix.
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



variable {δ : Ω}

theorem ProperCut.promote (B : ProperCut (o) d b t δ) (U : TowerBoundary q d t δ)
    (I : WideRestore (o) q d b t δ (x n))
    (e : E n x y) (v : y n < δ) (k : b < x n)
    (T : FixThrough d n x y) : FixThrough b n x y := by
  classical
  intro F low
  obtain ⟨A,J⟩ := U.base.out
  obtain ⟨W,L,M⟩ := B.level
  let G := insert (o) (insert q (insert d (insert b (A ∪ (W ∪ F)))))
  have D : d ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ j => by simp [G,j]
  have l := k.trans_le (e.shape.le _ le_rfl)
  have h := B.low.trans l
  have g := U.limit.1.trans h
  have Y : ∀ z ∈ G, z < y n := by
    intro z m
    simp only [G,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|rfl|m|m|m
    exacts [(botElem_le hreg _).trans_lt g,g,h,l,(J.1 _ m).trans_lt g,
      (L _ m).trans_lt l,low _ m]
  obtain ⟨f,H,K⟩ := T G Y
  have Q : PosCopy (x n) d G f :=
    ⟨H.mono,fun _ j u => K _ j u.le,H.bound,H.keep⟩
  have fd := K _ D le_rfl
  have fb := M _ (fun _ i => by simp [G,i]) _ _ _ Q K
  have P : WideCopy (o) q d b t δ (x n) G f :=
    ⟨Q,D,by simp [G],by simp [G],by simp [G],fb,fun _ j => (Y _ j).trans v,
      A,J,fun _ i => by simp [G,i]⟩
  have R := (I _ _ P fd).restrict Z
  refine ⟨restoreThrough b f,⟨R.mono,?_,?_,R.bound,R.keep⟩,fun _ _ h => if_pos h⟩
  · intro z j u
    by_cases h : z ≤ b
    · exact if_pos h
    exact (show restoreThrough b f z = f z from if_neg h).trans (H.fix _ (Z j) u)
  intro i j m
  rcases le_or_gt (y i) b with z|z
  · rw [show restoreThrough b f (y i) = y i from if_pos z]
    have p := H.pin _ j (Z m)
    rcases le_or_gt (y i) d with r|r
    · exact (K _ (Z m) r).symm.trans p
    have j' := j.lt_of_ne fun p => l.not_ge (p ▸ z)
    have X := U.limit.floor e v j' r.le (z.trans B.high)
    have R' := row_system hreg e j' ((botElem_le hreg _).trans_lt U.limit.1)
      ((U.limit.reach hreg U.lt.le).2.lower X ((e.shape.le _ j).trans (z.trans B.high)))
    have N := (R'.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_right (by
      rintro ⟨w,W⟩
      exact B.still ⟨_,(z.eq_or_lt.resolve_right fun p => w.2 p l) ▸ W⟩)
    exact (B.hold _ _ _ e l v _ j' X ((e.shape.le _ j).trans z) N).1.symm
  exact (show restoreThrough b f (y i) = f (y i) from if_neg z.not_ge).trans (H.pin _ j (Z m))

theorem ProperCut.restore (B : ProperCut (o) d b t δ) (U : RestartObstruction q d t δ)
    (h : a ≤ δ) : WideRestore (o) q d b t δ a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro F f P fd
    refine P.keep hreg U B ?_ (.inl fd)
    intro n x y e X Y k u v
    rw [fd] at X Y
    have A := through_head e (X.trans Y.symm) X.ge
    exact B.promote hreg U.toTowerBoundary (ih _ u (u.le.trans h)) e (v.trans_le h) k A

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperCut.restore
