import LogicUnity.CrossRepo.JointPinsClosureInteriorCover

/-!
# The only possible earlier motion is immediately before the final descent

The first prefix level after its preceding moving input must be
the motion roof. A new descent then occurs one step later. With
a further descent even this exceptional roof is ruled out.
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


variable {w u v z' : Ω}

theorem ProperBand.prior_exception (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages InteriorFree q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (R : AnyMotion (o) d u) (k : u ≤ c)
    (D : Motion a v w z') (h : w < u) :
    z' ⋖ v ∧ v ⋖ u ∧ PrefixLevel a v ∧ InteriorFree a v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have g : b ≤ w := le_of_not_gt fun t =>
    D.1.not_ge (((L.all w t).resolve_left D.lo.not_gt).level.blocks (age_motion D) le_rfl)
  obtain ⟨x,l,x',W,Z⟩ := B.interior_greatest_before hreg U K M L ⟨_,N⟩ g (h.le.trans k)
  have y := L.lt.trans_le l
  have X : ∃ s, x ≤ s ∧ s < u ∧ PrefixLevel a s := by
    by_contra! H
    exact B.separate hreg U K M R k W (x'.trans_lt h)
      (age_no_level hreg y (x'.trans h.le) H)
  obtain ⟨s,⟨xs,su,S'⟩,H⟩ := (@wellFounded_lt Ω _ _).has_min
    {s | x ≤ s ∧ s < u ∧ PrefixLevel a s} X
  have T := age_no_level hreg y xs (fun _ z l p => H _ ⟨z,l.trans su,p⟩ l)
  have ws : w ≤ s := by
    by_contra! m
    obtain ⟨s',z,A,E,_,V⟩ := B.interior_following hreg U K M L N R k W l T S' su
    have t : s ≤ s' := A.elim Eq.ge (fun h => h.1.le)
    have z' : w < z := lt_of_not_ge fun p => ((xs.trans t).trans_lt E.lt).not_ge (Z _ V p)
    have s'' := E.le_of_lt z'
    rcases A with rfl|⟨e,_⟩
    · exact m.not_ge s''
    have Q := le_antisymm s'' (le_of_not_gt (e.2 m))
    exact D.1.not_ge (((S'.next e).blocks (age_motion D) Q.le).trans Q.ge)
  obtain ⟨x₀,e⟩ := exists_covBy_of_noMaxOrder x
  have T' := B.interior_earlier hreg U K M R k W (x'.trans_lt h) y e
  have J : InteriorFree a s :=
    (show InteriorFree a x from fun _ _ _ D l => T' _ _ _ D (l.trans e.lt)).transport T
  have Q : s = v := by
    rcases lt_trichotomy v s with v'|v'|v'
    · exact (J _ _ _ D v').elim
    · exact v'.symm
    exact (D.1.ne (J.fixed hreg S' D.2 (i := 1) (by decide) D.lo ws v'
      (through_head D.2 rfl (le_refl a)))).elim
  subst s
  obtain ⟨z₁,t⟩ := exists_covBy_of_noMaxOrder z'
  have t' := (le_of_not_gt (t.2 D.hi)).eq_or_lt.resolve_right
    (fun l => J _ _ _ (D.trim t) l)
  refine ⟨t' ▸ t,?_,S',J⟩
  obtain ⟨s',z,A,E,zu,V⟩ := B.interior_following hreg U K M L N R k W l T S' su
  have Z' : s' = v := A.resolve_right (by
    rintro ⟨_,_,V⟩
    exact D.1.ne (U.quiet_at hreg V ((su.le.trans k).trans B.high) _ _ _ D.2 rfl 1
      (by decide) (U.limit.1.trans (M.1.trans D.lo)).le))
  subst s'
  rcases zu.eq_or_lt with t|t
  · exact t ▸ E
  obtain ⟨z₀,e'⟩ := exists_covBy_of_noMaxOrder z
  exact (B.interior_earlier hreg U K M R k V t (D.lo.trans (D.1.trans (D.hi.trans E.lt)))
    e' _ _ _ D (E.lt.trans e'.lt)).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.prior_exception
