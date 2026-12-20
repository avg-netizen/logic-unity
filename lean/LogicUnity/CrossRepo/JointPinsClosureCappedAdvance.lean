import LogicUnity.CrossRepo.JointPinsClosureLevelActions

/-!
# A passage with levels at every activated roof

When any earlier anchored motion remains, the last descent is
already at a prefix level, so the next level follows immediately.
Otherwise the new interval has no interior motions.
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


variable {u w v : Ω}

theorem CappedBand.roof (D : CappedBand hreg q d a p c t δ b r u w) :
    ∃ v, Age a w v ∧ v ≤ t ∧ (∀ z < v, z ≤ c) ∧
      (c < v → u = c ∧ w = v) ∧ PrefixLevel a v := by
  have a' := D.start hreg
  have c' : PrefixLevel a c := by
    obtain ⟨A,L,J⟩ := D.band.level
    exact ⟨A,L,fun _ X _ _ _ H V =>
      J _ X _ _ _ H (fun _ m g => V _ m (g.trans D.first.1.le))⟩
  rcases D.low.eq_or_lt with v|v
  · have Y := (D.low.trans D.band.high).lt_of_ne fun z => D.stuck.no_top hreg (z ▸ D.motion)
    have A : Age a w w := age_no_level hreg (a'.trans D.step.lt) le_rfl
      (fun _ g l => (l.not_ge g).elim)
    exact ⟨w,A,le_of_not_gt (D.step.2 Y),
      fun _ h => (D.step.le_of_lt h).trans D.low,fun _ => ⟨v,rfl⟩,
      c'.next (v ▸ D.step)⟩
  have z := le_of_not_gt (D.step.2 v)
  obtain ⟨s,⟨l,L⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {s | w ≤ s ∧ PrefixLevel a s} ⟨c,z,c'⟩
  have k := le_of_not_gt (K _ ⟨z,c'⟩)
  have A := age_no_level hreg (a'.trans D.step.lt) l
    (fun _ g h V => K _ ⟨g,V⟩ h)
  exact ⟨_,A,k.trans D.band.high,fun _ h => h.le.trans k,fun z => (z.not_ge k).elim,L⟩

theorem CappedBand.interior_cap (D : CappedBand hreg q d a p c t δ b r u w)
    (K : PriorPassages InteriorFree q d t δ) :
    ∃ v, CappedEnd hreg q d a p c t δ b r u w v ∧ LevelActions a v := by
  obtain ⟨v,A,V,G,Q,L⟩ := D.roof hreg
  have H (s x y) (M : Motion a s x y) (l : s ≤ w) :
      PrefixLevel a s ∧ w = v := by
    have h := M.1.trans_le (D.step.le_of_lt (M.hi.trans_le l))
    have X := D.band.prior_exception hreg D.stuck K D.first D.layer D.next
      ⟨_,D.motion⟩ D.low M h
    have Z := (X.2.2.1.next X.2.1).next D.step
    exact ⟨X.2.2.1,le_antisymm A.le (Z.blocks A le_rfl)⟩
  have T : LevelActions a v := by
    rcases A.le.eq_or_lt with e|e
    · exact fun _ _ _ M l => (H _ _ _ M (l.trans_eq e.symm)).1
    have F : InteriorFree a w := fun _ _ _ M l => e.ne (H _ _ _ M l.le).2
    exact (F.transport A).level_actions L
  exact ⟨v,⟨D,A.le,V,G,Q,L,T.short,T.no_over hreg L⟩,T⟩

theorem CappedBand.interior_advance (D : CappedBand hreg q d a p c t δ b r u w)
    (K : PriorPassages InteriorFree q d t δ) :
    c = t ∧ Passable LevelActions d t δ := by
  obtain ⟨v,Y,T⟩ := D.interior_cap hreg K
  have R := Y.total hreg
  exact ⟨R.1,_,_,R.2,.inr T⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.CappedBand.interior_cap
#print axioms LogicUnity.CrossRepo.JointPinsClosure.CappedBand.interior_advance
