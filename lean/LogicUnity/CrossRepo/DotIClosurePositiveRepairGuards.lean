import LogicUnity.CrossRepo.DotIClosurePositiveRepairRetract
import LogicUnity.CrossRepo.ImageCoreCrossingSignedBounds

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S" => stageOneI reg
variable {a b c d p q r z x y t:Ω} {F G H:Finset Ω} {U V W:Ultrafilter (Ω→Ω)} {f g:Ω→Ω}

theorem PositiveLimit.pull_at_stage (v:PositiveLimit b S U) (sq:S≤q) :
    pullBound reg U q=S := by
  apply (pullBound_le reg U q).antisymm
  apply le_of_not_gt
  intro H
  have E:=v.pull_high reg H le_rfl
  obtain ⟨f,L,_⟩:=((v {pullBound reg U q}).and E).exists
  exact (L.2 _ (by simp)).not_ge (sq.trans ‹q ≤ f (pullBound reg U q)›)

theorem MinimalPositive.range_lt_posNext (v:MinimalPositive a S U)
    (small:(Set.Iio a).Countable) (q':pullBound reg U q=q) (qs:q<S) : q<posNext a := by
  by_contra! C
  have P:PosCovers a (posNext a):=(posNext_spec reg small).2.1
  obtain ⟨V,J⟩:=positiveLimit_iff.mp P
  have L:PositiveLimit a S V:=fun F=>(J F).mono fun f K=>⟨K.1,fun z hz=>(K.2 _ hz).trans_le (C.trans qs.le)⟩
  have eq:pullBound reg V q=S:=by
    apply (pullBound_le reg V q).antisymm
    apply le_of_not_gt
    intro H
    obtain ⟨f,M,E⟩:=((J {pullBound reg V q}).and (L.pull_high reg H le_rfl)).exists
    exact (M.2 _ (by simp)).not_ge (C.trans E)
  have R:=v.on_range reg L q'
  rw [eq,v.free.1.pull_at_stage reg le_rfl] at R
  exact qs.ne R.symm

theorem finite_positive_test {R : (Ω → Ω) → Prop}
    (h : ∀ V, PositiveLimit a b V → ∀ᶠ f in V.toFilter, R f) :
    ∃ F, ∀ f, PosCopy a F f → (∀ x ∈ F, f x < b) → R f := by
  by_contra! e
  obtain ⟨V,w⟩ := simultaneous
    (fun F f => PosCopy a F f ∧ (∀ x ∈ F, f x < b) ∧ ¬R f)
    (fun s k => ⟨posCopy_mono_subset k.1 s,fun _ i => k.2.1 _ (s i),k.2.2⟩) e
  have v : PositiveLimit a b V := fun F => (w F).mono fun _ t => ⟨t.1,t.2.1⟩
  obtain ⟨_,k,_,_,m⟩ := ((h _ v).and (w ∅)).exists
  exact m k

/-- Removing the cap is valid at a split respected by one signed
limit. The limit furnishes a final copy preserving both sides. -/
theorem remove_positive_cap (u : PositiveLimit a S U) (q' : pullBound reg U q = q)
    (low : q < S) (R : Ω → Prop)
    (stable : ∀ y z, (y < q ↔ z < q) → R z → R y)
    (h : ∀ V, PositiveLimit a S V → ∀ᶠ f in V.toFilter, R (f x)) :
    ∃ F, x ∈ F ∧ ∀ f, PosCopy a F f → R (f x) := by
  obtain ⟨F,k⟩ := finite_positive_test h
  refine ⟨insert x F,Finset.mem_insert_self ..,fun f w => ?_⟩
  have side : ∀ᶠ g in U.toFilter, f x < q ↔ g (f x) < q := by
    rcases lt_or_ge (f x) q with t|t
    · exact (pullBound_low reg (t.trans_eq q'.symm)).mono fun _ j => iff_of_true t j
    exact (u.pull_high reg (q'.trans_lt low) (q'.le.trans t)).mono fun _ j =>
      iff_of_false t.not_gt j.not_gt
  obtain ⟨g,p,t,l⟩ := (side.and (u (F.image f))).exists
  have i (z) (o : z ∈ F) := Finset.mem_image_of_mem f o
  exact stable _ _ p (k _ (posCopy_comp le_rfl (posCopy_mono_subset w (Finset.subset_insert ..)) i t)
    (fun _ o => l _ (i _ o)))

theorem MinimalPositive.hold (v : MinimalPositive a S U) (q' : pullBound reg U q = q)
    (low : q < S) (m : pullBound reg U x < q) :
    ∃ F, x ∈ F ∧ ∀ f, PosCopy a F f → f x < q := by
  refine remove_positive_cap reg v.free.1 q' low (· < q) (fun _ _ t => t.mpr) ?_
  intro V w
  have e := v.on_range reg w q'
  exact pullBound_low reg (lt_of_not_ge fun t =>
    m.not_ge (e.ge.trans (pullBound_monotone reg U t)))

theorem MinimalPositive.guard (v : MinimalPositive a S U) (q' : pullBound reg U q = q)
    (low : q < S) (small:(Set.Iio a).Countable) (m : q < pullBound reg U x) :
    ∃ F, x ∈ F ∧ ∀ f, PosCopy a F f → q ≤ f x := by
  refine remove_positive_cap reg v.free.1 q' low (q ≤ ·)
    (fun _ _ e t => le_of_not_gt (fun h => t.not_gt (e.mp h))) ?_
  intro V w
  have e := v.on_range reg w q'
  exact w.pull_high reg (w.pull_lt_of_lt_posNext reg small (v.range_lt_posNext reg small q' low)) (le_of_not_gt fun t =>
    m.not_ge ((pullBound_monotone reg U t.le).trans e.le))

#print axioms PositiveLimit.pull_at_stage
#print axioms MinimalPositive.range_lt_posNext
#print axioms finite_positive_test
#print axioms MinimalPositive.hold
#print axioms MinimalPositive.guard
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
