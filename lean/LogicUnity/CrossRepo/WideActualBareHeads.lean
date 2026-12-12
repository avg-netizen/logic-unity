import LogicUnity.CrossRepo.WideCroppedHeadHistory

/-! For a valid older target the last first row is a
decoration, not part of the bare body. Take the literal
interval from its anchor to the row preceding it. -/
namespace LogicUnity.CrossRepo.WideActualBareHeads

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeCapsulePhase WideNativeCapsuleCountdown
open LogicUnity.CrossRepo.WideNativeReachableCapsules WideNativeCompanionExit
open LogicUnity.CrossRepo.WideOuterHeadTail WideOuterHeadPhase WideOuterHeadBody WideOuterHeadRank
open LogicUnity.CrossRepo.WideCroppedHeadHistory WideHeadRowTrace WideNativeEmptyLead
open LogicUnity.CrossRepo.RawBLPWellFormed RawMacroLeaves RawLiteralReach

theorem prefix_before_first_valid {h d : ℕ} (F : Phase h d) (target : Valid (headTarget F)) :
    Valid F.prefixRows ∧ Valid F.firstPrefix ∧ Stable F.prefixRows := by
  have cut : F.prefixRows<+:F.firstPrefix := List.prefix_append ..
  have step : F.firstPrefix<+:headTarget F := List.prefix_append ..
  have lg : 2≤F.prefixRows.length := by have := F.addr; have := F.old; have := F.ordered; omega
  have baseOld := shorter_prefix F.baseFirst cut (by change 2≤F.prefixRows.length; exact lg)
  have v := target.prefix F.baseFirst step
  have w := v.prefix baseOld cut
  exact ⟨w,v,stable_prefix cut w v F.stable⟩

def bareBody {h d : ℕ} (F : Phase h d) (target : Valid (headTarget F)) : Body h d := by
  let U := F.prefixRows.take (F.a-1)
  let W := F.prefixRows.drop (F.a-1)
  have len : F.a≤F.prefixRows.length := by have := F.ordered; have := F.addr; omega
  have old := F.old
  have eq : U++W=F.prefixRows := List.take_append_drop ..
  have good := prefix_before_first_valid F target
  have cut : F.prefixRows<+:F.firstPrefix := List.prefix_append ..
  have first := firstTrace_crop F.firstTrace cut (by have := F.firstBelow; omega)
  have lead := leadTrace_crop F.leadTrace cut (by have := F.leadCut; have := F.leadBelow; omega)
  refine ⟨U,W,phaseHead F,?_,?_,eq.symm ▸ good.1,eq.symm ▸ good.2.2,?_,?_⟩
  · change U.length+1=F.a
    simp only [U,List.length_take]
    omega
  · simp only [W,List.length_drop]
    omega
  · change RowTrace (U++W) F.s F.t d
    rwa [eq]
  · change LeadTrace (U++W) F.g F.l F.p h
    rwa [eq]

theorem bareBody_prefix {h d : ℕ} (F : Phase h d) (target : Valid (headTarget F)) :
    (bareBody F target).prefix=F.prefixRows := List.take_append_drop ..

theorem valid_target_iff_bare {h d : ℕ} (F : Phase h d) (valid : Valid (headTarget F)) :
    Ranked (headTarget F) ↔ BareTargets (bareBody F valid) (headTarget F) := by
  constructor
  · intro h D r seen
    exact seen.ranked h
  · intro all
    have on : BuiltOn F F.prefixRows [] := by simp [BuiltOn,Head.tape]
    refine target_ranked on (B:=0) (by intro x hx; simp at hx) ?_ (.refl _)
    intro z _ path
    let C := bareBody F valid
    have gateEq : gate (phaseHead F) F.prefixRows z=C.state z := by
      have e : C.prefix=F.prefixRows := bareBody_prefix F valid
      unfold Body.state
      rw [e]
      rfl
    rw [gateEq] at path ⊢
    exact ranked_from_bare C valid all C z (C.reads_rfl) path

def ActualBareTargets : Prop :=
  ∀ i : AllNativeCompanions,∀ h d (F : Phase h d),
    Reaches i.2.2.1 (headTarget F)→
    ∀ valid : Valid (headTarget F),BareTargets (bareBody F valid) (headTarget F)

def ActualOlderValidity : Prop :=
  ∀ i : AllNativeCompanions,∀ h d (F : Phase h d),
    Reaches i.2.2.1 (headTarget F)→Valid (headTarget F)

theorem seed_iff_actual_bare (valid : ActualOlderValidity) :
    Ranked WideCompletionWord.seed ↔ ActualBareTargets := by
  rw [seed_iff_older_targets]
  constructor
  · intro H i h d F path v
    exact (valid_target_iff_bare F v).mp (H i h d F path)
  · intro H i h d F path
    let v := valid i h d F path
    exact (valid_target_iff_bare F v).mpr (H i h d F path v)

theorem older_valid_from_companions (valid : ∀ i : AllNativeCompanions,Valid i.2.2.1) :
    ActualOlderValidity := by
  intro i h d F path
  exact reaches_valid path (valid i)

end LogicUnity.CrossRepo.WideActualBareHeads

#print axioms LogicUnity.CrossRepo.WideActualBareHeads.seed_iff_actual_bare
