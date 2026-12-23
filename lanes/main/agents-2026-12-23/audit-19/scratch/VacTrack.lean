import LogicUnity.CrossRepo.RoadCrossRootMainTrackStatement

/-! Audit 19, `track-a`: what `Common` and `Laws` say. -/
namespace LogicUnity.CrossRepo.MainTrack.Audit19
set_option autoImplicit false
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
attribute [local instance] Ultrafilter.semigroup
universe u v
variable {H : Leveled}

theorem self_map (F : Family.{u}) (T : Laws H F) : IsMap F F id :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => T.equiv.refl _, fun _ _ => T.equiv.refl _,
    fun _ => T.equiv.refl _, fun _ => rfl, fun _ _ _ => Iff.rfl⟩

/-- `Common` says nothing about the families together: it holds iff it holds for each family alone. -/
theorem common_single {ι : Type v} (F : ι → Family.{u}) :
    Common H F ↔ ∀ i, Common H (fun _ : Unit => F i) := by
  simp only [common_iff]; exact ⟨fun h i _ => h i, fun h i => h i ()⟩

/-- Every family with the laws contains the marks: it lies between `points` and `critical`. -/
theorem marks_in {F : Family.{u}} (T : Laws H F) : IsMap (points H) F F.mark :=
  IsMap.cancel (critical_laws H) (points_map H) T.into_map fun n => T.into_map.mark n

/-- Supports and fresh products are determined by the other data. -/
theorem supp_forced {F : Family.{u}} (T : Laws H F) (s : F.Name → Set ℕ) (r : F.Name → F.Name → F.Name → Prop)
    (T' : Laws H { F with supp := s, fresh := r }) : s = F.supp ∧ r = F.fresh := by
  refine ⟨funext fun x => Set.ext fun i => (T'.supp_iff x i).trans (T.supp_iff x i).symm, ?_⟩
  funext x y z
  exact propext ((T'.fresh_iff x y z).trans (T.fresh_iff x y z).symm)

/-- A map from the critical names to one of the other three families exists iff the open question has the answer yes. -/
theorem back_iff (k : {k : Kind // k ≠ .dilators}) :
    (∃ f, IsMap (critical H) (three H k) f) ↔ Limit.Exact (D := initial H) (root H) := by
  have marks (x : (three H k).Name) : ∃ n, (three H k).same x ((three H k).mark n) := by
    obtain ⟨k, h⟩ := k
    cases k with
    | patterns => exact pins_marks H x
    | tables => exact tables_marks H x
    | idempotents => exact idempotents_marks H x
    | dilators => exact (h rfl).elim
  have T := four_laws H k.val
  constructor
  · rintro ⟨f, m⟩
    apply (Limit.onto_iff (D := initial H) (root H)).mp
    intro y
    obtain ⟨n, e⟩ := marks (f y)
    exact ⟨n, Eq.symm ((m.same _ _).mp (T.equiv.trans e (T.equiv.symm (m.mark n))))⟩
  · intro h
    have on := (Limit.onto_iff (D := initial H) (root H)).mpr h
    choose g hg using on
    exact ⟨fun y => (three H k).mark (g y), IsMap.cancel (critical_laws H) (self_map _ (critical_laws H))
      T.into_map fun y => (T.into_map.mark (g y)).trans (hg y)⟩

/-- `fresh_not_disjoint` uses only that P*P = P and that the number is not 0; critical names play no other part. -/
theorem no_sum (c : (idempotents H).Name → ℕ) (pos : ∀ P, 0 < c P) :
    ¬ ∀ P Q R : (idempotents H).Name, R.val = P.val * Q.val → c R = c P + c Q := by
  intro h
  let P := (idempotents H).mark 0
  have k := h P P P P.property.1.2.symm
  have := pos P
  omega

end LogicUnity.CrossRepo.MainTrack.Audit19
#print axioms LogicUnity.CrossRepo.MainTrack.Audit19.back_iff
#print axioms LogicUnity.CrossRepo.MainTrack.Audit19.marks_in
#print axioms LogicUnity.CrossRepo.MainTrack.Audit19.supp_forced
