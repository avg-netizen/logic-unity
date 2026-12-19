import LogicUnity.CrossRepo.RealizeIntervalTransfer

/-!
# Exact strength for each starting point, old measure and mixed omega target

On the uniform iterate even arbitrarily sparse tests on the dyadic
critical cuts have the same existence strength as the full extension.
-/

namespace LogicUnity.CrossRepo.RealizeIntervals

open LogicUnity.TrackA AppRibbonCopy LaverFBridge RealizeAbstractTables
open RealizeLaverLists SubtleOmega MixedIter FactLogic LaverDoughertyJech

universe u v w
open RealizePair RealizeGround AppDyadicCritical RealizeClosedShifts
open TriplesMeasureSeeds (IterUlt shift)
open AlgebraBetweenSeedObstruction (kMap)
open JointPins (up)
open ImageMover (MoverI)

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
  {S : ℕ → NormalMeasure Ω} {U : NormalMeasure Ω}
  {Y : Type u} [LinearOrder Y] [WellFoundedLT Y] (e : Y ≃o Ult S)

theorem to_iterate : Elementary e :=
  fun φ x => (MeasuresAgree.sat_iso e (fun y => by
    obtain ⟨i,l⟩ := above e y
    exact ⟨_,l⟩) φ x).symm

theorem from_iterate : Elementary e.symm :=
  fun φ x => (MeasuresAgree.sat_iso e.symm (fun y => by
    obtain ⟨i,l⟩ := above (OrderIso.refl (Ult S)) y
    exact ⟨_,l⟩) φ x).symm

noncomputable def transfer (D : Representation U (Ult S)) : Representation U Y where
  into := e.symm ∘ D.into
  push f m := e.symm ∘ D.push f m ∘ e
  incl := (from_iterate e).comp D.incl
  cofinal y := by
    obtain ⟨x,l⟩ := D.cofinal (e y)
    exact ⟨x,e.lt_symm_apply.mpr l⟩
  el m := (from_iterate e).comp ((D.el m).comp (to_iterate e))
  commute m x := by simp only [Function.comp_apply,OrderIso.apply_symm_apply,D.commute]
  mul m n x := by simp only [Function.comp_apply,OrderIso.apply_symm_apply,D.mul]
  low m i a y l := by
    simp only [Function.comp_apply] at l ⊢
    rw [D.low m a _ (e.lt_symm_apply.mp l),OrderIso.symm_apply_apply]

variable {p : ℕ} {o : Orbit ℕ}

theorem reads_transfer (h : Supply S o) :
    RealizeHull.Reads (transfer e h.representation) e := by
  have a : e ∘ (transfer e h.representation).into ∘ (prefixIso (S o.first)).symm =
      OrderIso.refl (Ult S) ∘ h.representation.into ∘ (prefixIso (S o.first)).symm := by
    funext x
    simp [transfer]
  unfold RealizeHull.Reads
  rw [a]
  exact h.reads

theorem acts_transfer (h : Supply S o) (B : EmbeddingAlgebra.{0,0} ℕ) :
    Compatible e ((transfer e h.representation).onAlgebra B) := by
  intro a
  let D := transfer e h.representation
  have t : e ∘ D.onMap B a ∘ e.symm = h.push _ (B.act_strictMono a) := by
    funext x
    simp only [D,Representation.onMap,transfer,Function.comp_apply,OrderIso.apply_symm_apply]
    rfl
  change Commutes S S (e ∘ D.onMap B a ∘ e.symm)
  rw [t]
  exact h.commutes _

theorem full_iff : FullAt e U p ↔ FTotal ∧ RecursAt S p ∧ S p = U := by
  constructor
  · intro h
    exact ⟨h.model.necessary.1,h.model.necessary.2,h.label⟩
  rintro ⟨f,r,rfl⟩
  obtain ⟨o,rfl,h⟩ := supply_iff.mp r
  refine construct (transfer e h.representation) (reads_transfer e h) (acts_transfer e h) ?_ f
  exact congrArg e.symm (h.axis 0)

theorem model_iff : ModelAt e p ↔ FTotal ∧ RecursAt S p :=
  ⟨ModelAt.necessary,fun h => ((full_iff e (U:=S p)).mpr ⟨h.1,h.2,rfl⟩).model⟩

theorem any_iff :
    (∃ E : EmbeddingAlgebra.{u,0} Y, Nonempty E.A ∧ Compatible e E) ↔ FTotal ∧ Recurs S := by
  constructor
  · rintro ⟨E,⟨j⟩,h⟩
    obtain ⟨p,t⟩ := h.crit_mark j
    obtain ⟨f,a⟩ := (model_iff e (p:=p)).mp ⟨E,j,h,t.symm⟩
    exact ⟨f,p,a⟩
  rintro ⟨f,p,a⟩
  obtain ⟨E,j,h,_⟩ := (model_iff e).mpr ⟨f,a⟩
  exact ⟨E,⟨j⟩,h⟩

theorem old_measure_iff :
    (∃ p, FullAt e U p) ↔ FTotal ∧ Recurs S ∧ ∀ n, ∃ k > n, S k = U := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨f,r,e⟩ := (full_iff _).mp h
    refine ⟨f,⟨p,r⟩,fun n => ?_⟩
    obtain ⟨k,l,t⟩ := later r le_rfl n
    exact ⟨k,l,t.trans e⟩
  rintro ⟨f,⟨p,r⟩,a⟩
  obtain ⟨k,l,w⟩ := a p
  exact ⟨k,(full_iff e).mpr ⟨f,fun i b => r i (l.le.trans b),w⟩⟩

theorem uniform_full (U : NormalMeasure Ω) (p : ℕ) :
    FullAt (prefixIso U) U p ↔ FTotal := by
  rw [full_iff]
  exact ⟨And.left,fun f => ⟨f,fun i _ => ⟨i+1,by omega,rfl⟩,rfl⟩⟩

theorem uniform_sparse (U : NormalMeasure Ω) :
    (∃ (E : EmbeddingAlgebra.{u,0} (IterUlt U)) (j : E.A), DyadicCuts (prefixIso U) E j) ↔
      FTotal := by
  refine ⟨by rintro ⟨E,j,h⟩; exact forces _ E j h,fun f => ?_⟩
  obtain ⟨B,j,c,_⟩ := ((uniform_full U 0).mpr f).model
  exact ⟨B,j,by_actions _ _ _ (by_all _ _ _ c)⟩

end LogicUnity.CrossRepo.RealizeIntervals

#print axioms LogicUnity.CrossRepo.RealizeIntervals.transfer
#print axioms LogicUnity.CrossRepo.RealizeIntervals.reads_transfer
#print axioms LogicUnity.CrossRepo.RealizeIntervals.acts_transfer
#print axioms LogicUnity.CrossRepo.RealizeIntervals.full_iff
#print axioms LogicUnity.CrossRepo.RealizeIntervals.model_iff
#print axioms LogicUnity.CrossRepo.RealizeIntervals.any_iff
#print axioms LogicUnity.CrossRepo.RealizeIntervals.old_measure_iff
#print axioms LogicUnity.CrossRepo.RealizeIntervals.uniform_full
#print axioms LogicUnity.CrossRepo.RealizeIntervals.uniform_sparse
