import LogicUnity.CrossRepo.RealizeDirectWalk

/-!
# Residual finiteness is exactly the small-target comparison criterion

The comparison is an explicit order isomorphism intertwining all
stage maps, motions and answers. Conversely even an order embedding of
the limit into the original iterate forces residual finiteness.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open MixedIter RealizeOrderLimit SubtleOmega FactLogic ImageMover CompletionLos
open LogicUnity.TrackA AppRibbonCopy RealizeDyadicSlots
open TriplesMeasureSeeds (IterUlt)
universe u

namespace Series
variable (C : Series)

variable {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)

theorem small_exists (b : Bounded C.f) :
    ∃ e : C.Target U ≃o IterUlt U, ∀ i x, e (C.send U i x) = liftR U (leg_regular b i) x := by
  obtain ⟨G,⟨m,t⟩,_⟩ := into_order_colimit U C.slotSteps (fun i => liftR U (leg_regular b i))
    (liftR_compatible U C.reg b) (fun _ => liftR_mono U _)
  have g : Function.Surjective G := by
    intro z
    obtain ⟨i,x,rfl⟩ := liftR_full U b z
    exact ⟨_,t i x⟩
  exact ⟨StrictMono.orderIsoOfSurjective G m g,t⟩

noncomputable def small (b : Bounded C.f) := (C.small_exists U b).choose

theorem small_send (b : Bounded C.f) (i : ℕ) (x : IterUlt U) :
    C.small U b (C.send U i x) = liftR U (leg_regular b i) x := (C.small_exists U b).choose_spec i x

theorem bounded_leg (b : Bounded C.f) (i : ℕ) : infinity C.f i = RealizeLaverLimit.leg b i :=
  tendsto_nhds_unique (all_forward _ _) (towards b i)

theorem regular_completion (b : Bounded C.f) (p : C.Motion) :
    Regular (C.completion p.val) := by
  obtain ⟨i,x,e⟩ := C.covered p.val
  rw [←e,completion_put,C.bounded_leg b i]
  exact (regular_app (leg_regular b i)).mpr (C.regular_of_name e).1

theorem small_move (b : Bounded C.f) (p : C.Motion) (q : C.Target U) :
    C.small U b (C.move U p q) =
      liftR U (C.regular_completion b p) (C.small U b q) := by
  obtain ⟨i,x,z,e,rfl⟩ := C.shared U p q
  rw [C.move_stage U e,small_send,small_send]
  have r := (C.regular_of_name e).1
  have t : C.completion p.val = app (RealizeLaverLimit.leg b i) x := by
    rw [←e,completion_put,C.bounded_leg b i]
  rw [liftR_equal U _ ((regular_app (leg_regular b i)).mpr r) t]
  exact (liftR_app _ _ _ _).symm

variable [WellFoundedLT Ω]

theorem small_iff : Nonempty (C.Target U ↪o IterUlt U) ↔ C.ResiduallyFinite := by
  rw [residual_iff]
  constructor
  · rintro ⟨G⟩
    refine (liftR_cocone U C.reg).mp ⟨fun i => G ∘ (C.send U i),
      fun i => G.strictMono.comp (C.send U i).strictMono,fun i x => ?_⟩
    exact congrArg G (into_compatible U C.slotSteps i x)
  · exact fun b => ⟨(C.small U b).toOrderEmbedding⟩

theorem iso_iff : Nonempty (C.Target U ≃o IterUlt U) ↔ C.ResiduallyFinite :=
  ⟨fun ⟨e⟩ => (C.small_iff U).mp ⟨e.toOrderEmbedding⟩,
    fun h => ⟨C.small U (C.residual_iff.mp h)⟩⟩

variable [WellFoundedLT C.Slots]

theorem small_elementary (b : Bounded C.f) : Elementary (C.small U b) := by
  have m (x : IterUlt U) : ∃ y, x < y := by
    refine Quotient.inductionOn x fun a => ?_
    exact ⟨_,TriplesMeasureSeeds.arity_le_lt_seed U a.fn⟩
  have d (x : C.Target U) : ∃ y, x < y := by
    obtain ⟨y,h⟩ := m (C.small U b x)
    exact ⟨(C.small U b).symm y,(C.small U b).lt_symm_apply.mpr h⟩
  exact fun φ v => (MeasuresAgree.sat_iso (C.small U b) d φ v).symm

theorem small_answer (b : Bounded C.f) (p : C.Motion) (q : C.Target U)
    (xs us : List (C.Target U)) (l : ℕ) :
    let e := C.small U b
    let g := liftR U (C.regular_completion b p)
    (Answer (BelowR Fact (e q)) (xs.map e) l (us.map e) ((us.map e).map g) ∧
      Fact (fList (xs.map e) (us.map e) ((us.map e).map g) l) (l + us.length)) ↔
    (Answer (BelowR Fact q) xs l us (us.map (C.move U p)) ∧
      Fact (fList xs us (us.map (C.move U p)) l) (l + us.length)) := by
  intro e g
  have a : (us.map e).map g = (us.map (C.move U p)).map e := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun z _ => (C.small_move U b p z).symm
  rw [a]
  exact (C.small_elementary U b).complete _ _ _ _ _

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.small_send
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.small_move
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.small_iff
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.iso_iff
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.small_elementary
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.small_answer
