import LogicUnity.CrossRepo.RealizeDirectRight
import LogicUnity.CrossRepo.RealizeDirectVisible

/-!
# The intrinsic Laver–Steel test is equivalent to a well-ordered slot limit

At a fixed level, checking activity on the output instead of the input
does not change well-foundedness. The critical order needs no separate
assumption. Every strict initial segment embeds into a single block via
the labels themselves.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

namespace Series
variable (C : Series)


theorem right_iff_steel (k : C.Levels) : WellFounded (C.Right k) ↔ WellFounded (C.Steel k) := by
  constructor
  · intro h
    have e (x) : C.Live k x → Acc (C.Steel k) x := by
      induction x using h.induction with
      | h x ih =>
        intro a
        exact .intro _ fun y r => ih y ⟨a,r.2⟩ r.1
    exact ⟨fun _ => .intro _ fun y r => e y r.1⟩
  · intro h
    constructor
    intro x
    induction x using h.induction with
    | h x ih =>
      constructor
      intro y r
      by_cases l : C.Live k y
      · exact ih y ⟨l,r.2⟩
      · exact .intro _ fun _ a => (l a.1).elim

theorem label_step {a b k : C.Levels} (u : a < b) (v : b < k) :
    C.Right k (C.label a) (C.label b) := by
  refine ⟨fun e => v.not_ge ((C.compare_labels _ _).mp e),C.label a,?_⟩
  rw [C.label_drop u]

theorem acc_level (k : C.Levels) (t : WellFounded (C.Steel k)) : Acc (· < ·) k := by
  have g (x : C.Space) : ∀ a < k, C.label a = x → Acc (· < ·) a := by
    induction x using ((C.right_iff_steel k).mpr t).induction with
    | h x ih =>
      rintro a l rfl
      exact .intro _ fun b e => ih _ (C.label_step e l) b (e.trans l) rfl
  exact .intro _ fun a h => g _ a h rfl

theorem level_order (t : ∀ k, WellFounded (C.Steel k)) : WellFoundedLT C.Levels :=
  ⟨⟨fun k => C.acc_level k (t k)⟩⟩

theorem steel_of_slots (h : WellFoundedLT C.Slots) (k : C.Levels) : WellFounded (C.Steel k) :=
  (C.right_iff_steel k).mp (Subrelation.wf (fun {_ _} t => C.right_less t)
    (InvImage.wf (C.place k) wellFounded_lt))

theorem slots_of_steel (t : ∀ k, WellFounded (C.Steel k)) : WellFoundedLT C.Slots := by
  letI := C.level_order t
  have w : WellFounded (fun a b : C.Levels => a < b) := wellFounded_lt
  have e (k : C.Levels) : ∀ x, Acc (· < ·) (C.place k x) := by
    induction k using w.induction with
    | h k ih =>
      intro x
      induction x using ((C.right_iff_steel k).mpr (t k)).transGen.induction with
      | h x g =>
        constructor
        intro s l
        obtain ⟨j,y,rfl⟩ := C.place_hits s
        rcases (C.order_test _ _ _ _).mp l with a|⟨rfl,b⟩
        · exact ih j a y
        · exact g _ b
  refine ⟨⟨fun s => ?_⟩⟩
  obtain ⟨k,x,rfl⟩ := C.place_hits s
  exact e _ _

theorem steel_iff : (∀ k, WellFounded (C.Steel k)) ↔ WellFoundedLT C.Slots :=
  ⟨C.slots_of_steel,C.steel_of_slots⟩

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.right_iff_steel
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.acc_level
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.level_order
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.steel_iff
