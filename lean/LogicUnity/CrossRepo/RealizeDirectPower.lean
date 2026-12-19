import LogicUnity.CrossRepo.RealizePowerAlgebra
import LogicUnity.CrossRepo.RealizeCountableUlt

/-!
# The direct-limit action on the actual ultrapower

Every regular motion acts uniquely by the shifts of all its stage
representatives. Faithfulness does not require well-foundedness.
When the slot order is well founded these are elementary movers, and
a prescribed completion answer is transported by every stage map.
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

abbrev Target := Power U C.Slots
noncomputable def send (i : ℕ) := into U C.slotSteps i
noncomputable def orderMap (p : C.Motion) : C.Slots ↪o C.Slots :=
  OrderEmbedding.ofStrictMono _ (C.act_mono p)

noncomputable def move (p : C.Motion) (x : C.Target U) : C.Target U :=
  liftIndex U (C.orderMap p) x

theorem move_stage {p : C.Motion} {i : ℕ} {x : Point} (e : C.put i x = p.val)
    (z : IterUlt U) : C.move U p (C.send U i z) =
    C.send U i (liftR U (C.regular_of_name e).1 z) := by
  let r := (C.regular_of_name e).1
  have a : (inclusion C.slotSteps i).trans (C.orderMap p) =
      (OrderEmbedding.ofStrictMono _ (render_mono r)).trans (inclusion C.slotSteps i) :=
    DFunLike.ext _ _ (C.act_stage e)
  change liftIndex U (C.orderMap p) (liftIndex U (inclusion C.slotSteps i) (prefixIso U z)) =
    liftIndex U (inclusion C.slotSteps i) (prefixIso U (liftR U r z))
  rw [liftR,prefix_shift,←lift_comp,←lift_comp,a]

theorem shared (p : C.Motion) (q : C.Target U) :
    ∃ i x z, C.put i x = p.val ∧ C.send U i z = q := by
  obtain ⟨i,x,e⟩ := C.covered p.val
  obtain ⟨j,z,t⟩ := into_full U C.slotSteps q
  obtain ⟨m,y,w,f,g⟩ := common C.consistent (into_compatible U C.slotSteps) i j x z
  exact ⟨m,y,w,f.trans e,g.trans t⟩

theorem move_unique (p : C.Motion) :
    ∃! F : C.Target U → C.Target U, ∀ i x (e : C.put i x = p.val) z,
      F (C.send U i z) = C.send U i (liftR U (C.regular_of_name e).1 z) := by
  refine ⟨C.move U p,fun _ _ e z => C.move_stage U e z,fun F h => ?_⟩
  funext q
  obtain ⟨i,x,z,e,rfl⟩ := C.shared U p q
  exact (h _ _ e _).trans (C.move_stage U e z).symm

theorem move_faithful : Function.Injective (C.move U) := by
  intro p q e
  have h : C.orderMap p = C.orderMap q :=
    (lift_faithful U).mp (DFunLike.ext _ _ (congrFun e))
  exact C.act_faithful (funext (fun i => DFunLike.congr_fun h i))

theorem move_app (p q : C.Motion) (x : C.Target U) :
    C.move U (C.applyMotion p q) (C.move U p x) = C.move U p (C.move U q x) := by
  have e : (C.orderMap p).trans (C.orderMap (C.applyMotion p q)) =
      (C.orderMap q).trans (C.orderMap p) := DFunLike.ext _ _ (C.act_app p q)
  unfold move
  rw [←lift_comp,←lift_comp,e]

theorem move_comp (p q : C.Motion) (x : C.Target U) :
    C.move U (C.composeMotion p q) x = C.move U p (C.move U q x) := by
  have e : C.orderMap (C.composeMotion p q) = (C.orderMap q).trans (C.orderMap p) :=
    DFunLike.ext _ _ (C.act_comp p q)
  unfold move
  rw [←lift_comp,e]

noncomputable def moved (p : C.Motion) := seed (uniform U C.Slots) (C.first p)

theorem first_stage {p : C.Motion} {i : ℕ} {x : Point} (e : C.put i x = p.val)
    {k : ℕ} (t : At x k) : C.first p = C.atSlot i (start k) := by
  rw [first,C.critical_name e t,←C.put_top i,place_at,address_value]
  change C.atSlot i (start k + (2^k-2^k)) = _
  rw [Nat.sub_self,add_zero]

theorem moved_stage {p : C.Motion} {i : ℕ} {x : Point} (e : C.put i x = p.val)
    {k : ℕ} (t : At x k) : C.moved U p = C.send U i (TriplesMeasureSeeds.seed (start k)) := by
  rw [moved,C.first_stage e t,send,into_seed]
  rfl

variable [WellFoundedLT Ω] [WellFoundedLT C.Slots]

theorem move_elementary (p : C.Motion) : Elementary (C.move U p) :=
  RealizePowerAlgebra.elementary U C.algebra p

theorem move_mover (p : C.Motion) : MoverI (C.move U p) (C.moved U p) :=
  RealizePowerAlgebra.mover U C.algebra p

noncomputable abbrev targetAlgebra := RealizePowerAlgebra.lift U C.algebra
noncomputable abbrev targetComp := RealizePowerAlgebra.liftComp U C.algebra C.compositions

theorem send_answer {p : C.Motion} {i : ℕ} {x : Point} (e : C.put i x = p.val)
    (z : IterUlt U) (xs us : List (IterUlt U)) (l : ℕ) :
    let f := C.send U i
    let g := liftR U (C.regular_of_name e).1
    let h := C.move U p
    (Answer (BelowR Fact (f z)) (xs.map f) l (us.map f) ((us.map f).map h) ∧
      Fact (fList (xs.map f) (us.map f) ((us.map f).map h) l) (l + us.length)) ↔
    (Answer (BelowR Fact z) xs l us (us.map g) ∧ Fact (fList xs us (us.map g) l) (l + us.length)) := by
  intro f g h
  have a : (us.map f).map h = (us.map g).map f := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun y _ => C.move_stage U e y
  rw [a]
  exact RealizeOrderLimit.completion U C.slotSteps i z xs us _ l

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.move_stage
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.move_unique
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.move_faithful
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.move_app
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.move_comp
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.moved_stage
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.move_elementary
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.move_mover
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.send_answer
