import LogicUnity.CrossRepo.RealizeHullLeast

/-!
# The compiler descends to the least chart

For a fixed ground measure the same maps on its iterate work in all
pointed slot models with Laver's laws. The comparison carries and
reflects completed answers, including the final fact.
-/

namespace LogicUnity.CrossRepo.RealizeHull

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic LaverDoughertyJech

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
    {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
    (E : EmbeddingAlgebra.{0,w} ℕ) (j : E.A) {p : ℕ → ℕ}

local notation "s" => seed (M:=U)

open RealizeQiLeast (numbers image_mono)
open RealizeBranches (AtLimit pointCode)

variable {E} {C : ComposeLaws E} (j : E.A) (L : Laver E C)
variable (H : Leveled)

include L in
theorem restrict_code (a : Code) (x : IterUlt U) :
    D.onMap E (eval C j a) (base D E j x) =
      base D E j (shift U _ (image_mono H a) x) :=
  D.actOld (strict E j) (E.act_strictMono _) _ (RealizeQiUniversality.action H j L a) x

include L in
theorem cut (a : Code) :
    D.onCut E (eval C j a) = base D E j (s (index H a)) := by
  rw [Representation.onCut,critical H j L,point]

include L in
theorem restrict_answer (a : Code) (z : IterUlt U) (xs us : List (IterUlt U)) (l : ℕ) :
    let f := base D E j
    let g := shift U _ (image_mono H a)
    let h := D.onMap E (eval C j a)
    Answered h (f z) (xs.map f) l (us.map f) ↔ Answered g z xs l us := by
  intro f g h
  have t : (us.map f).map h = (us.map g).map f := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x _ => restrict_code D j L H a x
  rw [Answered,Answered,t,List.length_map]
  exact (elementary D E j).complete _ _ _ _ _

def Program (C : ComposeLaws E) (j : E.A) (V : Set Y) : Prop :=
  Set.range (D.observe E j) ⊆ V ∧ ∀ a, Set.MapsTo (D.onMap E (eval C j a)) V V

theorem code_closed {V : Set Y} (h : Program D C j V) : Closed D E j V := by
  refine ⟨h.1 ⟨_,rfl⟩,fun a => ?_⟩
  have e := h.2 (RealizeQiComparison.pure a)
  rwa [eval_pure] at e

include L in
theorem program : Program D C j (Set.range (base D E j)) := by
  refine ⟨contains D E j,?_⟩
  rintro a _ ⟨x,rfl⟩
  exact ⟨_,(restrict_code D j L (levels E j) a x).symm⟩

include L in
theorem least_program :
    IsLeast {V | Chart D V ∧ Program D C j V} (Set.range (base D E j)) :=
  ⟨⟨⟨_,strict E j,rfl⟩,program D j L⟩,fun _ h => (least D E j).2 ⟨h.1,code_closed D j h.2⟩⟩

include L in
theorem read (t : ℕ → Code) {p : ℕ → ℕ} (e : ∀ i, p i = pin C j (t i)) :
    p = gamma E j ∘ (index H ∘ t) :=
  funext fun i => (e i).trans (critical H j L _)

include L in
theorem via_base (t : ℕ → Code) (m : StrictMono p) (e : ∀ i, p i = pin C j (t i)) :
    ∃ m' : StrictMono (index H ∘ t),
      D.includeOld m = base D E j ∘ shift U _ m' := by
  have a := read j L H t e
  have b : StrictMono (index H ∘ t) := by
    rw [a] at m
    exact fun _ _ l => (strict E j).lt_iff_lt.mp (m l)
  exact ⟨b,((D.factor m (strict E j) b).mpr a.symm).symm⟩

variable {P : Pat} {T : Deck}
include L in
theorem tape (h : Realized C j P T) :
    ∃ m : StrictMono (numbers H T),
      D.includeOld h.mono = base D E j ∘ shift U _ m :=
  via_base D j L H T.1 _ fun _ => rfl

include L in
theorem branch (h : AtLimit C j P T) :
    ∃ m : StrictMono (index H ∘ pointCode P T),
      D.includeOld h.mono = base D E j ∘ shift U _ m :=
  via_base D j L H _ _ fun _ => rfl

end LogicUnity.CrossRepo.RealizeHull

#print axioms LogicUnity.CrossRepo.RealizeHull.restrict_code
#print axioms LogicUnity.CrossRepo.RealizeHull.cut
#print axioms LogicUnity.CrossRepo.RealizeHull.restrict_answer
#print axioms LogicUnity.CrossRepo.RealizeHull.least_program
#print axioms LogicUnity.CrossRepo.RealizeHull.via_base
#print axioms LogicUnity.CrossRepo.RealizeHull.tape
#print axioms LogicUnity.CrossRepo.RealizeHull.branch
