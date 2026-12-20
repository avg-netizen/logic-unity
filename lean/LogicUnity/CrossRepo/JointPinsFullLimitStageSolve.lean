import LogicUnity.CrossRepo.JointPinsFullLimitStageQuery

/-!
Exact finite realization in the presence of the Laver laws.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
namespace Stages
universe u₀ u₁ u₂ u₃
variable {P : Type u₀} {Q : Type u₁} {R : Type u₂} {T : Type u₃}
variable {C : ComposeLaws D} (l : Laver D C)
open RealizeQiUniversality (initial root ops build)
open RealizeQiLeast (initial_gamma)
variable {α : Type u₀} [LinearOrder α] [WellFoundedLT α] {B : EmbeddingAlgebra.{u₀,u₁} α}
variable {r : Finset X → B.A} (L : Leveled)
local notation "j₀" => root L
local notation "D₀" => initial L
open RealizeQiComparison (numeral index_numeral)
local notation "codeIndex" => RealizeQiComparison.index
variable {J : ComposeLaws B} (v : Roots B r) (law : Laver B J)
variable {U V : Finset X}
def fieldOf (d : List (Query X)) := d.foldr (fun q F => q.scope ∪ F) ∅

theorem fieldOf_mem {d : List (Query X)} {q : Query X} (m : q ∈ d) :
    q.scope ⊆ fieldOf d := by
  induction d with
  | nil => simp at m
  | cons a d ih =>
    rw [fieldOf,List.foldr_cons]
    rcases List.mem_cons.mp m with rfl|i
    · exact Finset.subset_union_left
    exact (ih i).trans Finset.subset_union_right

def checkAt (L : Leveled) (U : Finset X) (d : List (Query X)) :=
  d.all (Query.accept L U)

def solve (L : Leveled) (d : List (Query X)) := checkAt L (fieldOf d) d

def Realizes (J : ComposeLaws B) (r : Finset X → B.A) (d : List (Query X)) :=
  ∀ q ∈ d, Query.met J r q

variable {d : List (Query X)}

include law in
theorem checkAt_iff (h : Window B r U) (m : fieldOf d ⊆ U) :
    checkAt L U d = true ↔ Realizes J r d := by
  rw [checkAt,List.all_eq_true]
  exact forall_congr' fun _ => forall_congr' fun u => Query.accepts L law h ((fieldOf_mem u).trans m)

include law in
theorem solve_iff (h : Window B r (fieldOf d)) :
    solve L d = true ↔ Realizes J r d :=
  checkAt_iff L law h (Finset.Subset.refl _)

include law in
theorem Roots.recognizes (h : Roots B r) (d : List (Query X)) :
    solve L d = true ↔ Realizes J r d := solve_iff L law (h.window _)

theorem recognize (d : List (Query X)) :
    solve L d = true ↔ ∃ (D : EmbeddingAlgebra.{0,0} ℕ) (C : ComposeLaws D) (f : Finset X → D.A),
      Laver D C ∧ Window D f (fieldOf d) ∧ Realizes C f d := by
  constructor
  · intro q
    have w : Laver D₀ (ops L) := RealizeLaverLists.laver _
    have h := down_window (B:=D₀) j₀ (fieldOf d)
    exact ⟨D₀,ops L,_,w,h,(solve_iff L w h).mp q⟩
  rintro ⟨D,C,f,l,h,g⟩
  exact (solve_iff L l h).mpr g

theorem stable (m : fieldOf d ⊆ U) : checkAt L U d = solve L d := by
  have w : Laver D₀ (ops L) := RealizeLaverLists.laver _
  have h := down_window (B:=D₀) j₀ U
  exact Bool.eq_iff_iff.mpr ((checkAt_iff L w h m).trans (solve_iff L w (h.restrict m)).symm)

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.fieldOf_mem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.checkAt_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.solve_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Roots.recognizes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.recognize
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.stable
