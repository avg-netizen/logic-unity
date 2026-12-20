import LogicUnity.CrossRepo.JointPinsCardinalBaseSchedule

/-!
# Simultaneous ground actions with prescribed critical sequences

One set of measure one works for all increasing sequences and all
prescribed spacings. On the whole original well-order, the
extension agrees literally at the chosen labels, preserves both
signs and both mover structures, and respects all compositions.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

open ImageMover
variable {D : Set Ω} {p q : ℕ → ℕ} {t : ℕ → Ω} {x y : Ω} {i j : ℕ}



structure Run (t : ℕ → Ω) where
  mono : StrictMono t
  cores : ∀ i, Core (t i) ∧ CoreI (t i)
  act : ∀ {p : ℕ → ℕ}, StrictMono p → Ω → Ω
  one : act strictMono_id = id
  comp : ∀ {p q : ℕ → ℕ} (a : StrictMono p) (b : StrictMono q), act (a.comp b) = act a ∘ act b
  step : ∀ {p : ℕ → ℕ} (a : StrictMono p) i, act a (t i) = t (p i)
  elem : ∀ {p : ℕ → ℕ} (a : StrictMono p), Elementary (act a)
  rows : ∀ {p : ℕ → ℕ} (a : StrictMono p) n x y, E n x y ↔ E n (act a ∘ x) (act a ∘ y)
  moves : ∀ {p : ℕ → ℕ} (a : StrictMono p) i,
    (∀ j < i, p j = j) → i < p i → Mover (act a) (t i)

namespace Run
variable (R : Run t)

theorem faithful (a : StrictMono p) (b : StrictMono q) :
    R.act a = R.act b ↔ p = q := by
  refine ⟨fun d => ?_,by rintro rfl; rfl⟩
  funext i
  exact R.mono.injective ((R.step a i).symm.trans ((congrFun d _).trans (R.step b i)))

theorem images (a : StrictMono p) (i : ℕ) (k : ∀ j < i, p j = j) (l : i < p i) :
    MoverI (R.act a) (t i) :=
  (R.elem a).mover (R.moves a i k l).fix (R.moves a i k l).moves

theorem realization (A : Action M) (B : Columns.Tails Ω)
    (w : Good {z | Columns.Closed B z} t) (v : ∀ i, A.label (t i) = t i) :
    Nonempty (Run t) := by
  let g {p : ℕ → ℕ} (a : StrictMono p) := A.lift (Columns.mono B w a)
  refine ⟨⟨w.1,fun i => (v i) ▸ A.cores (t i),g,?_,?_,?_,fun _ => A.elem _,
    fun _ => A.rows _,?_⟩⟩
  · exact ((A.faithful (Columns.mono B w strictMono_id) strictMono_id).mpr
      (Columns.one B w)).trans A.one
  · intro p q a b
    exact ((A.faithful _ _).mpr (Columns.composed B w b)).trans (A.comp _ _)
  · intro p a i
    exact (congrArg (g a) (v i).symm).trans ((A.at_label _ _).trans
      ((congrArg A.label (Columns.values B w.1 _ _)).trans (v _)))
  intro p a i k l
  exact (v i) ▸ A.moves (Columns.mono B w a) (t i) (Columns.fixed B w k)
    ((w.1 l).trans_eq (Columns.values B w.1 _ _).symm)

theorem all (M : NormalMeasure Ω) :
    ∃ D ∈ M.U, ∀ t, Good D t → Nonempty (Run t) := by
  obtain ⟨A⟩ := system M
  obtain ⟨B⟩ := Columns.tails M
  refine ⟨_,M.U.inter_mem (Columns.closed B M) A.fixed,fun t w =>
    realization A B (w.mono Set.inter_subset_left) (fun i => (w.2 i).2)⟩

theorem every (M : NormalMeasure Ω) :
    ∃ D ∈ M.U, ∀ t, Good D t → ∀ p, Blocks p → ∃ u, Nonempty (Run u) ∧ u ∘ p = t := by
  obtain ⟨S,h,w⟩ := all M
  obtain ⟨D,m,k⟩ := Columns.pad h
  refine ⟨D,m,fun t v p a => ?_⟩
  obtain ⟨u,b,e⟩ := k t v p a
  exact ⟨u,w _ b,e⟩

end Run
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.images
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.realization
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.every
