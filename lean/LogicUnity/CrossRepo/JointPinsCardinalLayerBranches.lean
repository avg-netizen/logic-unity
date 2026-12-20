import LogicUnity.CrossRepo.JointPinsCardinalLayerGround

/-!
# Eliminating the measure powers

Only the restrictions of a sign to bounded initial segments are
needed. For every bound one ground tuple gives all answers below
that bound. Conversely, measuring a family of these tuples once
recovers the whole sign. The approximation uses arbitrary bounded
segments, including infinite ones.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Traces.Layer

theorem simultaneous (M : NormalMeasure Ω) {N : ℕ}
    (Q : Ω → (Fin N → Ω) → Prop) (d : Ω) :
    ∃ t, ∀ b < d, prodMem M N {w | Q b w} ↔ Q b t := by
  induction N with
  | zero => exact ⟨Fin.elim0,fun _ _ => Iff.rfl⟩
  | succ N ih =>
    let A (b : Ω) := {a | prodMem M N {w | Q b (Fin.cons a w)}}
    let H (b : Ω) := {a | A b ∈ M.U ↔ a ∈ A b}
    have h (b) : H b ∈ M.U := by
      rcases M.U.mem_or_compl_mem (A b) with t|t
      · exact Filter.mem_of_superset t fun _ k => iff_of_true t k
      exact Filter.mem_of_superset t fun _ k => iff_of_false (Ultrafilter.compl_mem_iff_notMem.mp t) k
    obtain ⟨a,p,l⟩ := M.above (M.diag H h) d
    obtain ⟨t,w⟩ := ih (fun b u => Q b (Fin.cons a u))
    exact ⟨Fin.cons a t,fun b r => Iff.trans (p _ (r.trans l)) (w b r)⟩

def Branch (P : Probe) (p : Prop) (T : Set Ω) :=
  ∀ d, ∃ x y : ℕ → Ω, ∀ b < d, b ∈ T ↔ (p ↔ truth P b x y)

theorem branch_power (M : NormalMeasure Ω) (P : Probe) (p : Prop) (T : Set Ω) :
    Branch P p T ↔ ∃ (N : ℕ) (x y : ℕ → (Fin N → Ω) → Ω),
      T = {b | p ↔ prodMem M N {t | truth P b (fun i => x i t) (fun i => y i t)}} := by
  constructor
  · intro h
    choose x y w using h
    refine ⟨1,fun i t => x (t 0) i,fun i t => y (t 0) i,?_⟩
    ext b
    let R := {d | truth P b (x d) (y d)}
    change b ∈ T ↔ (p ↔ prodMem M 1
      {t | truth P b (fun i => x (t 0) i) (fun i => y (t 0) i)})
    have t : prodMem M 1 {t | truth P b (fun i => x (t 0) i) (fun i => y (t 0) i)} ↔
        R ∈ M.U := by
      simp only [prodMem,Set.mem_setOf_eq,Fin.cons_zero,R]
    rw [t]
    obtain ⟨d,l,r⟩ := M.above (show {a | R ∈ M.U ↔ a ∈ R} ∈ M.U from by
      rcases M.U.mem_or_compl_mem R with g|g
      · exact Filter.mem_of_superset g fun _ m => iff_of_true g m
      exact Filter.mem_of_superset g fun _ m =>
        iff_of_false (Ultrafilter.compl_mem_iff_notMem.mp g) m) b
    exact (w d b r).trans (iff_congr Iff.rfl (Iff.symm l))
  rintro ⟨N,x,y,rfl⟩ d
  obtain ⟨t,h⟩ := simultaneous M (fun b w => truth P b (fun i => x i w) (fun i => y i w)) d
  exact ⟨fun i => x i t,fun i => y i t,fun _ m => iff_congr Iff.rfl (h _ m)⟩

def Bounded (M : NormalMeasure Ω) (T : Test Ω) :=
  (∃ (P : Probe) (p : Prop), ∀ a, Branch P p (T a)) ∧ {a | T a ∈ M.U} ∈ M.U

theorem bounded_iff {T : Test Ω} : Bounded M T ↔ Native M T := by
  rw [←ground_iff]
  constructor
  · rintro ⟨⟨P,p,h⟩,v⟩
    exact ⟨P,p,fun a => (branch_power M P p _).mp (h a),v⟩
  rintro ⟨P,p,h,v⟩
  exact ⟨⟨P,p,fun a => (branch_power M P p _).mpr (h a)⟩,v⟩

theorem bounded_first (M : NormalMeasure Ω) (n : ℕ) :
    IsLeast {c | ∃ A : Set (Test Ω), #A = c ∧ (∀ T ∈ A, Bounded M T) ∧
      ¬ Solves M n A} (number M n) := by
  simpa only [bounded_iff,bad] using least M n

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.simultaneous
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.branch_power
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.bounded_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.bounded_first
