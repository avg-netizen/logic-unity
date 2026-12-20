import LogicUnity.CrossRepo.JointPinsCardinalDeep

/-!
# Families of unary tests varying with the first coordinate

The recursion uses just the base ultrafilter. Level zero chooses a
single function above the diagonal. Adding one level permits a family
of previous solutions that covers each test almost everywhere.
The equivalent description uses the corresponding gap in the iterate.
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

abbrev Test (Ω : Type u) := Ω → Set Ω

def Solves (M : NormalMeasure Ω) : ℕ → Set (Test Ω) → Prop
  | 0, A => ∃ f : Ω → Ω, {a | a < f a} ∈ M.U ∧ ∀ T ∈ A, {a | f a ∈ T a} ∈ M.U
  | n+1, A => ∃ B : Ω → Set (Test Ω), (∀ a, Solves M n (B a)) ∧
      ∀ T ∈ A, {a | T ∈ B a} ∈ M.U

def Reads (M : NormalMeasure Ω) : ℕ → Test Ω → IterUlt M → Prop
  | 0, T, z => {a | ∃ b, slice z a = konst M b ∧ b ∈ T a} ∈ M.U
  | n+1, T, z => {a | Reads M n T (slice z a)} ∈ M.U

variable {A : Set (Test Ω)} {n : ℕ}

theorem unary_slices (M : NormalMeasure Ω) (f : Ω → Ω) :
    {a | slice (unaryAt M 0 f) a = konst M (f a)} ∈ M.U := by
  refine Filter.mem_of_superset (uncons (unary_value M 0 f)) fun a h => ?_
  apply (eq_iff_ae _ _).mpr
  refine ((h.inter (val_slice (unaryAt M 0 f) a)).inter (val_konst (f a))).mono ?_
  rintro w ⟨⟨l,v⟩,q⟩
  exact (Eq.trans v l).trans (Eq.symm q)

theorem reads_zero (M : NormalMeasure Ω) (T : Test Ω) (f : Ω → Ω) :
    Reads M 0 T (unaryAt M 0 f) ↔ {a | f a ∈ T a} ∈ M.U := by
  rw [Reads]
  constructor <;> intro h <;>
    refine Filter.mem_of_superset (M.U.inter_mem h (unary_slices M f)) ?_
  · rintro a ⟨⟨b,l,w⟩,q⟩
    change f a ∈ T a
    exact (ImageCore.konst_inj (l.symm.trans q)) ▸ w
  rintro a ⟨m,h⟩
  exact ⟨_,h,m⟩

theorem solves_zero :
    Solves M 0 A ↔ ∃ z : I, s 0 < z ∧ z < s 1 ∧ ∀ T ∈ A, Reads M 0 T z := by
  rw [Solves]
  constructor
  · rintro ⟨f,h,u⟩
    exact ⟨unaryAt M 0 f,(unary_lt (M:=M) (f:=id) (g:=f)).mpr h,
      unaryAt_lt_nextSeed _ _ _,fun T w => (reads_zero _ _ _).mpr (u _ w)⟩
  rintro ⟨z,h,l,u⟩
  obtain ⟨f,rfl⟩ := below_unary l
  exact ⟨f,(unary_lt (M:=M) (f:=id) (g:=f)).mp h,
    fun T w => (reads_zero _ _ _).mp (u _ w)⟩

theorem solves : Solves M n A ↔
    ∃ z : I, s n < z ∧ z < s (n+1) ∧ ∀ T ∈ A, Reads M n T z := by
  classical
  induction n generalizing A with
  | zero => exact solves_zero
  | succ n ih =>
    have e (i : ℕ) : up M (s i) = s (i+1) := shift_seed _ _ succ_strict _
    rw [Solves]
    constructor
    · rintro ⟨B,h,w⟩
      choose Y v b q using fun a => ih.mp (h a)
      obtain ⟨z,d⟩ := assemble Y
      refine ⟨z,?_,?_,?_⟩
      · rw [←e,up_lt]
        exact Filter.mem_of_superset d fun a t => lt_of_lt_of_eq (v a) (Eq.symm t)
      · rw [←e,lt_up]
        exact Filter.mem_of_superset d fun a t => lt_of_eq_of_lt t (b a)
      intro T m
      rw [Reads]
      refine Filter.mem_of_superset (M.U.inter_mem d (w T m)) fun a t => ?_
      change Reads M n T (slice z a)
      rw [show slice z a = Y a from t.1]
      exact q _ _ t.2
    rintro ⟨z,l,r,t⟩
    rw [←e,up_lt] at l
    rw [←e,lt_up] at r
    let B (a : Ω) := {T ∈ A | s n < slice z a ∧ slice z a < s (n+1) ∧
      Reads M n T (slice z a)}
    refine ⟨B,fun a => ih.mpr ?_,?_⟩
    · by_cases h : (B a).Nonempty
      · obtain ⟨T,_,v,w,_⟩ := h
        exact ⟨_,v,w,fun _ m => m.2.2.2⟩
      obtain ⟨y,g,k,_⟩ := gap_nonempty M n
      exact ⟨y,g,k,fun _ m => (h ⟨_,m⟩).elim⟩
    intro T m
    have f := t _ m
    rw [Reads] at f
    exact Filter.mem_of_superset (M.U.inter_mem l (M.U.inter_mem r f)) fun _ j => ⟨m,j⟩

theorem next (v : Solves M n A) : Solves M (n+1) A :=
  ⟨fun _ => A,fun _ => v,fun _ m => Filter.mem_of_superset Filter.univ_mem fun _ _ => m⟩

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.unary_slices
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.reads_zero
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.solves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.next
