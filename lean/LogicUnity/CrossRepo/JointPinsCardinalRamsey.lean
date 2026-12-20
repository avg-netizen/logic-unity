import LogicUnity.CrossRepo.JointPinsCardinalStationary

/-!
# A Ramsey alternative for a family of unary tests

Either every finite pattern occurs on every finite increasing list
of one measure-one set, or all traces are eventually constant on
a common measure-one set. This includes every trace whose finite
restrictions are realized by members of the given family.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

namespace Traces

open Classical in
noncomputable def bit (T : Set Ω) (x : Ω) := decide (x ∈ T)

theorem bit_eq (T : Set Ω) (x : Ω) : bit T x = true ↔ x ∈ T := by
  classical
  simp [bit]

def Shatters (A : Set (Set Ω)) (H : Set Ω) : Prop :=
  ∀ L : List Ω, L.Pairwise (· < ·) → (∀ x ∈ L, x ∈ H) →
    ∀ w : List Bool, w.length = L.length → ∃ S ∈ A, L.map (bit S) = w

def Approximates (A : Set (Set Ω)) (T : Set Ω) : Prop :=
  ∀ L : List Ω, ∃ S ∈ A, ∀ x ∈ L, x ∈ S ↔ x ∈ T

def Uniform (M : NormalMeasure Ω) (A : Set (Set Ω)) (H : Set Ω) : Prop :=
  ∀ T, Approximates A T → ∃ a, ∀ x ∈ H, a < x → (x ∈ T ↔ T ∈ M.U)

variable {A : Set (Set Ω)} {T H : Set Ω}

theorem approx (h : Approximates A T) (L : List Ω) : ∃ S ∈ A, L.map (bit S) = L.map (bit T) := by
  obtain ⟨S,m,w⟩ := h L
  refine ⟨S,m,List.map_congr_left fun x l => ?_⟩
  exact Bool.eq_iff_iff.mpr (by rw [bit_eq,bit_eq,w _ l])

theorem split (h : H ∈ M.U)
    (n : ¬ ∃ a, ∀ x ∈ H, a < x → (x ∈ T ↔ T ∈ M.U)) :
    ∀ a (b : Bool), ∃ x ∈ H, a < x ∧ bit T x = b := by
  intro a b
  have d : ∃ x ∈ H, a < x ∧ ¬ (x ∈ T ↔ T ∈ M.U) := by
    by_contra! r
    exact n ⟨a,r⟩
  obtain ⟨x,m,v,t⟩ := d
  rcases M.U.mem_or_compl_mem T with u|u
  · obtain ⟨y,⟨k,w⟩,l⟩ := M.above (M.U.inter_mem h u) a
    cases b
    · exact ⟨x,m,v,Bool.eq_false_iff.mpr (fun e => t (iff_of_true ((bit_eq _ _).mp e) u))⟩
    exact ⟨y,k,l,(bit_eq _ _).mpr w⟩
  obtain ⟨y,⟨k,w⟩,l⟩ := M.above (M.U.inter_mem h u) a
  have r := Ultrafilter.compl_mem_iff_notMem.mp u
  cases b
  · exact ⟨y,k,l,Bool.eq_false_iff.mpr (fun e => w ((bit_eq _ _).mp e))⟩
  exact ⟨x,m,v,(bit_eq _ _).mpr (by by_contra q;exact t (iff_of_false q r))⟩

theorem patterns (d : ∀ a (b : Bool), ∃ x ∈ H, a < x ∧ bit T x = b)
    (a : Ω) (w : List Bool) :
    ∃ L : List Ω, L.Pairwise (· < ·) ∧ (∀ x ∈ L, x ∈ H) ∧
      (∀ x ∈ L, a < x) ∧ L.map (bit T) = w := by
  induction w generalizing a with
  | nil => exact ⟨[],by simp⟩
  | cons b w ih =>
    obtain ⟨x,m,l,e⟩ := d a b
    obtain ⟨L,u,v,r,t⟩ := ih x
    exact ⟨x::L,List.pairwise_cons.mpr ⟨r,u⟩,List.forall_mem_cons.mpr ⟨m,v⟩,
      List.forall_mem_cons.mpr ⟨l,fun y hy => l.trans (r y hy)⟩,by rw [List.map_cons,e,t]⟩

theorem ramsey (M : NormalMeasure Ω) (A : Set (Set Ω)) :
    ∃ H ∈ M.U, Shatters A H ∨ Uniform M A H := by
  classical
  let P (w : List Bool) (L : List Ω) := ∃ S ∈ A, L.map (bit S) = w
  choose B m t using fun w => M.rowbottom w.length (P w)
  let H := {a | ∀ w, a ∈ B w}
  have u : H ∈ M.U := all_countable B m
  refine ⟨H,u,or_iff_not_imp_right.mpr ?_⟩
  intro n
  unfold Uniform at n
  simp only [not_forall] at n
  obtain ⟨T,q,r⟩ := n
  intro L l h w s
  obtain ⟨a⟩ := nonempty_of_normalMeasure M
  obtain ⟨K,k,g,_,e⟩ := patterns (split u r) a w
  have z : K.length = w.length := by rw [←e,List.length_map]
  have v := (t w K L z s.symm k l (fun _ x => g _ x w) (fun _ x => h _ x w)).mp
  apply v
  obtain ⟨S,b,j⟩ := approx q K
  exact ⟨S,b,j.trans e⟩

theorem countable {ι : Type v} [Countable ι] (A : ι → Set (Set Ω))
    (n : ∀ i, ¬ ∃ H ∈ M.U, Shatters (A i) H) :
    ∃ H ∈ M.U, ∀ i, Uniform M (A i) H := by
  choose B m h using fun i => ramsey M (A i)
  refine ⟨_,all_countable B m,fun i T w => ?_⟩
  obtain ⟨a,v⟩ := (h i).resolve_left (fun q => n i ⟨_,m i,q⟩) T w
  exact ⟨a,fun x l => v x (l i)⟩

end Traces

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.patterns
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.ramsey
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.countable
