import LogicUnity.CrossRepo.JointPinsCardinalMoving

/-!
# Many witnesses for every finite pattern

After discarding at most λ traces, with λ at least the base size,
every pattern still present has more than λ witnesses in the original
family. At the base size the discarded traces can themselves be made
constant on tails by normality.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

namespace Traces
variable {A : Set (Set Ω)} {H : Set Ω} {c : Cardinal.{u}}

def witnesses (A : Set (Set Ω)) (L : List Ω) (w : List Bool) :=
  {T ∈ A | L.map (bit T) = w}

def Many (c : Cardinal.{u}) (A : Set (Set Ω)) (H : Set Ω) : Prop :=
  ∀ L : List Ω, L.Pairwise (· < ·) → (∀ x ∈ L, x ∈ H) →
    ∀ w : List Bool, w.length = L.length → c < #(witnesses A L w)

theorem Many.shatters (h : Many c A H) : Shatters A H := by
  intro L l m w e
  by_contra p
  have d : witnesses A L w = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨T,q⟩ => p ⟨T,q⟩
  have b := h L l m w e
  have r : #(witnesses A L w) ≤ c := by rw [d]; simp
  exact r.not_gt b

def frequent (c : Cardinal.{u}) (A : Set (Set Ω)) :=
  {T ∈ A | ∀ L : List Ω, c < #(witnesses A L (L.map (bit T)))}

theorem many_of_frequent (h : Shatters (frequent c A) H) : Many c A H := by
  intro L l m w e
  obtain ⟨T,t,rfl⟩ := h L l m w e
  exact t.2 L

theorem rare_le [Infinite Ω] (b : #Ω ≤ c) (A : Set (Set Ω)) :
    #(A \ frequent c A : Set (Set Ω)) ≤ c := by
  let J := List Ω × ULift.{u} (List Bool)
  let R (i : J) := {T ∈ witnesses A i.1 i.2.down | #(witnesses A i.1 i.2.down) ≤ c}
  have sub : A \ frequent c A ⊆ ⋃ i, R i := by
    rintro T ⟨m,n⟩
    obtain ⟨L,r⟩ := not_forall.mp (fun h => n ⟨m,h⟩)
    exact Set.mem_iUnion.mpr ⟨(L,⟨L.map (bit T)⟩),⟨m,rfl⟩,le_of_not_gt r⟩
  have bound (i) : #(R i) ≤ c := by
    by_cases t : (R i).Nonempty
    · exact (mk_le_mk_of_subset (show R i ⊆ witnesses A _ _ from fun _ m => m.1)).trans
        t.choose_spec.2
    rw [Set.not_nonempty_iff_eq_empty.mp t]
    simp
  have inf := (aleph0_le_mk Ω).trans b
  have count : #J ≤ c := by
    have a := (mk_list_le_max Ω).trans (max_le inf b)
    have t : #(ULift.{u} (List Bool)) ≤ c := mk_le_aleph0.trans inf
    simp only [J,mk_prod,lift_id]
    exact mul_le_of_le inf a t
  exact (mk_le_mk_of_subset sub).trans ((mk_iUnion_le R).trans
    (mul_le_of_le inf count (ciSup_le' bound)))

def Tame (M : NormalMeasure Ω) (A : Set (Set Ω)) (H : Set Ω) :=
  ∀ T ∈ A, ∃ a, ∀ x ∈ H, a < x → (x ∈ T ↔ T ∈ M.U)

theorem tame_small (M : NormalMeasure Ω) (b : #A ≤ #Ω) : ∃ H ∈ M.U, Tame M A H := by
  classical
  obtain ⟨e⟩ := b
  let X (T : A) := {a | a ∈ T.val ↔ T.val ∈ M.U}
  have t (T : A) : X T ∈ M.U := by
    rcases M.U.mem_or_compl_mem T.val with h|h
    · exact Filter.mem_of_superset h (fun _ m => iff_of_true m h)
    exact Filter.mem_of_superset h (fun _ m => iff_of_false m (Ultrafilter.compl_mem_iff_notMem.mp h))
  exact ⟨_,diagonal e t,fun T m => ⟨e ⟨T,m⟩,fun _ u l => u ⟨T,m⟩ l⟩⟩

theorem many_or_tame (M : NormalMeasure Ω) (A : Set (Set Ω)) :
    ∃ H ∈ M.U, Many (#Ω) A H ∨ Tame M A H := by
  haveI := infinite_base M
  obtain ⟨H,h,t⟩ := ramsey M (frequent (#Ω) A)
  rcases t with r|r
  · exact ⟨H,h,.inl (many_of_frequent r)⟩
  obtain ⟨K,k,w⟩ := tame_small M (rare_le le_rfl A)
  refine ⟨H ∩ K,M.U.inter_mem h k,.inr fun T m => ?_⟩
  by_cases v : T ∈ frequent (#Ω) A
  · obtain ⟨a,t⟩ := r T (fun _ => ⟨T,v,fun _ _ => Iff.rfl⟩)
    exact ⟨a,fun _ x => t _ x.1⟩
  obtain ⟨a,t⟩ := w T ⟨m,v⟩
  exact ⟨a,fun _ x => t _ x.2⟩

theorem tame_countable {ι : Type v} [Countable ι] (A : ι → Set (Set Ω))
    (n : ∀ i, ¬ ∃ H ∈ M.U, Many (#Ω) (A i) H) :
    ∃ H ∈ M.U, ∀ i, Tame M (A i) H := by
  choose B m h using fun i => many_or_tame M (A i)
  refine ⟨_,all_countable B m,fun i T w => ?_⟩
  obtain ⟨a,v⟩ := (h i).resolve_left (fun q => n i ⟨_,m i,q⟩) T w
  exact ⟨a,fun x l => v x (l i)⟩

end Traces

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Many.shatters
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.rare_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.many_or_tame
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.tame_countable
