import LogicUnity.CrossRepo.JointPinsCardinalLayerSharp

/-!
# Computing every level using the basic probes alone

A column of arbitrary signs can be replaced by countably many
columns of basic signs. Finite refinements may have unbounded
sizes as the row changes. The common solution still combines them
at every level.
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

variable {n : ℕ} {z : IterUlt M} {T : Test Ω}

theorem combine (S : ℕ → Test Ω) (v : ∀ a b, (∀ i, b ∈ S i a) → b ∈ T a)
    (h : ∀ i, Reads M n (S i) z) : Reads M n T z := by
  induction n generalizing z with
  | zero =>
    simp only [Reads] at h ⊢
    refine Filter.mem_of_superset (all_countable _ h) fun a t => ?_
    obtain ⟨b,e,_⟩ := t 0
    refine ⟨b,e,v _ _ fun i => ?_⟩
    obtain ⟨c,k,g⟩ := t i
    exact ImageCore.konst_inj (k.symm.trans e) ▸ g
  | succ n ih =>
    simp only [Reads] at h ⊢
    exact Filter.mem_of_superset (all_countable _ h) fun a t => ih t

theorem basic_all (M : NormalMeasure Ω) : (Set.univ : Set Ω) ∈ BasicSet M := by
  refine ⟨Filter.univ_mem,.inl (.eq 0 0,[]),True,by trivial,fun d => ?_⟩
  exact ⟨fun _ => d,fun _ => d,fun _ _ => iff_of_true trivial (iff_of_true trivial rfl)⟩

theorem decompose (v : Matrix M T) :
    ∃ S : ℕ → Test Ω, (∀ i a, S i a ∈ BasicSet M) ∧
      ∀ a b, (∀ i, b ∈ S i a) → b ∈ T a := by
  classical
  choose F t w using fun a => refined (v a)
  let G (a : Ω) := insert (Set.univ : Set Ω) (F a)
  haveI (a : Ω) : Nonempty (G a) := ⟨⟨_,Finset.mem_insert_self _ _⟩⟩
  choose f h using fun a => exists_surjective_nat (G a)
  refine ⟨fun i a => (f a i).val,?_,?_⟩
  · intro i a
    rcases Finset.mem_insert.mp (f a i).property with e|e
    · change (f a i).val ∈ BasicSet M
      rw [e]
      exact basic_all M
    exact t _ _ e
  intro a b g
  apply w
  intro U m
  obtain ⟨i,e⟩ := h a ⟨U,Finset.mem_insert_of_mem m⟩
  exact (show (f a i).val = U from congrArg Subtype.val e) ▸ g i

theorem basic_first (M : NormalMeasure Ω) (n : ℕ) :
    IsLeast {c | ∃ A : Set (Test Ω), #A = c ∧ (∀ T ∈ A, ∀ a, T a ∈ BasicSet M) ∧
      ¬ Solves M n A} (number M n) := by
  have low (A : Set (Test Ω)) (v : ∀ T ∈ A, ∀ a, T a ∈ BasicSet M) (r : ¬ Solves M n A) :
      number M n ≤ #A := by
    refine (matrix_first M n).2 ⟨A,rfl,fun T t a => ?_,r⟩
    obtain ⟨h,P,p,_,q⟩ := v _ t a
    exact ⟨h,P,p,q⟩
  obtain ⟨A,e,u,r⟩ := (matrix_first M n).1
  choose S v w using fun i : A => decompose (u _ i.property)
  let B := Set.range (fun t : A × ULift.{u} ℕ => S t.1 t.2.down)
  have t : ∀ T ∈ B, ∀ a, T a ∈ BasicSet M := by
    rintro _ ⟨i,rfl⟩
    exact v _ _
  have d : ¬ Solves M n B := by
    intro h
    obtain ⟨y,l,b,q⟩ := solves.mp h
    refine r (solves.mpr ⟨y,l,b,fun T m => ?_⟩)
    let i : A := ⟨T,m⟩
    exact combine (S i) (w i) (fun j => q _ ⟨(i,⟨j⟩),rfl⟩)
  have b : #B ≤ number M n := by
    refine mk_range_le.trans ?_
    have p := (large M n).le
    have g : #(ULift.{u} ℕ) ≤ number M n := mk_le_aleph0.trans p
    simp only [mk_prod,lift_id]
    exact mul_le_of_le p e.le g
  refine ⟨⟨B,le_antisymm b (low _ t d),t,d⟩,?_⟩
  rintro _ ⟨C,rfl,p,h⟩
  exact low _ p h

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.combine
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.decompose
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.basic_first
