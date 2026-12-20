import LogicUnity.CrossRepo.JointPinsCardinalLayerDepth

/-!
# Many branches of one nontrivial signed probe

Every level strictly below the order threshold requires shattering
by basic measure-one branches of one deep probe. The multiplicity
can exceed any prescribed cardinal below the pseudointersection
number of the base, even on one fixed small family of branches.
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

local notation "D" => Set.Iio (s 1)
variable {n : ℕ} {B : Set (Set Ω)} {c : Cardinal.{u}}

theorem rich (t : B ⊆ BasicSet M) (v : ¬ HasPseudo B) (b : c < pseudoNumber Ω) :
    ∃ i : Probe × Bool, Width.Deep i.1 ∧ ∃ H ∈ M.U, Many c (signs B i) H := by
  classical
  haveI := infinite_base M
  let d := max (#Ω) c
  have l : #Ω ≤ d := le_max_left _ _
  have k : c ≤ d := le_max_right _ _
  have q : d < pseudoNumber Ω := max_lt (cardinal_chain M).1 b
  have m := (aleph0_le_mk Ω).trans l
  let J := ULift.{u} (Probe × Bool)
  let A (j : J) := signs B j.down
  choose H w r using fun j => ramsey M (frequent d (A j))
  by_contra f
  have o (j) : Uniform M (frequent d (A j)) (H j) := by
    refine (r j).resolve_left fun h => ?_
    have e := many_of_frequent h
    exact f ⟨j.down,deep_of_shatters (w j) e.shatters,H j,w j,fun L u g W p =>
      k.trans_lt (e L u g W p)⟩
  let R (j) := A j \ frequent d (A j)
  let X := {a | ∀ j, a ∈ H j}
  have u : X ∈ M.U := all_countable H w
  let S := insert X (⋃ j, R j)
  have e : #S < pseudoNumber Ω := by
    have a : #J ≤ d := mk_le_aleph0.trans m
    have g : #(⋃ j, R j) ≤ d := (mk_iUnion_le R).trans
      (mul_le_of_le m a (ciSup_le' fun j => rare_le l (A j)))
    exact mk_insert_le.trans_lt ((add_le_of_le m g (one_le_aleph0.trans m)).trans_lt q)
  have large : ∀ T ∈ S, T ∈ M.U := by
    rintro T (rfl|a)
    · exact u
    obtain ⟨j,p⟩ := Set.mem_iUnion.mp a
    exact (t p.1.1).1
  have p : HasPseudo S := by
    by_contra y
    exact e.not_ge ((pseudo_exact (M:=M)).2 ⟨S,rfl,strong_of_large large,y⟩)
  obtain ⟨Y,g,z⟩ := p
  obtain ⟨a,y⟩ := z X (.inl rfl)
  refine v ⟨Y,g,fun T j => ?_⟩
  obtain ⟨i,h⟩ := sign_class t T j
  let α : J := ⟨i⟩
  by_cases l' : T ∈ frequent d (A α)
  · obtain ⟨b,w⟩ := o α T (fun _ => ⟨T,l',fun _ _ => Iff.rfl⟩)
    refine ⟨max a b,fun x r u => ?_⟩
    have j' := y x r (lt_of_le_of_lt (le_max_left _ _) u)
    exact (w x (j' α) (lt_of_le_of_lt (le_max_right _ _) u)).mpr (t j).1
  exact z T (.inr (Set.mem_iUnion.mpr ⟨α,h,l'⟩))

theorem early_rich (h : number M n < Order.cof D) :
    ∃ B ⊆ BasicSet M, #B ≤ number M n ∧ ¬ HasPseudo B ∧
      ∀ c < pseudoNumber Ω, ∃ i : Probe × Bool, Width.Deep i.1 ∧ ∃ H ∈ M.U, Many c (signs B i) H := by
  obtain ⟨B,t,b,v⟩ := early_basic h
  exact ⟨B,t,b,v,fun _ p => rich t v p⟩

theorem residual (h : number M n < Order.cof D) : Width.Residual M := by
  obtain ⟨B,_,_,_,p⟩ := early_rich h
  obtain ⟨i,d,H,m,u⟩ := p _ (cardinal_chain M).1
  exact ⟨i.1,d,H,m,shatters_basic M u.shatters⟩

theorem order_level (h : ¬ Width.Residual M) (n : ℕ) :
    number M n = Order.cof D :=
  le_antisymm (bounds M n).2 (le_of_not_gt fun t => h (residual t))

def DeepSets (M : NormalMeasure Ω) : Set (Set Ω) :=
  {S | S ∈ M.U ∧ ∃ (P : Probe) (p : Prop), Width.Deep P ∧ Branch P p S}

theorem large_deep (h : number M n < Order.cof D) : pseudoNumber Ω ≤ #(DeepSets M) := by
  by_contra! v
  obtain ⟨B,t,_,_,p⟩ := early_rich h
  obtain ⟨i,d,H,_,u⟩ := p _ v
  have l := u [] (by simp) (by simp) [] rfl
  apply l.not_ge
  refine mk_le_mk_of_subset ?_
  rintro T ⟨⟨m,_,w⟩,_⟩
  exact ⟨(t m).1,i.1,i.2 = true,d,w⟩

theorem sparse_deep (h : #(DeepSets M) < pseudoNumber Ω) (n : ℕ) :
    number M n = Order.cof D :=
  le_antisymm (bounds M n).2 (le_of_not_gt fun t => h.not_ge (large_deep t))

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.rich
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.early_rich
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.residual
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.order_level
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.large_deep
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.sparse_deep
