import LogicUnity.CrossRepo.RealizeMixedOperations

/-!
# The substructures closed under all finite ground operations

These substructures are exactly the subiterations on arbitrary subsets
of the index set, including the constants for the empty subset.
-/

namespace LogicUnity.CrossRepo.MixedIter

open SubtleOmega
open Function (update)

universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

def GroundClosed (V : Set (Ult S)) :=
  ∀ {K : Type v} [Fintype K] (f : (K → Ω) → Ω) (x : K → Ult S),
    (∀ k, x k ∈ V) → operation S f x ∈ V

def carrier (A : Set I) : Set (Ult S) := {x | ∀ i ∈ support S x, i ∈ A}

theorem carrier_seed (A : Set I) (i : I) : seed S i ∈ carrier S A ↔ i ∈ A := by
  simp [carrier,support_seed]

theorem carrier_le (A B : Set I) : carrier S A ⊆ carrier S B ↔ A ⊆ B :=
  ⟨fun h i a => (carrier_seed S B i).mp (h ((carrier_seed S A i).mpr a)),
    fun h _ m i hi => h (m i hi)⟩

theorem carrier_closed (A : Set I) : GroundClosed S (carrier S A) := by
  intro K _ f x m i h
  obtain ⟨k,_,e⟩ := Finset.mem_biUnion.mp (operation_support S f x h)
  exact m k i e

theorem carrier_subiteration (A : Set I) :
    carrier S A = Set.range (emb (fun i : A => S i) S
      (show StrictMono (Subtype.val : A → I) from fun _ _ l => l) (fun _ => rfl)) := by
  ext x
  rw [emb_range]
  exact forall₂_congr fun i _ =>
    ⟨fun h => ⟨⟨i,h⟩,rfl⟩,by rintro ⟨i,rfl⟩;exact i.prop⟩

variable {S} {V : Set (Ult S)}

theorem GroundClosed.unary_mem (h : GroundClosed S V) (f : Ω → Ω) {x : Ult S} (a : x ∈ V) :
    unary S f x ∈ V := by
  rw [←operation_unary S f x (ULift.up.{v} ())]
  exact h _ _ (fun _ => a)

theorem GroundClosed.membership (h : GroundClosed S V) (x : Ult S) :
    x ∈ V ↔ ∀ i ∈ support S x, seed S i ∈ V := by
  constructor
  · intro a i m
    obtain ⟨f,e⟩ := decode_seed S x m
    rw [←e]
    exact h.unary_mem f a
  intro a
  obtain ⟨f,e⟩ := generate S x
  exact e ▸ h f _ (fun i : support S x => a i i.prop)

theorem GroundClosed.form (h : GroundClosed S V) : V = carrier S (seed S ⁻¹' V) :=
  Set.ext fun x => h.membership x

theorem GroundClosed.agree {J : Type v} [LinearOrder J] {T : J → NormalMeasure Ω}
    {F G : Ult S → Ult T} (h : GroundClosed S V) (a : Commutes S T F) (b : Commutes S T G)
    (e : ∀ i, seed S i ∈ V → F (seed S i) = G (seed S i)) : Set.EqOn F G V :=
  fun x m => a.unique_at b x fun i l => e i ((h.membership x).mp m i l)

variable (S)

def structures : Set I ≃o {V // GroundClosed S V} where
  toFun A := ⟨carrier S A,carrier_closed S A⟩
  invFun V := seed S ⁻¹' V.val
  left_inv A := Set.ext fun i => carrier_seed S A i
  right_inv V := Subtype.ext (GroundClosed.form V.prop).symm
  map_rel_iff' := carrier_le S _ _

theorem minimal (A : Set I) :
    IsLeast {V | GroundClosed S V ∧ ∀ i ∈ A, seed S i ∈ V} (carrier S A) :=
  ⟨⟨carrier_closed S A,fun _ a => (carrier_seed S A _).mpr a⟩,
    fun _ h x m => (GroundClosed.membership h.1 x).mpr fun i l => h.2 i (m i l)⟩

theorem generated_by (X : Set (Ult S)) :
    IsLeast {V | GroundClosed S V ∧ X ⊆ V}
      (carrier S {i | ∃ x ∈ X, i ∈ support S x}) := by
  refine ⟨⟨carrier_closed S _,fun x m _ h => ⟨x,m,h⟩⟩,?_⟩
  intro V a x m
  refine (GroundClosed.membership a.1 x).mpr fun i e => ?_
  obtain ⟨p,u,w⟩ := m i e
  exact (GroundClosed.membership a.1 p).mp (a.2 u) i w

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.carrier_subiteration
#print axioms LogicUnity.CrossRepo.MixedIter.GroundClosed.membership
#print axioms LogicUnity.CrossRepo.MixedIter.GroundClosed.agree
#print axioms LogicUnity.CrossRepo.MixedIter.structures
#print axioms LogicUnity.CrossRepo.MixedIter.minimal
#print axioms LogicUnity.CrossRepo.MixedIter.generated_by
