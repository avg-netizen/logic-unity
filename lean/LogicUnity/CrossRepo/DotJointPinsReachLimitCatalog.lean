import LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralCase

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitCatalog

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsClosure

def RowData (Ω : Type u) := ℕ × (ℕ → Ω) × (ℕ → Ω)

def PrefixEq (a b : RowData Ω) : Prop :=
  a.1 = b.1 ∧ ∀ i ≤ a.1, a.2.1 i = b.2.1 i ∧ a.2.2 i = b.2.2 i

/-- Arbitrary width is represented, but each one finite set has a finite
catalog of row prefixes. In particular a simultaneous response can include
one witness set for the least unmarked origin of each exceptional row. -/
theorem finite_prefix_catalog (F : Finset Ω) :
    ∃ S : Finset (RowData Ω), ∀ n (x y : ℕ → Ω),
      E n x y → (∀ i ≤ n, x i ∈ F ∧ y i ∈ F) →
      ∃ b ∈ S, PrefixEq (n,x,y) b := by
  classical
  let Shape := Fin F.card × (Fin F.card → {a : Ω // a ∈ F}) ×
    (Fin F.card → {a : Ω // a ∈ F})
  let decode (s : Shape) : RowData Ω :=
    (s.1.val,
      fun i => ((s.2.1 (if h : i < F.card then ⟨i,h⟩ else s.1)).val),
      fun i => ((s.2.2 (if h : i < F.card then ⟨i,h⟩ else s.1)).val))
  refine ⟨Finset.univ.image decode,?_⟩
  intro n x y e on
  have inj : Function.Injective (fun i : Fin (n+1) => (⟨x i.val,(on _ (Nat.lt_succ_iff.mp i.isLt)).1⟩ : {a // a ∈ F})) := by
    intro a b H
    have E := congrArg Subtype.val H
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with h|h|h
    · exact ((e.shape.left _ _ h (Nat.lt_succ_iff.mp b.isLt)).ne E).elim
    · exact h
    exact ((e.shape.left _ _ h (Nat.lt_succ_iff.mp a.isLt)).ne E.symm).elim
  have len := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_coe] at len
  have nLt := Nat.lt_of_succ_le len
  let s : Shape :=
    (⟨n,nLt⟩,
      fun i => if h : i.val ≤ n then ⟨x i.val,(on _ h).1⟩ else ⟨x 0,(on _ (Nat.zero_le _)).1⟩,
      fun i => if h : i.val ≤ n then ⟨y i.val,(on _ h).2⟩ else ⟨y 0,(on _ (Nat.zero_le _)).2⟩)
  refine ⟨decode s,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,rfl,?_⟩
  intro i h
  have iLt := h.trans_lt nLt
  simp [decode,s,dif_pos iLt,dif_pos h]

/-- A local consequence of the catalog. Any prefix-invariant choice
of finite certificates can be joined into a single finite test. -/
theorem choose_certificates_at_once (F : Finset Ω) (P : RowData Ω → Finset Ω → Prop)
    (transport : ∀ a b, PrefixEq a b → ∀ S, P b S → P a S)
    (exists_test : ∀ a, ∃ S, P a S) :
    ∃ G : Finset Ω, F ⊆ G ∧
      ∀ n (x y : ℕ → Ω), E n x y → (∀ i ≤ n, x i ∈ F ∧ y i ∈ F) →
        ∃ S ⊆ G, P (n,x,y) S := by
  classical
  obtain ⟨S,H⟩ := finite_prefix_catalog F
  let f : RowData Ω → Finset Ω := fun r => (exists_test r).choose
  refine ⟨F ∪ S.biUnion f,Finset.subset_union_left,?_⟩
  intro n x y e on
  obtain ⟨b,B,R⟩ := H n x y e on
  refine ⟨f b,fun z m => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,B,m⟩),?_⟩
  exact transport _ _ R _ (exists_test b).choose_spec

#print axioms finite_prefix_catalog
#print axioms choose_certificates_at_once
end LogicUnity.CrossRepo.DotJointPinsReachLimitCatalog
