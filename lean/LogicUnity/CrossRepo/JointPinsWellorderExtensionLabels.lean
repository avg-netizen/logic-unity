import LogicUnity.CrossRepo.JointPinsWellorderExtensionCode

/-!
# A single coding for every countable comparison problem and root
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
open Bounds Windows Terms
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)
local notation "act" => Bounds.actions A z
variable {a b d p q x y : Set.Iio o} {i k n : ℕ}
variable {f g : Set.Iio o → Set.Iio o} {R : Set.Iio o → Set.Iio o → Prop}
universe v
variable {L : Type v} {B B' : PrefixData (Set.Iio o) L}
variable {T T' : PrefixTree (Set.Iio o) L}

structure ComparisonQuery where
  sys : Bounds.Problem
  root : ℕ

abbrev ComparisonQuery.Bit := ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)

def ComparisonQuery.read (q : ComparisonQuery) : ComparisonQuery.Bit → Prop
  | .inl n => q.root = n
  | .inr (.inl (i,k)) => q.sys.lt i k
  | .inr (.inr (n,i,k)) => q.sys.move n i k

theorem ComparisonQuery.injective : Function.Injective ComparisonQuery.read := by
  rintro ⟨⟨r,s⟩,i⟩ ⟨⟨t,u⟩,k⟩ e
  have a : i = k := Eq.mp (congrFun e (.inl k)).symm rfl
  have b : r = t := funext fun n => funext fun k₂ =>
    congrFun e (.inr (.inl (n,k₂)))
  have d : s = u := funext fun n => funext fun k₂ => funext fun l =>
    congrFun e (.inr (.inr (n,k₂,l)))
  rw [a,b,d]

noncomputable instance : LinearOrder ComparisonQuery :=
  IsWellOrder.linearOrder (WellOrderingRel (α:=ComparisonQuery))

instance : WellFoundedLT ComparisonQuery :=
  ⟨(inferInstance : IsWellOrder ComparisonQuery WellOrderingRel).wf⟩

theorem query_frozen : Frozen z ComparisonQuery :=
  frozen_bits z ComparisonQuery.read ComparisonQuery.injective

open Cardinal

include z in
theorem query_tag : Nonempty (ComparisonQuery ↪ O) := by
  let a := criticalSeq z.val 0
  let b := criticalSeq z.val 1
  let M := (Strong.measured (a:=z.val) z.prop 0).some
  letI : Infinite (Set.Iio a) := infinite_base M
  obtain ⟨e⟩ : Nonempty (ComparisonQuery.Bit ↪ Set.Iio a) := by
    let f := (Infinite.natEmbedding (Set.Iio a))
    have t : Function.Injective (Encodable.encode (α:=ComparisonQuery.Bit)) :=
      Encodable.encode_injective
    exact ⟨(⟨_,t⟩ : ComparisonQuery.Bit ↪ ℕ).trans f⟩
  obtain ⟨u⟩ : Nonempty (Set (Set.Iio a) ↪ Set.Iio b) :=
    (Coloring.step (critical_strict z.val (Nat.lt_succ_self 0))
      (Strong.measured (a:=z.val) z.prop 1).some).le
  refine ⟨⟨fun r => (u (e '' {i | r.read i})).val,?_⟩⟩
  intro r s t
  apply ComparisonQuery.injective
  exact Set.image_injective.mpr e.injective (u.injective (Subtype.ext t))

include z in
theorem prefix_data_of_tag (e : L ↪ O) (d : L) : Nonempty (PrefixData O L) := by
  letI : Infinite O := Infinite.of_injective _ (kappa_strictMono A z).injective
  obtain ⟨v⟩ : Nonempty (List O ↪ O) := (mk_list_eq_mk _).le
  let f : L × List O → O := fun p => v (e p.1 :: p.2)
  have h : Function.Injective f := by
    intro a b t
    have s := List.cons.inj (v.injective t)
    exact Prod.ext (e.injective s.1) s.2
  letI : Nonempty (L × List O) := ⟨(d,[])⟩
  let g := Function.invFun f
  let row := fun (i : ℕ) (a : O) => if h : i < (g a).2.length then (g a).2[i] else κ 0
  refine ⟨⟨fun a => (g a).1,fun a => (g a).2.length,row,?_⟩⟩
  intro l n x
  let t := List.ofFn (fun i : Fin n => x i.val)
  have r : g (f (l,t)) = (l,t) := Function.leftInverse_invFun h _
  refine ⟨f (l,t),congrArg Prod.fst r,?_,?_⟩
  · simp only [r,t,List.length_ofFn]
  intro i u
  unfold row
  simp only [r,t,List.length_ofFn,u,dif_pos,List.getElem_ofFn]

include z in
theorem query_data : Nonempty (PrefixData O ComparisonQuery) :=
  prefix_data_of_tag z (query_tag z).some ⟨⟨fun _ _ => False,fun _ _ _ => False⟩,0⟩

#print axioms ComparisonQuery.injective
#print axioms query_frozen
#print axioms query_tag
#print axioms prefix_data_of_tag
#print axioms query_data

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
