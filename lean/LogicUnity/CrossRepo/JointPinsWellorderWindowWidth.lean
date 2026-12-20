import LogicUnity.CrossRepo.JointPinsWellorderInterleave

/-!
# Measuring the final intervals of an ordinal cut

Wide intervals admit a common initial enumeration. Every point
in it has a shorter initial interval, of length at least its index.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


def Span (u a b : O) := typeLT (Set.Iio u) ≤ typeLT (Set.Ico a b)

def Broad (u d : O) := ∀ a < d, Span u a d

theorem Span.get (h : Span u a b) : Nonempty (Set.Iio u ↪o Set.Ico a b) := by
  obtain ⟨f⟩ := type_le_iff'.mp h
  exact ⟨OrderEmbedding.ofStrictMono f (fun _ _ l => f.map_rel_iff.mpr l)⟩

theorem Span.of (f : Set.Iio u ↪o Set.Ico a b) : Span u a b :=
  type_le_iff'.mpr ⟨⟨f.toEmbedding,fun {_ _} => f.lt_iff_lt⟩⟩

theorem Span.enlarge (h : Span u a b) (p : d ≤ a) (q : b ≤ e) : Span u d e :=
  le_trans h (Ordinal.type_mono (Set.Ico_subset_Ico p q))

theorem Span.shorter (h : Span u a b) (p : v ≤ u) : Span v a b :=
  le_trans (Ordinal.type_mono (Set.Iio_subset_Iio p)) h

theorem thin (h : ¬ Span u a b) : Nonempty (Set.Ico a b ↪o Set.Iio u) := by
  have m : typeLT (Set.Ico a b) ≤ typeLT (Set.Iio u) := le_of_not_ge h
  obtain ⟨f⟩ := type_le_iff'.mp m
  exact ⟨OrderEmbedding.ofStrictMono f (fun _ _ l => f.map_rel_iff.mpr l)⟩

def Initial (u a d : O) (f : Set.Iio u → O) :=
  StrictMono f ∧ ∀ t, a ≤ f t ∧ f t < d ∧ Span t.val a (f t) ∧ ¬ Span u a (f t)

theorem Span.initial (h : Span u a d) : ∃ f, Initial u a d f := by
  obtain ⟨f⟩ := type_le_iff.mp h
  refine ⟨fun i => (f i).val,fun _ _ l => f.map_rel_iff.mpr l,?_⟩
  intro i
  refine ⟨(f i).prop.1,(f i).prop.2,?_,?_⟩
  · let e : Set.Iio i.val → Set.Iio u := fun t => ⟨t.val,lt_trans (show t.val < i.val from t.prop) i.prop⟩
    refine Span.of (OrderEmbedding.ofStrictMono
      (fun t => ⟨(f (e t)).val,(f (e t)).prop.1,f.map_rel_iff.mpr t.prop⟩) ?_)
    exact fun _ _ l => f.map_rel_iff.mpr l
  intro r
  obtain ⟨g⟩ := r.get
  let q (t : Set.Iio u) : Set.Ico a d :=
    ⟨(g t).val,(g t).prop.1,(g t).prop.2.trans (f i).prop.2⟩
  have b (t) : q t ∈ Set.range f := f.mem_range_of_rel (a:=i) (g t).prop.2
  choose w l using b
  have k : StrictMono w := by
    intro x y s
    rw [←f.map_rel_iff,l,l]
    exact g.strictMono s
  exact (show w i < i from f.map_rel_iff.mp ((l i).trans_lt (show q i < f i from
    (g i).prop.2))).not_ge k.le_apply

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Span.enlarge
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Span.shorter
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.thin
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Span.initial
