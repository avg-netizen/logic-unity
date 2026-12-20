import LogicUnity.CrossRepo.JointPinsWellorderProfiles

/-!
# Transporting a pair of countable supports

The two labels each use their own sample. A joint sample realizes
every comparison in their union, with both repetitions and internal
comparisons included.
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


universe v
variable {β : Type v} [LinearOrder β]
variable {ι : Type*} {p q : Set.Iio o}
variable {x : ι → Set.Iio o} {f : ι → Set.Iio o → β}
open Terms
universe w
variable {Y : Type w} [LinearOrder Y] {σ τ : Type*}

def SameOrder (f : σ → β) (g : σ → Y) := ∀ i k, f i < f k ↔ g i < g k

theorem SameOrder.eq {f : σ → β} {g : σ → Y} (h : SameOrder f g) {i k : σ} :
    f i = f k ↔ g i = g k := by
  rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,← not_lt,← not_lt]
  exact and_congr (not_congr (h _ _)) (not_congr (h _ _))

theorem SameOrder.range {f : σ → β} {g : σ → Y} (h : SameOrder f g) :
    ∃ e : Set.range f ↪o Y, ∀ i, e ⟨f i,i,rfl⟩ = g i := by
  let a := fun i : Set.range f => i.prop.choose
  have m (i : Set.range f) : f (a i) = i.val := i.prop.choose_spec
  have r : StrictMono (fun i => g (a i)) := by
    intro i k t
    rw [←h,m,m]
    exact t
  exact ⟨OrderEmbedding.ofStrictMono _ r,fun i => h.eq.mp (m ⟨f i,i,rfl⟩)⟩

theorem pair_diagonal {Q : O → O → Prop} (t : Pair z p p Q) :
    Seed z p (fun a => Q a a) := by
  obtain ⟨d,e,s,u,rfl,r,t⟩ := t
  obtain rfl : u = s := Subtype.ext r
  exact ⟨d,e,_,rfl,t⟩

theorem pair_in_union {Q : O → O → Prop} (t : Pair z p p Q) (q : O) :
    Pair z p q (fun a _ => Q a a) :=
  ((pair_all z p q).first z (pair_diagonal z t)).mono z fun _ _ l => l.1

theorem pair_union [Countable σ] [Countable τ] (f : O → σ → β) (g : O → τ → β)
    (r : σ → Y) (s : τ → Y)
    (m : ∀ i k, r i < r k ↔ Pair z p p (fun a b => f a i < f b k))
    (n : ∀ i k, s i < s k ↔ Pair z q q (fun a b => g a i < g b k))
    (u : ∀ i k, r i < s k ↔ Pair z p q (fun a b => f a i < g b k))
    (v : ∀ i k, s i < r k ↔ Pair z q p (fun a b => g a i < f b k)) :
    Pair z p q (fun a b => SameOrder (Sum.elim (f a) (g b)) (Sum.elim r s)) := by
  unfold SameOrder
  apply pair_fusion z
  intro i
  apply pair_fusion z
  intro k
  cases i <;> cases k
  · exact pair_in_union z ((pair_iff z p p _).mono z (fun _ _ t => t.trans (m _ _).symm)) q
  · exact (pair_iff z p q _).mono z (fun _ _ t => t.trans (u _ _).symm)
  · exact Pair.reverse z ((pair_iff z q p _).mono z (fun _ _ t => t.trans (v _ _).symm))
  · exact Pair.reverse z (pair_in_union z
      ((pair_iff z q q _).mono z (fun _ _ t => t.trans (n _ _).symm)) p)

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.SameOrder.range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.pair_union
