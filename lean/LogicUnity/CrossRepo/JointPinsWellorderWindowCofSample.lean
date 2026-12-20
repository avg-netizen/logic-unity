import LogicUnity.CrossRepo.JointPinsWellorderWindowCofLength

/-!
# Cofinality forces generated points arbitrarily high

Whenever a generated endpoint has a cofinal list of length at
most the seed cutoff, a lifted family of such lists supplies
generated points cofinally below the endpoint itself.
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


local notation "ceil" => upper z
local notation "back" => inverse z
variable {T : Set (Set.Iio o)}
local notation "low" => margin T
local notation "H" => κ (n+2)
variable {f : Set.Iio o → ℕ → Set.Iio o} {i l : ℕ}
variable {P : ℕ → Prop}
local notation "topAt" => fun y => upper z (x y)
local notation "TailAct" => Bounds.tail (Bounds.actions A z)

local notation "Main" => Strong.initial (a:=z.val) z.prop

theorem list_sample (h : ListsBelow ((j) a) q) :
    Seed z q (fun t => ListsBelow a t) := by
  obtain ⟨n,r⟩ := orbit_cofinal z q
  let d := κ n
  let p : Set.Iio ((j) d) := ⟨q,r.trans_le (Horizon.index_strict z.val).le_apply⟩
  let t : Frame o (Set.Iio ((j) d)) :=
    ⟨Fin 2,inferInstance,![.inl (levels o a),.inr p],
      fun v M => CofCode (M ()) (v 0) (v 1),cofCode_form _ _ _⟩
  have m : t.Holds z.val.val (Main d).dst := by
    have u := (lists_iff (ho:=ho) _ _).mp h
    rw [show levels o ((j) a) = z.val.val (levels o a) from point_index z.val a] at u
    exact u
  letI : Nonempty (Set.Iio d) := ⟨⟨_,r⟩⟩
  letI : Nonempty (Set.Iio ((j) d)) := ⟨p⟩
  exact ⟨d,inferInstance,p,rfl,(((Main d).criterion z.prop t).mp m).mono
    (fun _ v => (lists_iff (ho:=ho) _ _).mpr v)⟩

theorem listed_lift (h : ListsBelow ((j) a) q) (t : p < q) :
    ∃ (F : O → O → O) (s : O), s < (j) a ∧
      p ≤ liftBinary z F q s ∧ liftBinary z F q s < q := by
  have r (b : O) : ∃ f : O → O, ListsBelow a b →
      ∀ v < b, ∃ i < a, v ≤ f i ∧ f i < b := by
    by_cases l : ListsBelow a b
    · obtain ⟨f,u⟩ := l
      exact ⟨f,fun _ => u⟩
    exact ⟨id,fun e => (l e).elim⟩
  choose F w using r
  obtain ⟨b,f,g,m,u⟩ := joint z q p
  have e := (list_sample z h).push z (Pair.reverse z m)
    (T:=fun s => ListsBelow a s) (W:=fun s => ListsBelow a (f s))
    (fun _ _ t l => l.symm ▸ t)
  have c := e.both z ((u.lt z m).mp t)
  have d (s : O) : ∃ i, ListsBelow a (f s) ∧ g s < f s →
      i < a ∧ g s ≤ F (f s) i ∧ F (f s) i < f s := by
    by_cases t : ListsBelow a (f s) ∧ g s < f s
    · obtain ⟨i,v⟩ := w _ t.1 _ t.2
      exact ⟨i,fun _ => v⟩
    exact ⟨a,fun e => (t e).elim⟩
  choose k l using d
  obtain ⟨s,v⟩ := Value.total z b k
  have o' := lift_value z F m v
  exact ⟨F,s,Seed.lt z (c.push z v (fun _ _ t r => r ▸ (l _ t).1)),
    (u.le z o').mpr (c.mono z (fun _ t => (l _ t).2.1)),
    (o'.lt z m).mpr (c.mono z (fun _ t => (l _ t).2.2))⟩

theorem Origin.cofinal (u : Origin z n q) (h : ListsBelow (κ (n+1)) q) (t : p < q) :
    ∃ b, p ≤ b ∧ b < q ∧ Origin z n b := by
  obtain ⟨F,s,l,m,r⟩ := listed_lift z (a:=κ n) h t
  exact ⟨_,m,r,u.binary z F (Origin.small z l)⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.list_sample
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.listed_lift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Origin.cofinal
