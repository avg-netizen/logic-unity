import LogicUnity.CrossRepo.JointPinsWellorderWindowCapPath

/-!
# Every short seed lies below a representative from the endpoint

At an endpoint admitting no cofinal list as short as an image
cutoff, every point generated below the cutoff is bounded away
from the endpoint by a point generated from the endpoint itself.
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
local notation "L" => κ (n+1)
local notation "H" => κ (n+2)
variable {f : Set.Iio o → ℕ → Set.Iio o} {i l : ℕ}
variable {P : ℕ → Prop}
local notation "topAt" => fun y => upper z (x y)
local notation "TailAct" => Bounds.tail (Bounds.actions A z)

variable {s : ℕ} {g : ℕ → ℕ}
local notation "rounded" => round z d ∘ x
local notation "pruned" => filtered z R (round z d ∘ x)

variable {m : ℕ}
local notation "caps" => cap z n ∘ x
local notation "restricted" => filtered z R (cap z n ∘ x)

local notation "links" => Relation.ReflTransGen (Tie z R x P (cap z n ∘ x))
local notation "sameDrop" => EqualDrop z R x P (cap z n ∘ x)

local notation "Main" => Strong.initial (a:=z.val) z.prop

theorem no_list_sample (h : ¬ListsBelow ((j) a) q) :
    Seed z q (fun t => ¬ListsBelow a t) := by
  obtain ⟨n,r⟩ := orbit_cofinal z q
  let d := κ n
  let p : Set.Iio ((j) d) := ⟨q,r.trans_le (Horizon.index_strict z.val).le_apply⟩
  let t : Frame o (Set.Iio ((j) d)) :=
    ⟨Fin 2,inferInstance,![.inl (levels o a),.inr p],
      fun v M => ¬CofCode (M ()) (v 0) (v 1),Form.neg (cofCode_form _ _ _)⟩
  have m : t.Holds z.val.val (Main d).dst := by
    have u := (lists_iff (ho:=ho) _ _).not.mp h
    rw [show levels o ((j) a) = z.val.val (levels o a) from point_index z.val a] at u
    exact u
  letI : Nonempty (Set.Iio d) := ⟨⟨_,r⟩⟩
  letI : Nonempty (Set.Iio ((j) d)) := ⟨p⟩
  exact ⟨d,inferInstance,p,rfl,(((Main d).criterion z.prop t).mp m).mono
    (fun _ v => (lists_iff (ho:=ho) _ _).not.mpr v)⟩

theorem upper_for_small (f : O → O) (u : ¬ListsBelow a q) :
    ∃ b < q, ∀ v < a, f v < q → f v < b := by
  by_contra! h
  apply u
  refine ⟨f,fun x l => ?_⟩
  obtain ⟨v,r,t,m⟩ := h x l
  exact ⟨v,r,m,t⟩

theorem Value.pull {g : O → O} {Q : O → Prop} (t : Value z p g q) (s : Seed z q Q) :
    Seed z p (fun x => Q (g x)) :=
  s.push z (Pair.reverse z t) (fun _ _ i r => r.symm ▸ i)

theorem small_separator (c : (j) a < breadth q) (t : b < (j) a)
    (r : Generates z b p) (u : p < q) :
    ∃ d, Generates z q d ∧ p < d ∧ d < q := by
  obtain ⟨f,h⟩ := r
  have v (x : O) : ∃ d, ¬ListsBelow a x →
      d < x ∧ ∀ s < a, f s < x → f s < d := by
    by_cases e : ListsBelow a x
    · exact ⟨x,fun w => (w e).elim⟩
    obtain ⟨d,l,w⟩ := upper_for_small f e
    exact ⟨d,fun _ => ⟨l,w⟩⟩
  choose g w using v
  obtain ⟨d,o'⟩ := Value.total z q g
  obtain ⟨_,_,_,l,m⟩ := joint z q b
  have k := no_list_sample z (fun e => c.not_ge (breadth_le e))
  have s := l.pull z k
  have y := m.pull z (seed_below z t)
  have e := m.comp z (show Value z b f p from h)
  have j' := (e.lt z l).mp u
  refine ⟨d,o'.generates z,(e.lt z (l.comp z o')).mpr ?_,?_⟩
  · exact (s.both z (y.both z j')).mono z
      (fun _ v => (w _ v.1).2 _ v.2.1 v.2.2)
  exact (o'.lt z (Value.refl z q)).mpr (k.mono z (fun _ i => (w _ i).1))

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.no_list_sample
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.small_separator
