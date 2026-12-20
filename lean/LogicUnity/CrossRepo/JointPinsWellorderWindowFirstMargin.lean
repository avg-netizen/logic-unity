import LogicUnity.CrossRepo.JointPinsWellorderWindowFirstWide

/-!
# Countable cuts below the first minima

Closing a countable set under the forward actions and taking
its supremum separately below each first minimum gives an
assignment strictly below these minima. The weak inequalities
now point forwards, as required when subtracting a base.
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

local notation "sumAt" => liftBinary z (plus z)
local notation "len" => liftBinary z length

variable {y t : ℕ → Set.Iio o}
local notation "first" => start (ho:=ho) T
local notation "shiftBase" => fun i => (j) (start (ho:=ho) T (upper z (x i)))

local notation "part" => exactEdges z R x P
local notation "rest" => fun l => length ((j) (start (ho:=ho) T (upper z (x l)))) (x l)

theorem countable_list (f : ℕ → O) (m : ∀ x < b, ∃ i, x ≤ f i ∧ f i < b) :
    breadth b ≤ κ 0 := by
  let c := κ 0
  have r : ω < c.val := Strong.above_omega (a:=z.val) z.prop
  let g := fun i : ℕ => (⟨i,(natCast_lt_omega0 i).trans (r.trans c.prop)⟩ : O)
  have h : Function.Injective g := fun i j' t =>
    Nat.cast_injective (congrArg Subtype.val t : (i : Ordinal.{u}) = j')
  apply breadth_le
  refine ⟨f ∘ Function.invFun g,?_⟩
  intro x l
  obtain ⟨i,t⟩ := m x l
  refine ⟨g i,(natCast_lt_omega0 i).trans r,?_⟩
  rw [Function.comp_apply,Function.leftInverse_invFun h]
  exact t

theorem lower_margin (h : Occupied z d) (c : T.Countable) (v : a ∈ T)
    (t : a < lower z d) : low (lower z d) < lower z d := by
  by_contra! e
  obtain ⟨f,r⟩ := (c.mono (Set.inter_subset_left (t:=Set.Iio (lower z d)))).exists_eq_range
    ⟨a,v,t⟩
  apply (kappa_lt_succ A z 0).not_ge ((lower_wide z h).trans _)
  apply countable_list z f
  intro x l
  by_contra! b
  refine l.not_ge (e.trans (margin_le ?_))
  intro y u w
  have k : y ∈ T ∩ Set.Iio (lower z d) := ⟨u,w⟩
  rw [r] at k
  obtain ⟨i,rfl⟩ := k
  exact (lt_of_not_ge (fun m => w.not_ge (b i m))).le

theorem Synced.push (w : Synced z x T) (h : Occupied z b) (r : a ∈ T)
    (t : a < lower z d) (u : ExactCut z d (some k) b) :
    (U) (k+1) (low (lower z d)) ≤ low (lower z b) := by
  obtain ⟨f,s⟩ := (w.small.mono (Set.inter_subset_left (t:=Set.Iio (lower z d)))).exists_eq_range
    ⟨a,r,t⟩
  have v (i) : f i ∈ T ∩ Set.Iio (lower z d) := s.symm ▸ Set.mem_range_self i
  have e : low (lower z d) ≤ sup f := by
    apply margin_le
    intro b y l
    have q : b ∈ T ∩ Set.Iio (lower z d) := ⟨y,l⟩
    rw [s] at q
    obtain ⟨i,rfl⟩ := q
    exact le_sup (a:=lower z d) (fun i => (show f i < _ from (v i).2).le) i
  exact (((A).act_strictMono (D (k+1))).monotone e).trans (image_of_sup (D (k+1)) f
    (fun i => le_margin (w.forward _ _ (v i).1) (lower_image_lt z h u (v i).2)))

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.countable_list
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lower_margin
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Synced.push
