import LogicUnity.CrossRepo.JointPinsWellorderCoreShape

/-!
# Lifting the rank at a tuple of levels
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


variable {i l m r : ℕ}
variable {f g : Set.Iio o → Set.Iio o}
local notation "c₀" => κ 0
local notation "c₁" => κ 1

local notation "CoreOrd" => {a : Set.Iio o // Core z a}

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}

variable {α β : Type} [Fintype α] [Fintype β]
variable {w₁ : α → Set.Iio o} {w₂ : β → Set.Iio o}
variable {v₁ : Set.Iio o → α → Set.Iio o} {v₂ : Set.Iio o → β → Set.Iio o}


def LiftRank (v : State O → O) (x : State O) (a : O) :=
  ∃ (n i : ℕ) (p : O) (t : O → Fin n → O) (w : Fin n → O), RealTuple z p t w ∧
    x = placed i w ∧ Value z p (fun b => v (placed i (t b))) a

theorem tuple_generate (w : Fin n → O) : ∃ p v, RealTuple z p v w := by
  let x := fun i : ℕ => if h : i < n then w ⟨i,h⟩ else c₀
  letI : Nonempty O := ⟨c₀⟩
  obtain ⟨d,r⟩ := (Set.finite_range w).bddAbove
  obtain ⟨k,l⟩ := orbit_cofinal z d
  have e (i) : x i < κ (k+1) := by
    unfold x
    split
    · exact ((r (Set.mem_range_self _)).trans_lt l).trans (kappa_lt_succ A z k)
    exact kappa_strictMono A z (Nat.zero_lt_succ _)
  obtain ⟨p,_,t⟩ := common z (x:=x) (n:=k) (fun i => Origin.small z (e i))
  have h (i : Fin n) : ∃ g, Value z p g (w i) := by
    simpa only [x,dif_pos i.prop] using t i.val
  choose g m using h
  exact ⟨p,fun a i => g i a,m⟩

theorem LiftRank.total (v : State O → O) (s : State O) : ∃ a, LiftRank z v s a := by
  obtain ⟨w,e⟩ := place_state s
  obtain ⟨p,g,r⟩ := tuple_generate z w
  obtain ⟨a,t⟩ := Value.total z p (fun b => v (placed s.2 (g b)))
  exact ⟨a,_,_,p,g,w,r,e.symm,t⟩

theorem LiftRank.strict (r : Scale L d v₀) (h : LiftRank z v₀ s a) (w : LiftRank z v₀ t b)
    (k : Previous L ((j) d) s t) : a < b := by
  obtain ⟨n,i,p,f,u,c,rfl,m⟩ := h
  obtain ⟨l,y,q,g,v,e,rfl,r'⟩ := w
  exact (m.pair_lt z r').mpr ((c.previous z e L d i y).mono z
    (fun _ _ t => r.strict (t.mpr k)))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tuple_generate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.LiftRank.total
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.LiftRank.strict
