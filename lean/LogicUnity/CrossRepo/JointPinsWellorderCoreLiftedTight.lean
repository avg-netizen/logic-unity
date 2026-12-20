import LogicUnity.CrossRepo.JointPinsWellorderCoreLiftedRank

/-!
# The lift realizes all smaller ranks, including at discontinuities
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


theorem Seed.predecessor (r : Scale L d v₀) {x : O → State O}
    (t : Seed z p (fun a => g a < v₀ (x a))) :
    ∃ (n i : ℕ) (f : O → Fin n → O),
      Seed z p (fun a => Previous L d (placed i (f a)) (x a) ∧ v₀ (placed i (f a)) = g a) := by
  let Q := fun (u : ℕ × ℕ) (a : O) (f : Fin u.1 → O) =>
    Previous L d (placed u.2 f) (x a) ∧ v₀ (placed u.2 f) = g a
  have c : Seed z p (fun a => ∃ u f, Q u a f) := by
    refine t.mono z ?_
    intro a h
    obtain ⟨s,m,v⟩ := r.tight h
    obtain ⟨w,e⟩ := place_state s
    exact ⟨(s.1.card,s.2),w,show Previous L d (placed s.2 w) (x a) ∧
      v₀ (placed s.2 w) = g a from e.symm ▸ And.intro m v⟩
  obtain ⟨u,w⟩ := Seed.pick z (fun u a => ∃ f, Q u a f) c
  have m (a) : ∃ f, (∃ l, Q u a l) → Q u a f := by
    by_cases e : ∃ f, Q u a f
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨fun _ => p,fun h => (e h).elim⟩
  choose f h using m
  exact ⟨u.1,u.2,f,w.mono z h⟩

theorem LiftRank.tight (r : Scale L d v₀) (h : LiftRank z v₀ t a) (l : b < a) :
    ∃ s, Previous L ((j) d) s t ∧ LiftRank z v₀ s b := by
  obtain ⟨n,i,p,f,u,c,rfl,m⟩ := h
  obtain ⟨q,w,g,v,k⟩ := joint z p b
  have e : RealTuple z q (f ∘ w) u := fun i => v.comp z (c i)
  let y := fun s => placed i (f (w s))
  have t : Seed z q (fun s => g s < v₀ (y s)) := (k.lt z (v.comp z m)).mp l
  obtain ⟨l,r',x,b'⟩ := Seed.predecessor z r (x:=y) t
  choose a' p' using fun i => Value.total z q (fun s => x s i)
  have b₀ : RealTuple z q x a' := p'
  obtain ⟨w',m'⟩ := Value.total z q (fun s => v₀ (placed r' (x s)))
  have c' : w' = b := (m'.eq z k).mpr (b'.mono z (fun _ h => h.2))
  refine ⟨placed r' a',?_,l,r',q,x,a',b₀,rfl,c' ▸ m'⟩
  obtain ⟨s,u,w⟩ := (b'.both z (pair_diagonal z (b₀.previous z e L d r' i))).witness z
  exact w.mp u.1


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Seed.predecessor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.LiftRank.tight
