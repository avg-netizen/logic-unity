import LogicUnity.CrossRepo.JointPinsWellorderSeedLaws

/-!
# A common ordinal cut for every late term of a descent

Minimize the strict sampled upper bound over the entire chain.
All later terms stay below it on a large event. At any earlier or
later term, each strictly smaller ordinal is a strict sampled lower
bound, by comparing once to the next term.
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
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
variable {p : Set.Iio o} {x : ℕ → Set.Iio o}
variable {r : ℕ → Set.Iio o → Ordinal.{u+1}} {δ : Ordinal.{u+1}}


theorem seed_either (p : O) (Q : O → Prop) : Seed z p Q ∨ Seed z p (fun a => ¬Q a) := by
  obtain ⟨n,m⟩ := orbit_cofinal z p
  let d := κ n
  let t : Set.Iio ((j) d) := ⟨p,m.trans_le (Horizon.index_strict z.val).le_apply⟩
  letI : Nonempty (Set.Iio d) := ⟨⟨p,m⟩⟩
  by_cases h : (Main d).Large {s | Q (s t).val}
  · exact .inl ⟨d,inferInstance,t,rfl,h⟩
  exact .inr ⟨d,inferInstance,t,rfl,pair_decides z (Q:=fun a _ => Q a) t t h⟩

structure Plateau (r : ℕ → O → Ordinal.{u+1}) (x : ℕ → O) (δ : Ordinal.{u+1}) (N : ℕ) : Prop where
  below : ∀ n ≥ N, Seed z (x n) (fun a => r n a < δ)
  above : ∀ γ < δ, ∀ n, Seed z (x n) (fun a => γ < r n a)

theorem Descends.plateau (h : Descends z r x) : ∃ δ N, Plateau z r x δ N := by
  let S : Set Ordinal.{u+1} := {d | ∃ n, Seed z (x n) (fun a => r n a < d)}
  have u : S.Nonempty := by
    refine ⟨Order.succ (⨆ a, r 0 a),0,seed_bound z (Horizon.index_strict z.val).le_apply ?_⟩
    exact fun a _ => (Ordinal.le_iSup (r 0) a).trans_lt (Order.lt_succ _)
  let d := wellFounded_lt.min S u
  obtain ⟨n,b⟩ : ∃ n, Seed z (x n) (fun a => r n a < d) := wellFounded_lt.min_mem S u
  refine ⟨d,n,?_,?_⟩
  · intro m l
    rcases l.eq_or_lt with e|e
    · exact e ▸ b
    exact b.push z (h.compare z e) (fun _ _ w t => t.trans w)
  intro γ l m
  rcases seed_either z (x m) (fun a => γ < r m a) with k|k
  · exact k
  have v : γ ∈ S :=
    ⟨m+1,k.push z (h m) (fun _ _ w t => t.trans_le (le_of_not_gt w))⟩
  exact (l.not_ge (wellFounded_lt.min_le v)).elim

variable {N : ℕ}

theorem Plateau.big (h : Plateau z r x δ N) (s : ℕ → Ordinal.{u+1}) (m : ∀ n, s n < δ) :
    ∃ γ < δ, ∀ n, s n < γ := by
  by_contra! u
  have t : Seed z (x N) (fun a => ∃ n, r N a ≤ s n) :=
    (h.below N le_rfl).mono z (fun _ b => u _ b)
  obtain ⟨n,v⟩ := Seed.pick z (fun n a => r N a ≤ s n) t
  obtain ⟨_,w,l⟩ := (v.both z (h.above _ (m n) N)).witness z
  exact l.not_ge w


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Descends.plateau
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Plateau.big
