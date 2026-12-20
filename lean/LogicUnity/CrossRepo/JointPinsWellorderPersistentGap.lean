import LogicUnity.CrossRepo.JointPinsWellorderGapStep

/-!
# Failure requires infinitely many strict steps within a gap

No bounded family of initial seeds can generate an infinite tail.
Consequently even after the rank cut and the gap behavior have
stabilized, strict steps crossing a gap in the generated values
continue to occur.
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
local notation "act" => Bounds.actions A z
variable {R : Bounds.Problem} {x : ℕ → Set.Iio o} {i : ℕ}
local notation "Ref" => Bounds.Problem.Refutation
local notation "Win" => Bounds.Problem.Wins
variable {p q : Set.Iio o} {k : Option ℕ} {l : ℕ}
local notation "allows" => Bounds.Problem.Permits
variable {v : ℕ → ℕ} {y : ℕ → Set.Iio o} {c : ℕ → Option ℕ}
variable {δ : Ordinal.{u+1}}

theorem Guided.fresh (h : Guided z R x v y c) (N : ℕ) :
    ∃ m ≥ N, ¬ Generates z (y m) (y (m+1)) := by
  by_contra! u
  have w (m : ℕ) (l : N ≤ m) : Generates z (y N) (y m) := by
    induction m, l using Nat.le_induction with
    | base => exact Generates.refl z _
    | succ m l ih => exact ih.trans z (u m l)
  obtain ⟨n,b⟩ := (h.down z).independent z (y N)
  exact b (max n N) (le_max_left ..) ⟨_,le_rfl,w _ (le_max_right ..)⟩

theorem Guided.strict_steps (h : Guided z R x v y c) (N : ℕ) :
    ∃ n ≥ N, c n = none ∧ y (n+1) < y n ∧
      ∀ t < y n, Generates z (y n) t → t < y (n+1) := by
  obtain ⟨n,w,b⟩ := h.fresh z N
  obtain ⟨u,t⟩ := (h.follows n).strict z b
  exact ⟨n,w,u,t,(h.follows n).preferred b⟩

structure RegularTail (R : Bounds.Problem) (v : ℕ → ℕ) (y : ℕ → O) (c : ℕ → Option ℕ)
    (δ : Ordinal.{u+1}) (N : ℕ) (g : ℕ → O) : Prop where
  tall : typeLT O < δ
  large : ∀ d < κ 0, ∀ s : O → Ordinal.{u+1}, (∀ i < d, s i < δ) →
    ∃ a < δ, ∀ i < d, s i < a
  crossing : ∀ n ≥ N, Crosses z (R.rank act (v n)) (y n) (g n) δ
  exact : ∀ n ≥ N, ExactCut z (g n) (c n) (g (n+1))
  unbounded : ∀ d, ∃ n, ∀ m ≥ n, d < g m

theorem Guided.regular (h : Guided z R x v y c) :
    ∃ δ N g, RegularTail z R v y c δ N g := by
  obtain ⟨δ,N,m⟩ := (h.down z).plateau z
  have k (n : ℕ) : ∃ d, N ≤ n → Crosses z (R.rank act (v n)) (y n) d δ := by
    by_cases b : N ≤ n
    · obtain ⟨d,u⟩ := m.gap z b (R.monotone_rank act (v n))
      exact ⟨d,fun _ => u⟩
    exact ⟨y n,fun a => (b a).elim⟩
  choose g w using k
  refine ⟨δ,N,g,m.large z (h.down z),fun _ l => m.regular z l,w,?_,?_⟩
  · exact fun n l => (h.follows n).exactCut z (w _ l) (w _ (l.trans (Nat.le_succ _)))
  intro d
  obtain ⟨n,t⟩ := (h.down z).escapes z ((j) d)
  refine ⟨max n N,fun a l => ?_⟩
  exact (Horizon.index_strict z.val).lt_iff_lt.mp
    ((t a ((le_max_left ..).trans l)).trans (w a ((le_max_right ..).trans l)).gap.top)


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Guided.fresh
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Guided.strict_steps
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Guided.regular
