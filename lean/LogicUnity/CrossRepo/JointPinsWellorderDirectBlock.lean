import LogicUnity.CrossRepo.JointPinsWellorderDirectTailStep

/-!
# The earlier model is the whole initial segment after an omega block
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "Shift" => ordinals z X
variable {i j n : ℕ} {d : Set.Iio o}
open RealizeAbstractRestriction
local notation "Y₀" => X ⊕ₗ ℕ

theorem unbounded (i : Height z X) : ∃ n, i < threshold z X n := by
  obtain ⟨F,d,rfl⟩ := (Shift).full i
  obtain ⟨n,l⟩ := orbit_cofinal z d
  refine ⟨n,?_⟩
  rw [← threshold_at z F,put_lt]
  exact l.trans_le ((kappa_strictMono A z).monotone (Nat.le_add_left ..))

theorem threshold_strict : StrictMono (threshold z X) :=
  (level_strict z ∅).comp (kappa_strictMono A z)

theorem stable (x : Stage z X) (h : height z x < threshold z X n) (l : n ≤ i) :
    tailMap z i x = tailMap z n x := by
  induction i, l using Nat.le_induction with
  | base => rfl
  | succ i l ih =>
    exact (tail_fixed z x (h.trans_le ((threshold_strict z).monotone l))).trans ih

noncomputable def block (x : Stage z X) : Stage z (X ⊕ₗ ℕ) :=
  tailMap z (unbounded z (height z x)).choose x

theorem block_eq (x : Stage z X) (h : height z x < threshold z X n) :
    block z x = tailMap z n x := by
  let q := unbounded z (height z x)
  rcases le_total n q.choose with t|t
  · exact stable z _ h t
  exact (stable z _ q.choose_spec t).symm

theorem block_pair (x y : Stage z X) :
    ∃ n, block z x = tailMap z n x ∧ block z y = tailMap z n y := by
  obtain ⟨a,t⟩ := unbounded z (height z x)
  obtain ⟨b,u⟩ := unbounded z (height z y)
  exact ⟨max a b,block_eq z x (t.trans_le ((threshold_strict z).monotone (le_max_left ..))),
    block_eq z y (u.trans_le ((threshold_strict z).monotone (le_max_right ..)))⟩

theorem block_injective : Function.Injective (block z (X:=X)) := by
  intro x y e
  obtain ⟨n,t,w⟩ := block_pair z x y
  rw [t,w] at e
  exact (tailMap z n).injective e

theorem block_mem (x y : Stage z X) : Mem (block z x) (block z y) ↔ Mem x y := by
  obtain ⟨n,t,w⟩ := block_pair z x y
  rw [t,w,← map_mem]

noncomputable def head (X : Type) [LinearOrder X] : Stage z X := point z (threshold z X 0)

theorem inside_block (x : Stage z X) : Mem (block z x) (head z (X ⊕ₗ ℕ)) := by
  obtain ⟨n,e⟩ := unbounded z (height z x)
  rw [head,← rank_lt_level,block_eq z x e,tail_below]
  exact e

theorem block_range (x : Stage z (X ⊕ₗ ℕ)) :
    x ∈ Set.range (block z (X:=X)) ↔ Mem x (head z (X ⊕ₗ ℕ)) := by
  constructor
  · rintro ⟨y,rfl⟩
    exact inside_block z y
  obtain ⟨n,y,rfl⟩ := tail_onto z x
  rw [head,← rank_lt_level,tail_below]
  exact fun t => ⟨y,block_eq z y t⟩

theorem transitive_range {x y : Stage z (X ⊕ₗ ℕ)} (m : Mem x y) (h : y ∈ Set.range (block z)) :
    x ∈ Set.range (block z) := by
  rw [block_range,head,← rank_lt_level] at h ⊢
  exact (ht_strict z m).trans h

theorem block_levels (i : Height z X) (n : ℕ) (l : i < threshold z X n) :
    block z (point z i) = tailMap z n (point z i) :=
  block_eq z _ (by rw [retract z]; exact l)

theorem block_level (x : Stage z X) : Level ho (block z x) ↔ Level ho x := by
  obtain ⟨n,t⟩ := unbounded z (height z x)
  rw [block_eq z x t,← map_level]

#print axioms unbounded
#print axioms threshold_strict
#print axioms stable
#print axioms block_eq
#print axioms block_pair
#print axioms block_injective
#print axioms block_mem
#print axioms block_range
#print axioms transitive_range
#print axioms block_level

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
