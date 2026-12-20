import LogicUnity.CrossRepo.JointPinsWellorderWindowLiftTest

/-!
# Any one cofinal tail class of nontranslating maps suffices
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

local notation "PAdd" => Ordinal.IsPrincipal (· + ·)

variable {i l : ℕ} {y : ℕ → Set.Iio o}
variable {F G : ℕ → ℕ → Prop}
local notation "shifted" => Bounds.tail (Bounds.actions A z)

variable {W : Ultrafilter (ℕ × ℕ)}
local notation "Edges" => Set (ℕ × ℕ)

variable {f g : Set.Iio o → Set.Iio o}

variable {w : List ℕ} {B : Set (Set.Iio o × Set.Iio o)}

variable {E : Set (ℕ × ℕ)} {g' : ℕ × ℕ → Set.Iio o}

variable {m r : ℕ}
local notation "I" => fun n => Set.Ico (κ (n+1)) (κ (n+2))
local notation "K" => fun n => Set.Ico (κ n) (κ (n+1))

local notation "level" => grade z

open Reindex
variable {σ τ : ℕ → ℕ}
variable {P Q : (ℕ → ℕ) → Prop}

def UnboundedShift (τ : ℕ → ℕ) :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ i ≥ n, i + m < τ i

def SameTail (τ σ : ℕ → ℕ) := ∃ n : ℕ, ∀ i ≥ n, σ i = τ i

theorem UnboundedShift.tail (h : UnboundedShift τ) (t : SameTail τ σ) : UnboundedShift σ := by
  obtain ⟨n,e⟩ := t
  intro m
  obtain ⟨l,r⟩ := h m
  exact ⟨max l n,fun i w => (r _ ((le_max_left _ _).trans w)).trans_eq
    (e i ((le_max_right _ _).trans w)).symm⟩

theorem UnboundedShift.dense (h : UnboundedShift τ) (v : StrictMono τ) :
    PrefixComplete (SameTail τ) := by
  intro σ s n
  let g := fun i => if i < n then σ i else max (σ n + i - n) (τ i)
  have b := s.le_apply (x:=n)
  refine ⟨g,?_,?_,fun _ q => (if_pos q).symm⟩
  · intro i k l
    have := s l
    have := v l
    unfold g
    split_ifs
    · exact s l
    · have e := s (show i < n by omega)
      omega
    · omega
    omega
  obtain ⟨r,w⟩ := h (σ n)
  refine ⟨max n r,fun i q => ?_⟩
  have e := w i ((le_max_right _ _).trans q)
  rw [show g i = _ from if_neg (not_lt_of_ge ((le_max_left _ _).trans q))]
  omega

theorem tails_countable (τ : ℕ → ℕ) : Set.Countable {σ | SameTail τ σ} := by
  let assemble := fun t : Σ n : ℕ, Fin n → ℕ => fun i =>
    if h : i < t.1 then t.2 ⟨i,h⟩ else τ i
  apply (Set.countable_range assemble).mono
  rintro σ ⟨n,e⟩
  refine ⟨⟨n,fun i => σ i.val⟩,?_⟩
  funext i
  change (if h : i < n then σ i else τ i) = σ i
  split
  · rfl
  exact (e i (by omega)).symm

theorem same_tail_iff (h : UnboundedShift τ) (v : StrictMono τ) :
    StrictLifts z (SameTail τ) ↔ Bounds.Solvable act := strict_lifts_iff z (h.dense v)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.UnboundedShift.dense
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tails_countable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.same_tail_iff
