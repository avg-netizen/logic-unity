import LogicUnity.CrossRepo.JointPinsWellorderWindowLeftAction

/-!
# A countable testing family disjoint from the finite programs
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

theorem UnboundedShift.ne (h : UnboundedShift σ) : σ ≠ id := by
  obtain ⟨n,e⟩ := h 0
  exact fun t => (e n le_rfl).ne' (congrFun t n)

theorem UnboundedShift.no_total (h : UnboundedShift σ) : ¬RealizeRestriction.TotalMap σ := by
  rintro ⟨_,m,_,n,w⟩
  obtain ⟨k,t⟩ := h m
  exact (t _ (le_max_left k n)).ne' (w _ (le_max_right k n))

def tailFamily (τ : ℕ → ℕ) : Set (Self ho) :=
  {x | ∃ σ, SameTail τ σ ∧ ∃ (h : StrictMono σ) (u : σ ≠ id), x = arrow z h u}

theorem family_countable (τ : ℕ → ℕ) : (tailFamily z τ).Countable := by
  let T := {σ | SameTail τ σ ∧ StrictMono σ ∧ σ ≠ id}
  have c : T.Countable := (tails_countable τ).mono (fun _ e => e.1)
  letI := c.to_subtype
  let g := fun t : T => arrow z t.prop.2.1 t.prop.2.2
  apply (Set.countable_range g).mono
  rintro x ⟨σ,s,h,u,rfl⟩
  exact ⟨⟨σ,s,h,u⟩,rfl⟩

theorem family_lifted {u : Self ho} (t : u ∈ tailFamily z τ) : Lifted z u := by
  obtain ⟨σ,_,h,v,rfl⟩ := t
  exact ⟨σ,h,v,rfl⟩

theorem family_excluded (h : UnboundedShift τ) {x : Self ho} (t : x ∈ tailFamily z τ) :
    (∀ w : Code, RealizeQiSource.eval C z w ≠ x) ∧
    (∀ y, Lifted z y → ¬Reindex.Preserves z ((A).app x y)) := by
  obtain ⟨σ,s,m,u,rfl⟩ := t
  have f := (h.tail s).no_total
  refine ⟨fun w e => f ((program_iff z m u).mp ⟨w,e⟩),?_⟩
  rintro y ⟨g,d,v,rfl⟩ p
  obtain ⟨a,_,r,_⟩ := Reindex.first z d v
  obtain ⟨k,e⟩ := (tail_of_preserved z m u d v r p).translate m u
  exact f ⟨m,k+1,Nat.succ_pos _,a,e⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.family_countable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.family_lifted
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.family_excluded
