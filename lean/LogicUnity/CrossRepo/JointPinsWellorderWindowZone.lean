import LogicUnity.CrossRepo.JointPinsWellorderWindowGraded

/-!
# Keeping only the high comparisons with equal generated endpoints

One may first discard every comparison below a chosen critical
bound and every pair separated by a generated point at that
bound. At the first failure the remaining set still belongs to
the same ultrafilter.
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

variable {A' : Set (ℕ × ℕ)}

def zone (x : ℕ → O) (n : ℕ) (S : Edges) :=
  {e ∈ S | κ (n+1) ≤ x e.1 ∧ x e.1 < x e.2 ∧ level (x e.1) = level (x e.2) ∧
    cap z n (x e.1) = cap z n (x e.2)}

theorem zone_aligned (x : ℕ → O) (n : ℕ) (E : Edges) : Aligned z x (zone z x n E) := by
  rintro _ ⟨_,v,b,w,_⟩
  exact ⟨((kappa_strictMono A z).monotone (Nat.succ_le_succ (Nat.zero_le _))).trans v,b,w⟩

theorem Rigid.zone_mem (h : Rigid z R i p W) (t : PrincipalGap z p d)
    (m : R.Solves shifted x) (u : x i = p) (c : E ∈ W) (n : ℕ) :
    zone z x n E ∈ W := by
  have r := Filter.inter_mem (h.same_grade z t m u) (h.equal_caps z t.gap m u n)
  refine Filter.mem_of_superset (Filter.inter_mem c
    (Filter.inter_mem (h.escapes z t.gap m u (κ (n+1))) r)) ?_
  rintro _ ⟨b,⟨v,w⟩,e⟩
  exact ⟨b,v.le,w,e⟩

def Handles (p d : O) (x : ℕ → O) (E : Edges) :=
  ∃ n, ∃ q < d, ∃ v, Graded z p q x (zone z x n E) v

theorem Rigid.fails (h : Rigid z R i p W) (t : PrincipalGap z p d)
    (m : R.Solves shifted x) (u : x i = p) (c : E ∈ W) : ¬Handles z p d x E := by
  rintro ⟨n,q,b,v,w⟩
  obtain ⟨f,g,a,r⟩ := (w.prices z (t.large z).le (zone_aligned z _ _ _)).build z
    (t.large z).le
  have e : distinguishes W (f ∘ x) := Filter.mem_of_superset (h.zone_mem z t m u c n) r
  have y : (f ∘ x) i < d := (congrArg f u).trans_lt (a.trans_lt b)
  exact (t.gap.bot _ y).not_ge (h.upper z m (g.restrict z _) e)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.zone_aligned
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Rigid.zone_mem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Rigid.fails
