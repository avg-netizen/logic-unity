import LogicUnity.CrossRepo.JointPinsWellorderWindowWordList

/-!
# Critical interval indices are already equal modulo the ultrafilter

The map taking each shifted interval to the first point of the
corresponding ground interval is itself a projection. At a
nonimage point it falls strictly below the ground endpoint.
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

noncomputable def grade (a : O) := if t : κ 1 ≤ a then (in_slice z t).choose else 0

theorem grade_spec (t : κ 1 ≤ a) : a ∈ (I) (grade z a) := by
  rw [grade,dif_pos t]
  exact (in_slice z t).choose_spec

theorem grade_eq (h : a ∈ (I) n) : grade z a = n :=
  slice_unique z (grade_spec z
    (((kappa_strictMono A z).monotone (Nat.succ_le_succ (Nat.zero_le n))).trans h.1)) h

theorem bottom_projection : Projection z ((κ) ∘ grade z) := by
  let v := fun (n : ℕ) (_ : O) => κ n
  have h : Rows z v := by
    refine ⟨fun n => ⟨monotone_const.monotoneOn _,fun _ _ => ⟨le_rfl,
      (kappa_lt_succ A z n).le⟩⟩,?_⟩
    exact fun n k t _ _ => (next_critical z t).ge
  have e : ((κ) ∘ grade z) = assemble z v := by
    funext a
    by_cases t : κ 1 ≤ a
    · rw [assembled z (grade_spec z t)]
      rfl
    rw [Function.comp_apply,grade,dif_neg t,assemble,dif_neg t]
  rw [e]
  exact h.projection z

theorem PrincipalGap.floor (h : PrincipalGap z p d) : κ (grade z p) < d := by
  apply (Horizon.index_strict z.val).lt_iff_lt.mp
  exact (grade_spec z (h.large z).le).1.trans_lt h.gap.top

theorem Rigid.same_grade (h : Rigid z R i p W) (t : PrincipalGap z p d)
    (m : R.Solves shifted x) (u : x i = p) :
    {e | grade z (x e.1) = grade z (x e.2)} ∈ W := by
  by_contra r
  have w := Filter.inter_mem h.strict (Ultrafilter.compl_mem_iff_notMem.mpr r)
  have c : distinguishes W (((κ) ∘ grade z) ∘ x) := by
    refine Filter.mem_of_superset w ?_
    intro e v
    exact ((bottom_projection z).monotone (m.1 _ _ v.1).le).lt_of_ne
      (fun b => v.2 ((kappa_strictMono A z).injective b))
  have b := h.upper z m ((bottom_projection z).restrict z x) c
  have g : κ (grade z (x i)) < d := u.symm ▸ t.floor z
  exact (t.gap.bot _ g).not_ge b

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.grade_spec
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.bottom_projection
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.PrincipalGap.floor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Rigid.same_grade
