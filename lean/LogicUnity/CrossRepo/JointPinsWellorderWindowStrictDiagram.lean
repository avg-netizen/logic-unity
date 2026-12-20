import LogicUnity.CrossRepo.JointPinsWellorderWindowSimultaneousMap

/-!
# Purely strict finite comparisons on a countable set

Assign one point in the preceding critical interval to each
chosen ordinal. Require only strict comparisons under finite
decreasing lists and the pointwise image bounds. There is no
ultrafilter, root choice, or auxiliary comparison graph in the
statement.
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

structure StrictDiagram (S : Set O) (f : O → O) : Prop where
  interval : ∀ a ∈ S, f a ∈ (K) (level a)
  below : ∀ a ∈ S, (j) (f a) ≤ a
  order : ∀ a ∈ S, ∀ b ∈ S, ∀ w ∈ wordList (level a) (level b),
    b < product z w a → f b < ground z w (f a)

def StrictDiagrams :=
  ∀ S : Set O, S.Countable → (∀ a ∈ S, κ 1 ≤ a) → ∃ f, StrictDiagram z S f

theorem diagrams (h : Bounds.Solvable act) : StrictDiagrams z := by
  intro S c u
  let T := S ∪ ⋃ w : List ℕ, (product z w) '' S
  have t : T.Countable := c.union (Set.countable_iUnion (fun _ => c.image _))
  obtain ⟨f,v,m,r⟩ := simultaneous_map z h t
  refine ⟨f,⟨?_,fun a _ => r a,?_⟩⟩
  · intro a l
    have w := grade_spec z (u _ l)
    exact ⟨(v.slice z w).1,(Horizon.index_strict z.val).lt_iff_lt.mp ((r _).trans_lt w.2)⟩
  intro a l b e w _ q
  have a' : product z w a ∈ T := .inr (Set.mem_iUnion.mpr ⟨w,a,l,rfl⟩)
  exact (m (.inl e) a' q).trans_le (v.word z _ _)

theorem StrictDiagram.grades (h : StrictDiagram z S f) (t : PrincipalGap z p d) (r : p ∈ S)
    (u : Aligned z x E) (m : ∀ e ∈ E, x e.1 ∈ S) :
    f p < d ∧ Graded z p (f p) x E (fun e => f (x e.1)) := by
  refine ⟨(Horizon.index_strict z.val).lt_iff_lt.mp ((h.below _ r).trans_lt t.gap.top),
    h.interval _ r,fun _ e => h.interval _ (m _ e),?_,?_⟩
  · intro e c w v b
    exact h.order _ r _ (m _ c) w v ((u _ c).2.1.trans_le b)
  intro e c g b w v l
  exact h.order _ (m _ c) _ (m _ b) w v ((u _ b).2.1.trans_le l)

theorem StrictDiagrams.two (h : StrictDiagrams z) : TwoClass z := by
  intro p d t x
  let S := insert p (Set.range x ∩ Set.Ici (κ 1))
  have c : S.Countable := ((Set.countable_range x).mono Set.inter_subset_left).insert _
  have v (a) (b : a ∈ S) : κ 1 ≤ a := b.elim (fun e => e.symm ▸ (t.large z).le)
    (fun y => y.2)
  obtain ⟨f,m⟩ := h S c v
  have e (E : Edges) : Handles z p d x E := by
    have b := zone_aligned z x 0 E
    have r := m.grades z t (.inl rfl) b
      (fun _ w => .inr ⟨Set.mem_range_self _,(b _ w).1⟩)
    exact ⟨0,_,r.1,_,r.2⟩
  exact ⟨Set.univ,e _,e _⟩

theorem strict_diagrams_iff : StrictDiagrams z ↔ Bounds.Solvable act :=
  ⟨fun h => (two_class_iff z).mp (h.two z),diagrams z⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.diagrams
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.StrictDiagram.grades
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.strict_diagrams_iff
