import LogicUnity.CrossRepo.JointPinsWellorderWindowGlobalSupport

/-!
# The ultrafilter misses every bounded separator

All projections of the original minima to the generated sets
are constant on the two endpoints almost everywhere. Thus both
endpoint sequences are cofinal modulo that same ultrafilter.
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

theorem Rigid.generated (h : Rigid z R i p W) (t : Gap z p d)
    (m : Paint z R F y) (w : ∀ l, FromBelow z a (y l))
    (u : y i < (j) d) : {e | F e.1 e.2} ∉ W := by
  intro e
  have v := (paint_iff z).mp m
  have c := generated_solution z v w i
  have r := (Horizon.index_strict z.val).lt_iff_lt.mp (c.trans_lt u)
  exact (t.bot _ r).not_ge (h.forces _ e _ ((paint_iff z).mpr
    (Bounds.push A z (Bounds.Problem.solves_least (feasible z v)))))

theorem Rigid.equal_caps (h : Rigid z R i p W) (t : Gap z p d)
    (m : R.Solves shifted x) (u : x i = p) (n : ℕ) :
    {e | cap z n (x e.1) = cap z n (x e.2)} ∈ W := by
  obtain ⟨s,l⟩ := orbit_cofinal z d
  let r := n+s+1
  have e : breadth d ≤ κ r := (breadth_le (a:=d) (b:=d)
    ⟨id,fun _ c => ⟨_,c,le_rfl,c⟩⟩).trans
    (l.le.trans ((kappa_strictMono A z).monotone (by unfold r; omega)))
  let F := fun l s => cap z r (x l) ≠ cap z r (x s)
  have c : Paint z R F (cap z r ∘ x) :=
    ⟨fun _ _ e => cap_mono z _ (m.1 _ _ e).le,
      fun _ _ e w => (cap_mono z _ (m.1 _ _ e).le).lt_of_ne w,
      fun k _ _ e => cap_weak z (k:=k) (m.2 _ _ _ e) _⟩
  have a : cap z r (x i) < (j) d := u.symm ▸ (cap_inside_iff z t).mpr e
  have v : {e | cap z r (x e.1) = cap z r (x e.2)} ∈ W :=
    Ultrafilter.compl_notMem_iff.mp (h.generated z t c
      (fun _ => (cap_spec z r _).1.bound z) a)
  exact Filter.mem_of_superset v (fun _ => cap_equal z (show n ≤ r by unfold r; omega))

theorem Rigid.escapes (h : Rigid z R i p W) (t : Gap z p d)
    (m : R.Solves shifted x) (u : x i = p) (a : O) :
    {e | a < x e.1 ∧ x e.1 < x e.2} ∈ W := by
  obtain ⟨n,b⟩ := orbit_cofinal z a
  refine Filter.mem_of_superset (Filter.inter_mem h.strict (h.equal_caps z t m u n)) ?_
  rintro ⟨l,s⟩ ⟨e,v⟩
  have w := m.1 _ _ e
  refine ⟨lt_of_not_ge (fun c => w.not_ge ?_),w⟩
  exact ((cap_spec z n _).2.trans_eq v.symm).trans
    (cap_le z (Origin.small z ((c.trans_lt b).trans (kappa_lt_succ A z n))) le_rfl)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Rigid.generated
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Rigid.equal_caps
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Rigid.escapes
