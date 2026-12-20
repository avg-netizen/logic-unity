import LogicUnity.CrossRepo.JointPinsWellorderWindowBinaryLift
import LogicUnity.CrossRepo.JointPinsWellorderPairFusion

/-!
# Countable suprema stay in the generated set

Use a common seed for the whole list. To compare the sampled
supremum with any upper bound, refine once more with that
bound and combine the countably many comparisons there.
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
variable {T : Set (Set.Iio o)}
local notation "low" => margin T
local notation "L" => κ (n+1)
local notation "H" => κ (n+2)
variable {f : Set.Iio o → ℕ → Set.Iio o} {i l : ℕ}
variable {P : ℕ → Prop}
local notation "topAt" => fun y => upper z (x y)
local notation "TailAct" => Bounds.tail (Bounds.actions A z)

variable {g h m r : Set.Iio o → Set.Iio o}

theorem seed_many (Q : ℕ → O → Prop) (t : ∀ i, Seed z p (Q i)) :
    Seed z p (fun a => ∀ i, Q i a) :=
  (Terms.pair_fusion z (fun i a _ => Q i a) (fun i => (t i).self z)).left z
    (fun _ _ h => h)

open Classical in
noncomputable def sup (x : ℕ → O) :=
  if c : ∃ a, ∀ i, x i ≤ a then wellFounded_lt.min {a | ∀ i, x i ≤ a} c else x 0

theorem sup_le (v : ∀ i, x i ≤ a) : sup x ≤ a := by
  rw [sup,dif_pos (show ∃ a, ∀ i, x i ≤ a from ⟨a,v⟩)]
  exact wellFounded_lt.min_le (show a ∈ {a | ∀ i, x i ≤ a} from v)

theorem le_sup (v : ∀ i, x i ≤ a) (i : ℕ) : x i ≤ sup x := by
  have c : ∃ a, ∀ i, x i ≤ a := ⟨a,v⟩
  rw [sup,dif_pos c]
  exact (show ∀ i, x i ≤ wellFounded_lt.min {a | ∀ i, x i ≤ a} c from
    wellFounded_lt.min_mem _ c) i

theorem common_upper {f : ℕ → O → O} (t : ∀ i, Value z p (f i) (x i))
    (u : Value z p (fun a => sup (fun i => f i a)) b) (m : ∀ i, x i ≤ d) :
    b ≤ d ∧ ∀ i, x i ≤ b := by
  obtain ⟨_,_,_,l,r⟩ := joint z p d
  have v := seed_many z _ (fun i => ((l.comp z (t i)).le z r).mp (m i))
  exact ⟨((l.comp z u).le z r).mpr (v.mono z (fun _ h => sup_le h)),
    fun i => ((l.comp z (t i)).le z (l.comp z u)).mpr (v.mono z (fun _ h => le_sup h i))⟩

theorem Origin.supremum (t : ∀ i, Origin z n (x i)) (u : ∀ i, x i ≤ d) :
    Origin z n (sup x) := by
  obtain ⟨p,b,e⟩ := common z t
  choose f l using e
  obtain ⟨a,m⟩ := Value.total z p (fun q => sup (fun i => f i q))
  have h := common_upper z l m (le_sup u)
  rw [show sup x = a from (sup_le h.2).antisymm h.1]
  exact ⟨p,b,m.generates z⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.seed_many
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.common_upper
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Origin.supremum
