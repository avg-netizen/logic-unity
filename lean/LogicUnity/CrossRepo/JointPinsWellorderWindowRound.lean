import LogicUnity.CrossRepo.JointPinsWellorderWindowDense

/-!
# One fixed rounded problem witnesses every high-label obstruction

At a nonimage coordinate of a least assignment, choose the seed
cutoff once, before the labels to discard are specified. Every
larger cutoff works too. After throwing away all nonties and all
low weak labels there remains a cofinal path with infinitely many
actual strict comparisons.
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

variable {s : ℕ} {g : ℕ → ℕ}
local notation "rounded" => round z d ∘ x
local notation "pruned" => filtered z R (round z d ∘ x)

theorem least_region (m : R.Solves TailAct x) (t : Gap z (x i) (ceil (x i)))
    (u : ∀ v, R.Solves TailAct v → ∀ l, x l ≤ v l)
    (b : (j) (ceil (x i)) ≤ d) (n : ℕ) :
    ∃ s g, Reach z R x i s ∧
      HighPath z n pruned x (Reach z R x s) g ∧
      (∀ l, Marked z (n+1) (x (g l))) ∧
      (∀ l, round z d (x (g l)) < (j) (ceil (x (g l)))) := by
  obtain ⟨w,k,s,r⟩ := next_segment z m t u (n+1)
  have v := (r.wide z m).2
  have h := r.reach z
  obtain ⟨T,c⟩ := close z x
  have a := region z m v.1 c
  have e := ((dense_reach z h).up z b).round_lt z v.1.top
  obtain ⟨g,f⟩ := high_filtered z (n:=n) (round_envelope z m _ d) a
    (fun _ l => u _ l s) .refl (fun _ => (round_spec z d _).1) e v.2
  have o' (l) := (f.steps l).start z
  exact ⟨s,g,h,f,fun l => along_marked z (o' l) m v,
    fun l => ((dense_reach z (h.trans (o' l))).up z b).round_lt z (f.gap l).top⟩

theorem HighPath.omits (h : HighPath z n pruned x P g)
    (m : R.Solves TailAct x) (l : ℕ) :
    ¬FromBelow z d (x (g (l+1))) := by
  obtain ⟨_,_,_,e,w,r,_⟩ := (drop_tie z (h.steps l)).split z
  exact (rounded_miss z e w r).independent z m

theorem HighPath.composition (h : HighPath z n pruned x P g) (l : ℕ) :
    ∃ w, product z w (round z d (x (g l))) = round z d (x (g (l+1))) := by
  obtain ⟨_,_,_,_,_,_,r⟩ := (drop_tie z (h.steps l)).split z
  exact r

theorem HighPath.single_seed (h : HighPath z n pruned x P g) :
    ∃ p ≤ d, ∀ l, Generates z p (round z d (x (g l))) := by
  obtain ⟨p,b,t⟩ := (round_spec z d (x (g 0))).1
  refine ⟨p,b,?_⟩
  intro l
  induction l with
  | zero => exact t
  | succ l ih =>
    obtain ⟨w,e⟩ := h.composition z l
    rw [←e]
    exact ih.trans z (product_generates z _ _)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.least_region
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HighPath.omits
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HighPath.single_seed
