import LogicUnity.CrossRepo.JointPinsWellorderWindowSegment

/-!
# One coherent sequence of strict and weak obstructions

At each stage a finite chain of exact dependencies traverses a
strict omission above the last ceiling and then a large active
move. The next stage starts at that very target.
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

variable {r w c : ℕ → ℕ}

structure Sequence (R : Bounds.Problem) (x : ℕ → O) (r w c : ℕ → ℕ) : Prop where
  solves : R.Solves TailAct x
  next : ∀ n, Segment z R x (c n) (r n) (w n) (c (n+1)) (r (n+1))

theorem run (m : R.Solves TailAct x) (t : Gap z (x i) (ceil (x i)))
    (u : ∀ y, R.Solves TailAct y → ∀ l, x l ≤ y l) (n : ℕ) :
    ∃ r w c, r 0 = i ∧ c 0 = n ∧ Sequence z R x r w c := by
  let T := {p : ℕ × ℕ // Gap z (x p.1) (ceil (x p.1))}
  have r (p : T) : ∃ (w : ℕ) (q : T), Segment z R x p.val.2 p.val.1 w q.val.2 q.val.1 := by
    obtain ⟨w,k,s,h⟩ := next_segment z m p.prop u p.val.2
    exact ⟨w,⟨(s,k),(h.wide z m).2.1⟩,h⟩
  choose w f e using r
  let g := fun a => Nat.rec (motive:=fun _ => T) ⟨(i,n),t⟩ (fun _ p => f p) a
  exact ⟨fun a => (g a).val.1,w ∘ g,fun a => (g a).val.2,rfl,rfl,m,fun a => e (g a)⟩

theorem Sequence.labels (h : Sequence z R x r w c) : StrictMono c :=
  strictMono_nat_of_lt_succ fun n => (Nat.lt_succ_self _).trans (h.next n).label

theorem Sequence.grows (h : Sequence z R x r w c) (n : ℕ) :
    (j) (ceil (x (r n))) < x (w n) ∧ x (w n) < x (r (n+1)) :=
  ⟨((h.next n).high z h.solves).1,(h.next n).active.2.2⟩

theorem Sequence.cuts (h : Sequence z R x r w c) :
    StrictMono (fun n => ceil (x (r n))) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have u := h.grows z n
  exact (Horizon.index_strict z.val).lt_iff_lt.mp ((u.1.trans u.2).trans_le (le_upper z _))

theorem Sequence.escapes (h : Sequence z R x r w c) (d : O) :
    ∃ n, ∀ a ≥ n, d < ceil (x (r a)) := by
  obtain ⟨n,t⟩ := orbit_cofinal z d
  refine ⟨n+1,fun a l => lt_of_lt_of_le ?_ ((h.cuts z).monotone l)⟩
  have u := t.trans_le ((kappa_strictMono A z).monotone
    ((Nat.le_succ n).trans ((h.labels z).le_apply (x:=n+1))))
  exact (Horizon.index_strict z.val).lt_iff_lt.mp
    (((Horizon.index_strict z.val u).trans ((h.next n).high z h.solves).2).trans_le (le_upper z _))


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.run
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Sequence.grows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Sequence.cuts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Sequence.escapes
