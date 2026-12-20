import LogicUnity.CrossRepo.JointPinsRankReindexTranslate
import LogicUnity.CrossRepo.JointPinsRankReindexGap

/-!
# Characterizing the closure of the finite omission words

A nontrivial map in the closure induces a strictly increasing map
of the critical sequence. The induced map fixes its lift uniquely.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace Reindex
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
variable {ho : IsSuccPrelimit o} {l r : List ℕ} {a b i k n : ℕ} {f g : ℕ → ℕ}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o

def Approximated (w : Ar) :=
  ∀ n, ∃ l, ∀ x, objMem x (V (κ n)) → w.val.val x = onRank z l x

def Preserves (w : Ar) := ∀ i, ∃ j, (A).act w (κ i) = κ j

def Lifted (w : Ar) :=
  ∃ (f : ℕ → ℕ) (h : StrictMono f) (u : f ≠ id), w = arrow z h u

theorem word_at {w : Ar} (t : ∀ x, objMem x (V (κ n)) → w.val.val x = onRank z l x)
    (m : i < n) : (A).act w (κ i) = κ (route l i) := by
  apply (levels o).injective
  exact (point_index w.val _).trans
    ((t _ (level_lt.mpr (kappa_strictMono A z m))).trans (onRank_point z l i))

theorem preserves {w : Ar} (p : Approximated z w) : Preserves z w := by
  intro i
  obtain ⟨l,u⟩ := p (i+1)
  exact ⟨_,word_at z u (Nat.lt_succ_self i)⟩

theorem closure (w : Ar) : Lifted z w ↔ Approximated z w := by
  constructor
  · rintro ⟨f,h,u,rfl⟩ n
    exact ⟨word h n,fun _ m => extend_at z h (fun _ l => match_word h l.le) m⟩
  intro q
  choose f t using preserves z q
  have h : StrictMono f := by
    intro i j m
    apply (kappa_strictMono A z).lt_iff_lt.mp
    rw [←t,←t]
    exact (A).act_strictMono _ (kappa_strictMono A z m)
  have e : w.val.val = extend z h := by
    funext x
    obtain ⟨n,m⟩ := cover z x
    obtain ⟨l,p⟩ := q n
    have a (i) (b : i < n) : route l i = f i :=
      (kappa_strictMono A z).injective ((word_at z p b).symm.trans (t i))
    exact (p x m).trans (extend_at z h a m).symm
  have u : f ≠ id := by
    intro v
    subst f
    rw [identity] at e
    obtain ⟨i,m⟩ := w.val.prop.2
    exact m (congrFun e _)
  exact ⟨f,h,u,Subtype.ext (Subtype.ext e)⟩

theorem applied (h : StrictMono f) (u : f ≠ id) (d : StrictMono g) (v : g ≠ id)
    (p : ∀ i < a, g i = i) (m : a < g a) (t : ∀ i ≥ a, f i = i + (k+1)) :
    Lifted z ((A).app (arrow z h u) (arrow z d v)) := by
  apply (closure z _).mpr
  intro n
  let N := max n (a+1)
  have b : a < N := Nat.lt_of_succ_le (le_max_right _ _)
  obtain ⟨l,r⟩ := approximate d N
  have w : route l ≠ id := fun e => m.ne ((congrFun e a).symm.trans (r a b.le))
  have s := low (l:=l) (n:=a) fun i k => (r i (k.trans b).le).trans (p i k)
  have y := apply_through z h u d v (strict l) w (n:=N) (fun _ l => (r _ l.le).symm)
  have i : n ≤ f N := (le_max_left n (a+1)).trans h.le_apply
  refine ⟨l.map f,fun x e => ?_⟩
  exact (y.lower ((kappa_strictMono A z).monotone i) x e).trans
    (congrFun (across_word z h u t w s) x)

end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.word_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.preserves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.closure
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.applied
