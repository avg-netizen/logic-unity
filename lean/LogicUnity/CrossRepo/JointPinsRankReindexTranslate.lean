import LogicUnity.CrossRepo.JointPinsRankReindexPrograms

/-!
# A translated tail acts on every later omission

After the shift becomes constant, application simply relabels every
omission index. The equality holds on every rank object.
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

theorem application_at (h : StrictMono f) (u : f ≠ id)
    (t : ∀ i ≥ n, f i = i + (k+1)) (r : n ≤ i) :
    (A).app (arrow z h u) (D i) = D (f i) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨p,g,l,w,e⟩ := RealizeRestriction.peel h t
    rw [RealizeRestriction.eventual_id l w,Function.comp_id] at e
    subst f
    have a : p ≤ i := by
      by_contra! b
      have m := t i r
      rw [RealizeRestriction.skip,if_pos b] at m
      omega
    change (A).app (arrow z (skipAt_mono p) (omit_ne p)) (D i) = D (skipAt p i)
    rw [arrow_skip,Products.Abstract.jj z a,skipAt,if_neg a.not_gt]
  | succ k ih =>
    obtain ⟨p,g,l,w,e⟩ := RealizeRestriction.peel h t
    subst f
    have v : g ≠ id := by
      intro d
      have q := w i r
      rw [d, id_eq] at q
      omega
    have a : p ≤ g i := by
      by_contra! b
      have m := t i r
      rw [Function.comp_apply,RealizeRestriction.skip,if_pos b] at m
      have := w i r
      omega
    change (A).app (arrow z ((skipAt_mono p).comp l) u) (D i) = D (skipAt p (g i))
    rw [←arrow_comp z (skipAt_mono p) (omit_ne p) l v,(universeLaws ho).left,
      arrow_skip,ih l v w,Products.Abstract.jj z a,skipAt,if_neg a.not_gt]

theorem cons_ne (i : ℕ) (l : List ℕ) : route (i::l) ≠ id :=
  fun e => (head_moves i l).ne' (congrFun e i)

theorem across_word (h : StrictMono f) (u : f ≠ id)
    (t : ∀ i ≥ n, f i = i + (k+1))
    (v : route l ≠ id) (s : ∀ i ∈ l, n ≤ i) :
    ((A).app (arrow z h u) (arrow z (strict l) v)).val.val = onRank z (l.map f) := by
  induction l with
  | nil => exact (v rfl).elim
  | cons i l ih =>
    have w := application_at z h u t (s i List.mem_cons_self)
    rw [List.map_cons,onRank]
    by_cases e : l = []
    · subst l
      change ((A).app (arrow z h u) (arrow z (skipAt_mono i) (omit_ne i))).val.val = _
      rw [arrow_skip,w]
      rfl
    have d : route l ≠ id := by
      cases l with
      | nil => contradiction
      | cons => exact cons_ne _ _
    have a : arrow z (strict (i::l)) v = (C).comp (D i) (arrow z (strict l) d) := by
      rw [←arrow_skip z i,arrow_comp z _ _ _ _ v]
      rfl
    rw [a,(universeLaws ho).right,w]
    exact congrArg (fun g => (D (f i)).val.val ∘ g)
      (ih d (fun j m => s j (List.mem_cons_of_mem i m)))

end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.application_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.cons_ne
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.across_word
