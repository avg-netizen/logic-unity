import LogicUnity.CrossRepo.RoadCrossRootFoothillPass

/-!
# Ranks from a normal form that need not be reached

A second form of `RoadCrossRootFoothillPass` (region N, lane A, 26 December 2026), for systems in which steps from a normal element pass the
smaller ones only up to normal form. `G x`: `x` is good. `f x`: its normal form (or any value in a linear order `N`).

* `acc`, `rank_eq`: if steps from good elements lead to good elements with smaller `f`, and each `s < f x` is at most `f y` for some step or steps
  from `x` to a good `y`, then the rank of `x` is the order type of the elements of `N` below `f x`.
* `wf`: if all runs from good elements end and every element of `N` is a value, `N` is well-ordered.
-/

namespace LogicUnity.CrossRepo.RoadCrossRootFoothillPassValue
open Relation Ordinal
universe u
variable {X N : Type u} [LinearOrder N]

structure Valued (St : X → X → Prop) (G : X → Prop) (f : X → N) : Prop where
  fall : ∀ {x y}, G x → St x y → G y ∧ f y < f x
  pass : ∀ {x s}, G x → s < f x → ∃ y, TransGen St x y ∧ s ≤ f y

variable {St : X → X → Prop} {G : X → Prop} {f : X → N} (V : Valued St G f)
include V

theorem good {x y : X} (g : G x) (c : TransGen St x y) : G y := by
  induction c with
  | single c => exact (V.fall g c).1
  | tail _ c ih => exact (V.fall ih c).1
theorem acc_of {x : X} (g : G x) (a : Acc (fun v w => St w v) x) : Acc (· < ·) (f x) := by
  have b : Acc (TransGen fun v w => St w v) x := a.transGen
  clear a
  induction b with
  | intro x _ ih =>
    refine ⟨_, fun s hs => ?_⟩
    obtain ⟨y, c, l⟩ := V.pass g hs
    have a := ih y (transGen_swap.2 c) (good V g c)
    rcases l.eq_or_lt with rfl | l
    exacts [a, a.inv l]
theorem wf (a : ∀ x, G x → Acc (fun v w => St w v) x) (sur : ∀ t, ∃ x, G x ∧ f x = t) : WellFoundedLT N :=
  ⟨⟨fun t => by obtain ⟨x, g, rfl⟩ := sur t; exact acc_of V g (a x g)⟩⟩

variable [WellFoundedLT N]
theorem acc_le {x : X} (g : G x) : ∃ a : Acc (fun v w => St w v) x, a.rank ≤ typein (α := N) (· < ·) (f x) := by
  induction o : f x using WellFoundedLT.induction generalizing x with
  | _ o ih =>
    subst o
    have st : ∀ y, St x y → ∃ a : Acc (fun v w => St w v) y, a.rank < typein (α := N) (· < ·) (f x) := fun y s => by
      obtain ⟨g', l⟩ := V.fall g s
      obtain ⟨a, h⟩ := ih _ l g' rfl
      exact ⟨a, h.trans_lt ((typein_lt_typein (· < ·)).2 l)⟩
    refine ⟨⟨_, fun y s => (st y s).1⟩, ?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun ⟨y, s⟩ => Order.succ_le_of_lt (st y s).2
theorem acc {x : X} (g : G x) : Acc (fun v w => St w v) x := (acc_le V g).1
theorem le_rank {x : X} (g : G x) (a : Acc (fun v w => St w v) x) : typein (α := N) (· < ·) (f x) ≤ a.rank := by
  induction o : a.rank using WellFoundedLT.induction generalizing x with
  | _ o ih =>
    subst o
    refine le_of_forall_lt fun o ho => ?_
    obtain ⟨s, rfl⟩ := typein_surj (α := N) (· < ·) (ho.trans (typein_lt_type (· < ·) (f x)))
    obtain ⟨y, c, l⟩ := V.pass g ((typein_lt_typein (· < ·)).1 ho)
    obtain ⟨a', h⟩ := RoadCrossRootFoothillPass.rank_trans a c
    exact (((typein_le_typein (· < ·)).2 (not_lt.2 l)).trans (ih _ h (good V g c) a' rfl)).trans_lt h
/-- **The rank of a good element is the order type of the elements of `N` below its value.** -/
theorem rank_eq {x : X} (g : G x) (a : Acc (fun v w => St w v) x) : a.rank = typeLT {s : N // s < f x} :=
  ((acc_le V g).2.antisymm (le_rank V g a)).trans (RoadCrossRootFoothillPass.typein_eq _)
end LogicUnity.CrossRepo.RoadCrossRootFoothillPassValue
