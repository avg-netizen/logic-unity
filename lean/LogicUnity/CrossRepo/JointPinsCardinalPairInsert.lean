import LogicUnity.CrossRepo.JointPinsCardinalPairLocal

/-!
# Inserting a point in a gap

If its class is already present, use the lower neighbor or an earlier
companion of the upper one. Otherwise begin at the lower neighbor or
its reserved point of equality.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace Duo
variable {α : Type v} {β : Type u} [LinearOrder α] [LinearOrder β]

variable {V : Moves α} {x y z : α} {F G : Set α} {f : α → IterUlt M} {n : ℕ}
local notation "R" => actual M

theorem insert_point (L : Laws V) (r : Realizes V (R) F f)
    (d : Neighbor F x z y) (h : Safe (R) (Multiple (n+2)) (f '' F)) :
    ∃ b : α → I, Set.EqOn b f F ∧ Realizes V (R) (insert z F) b ∧
      Safe (R) (Multiple n) (b '' insert z F) := by
  have X := Set.mem_image_of_mem f d.left
  have Y := Set.mem_image_of_mem f d.right
  have K := laws M
  have k := h.mono (U:=Multiple n) (fun _ q => q.weaken.weaken)
  have t := r.inc d.left d.right (d.lt.trans d.gt)
  by_cases l : V.Before x z
  · by_cases u : V.Before z y
    · have a : ∃ w, Multiple (n+2) w ∧ (R).Still w ∧ f x ≤ w ∧ w < f y := by
        by_cases p : (R).Still (f x)
        · exact ⟨f x,(h.nice X).good,p,le_rfl,t⟩
        obtain ⟨w,q,b,g,v⟩ := h.gap X Y p
          ((r.test d.left d.right).mpr (l.mono le_rfl d.gt.le))
        -- The former separator need serve only as the left edge.
        exact ⟨w,q,b,g.le,v⟩
      obtain ⟨w,q,b,g,v⟩ := a
      obtain ⟨j,e,m,o,a,m₂,st⟩ := fresh q (h.nice Y).good v b (V.Still z)
      have m₁ : (R).Before (f x) j := ((K.left b).mpr e).mono g le_rfl
      have i : Fit V (R) f x z y j :=
        ⟨g.trans_lt e,m,st,iff_of_true m₁ l,iff_of_true m₂ u⟩
      exact i.extend L K r d k o (fun p _ => ⟨w,q.weaken.weaken,b,
        g.lt_of_ne (fun f => p (f.symm ▸ b)),e⟩) a
    have a : V.Same z y := ⟨u,fun q => d.gt.asymm (L.lt q)⟩
    have w := mt (r.fix d.right).mp (L.different a d.gt).2
    obtain ⟨m,q,b,g⟩ := (h.nice Y).companion w
    have e := (r.test d.left d.right).mpr (l.mono le_rfl d.gt.le)
    have j := K.lt ((K.same_last g).mpr e)
    obtain ⟨p,v,t,o,c⟩ := inside q.weaken (h.nice Y).good.weaken b (K.different g b).1
    have s₁ := K.trans c.symm g
    have i : Fit V (R) f x z y p :=
      ⟨j.trans v,t,iff_of_false (K.different s₁ t).1 (L.different a d.gt).1,
        iff_of_true ((K.same_last s₁).mpr e) l,iff_of_false s₁.1 u⟩
    exact i.extend L K r d k o (Space.before K (k.gap X Y) s₁) (Space.close s₁)
  have a : V.Same x z := ⟨l,fun q => d.lt.asymm (L.lt q)⟩
  have w := mt (r.fix d.left).mp (L.different a d.lt).1
  obtain ⟨p,v,b,o,c⟩ := inside (h.nice X).good.weaken (h.nice Y).good.weaken t w
  have i : Fit V (R) f x z y p :=
    ⟨v,b,iff_of_false (K.different c v).2 (L.different a d.lt).2,iff_of_false c.1 l,
      (K.same_first c).symm.trans ((r.test d.left d.right).trans (L.same_first a))⟩
  exact i.extend L K r d k o (Space.close c) (Space.later K (k.gap X Y) c v)

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.insert_point
