import LogicUnity.CrossRepo.JointPinsCardinalGapCoherent

/-!
# Necessary bounds for frames

Every actual gap in a layout forces the corresponding single-slot
retraction on the smaller reflecting hull. Thus a single hull at
the obstruction cardinal defeats every layout with that gap, and
enlarging the domain of a proposed frame cannot help.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

variable {i : ℕ}

def pad (p : ℕ → ℕ) (i j : ℕ) :=
  if j ≤ i then p j else if j = i+1 then p i+1 else p (j-1)

theorem pad_mono (h : StrictMono p) (g : p i+1 < p (i+1)) : StrictMono (pad p i) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rcases lt_trichotomy j i with l|rfl|l
  · rw [pad,if_pos l.le,pad,if_pos (Nat.succ_le_of_lt l)]
    exact h (Nat.lt_succ_self _)
  · simp [pad]
  rcases (Nat.succ_le_of_lt l).eq_or_lt with rfl|t
  · simpa [pad] using g
  rw [pad,if_neg (by omega),if_neg (by omega),pad,if_neg (by omega),if_neg (by omega)]
  exact h (by omega)

theorem pad_eq (h : StrictMono p) (g : p i+1 < p (i+1)) (x : I) :
    shift M _ (pad_mono h g) (omitSlot M (i+1) x) = shift M _ h x := by
  rw [omitSlot,←shift_comp]
  apply (RealizePair.slot_agree _ _ x).mpr
  intro j _
  simp only [Function.comp_apply,pad,skipAt]
  split_ifs <;> first | rfl | omega

theorem frame_inverse (v : PairSlots.Reflect F) (m : F ⊆ H) {f : H → I}
    (w : Full.Frame p H f) :
    ∃ r : I → I, Function.LeftInverse r (shift M _ w.blocks.mono) ∧ DiagramOn F r := by
  classical
  haveI : Nonempty I := ⟨s 0⟩
  let e : F → H := Set.inclusion m
  let r (x : I) := if t : x ∈ F then f (e ⟨x,t⟩) else Function.invFun (shift M _ w.blocks.mono) x
  have a (x : F) : r x.val = f (e x) := dif_pos x.property
  refine ⟨r,?_,(suborder_iff v).mpr ?_⟩
  · intro x
    by_cases t : shift M _ w.blocks.mono x ∈ F
    · let y : F := ⟨x,v.reflects w.blocks.mono x t⟩
      exact (a (v.act w.blocks.mono y)).trans (w.back (e y))
    exact (dif_neg t).trans (Function.leftInverse_invFun
      (shift_strictMono M _ w.blocks.mono).injective x)
  have b : Elementary e := fun φ x =>
    (w.incl φ (e ∘ x)).symm.trans (v.incl φ x)
  have j : r ∘ (Subtype.val : F → I) = f ∘ e := funext a
  refine ⟨by rw [j]; exact w.elementary.comp b,fun n x y => ?_⟩
  change E n x y ↔ E n ((r ∘ Subtype.val) ∘ x) ((r ∘ Subtype.val) ∘ y)
  rw [j]
  exact (v.rows n x y).trans ((w.rows n (e ∘ x) (e ∘ y)).symm.trans (w.signs n _ _))

theorem necessary (v : PairSlots.Reflect F) (m : F ⊆ H) {f : H → I}
    (w : Full.Frame p H f) (g : p i+1 < p (i+1)) : Retract i F := by
  obtain ⟨r,d,u⟩ := frame_inverse v m w
  let k := pad_mono w.blocks.mono g
  refine ⟨r ∘ shift M _ k,fun x => ?_,(DiagramOn.reindex k).comp u (v.maps k)⟩
  rw [Function.comp_apply,pad_eq w.blocks.mono g,d]

theorem obstruction (M : NormalMeasure Ω) (i : ℕ) :
    ∃ F : Set (IterUlt M), #F = cost M i ∧ PairSlots.Reflect F ∧
      ∀ p : ℕ → ℕ, p i+1 < p (i+1) → ∀ H : Set (IterUlt M), F ⊆ H →
        ∀ f : H → IterUlt M, ¬ Full.Frame p H f := by
  have l := (large M 0).le.trans (costs M i).1
  obtain ⟨T,e,r⟩ := (least_cost M i).1
  obtain ⟨F,a,b,v⟩ := PairSlots.reflect_hull l e.le
  refine ⟨F,le_antisymm b (e.symm.trans_le (mk_le_mk_of_subset a)),v,fun p g H m f h => ?_⟩
  obtain ⟨u,t,w⟩ := necessary v m h g
  exact r ⟨u,t,w.restrict a⟩

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.pad_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.pad_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.frame_inverse
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.necessary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.obstruction
