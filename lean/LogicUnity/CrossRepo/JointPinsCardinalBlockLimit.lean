import LogicUnity.CrossRepo.JointPinsCardinalBlockSequence

/-!
# Signed inverse for an arbitrary slot embedding fixing zero

The limit map is a global left inverse of the shift. Its signed
diagram is required only on the prescribed small set. Choosing
the limiting value separately below each bounding seed works for
the global equation too, since the residual shift fixes everything
below that seed.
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

theorem inverse (b : #F < size M 0) (h : StrictMono p) (z : p 0 = 0) :
    ∃ g : I → I, Function.LeftInverse g (shift M _ h) ∧ DiagramOn F g := by
  classical
  obtain ⟨f,d,u,v⟩ := sequence b h z
  have bound (x : I) : ∃ n, x < s n :=
    Quotient.inductionOn x fun t => ⟨_,arity_le_lt_seed M t.fn⟩
  choose N w using bound
  let g (x : I) := f (N x) x
  refine ⟨g,?_,from_finite ?_⟩
  · intro x
    let n := N (shift M _ h x)
    change f n _ = _
    rw [u]
    have l : x < s n := lt_of_le_of_lt (shift_strictMono M _ h).le_apply (w _)
    exact shift_fix_lt_seed _ _ _ n (fun _ t => if_pos t.le) l
  intro B m
  let n := B.sup N
  have q : DiagramOn (B : Set I) (f n) := (d n).restrict m
  exact diagram_congr q (fun x t => v x (m t) _ (w x) _ (Finset.le_sup t))

theorem frame (v : SeedHull H) (b : #H < size M 0) (h : StrictMono p) (z : p 0 = 0) :
    ∃ f : H → I, Full.Frame p H f := by
  obtain ⟨g,t,d⟩ := inverse b h z
  refine ⟨g ∘ Subtype.val,v,⟨h,z⟩,?_,?_,fun x => t x.val⟩
  · intro φ x
    exact (d.formulas _ _ (fun i _ => (x i).property)).symm.trans (v.incl φ x)
  intro n x y
  exact (v.rows n x y).trans (d.rows _ _ _ (fun i _ => ⟨(x i).property,(y i).property⟩))

theorem coverage {c : Cardinal.{u}} (l : ℵ₀ ≤ c) (e : #F ≤ c) (b : c < size M 0) :
    ∃ H : Set I, F ⊆ H ∧ #H ≤ c ∧ PairSlots.Reflect H ∧
      ∀ p : ℕ → ℕ, StrictMono p → p 0 = 0 → ∃ f : H → I, Full.Frame p H f := by
  obtain ⟨H,t,m,v⟩ := PairSlots.reflect_hull l e
  exact ⟨H,t,m,v,fun _ => frame v.toSeedHull (m.trans_lt b)⟩

def insertSlot (p : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => p i
  | 1 => p i + 1
  | j+2 => p (j+1+i)

theorem insert_mono (h : StrictMono p) {i : ℕ} (g : p i + 1 < p (i+1)) :
    StrictMono (insertSlot p i) := by
  apply strictMono_nat_of_lt_succ
  rintro (_|_|j)
  · exact Nat.lt_succ_self _
  · simpa only [insertSlot,Nat.add_comm 1 i] using g
  exact h (Nat.add_lt_add_right (Nat.lt_succ_self (j+1)) i)

theorem insert_equation (h : StrictMono p) {i : ℕ} (g : p i + 1 < p (i+1)) (x : I) :
    shift M _ (insert_mono h g) (kShift M x) =
      shift M _ h (Direct.advance M i x) := by
  rw [kShift,Direct.advance,←shift_comp,←shift_comp]
  apply (RealizePair.slot_agree _ _ x).mpr
  rintro (_|j) _
  · simp [insertSlot,skipSecond]
  rfl

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.inverse
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.frame
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.coverage
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.insert_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.insert_equation
