import LogicUnity.CrossRepo.JointPinsCardinalDoubleInverse

/-!
# All order diagrams on two-slot parameters below the first gap

The same inverse works for every symmetry of the placement.
This includes all the specified omissions at once.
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

namespace Double
open Unary
open First
variable {H F G K : Set (IterUlt M)} {x y z : IterUlt M} {p q r : ℕ → ℕ}
variable {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))



open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}
variable {b d t : IterUlt M}
open Full.Thin (trim)
variable {B : Columns.Tails Ω}

variable {ρ : IterUlt M → IterUlt M} {u w : IterUlt M}

namespace Placement
variable (v : Full.Placement p e) (B : Columns.Tails Ω) (g h : Ω → Ω) (ρ : IterUlt M → IterUlt M)
local notation "P" => shift M _ v.blocks.mono

def board (F : Set I) := (fun A : Label M ℕ => A.map v.mono) '' (Label.source ⁻¹' F)

theorem covered (A : Label M ℕ) (m : A.source ∈ F) : A.map v.mono ∈ board v F :=
  ⟨A,m,rfl⟩

theorem size (l : First.Small F) : #(board v F) < δ := by
  let f : (Label.source ⁻¹' F) → F := fun a => ⟨_,a.property⟩
  have j : Function.Injective f := fun _ _ m => Subtype.ext (Label.source_inj
    (congrArg (fun y : F => y.val) m))
  exact mk_image_le.trans_lt ((mk_le_of_injective j).trans_lt l)

theorem high (A : Label M I) (m : A ∈ board v F) : s 0 ≤ A.low := by
  obtain ⟨d,_,rfl⟩ := m
  exact placed v _

variable (sm : ∀ x ∈ F, Short x)
variable (a : StrictMonoOn ρ (Label.raw '' board v F))
variable (k : ∀ A ∈ board v F, Label.Room B g h ρ A)

include sm k in
theorem commutes (u : StrictMono q) (w : StrictMono r)
    (j : ∀ i, e (q i) = shift M _ w (e i)) (d : x ∈ F) :
    move v B g h ρ (shift M _ u x) = shift M _ w (move v B g h ρ x) := by
  rcases lt_or_ge x (s 0) with l|l
  · rw [shift_fix_lt_seed M _ u 0 (by omega) l,low v B g h ρ l,
      shift_fix_lt_seed M _ w 0 (by omega) l]
  obtain ⟨A,rfl⟩ := (sm x d).decode l
  have b := k _ (covered v A d)
  have p : (A.map u).map v.mono = (A.map v.mono).map (shift_strictMono M _ w) :=
    Label.ext (j _) rfl (j _) rfl
  rw [Label.shift_source,record,record,p,Label.land_shift B g h b.low b.control.rank.1]

include sm a k in
theorem increasing : StrictMonoOn (move v B g h ρ) F := by
  intro x dx y dy l
  rcases lt_or_ge y (s 0) with u|u
  · rw [low v B g h ρ u,low v B g h ρ (l.trans u)]
    exact l
  obtain ⟨C,rfl⟩ := (sm _ dy).decode u
  rw [record]
  have d := covered v C dy
  have z := k _ d
  rcases lt_or_ge x (s 0) with b|b
  · rw [low v B g h ρ b]
    exact b.trans_le ((z.high.trans (Full.Thin.mono (z.spaced.mono B)).le_apply).trans z.start)
  obtain ⟨A,rfl⟩ := (sm _ dx).decode b
  rw [record]
  have f := covered v A dx
  exact (k _ f).compare z ((Label.before_of_lt l).map v.mono)
    (a (Set.mem_image_of_mem _ f) (Set.mem_image_of_mem _ d))

theorem copy (l : First.Small F) (d : ∀ x ∈ F, Short x) : ∃ f, OrderCopy v F f := by
  obtain ⟨D⟩ := Columns.tails M
  obtain ⟨g,h,ρ,u,r,b⟩ := Label.ready (size v l) (high v) D
  refine ⟨_,increasing v D g h ρ d r b,back v D g h ρ,?_,?_⟩
  · have w : move v D g h ρ ∘ s = trim g ∘ e := funext (at_seed v D g h ρ)
    rw [w]
    exact (Profile.identity e).trim (u.mono D)
  exact fun j k v' x l => commutes v D g h ρ d b j k v' l

end Placement
end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Placement.board
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Placement.covered
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Placement.size
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Placement.high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Placement.commutes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Placement.increasing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Placement.copy
