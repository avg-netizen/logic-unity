import LogicUnity.CrossRepo.JointPinsCardinalUnaryOffsets

/-!
# Simultaneous room for a small set of parameters

One unary bound for all the parameters suffices, even if there are
more parameters than ground points. The chosen stretching fixes
every seed and separates all the remaining labels.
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

namespace Unary
open First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


variable {a b d t : IterUlt M} {k m : ℕ}

open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}

open Full.Thin (trim)
variable {B : Columns.Tails Ω}

def Fits (g : Ω → Ω) (z : I) := Band 0 z ∧
  ∀ i (x : I), Band i x → s i < x → line i z < trim g x

theorem off_axis (l : Band i x) (d : s i < x) : x ∉ Set.range s := by
  rintro ⟨j,rfl⟩
  obtain rfl := l.unique (seed_band M j)
  exact lt_irrefl _ d

theorem value (l : x ∉ Set.range s) :
    AE M {t | val (trim g x) t = g (val x t)} := by
  simpa only [Full.Thin.read,l,if_false] using Full.Thin.eval_trim g x

theorem Spaced.fits (a : Spaced B g) (d : ∀ x, h x < g x)
    (u : Band 0 z) (l : z < unaryAt M 0 h) : Fits g z := by
  refine ⟨u,fun i x e m => (strict i l).trans ?_⟩
  rw [line_unary]
  apply (lt_iff_ae _ _).mpr
  refine (((unary_value M i h).inter (value (g:=g) (off_axis e m))).inter
    (((lt_iff_ae _ _).mp m).inter (val_seed i))).mono ?_
  rintro t ⟨⟨v,w⟩,r,k⟩
  exact v.trans_lt (((d _).trans (a.mono B ((Eq.symm k).trans_lt r))).trans_eq (Eq.symm w))

theorem choose (B : Columns.Tails Ω) (a : First.Small F) (b : ∀ z ∈ F, Band 0 z) :
    ∃ g, Spaced B g ∧ ∀ z ∈ F, Fits g z := by
  obtain ⟨x,l,d⟩ := AnySlot.wide_one M F a (fun _ m => (b _ m).2)
  obtain ⟨h,k,_⟩ := unaryAt_cofinal_below_nextSeed M 0 l
  obtain ⟨g,u,v⟩ := separate M B h
  exact ⟨g,u,fun z m => u.fits v (b _ m) ((d _ m).trans k)⟩

theorem Spaced.offset (a : Spaced B g) (u : x ∉ Set.range s) (l : x < y) :
    put B (trim g x) (trim g x) < trim g y := by
  by_cases h : y ∈ Set.range s
  · obtain ⟨i,rfl⟩ := h
    have j := Full.Thin.mono (M:=M) (a.mono B) l
    rw [Full.Thin.fixes] at j ⊢
    exact bounded B j j
  apply (lt_iff_ae _ _).mpr
  refine (((read B (trim g x) (trim g x)).inter (value (g:=g) h)).inter
    ((value (g:=g) u).inter ((lt_iff_ae _ _).mp l))).mono ?_
  rintro t ⟨⟨m,r⟩,j,k⟩
  exact (Eq.trans m (congrArg₂ (Columns.put B) j j)).trans_lt ((a _ _ k).trans_eq (Eq.symm r))

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.off_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.value
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Spaced.fits
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.choose
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Spaced.offset
