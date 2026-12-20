import LogicUnity.CrossRepo.JointPinsCardinalUnarySingle

/-!
# Offsets at arbitrary labels

The increasing enumeration of each final segment, lifted to the
iterate, gives room above a label for additional parameters. It
commutes with every shift. Seeds are closed under this operation.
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

variable (B : Columns.Tails Ω)

noncomputable def put (x y : I) :=
  AnySlot.lift (fun _ => Columns.put B) 0 x y

theorem read (x y : I) : AE M {t | val (put B x y) t = Columns.put B (val x t) (val y t)} :=
  AnySlot.read (fun _ => Columns.put B) 0 x y

theorem natural (a : StrictMono p) (x y : I) :
    put B (shift M _ a x) (shift M _ a y) = shift M _ a (put B x y) := by
  apply (eq_iff_ae _ _).mpr
  refine ((read B (shift M _ a x) (shift M _ a y)).inter (((val_shift a x).inter (val_shift a y)).inter
    ((val_shift a (put B x y)).inter (ae_comp a (read B x y))))).mono ?_
  rintro t ⟨h,⟨l,m⟩,d,k⟩
  exact (Eq.trans h (congrArg₂ (Columns.put B) l m)).trans (Eq.trans d k).symm

theorem offset (x : I) : StrictMono (put B x) := by
  intro y z h
  apply (lt_iff_ae _ _).mpr
  refine (((read B x y).inter (read B x z)).inter ((lt_iff_ae _ _).mp h)).mono ?_
  rintro t ⟨⟨k,e⟩,l⟩
  exact k.trans_lt ((Columns.strict B _ l).trans_eq (Eq.symm e))

theorem le_put (x y : I) : x ≤ put B x y := by
  by_contra! k
  obtain ⟨t,h,e⟩ := (((lt_iff_ae _ _).mp k).inter (read B x y)).nonempty
  exact ((Eq.symm e).trans_lt h).not_ge (Columns.left B _ _)

theorem bounded (u : x < s i) (v : y < s i) : put B x y < s i := by
  apply (lt_iff_ae _ _).mpr
  refine (((read B x y).inter (Full.Thin.ae_coord (Columns.closed B M) i)).inter
    (((lt_iff_ae _ _).mp u).inter ((lt_iff_ae _ _).mp v))).mono ?_
  rintro t ⟨⟨h,e⟩,l,d⟩
  exact h.trans_lt (e _ l _ d)

def Spaced (g : Ω → Ω) := ∀ x y, x < y → Columns.put B (g x) (g x) < g y

theorem Spaced.mono (a : Spaced B g) : StrictMono g :=
  fun _ _ h => (Columns.left B _ _).trans_lt (a _ _ h)

variable (M)

include M in
theorem separate (h : Ω → Ω) : ∃ g : Ω → Ω, Spaced B g ∧ ∀ x, h x < g x := by
  classical
  have step (x : Ω) (w : ∀ y, y < x → Ω) :
      ∃ z, h x < z ∧ ∀ y, ∀ l : y < x, Columns.put B (w y l) (w y l) < z := by
    let f (y : Ω) := if l : y < x then Set.Ioi (Columns.put B (w y l) (w y l)) else Set.univ
    have u (y) : f y ∈ M.U := by
      unfold f
      split
      · exact M.tail _
      exact Filter.univ_mem
    obtain ⟨z,⟨v,l⟩,k⟩ := M.U.nonempty_of_mem
      (M.U.inter_mem (M.U.inter_mem (M.diag f u) (M.tail x)) (M.tail (h x)))
    refine ⟨z,k,fun y e => ?_⟩
    simpa only [f,dif_pos e,Set.mem_Ioi] using v y (e.trans l)
  let F (x : Ω) (w : ∀ y, y < x → Ω) := (step x w).choose
  let g : Ω → Ω := wellFounded_lt.fix F
  have e (x) : g x = F x (fun y _ => g y) := wellFounded_lt.fix_eq _ _
  refine ⟨g,fun x y l => ?_,fun x => ?_⟩
  · rw [e y]
    exact (step y (fun z _ => g z)).choose_spec.2 x l
  rw [e x]
  exact (step x (fun y _ => g y)).choose_spec.1

end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.natural
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.offset
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.le_put
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.bounded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Spaced.mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.separate
