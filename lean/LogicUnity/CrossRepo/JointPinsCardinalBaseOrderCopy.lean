import LogicUnity.CrossRepo.JointPinsCardinalBaseMarked

/-!
# A change of labels preserves arbitrary shift equations

The order embedding on the labels need only be defined correctly
on the designated set. All commutation equations, across all pairs
of shifts, pass through to a single map preserving both signs.
The finite supports and the order profile at the old seeds survive.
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
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {n i j : ℕ}


open RealizePair (slots)
variable {F K : Set (IterUlt M)} {A : Atlas M H} {g : Ω → Ω}
variable {C : Atlas.Code A} {f : IterUlt M → IterUlt M}
variable {e : ℕ → IterUlt M} {r : ℕ → ℕ}

def Square (F : Set I) (f : I → I) (a : StrictMono q) (b : StrictMono r) :=
  ∀ x ∈ F, f (shift M q a x) = shift M r b (f x)

theorem promote (v : C.Natural) (a : StrictMono q) (b : StrictMono r)
    (l : Square (C.support F) f a b) : Square F (C.change f) a b := by
  intro x m
  obtain ⟨u,w⟩ := v a x
  unfold Atlas.Code.change
  rw [u,w,show f ∘ (shift M _ a ∘ C.labels x) = shift M _ b ∘ (f ∘ C.labels x) from
    funext fun i => l _ ⟨(⟨x,m⟩,i),rfl⟩,A.shift_build]

structure Profile (e y : ℕ → I) : Prop where
  points : ∀ i, slots (y i) = slots (e i)
  across : ∀ {q r : ℕ → ℕ} (a : StrictMono q) (b : StrictMono r) i j,
    shift M q a (y i) < shift M r b (y j) ↔ shift M q a (e i) < shift M r b (e j)

variable {y : ℕ → IterUlt M}

theorem Profile.identity (e : ℕ → I) : Profile e e :=
  ⟨fun _ => rfl,fun _ _ _ _ => Iff.rfl⟩

theorem Profile.recovers (h : Profile e y) (b : StrictMono r) (i j : ℕ) :
    y j = shift M r b (y i) ↔ e j = shift M r b (e i) := by
  have l := h.across strictMono_id b j i
  have k := h.across b strictMono_id i j
  rw [shift_id,shift_id] at l k
  rw [eq_iff_le_not_lt,eq_iff_le_not_lt,←not_lt,←not_lt,k,l]

theorem Profile.trim (h : Profile e y) (a : StrictMono g) :
    Profile e (Full.Thin.trim g ∘ y) := by
  constructor
  · intro i
    exact (Full.Thin.dependencies a _).trans (h.points i)
  intro q r k l i j
  rw [Function.comp_apply,Function.comp_apply,←Full.Thin.natural,←Full.Thin.natural,
    (Full.Thin.mono a).lt_iff_lt]
  exact h.across _ _ _ _

structure OrderCopy (t : Full.Placement p e) (F : Set I) (f : I → I) : Prop where
  mono : StrictMonoOn f F
  inverse : Function.LeftInverse f (shift M _ t.blocks.mono)
  profile : Profile e (f ∘ s)
  along : ∀ {q r : ℕ → ℕ} (a : StrictMono q) (b : StrictMono r),
    (∀ i, e (q i) = shift M r b (e i)) → Square F f a b

variable {d' : Full.Placement p e}

theorem OrderCopy.signed (w : OrderCopy d' (C.support F) f) (u : Pointed A g)
    (v : C.Marked) (h : SeedHull F) : Full.Copy p e F (C.change f ∘ Subtype.val) := by
  have k := C.signed w.mono
  have r : Full.Frame p F (C.change f ∘ Subtype.val) := by
    refine ⟨h,d'.blocks,?_,?_,fun x => C.left v.natural _ w.inverse x.val⟩
    · intro φ x
      exact (k.formulas _ _ (fun i _ => (x i).property)).symm.trans (h.incl φ x)
    intro n x y
    exact (h.rows n x y).trans (k.rows _ _ _ (fun i _ => ⟨(x i).property,(y i).property⟩))
  have d : Profile e (C.change f ∘ s) := by
    have l : C.change f ∘ s = Full.Thin.trim g ∘ (f ∘ s) :=
      funext fun i => C.at_seed u v w.mono (h.seeds i)
    rw [l]
    exact w.profile.trim u.strict
  refine ⟨r,d',?_,d.points,d.across⟩
  intro q r a b
  refine ⟨fun l i => ?_,fun m x => promote v.natural a b (w.along a b m) _ x.property⟩
  apply (d.recovers b i (q i)).mp
  have l' := l (h.point i)
  rw [h.act_point] at l'
  exact l'

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.promote
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Profile.identity
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Profile.recovers
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Profile.trim
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.OrderCopy.signed
