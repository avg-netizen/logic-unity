import LogicUnity.CrossRepo.JointPinsCardinalBaseRelabel

/-!
# Natural encodings and arbitrary simultaneous shift equations

The encoding is chosen once on the ground order. Countable
completeness freezes its term at each point of the iterate. This
ensures that both the term and all labels commute with all shifts.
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

namespace Atlas
variable (A : Atlas M H)

variable {F : Set (IterUlt M)} {B : Finset (IterUlt M)}
variable {f : IterUlt M → IterUlt M}

variable {A}

namespace Code
variable (C : Code A)

def Natural : Prop :=
  ∀ {p : ℕ → ℕ} (a : StrictMono p) x, C.term (shift M _ a x) = C.term x ∧
    C.labels (shift M _ a x) = shift M _ a ∘ C.labels x

theorem natural (A : Atlas M H) : ∃ C : Code A, C.Natural := by
  choose t k h using A.onto
  choose g e using h
  choose x m using A.constant g
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let w (z : I) (i : ℕ) := ofFn M (rep z).arity d (fun u => t (val z u) i)
  have b (z i) : AE M {u | val (w z i) u = t (val z u) i} :=
    val_ofFn d (fun u l a => congrArg (fun y => t y i) (val_congr z a))
  have inc (z) : StrictMono (w z) := by
    intro i j a
    exact (lt_iff_ae _ _).mpr (((b z i).inter (b z j)).mono (fun u r =>
      lt_of_eq_of_lt r.1 ((k (val z u) a).trans_eq (Eq.symm r.2))))
  have back (z) : A.build (x z) (w z) = z := by
    have l := Full.Thin.ae_first (span (x z)) (fun i => {u | val (w z i) u = t (val z u) i})
      (M:=M) (fun i _ => b z i)
    apply (eq_iff_ae _ _).mpr
    refine ((A.at_build (x z) (w z)).inter ((m z).inter l)).mono ?_
    rintro u ⟨q,r,h⟩
    exact q.trans ((A.finite (x z) _ _ h).trans
      ((congrArg (A.read (t (val z u))) (Eq.symm r)).trans (e (val z u))))
  refine ⟨⟨x,w,inc,back⟩,fun {p} a z => ?_⟩
  constructor
  · obtain ⟨u,r,v,q⟩ :=
      ((m (shift M _ a z)).inter ((val_shift a z).inter (ae_comp a (m z)))).nonempty
    exact (Eq.symm r).trans ((congrArg g v).trans q)
  funext i
  apply (eq_iff_ae _ _).mpr
  refine ((b (shift M _ a z) i).inter ((val_shift a z).inter
    ((ae_comp a (b z i)).inter (val_shift a (w z i))))).mono ?_
  rintro u ⟨r,v,q,l⟩
  exact r.trans ((congrArg (fun y => t y i) v).trans ((Eq.symm q).trans (Eq.symm l)))

theorem left (v : C.Natural) (a : StrictMono p) (h : Function.LeftInverse f (shift M _ a)) :
    Function.LeftInverse (C.change f) (shift M _ a) := by
  intro x
  obtain ⟨u,w⟩ := v a x
  unfold change
  rw [u,w,show f ∘ (shift M _ a ∘ C.labels x) = C.labels x from funext fun i => h (C.labels x i)]
  exact C.back x

theorem mixed (v : C.Natural) (a : StrictMono p) (b : StrictMono q)
    (h : ∀ z, f (shift M _ a z) = shift M _ b z) :
    ∀ x, C.change f (shift M _ a x) = shift M _ b x := by
  intro x
  obtain ⟨u,w⟩ := v a x
  unfold change
  rw [u,w,show f ∘ (shift M _ a ∘ C.labels x) = shift M _ b ∘ C.labels x from
    funext fun i => h (C.labels x i),A.shift_build,C.back]

theorem square (v : C.Natural) (a : StrictMono p) (b : StrictMono q)
    (h : ∀ z, f (shift M _ a z) = shift M _ b (f z)) :
    ∀ x, C.change f (shift M _ a x) = shift M _ b (C.change f x) := by
  intro x
  obtain ⟨u,w⟩ := v a x
  unfold change
  rw [u,w,show f ∘ (shift M _ a ∘ C.labels x) = shift M _ b ∘ (f ∘ C.labels x) from
    funext fun i => h (C.labels x i),A.shift_build]

end Code
end Atlas
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.Code.natural
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.Code.left
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.Code.mixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.Code.square
