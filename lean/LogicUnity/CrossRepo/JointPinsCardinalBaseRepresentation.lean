import LogicUnity.CrossRepo.JointPinsCardinalBaseAtlas

/-!
# Finite labels for arbitrary elements of the iterate

Every element of the iterate has a fixed name from the ground
presentation and an increasing sequence of labels in the iterate.
The name uses only a finite prefix. On the range of any prescribed
slot shift the labels can be chosen in that range as well.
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


noncomputable def build (x : H) (w : ℕ → I) : I :=
  ofFn M (Full.Thin.arity w (span x)) (nonempty_of_normalMeasure M).some
    (fun t => A.read (vals w t) x)

theorem at_build (x : H) (w : ℕ → I) :
    AE M {t | val (A.build x w) t = A.read (vals w t) x} := by
  apply val_ofFn
  intro t u e
  apply A.finite
  intro i b
  have l : (rep (w i)).arity ≤ Full.Thin.arity w (span x) :=
    Finset.le_sup (f:=fun j => (rep (w j)).arity) (Finset.mem_range.mpr b)
  exact val_congr _ fun j k => e j (k.trans_le l)

theorem shift_build (x : H) (w : ℕ → I) (a : StrictMono p) :
    A.build x (shift M _ a ∘ w) = shift M _ a (A.build x w) := by
  have h := Full.Thin.ae_first (span x)
    (fun i => {t | val (shift M _ a (w i)) t = val (w i) (t ∘ p)})
    (M:=M) (fun i _ => val_shift a (w i))
  apply (eq_iff_ae _ _).mpr
  refine ((A.at_build x (shift M _ a ∘ w)).inter (h.inter ((ae_comp a (A.at_build x w)).inter
    (val_shift a (A.build x w))))).mono ?_
  rintro t ⟨e,l,g,k⟩
  exact e.trans ((A.finite x (vals (shift M _ a ∘ w) t) (vals w (t ∘ p)) l).trans ((Eq.symm g).trans (Eq.symm k)))

include A in
theorem constant (f : Ω → H) (z : I) :
    ∃ x : H, AE M {t | f (val z t) = x} := by
  by_contra! bad
  have h (x : H) : AE M {t | f (val z t) ≠ x} := by
    have u : Supp (rep z).arity {t | f (val z t) = x} := by
      intro u w p e
      exact (congrArg f (val_congr z p)).symm.trans e
    exact (supp_dich u).resolve_left (bad x)
  obtain ⟨B,m,k⟩ := common A.small _ h
  obtain ⟨a,l⟩ := M.U.nonempty_of_mem m
  obtain ⟨t,w,_⟩ := starts m l
  exact k t w _ rfl

theorem represent (z : I) :
    ∃ x : H, ∃ w : ℕ → I, StrictMono w ∧ A.build x w = z := by
  choose t k h using A.onto
  choose f e using h
  obtain ⟨x,m⟩ := A.constant f z
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let w (i : ℕ) := ofFn M (rep z).arity d (fun u => t (val z u) i)
  have b (i) : AE M {u | val (w i) u = t (val z u) i} :=
    val_ofFn d (fun u l a => congrArg (fun y => t y i) (val_congr z a))
  refine ⟨x,w,fun i j a => (lt_iff_ae _ _).mpr ?_,(eq_iff_ae _ _).mpr ?_⟩
  · exact ((b i).inter (b j)).mono (fun u r =>
      lt_of_eq_of_lt r.1 ((k (val z u) a).trans_eq (Eq.symm r.2)))
  have l := Full.Thin.ae_first (span x) (fun i => {u | val (w i) u = t (val z u) i})
    (M:=M) (fun i _ => b i)
  refine ((A.at_build x w).inter (m.inter l)).mono ?_
  rintro u ⟨q,r,h⟩
  exact q.trans ((A.finite x _ _ h).trans
    ((congrArg (A.read (t (val z u))) (Eq.symm r)).trans (e (val z u))))

theorem anchored (a : StrictMono p) (z : I) :
    ∃ x : H, ∃ w : ℕ → I, StrictMono w ∧ A.build x w = z ∧
      ∀ g : I → I, Function.LeftInverse g (shift M _ a) →
        ∀ y, shift M _ a y = z → A.build x (g ∘ w) = y := by
  by_cases t : z ∈ Set.range (shift M _ a)
  · obtain ⟨y,rfl⟩ := t
    obtain ⟨x,w,k,e⟩ := A.represent y
    refine ⟨x,shift M _ a ∘ w,(shift_strictMono _ _ a).comp k,
      (A.shift_build x w a).trans (congrArg (shift M _ a) e),fun g h u b => ?_⟩
    have q : g ∘ (shift M _ a ∘ w) = w := funext fun i => h (w i)
    rw [q,e]
    exact (shift_strictMono _ _ a).injective b.symm
  obtain ⟨x,w,k,e⟩ := A.represent z
  exact ⟨x,w,k,e,fun _ _ u b => (t ⟨u,b⟩).elim⟩

end Atlas
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.at_build
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.shift_build
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.constant
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.represent
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.anchored
