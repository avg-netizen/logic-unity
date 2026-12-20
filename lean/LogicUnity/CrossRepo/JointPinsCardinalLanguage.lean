import LogicUnity.CrossRepo.JointPinsCardinalDirect

/-!
# Arbitrary additional finitary predicates

Truth for each extra predicate is evaluated in the original measured
iterate. Width zero and repeated arguments are allowed.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

namespace Direct

structure Extra (Ω : Type u) where
  width : ℕ
  truth : Set (ℕ → Ω)
  finite : Supp width truth

variable {x z : ℕ → IterUlt M} {r : IterUlt M → IterUlt M} {g : (ℕ → Ω) → ℕ → Ω}

def Holds (R : Extra Ω) (x : ℕ → I) := AE M {t | FactLogic.vals x t ∈ R.truth}

def check (R : Extra Ω) (x : ℕ → I) := {t | Holds R x ↔ FactLogic.vals x t ∈ R.truth}

theorem extra_ae (R : Extra Ω) (x : ℕ → I) : AE M (check R x) := by
  let d := Full.Thin.arity x R.width
  have v : Supp d {t | FactLogic.vals x t ∈ R.truth} := by
    intro t w h
    apply R.finite
    intro i b
    have l : (rep (x i)).arity ≤ d :=
      Finset.le_sup (f:=fun j => (rep (x j)).arity) (Finset.mem_range.mpr b)
    exact val_congr _ (fun j k => h _ (k.trans_le l))
  rcases supp_dich (M:=M) v with w|w
  · exact w.mono fun _ e => ⟨fun _ => e,fun _ => w⟩
  exact w.mono fun _ e => iff_of_false (fun l : Holds R x => AE.not_compl l w) e

theorem extra_congr (R : Extra Ω) (h : ∀ i < R.width, x i = z i) :
    Holds R x ↔ Holds R z := by
  have e (t) (i) (l : i < R.width) : FactLogic.vals x t i = FactLogic.vals z t i :=
    congrArg (fun p => val p t) (h i l)
  exact ⟨fun m => AE.mono m (fun t => R.finite _ _ (e t)),
    fun m => AE.mono m (fun t => R.finite _ _ (fun i l => (e t i l).symm))⟩

theorem eval_extra (R : Extra Ω) (h : AE M {t | g t ∈ check R x})
    (u : ∀ i < R.width, AE M {t | val (r (x i)) t = val (x i) (g t)}) :
    Holds R x ↔ Holds R (r ∘ x) := by
  have w := Full.Thin.ae_first R.width
    (fun i => {t | val (r (x i)) t = val (x i) (g t)}) u
  obtain ⟨t,⟨a,b⟩,q⟩ := ((h.inter w).inter (extra_ae R (r ∘ x))).nonempty
  have e : FactLogic.vals x (g t) ∈ R.truth ↔ FactLogic.vals (r ∘ x) t ∈ R.truth :=
    ⟨R.finite _ _ (fun i l => (b i l).symm),R.finite _ _ b⟩
  exact Iff.trans a (e.trans (Iff.symm q))

def Preserves {ι : Type u} (R : ι → Extra Ω) (F : Set I) (f : I → I) :=
  ∀ i x, (∀ k < (R i).width, x k ∈ F) → (Holds (R i) x ↔ Holds (R i) (f ∘ x))

def Expanded {ι : Type u} (n : ℕ) (R : ι → Extra Ω) (F : Set I) :=
  ∃ f : I → I, DiagramOn F f ∧ (∀ z, f (kShift M z) = advance M n z) ∧ Preserves R F f

def binary (C : Ω → Ω → Prop) : Extra Ω where
  width := 2
  truth := {x | C (x 0) (x 1)}
  finite := by
    intro x y e h
    change C (y 0) (y 1)
    rw [←e 0 (by decide),←e 1 (by decide)]
    exact h

def Related (C : Ω → Ω → Prop) (x y : I) := AE M {t | C (val x t) (val y t)}

theorem binary_at {F : Set I} {C : Ω → Ω → Prop} {p q : I}
    (h : Preserves (fun _ : PUnit.{u+1} => binary C) F r) (a : p ∈ F) (b : q ∈ F) :
    Related C p q ↔ Related C (r p) (r q) := by
  let y : ℕ → I := fun i => if i = 0 then p else q
  have k (i) (_ : i < (binary C).width) : y i ∈ F := by
    unfold y
    split
    · exact a
    exact b
  exact h .unit y k

end Direct

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.extra_ae
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.extra_congr
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.eval_extra
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.binary_at
