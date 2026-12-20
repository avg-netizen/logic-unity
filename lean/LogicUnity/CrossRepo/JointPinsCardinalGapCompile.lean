import LogicUnity.CrossRepo.JointPinsCardinalGapTests

/-!
# Evaluation on a sequence realizing the ground tests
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

namespace Wide
open Direct Full.Thin
open JointPinsRoom.Blocks (floor col)
variable {n i j : ℕ} {ι : Type u} {c : Cardinal.{u}} {A : Set (Set Ω)}

variable {y : ℕ → IterUlt M} {r : ℕ → ℕ}

variable {R : ι → Extra Ω} {e : ℕ → IterUlt M} {f : IterUlt M → IterUlt M}

theorem signed (t : Ready R H e) (q : ∀ p ∈ H,
    AE M {w | val (f p) w = val p (fill e id w)}) :
    DiagramOn H f ∧ Preserves R H f := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro φ x r
    obtain ⟨L,w⟩ := segment r
    have a := eval_fm (g:=fill e id) (f:=f) (φ:=φ) (x:=listed L)
      (t (.inl (.inl (L,φ)))) (fun i k => q _ ((w i k).symm ▸ r i k))
    exact (sat_congr _ w).symm.trans (a.trans (sat_congr _ fun i k => congrArg f (w i k)))
  · intro m x z r
    obtain ⟨L,w⟩ := segment (x:=x) (n:=m+1) (fun i k => (r i (Nat.le_of_lt_succ k)).1)
    obtain ⟨K,v⟩ := segment (x:=z) (n:=m+1) (fun i k => (r i (Nat.le_of_lt_succ k)).2)
    have X (i) (k : i ≤ m) := w i (Nat.lt_succ_of_le k)
    have Y (i) (k : i ≤ m) := v i (Nat.lt_succ_of_le k)
    have a := eval_row (g:=fill e id) (f:=f) (n:=m) (x:=listed L) (y:=listed K)
      (t (.inl (.inr (L,K,m)))) (fun i k => q _ ((X i k).symm ▸ (r i k).1))
      (fun i k => q _ ((Y i k).symm ▸ (r i k).2))
    exact (row_congr X Y).symm.trans (a.trans (row_congr
      (fun i k => congrArg f (X i k)) (fun i k => congrArg f (Y i k))))
  intro i x r
  obtain ⟨L,w⟩ := segment r
  have a := eval_extra (g:=fill e id) (r:=f) (x:=listed L) (R i)
    (t (.inr (.inr (L,i)))) (fun j k => q _ ((w j k).symm ▸ r j k))
  exact (extra_congr _ w).symm.trans (a.trans (extra_congr _ fun j k => congrArg f (w j k)))

theorem compile (a₀ : SeedHull H) (t : Ready R H e) :
    ∃ g, Projection H e id g ∧ Preserves R H g := by
  obtain ⟨z⟩ := nonempty_of_normalMeasure M
  let g (x : I) := ofFn M (arity e (rep x).arity) z (fun t => val x (fill e id t))
  have Z (x) : AE M {t | val (g x) t = val x (fill e id t)} :=
    val_ofFn z (fun _ _ r => val_congr x (supported e id r))
  obtain ⟨d,p⟩ := signed (f:=g) t (fun x _ => Z x)
  refine ⟨g,⟨strictMono_id,d,?_,Z,?_⟩,p⟩
  · intro i
    apply ((Z _).inter (t (.inr (.inl (a₀.point 0,List.range i))))).mono
    rintro t ⟨L,_,r⟩
    change val (s (List.range i).length) (fill e id t) = fill e id t (List.range i).length at r
    rw [List.length_range] at r
    exact L.trans r
  intro x hx σ a
  apply (t (.inr (.inl (⟨x,hx⟩,JointPinsRoom.Blocks.word x σ)))).mono
  intro t w
  let y := JointPinsRoom.Blocks.read x (JointPinsRoom.Blocks.word x σ)
  have q : val (shift M y y.strictMono x) (fill e id t) =
      val x (fill e id t ∘ y) := w.1
  rw [show shift M y y.strictMono x = shift M σ a x from JointPinsRoom.Blocks.read_shift x a] at q
  exact q.trans (JointPinsRoom.Blocks.word_agree x (JointPinsRoom.Blocks.read_spec x a) (fill e id t))

end Wide
end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.compile
