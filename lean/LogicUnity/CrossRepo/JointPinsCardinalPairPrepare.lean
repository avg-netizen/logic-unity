import LogicUnity.CrossRepo.JointPinsCardinalPairInitial

/-!
# Placing the images of the first band and filling the second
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

namespace Duo
variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

variable {x y z a b d : IterUlt M} {n i j m : ℕ}
local notation "R" => actual M
local notation "J₀" => up M
local notation "K₀" => kShift M

open AnySlot
local notation "O" => zero M
local notation "nxt" => Unary.succ
local notation "one" => nxt O
local notation "two" => nxt one

local notation "scale" => start (M:=M) 1
local notation "high" => start (M:=M) 2
variable {V : Moves ℕ} {p : ℕ → ℕ} {k : ℕ}
variable {f g : ℕ → IterUlt M}

variable (M) in
theorem prepared (L : Laws V) (a : Orbit V p) (n : ℕ) :
    ∃ g : ℕ → I, (∀ i, g (V.J i) = J₀ (row M (p 1) n i)) ∧
      Realizes V (R) (V.J '' band p 0) g ∧
      Safe (R) (Multiple n) (g '' (V.J '' band p 0)) := by
  let g (i : ℕ) := J₀ (row M (p 1) n (Function.invFun V.J i))
  have h (i) : g (V.J i) = J₀ (row M (p 1) n i) := by
    unfold g
    rw [Function.leftInverse_invFun V.jm.injective i]
  have d : StrictMonoOn g (V.J '' band p 0) := by
    rintro _ ⟨i,x,rfl⟩ _ ⟨j,y,rfl⟩ l
    rw [h,h]
    exact up_strict (row_inc M _ _ x.2 y.2 (V.jm.lt_iff_lt.mp l))
  have u (i) (q : i ∈ V.J '' band p 0) : V.Still i ∧ (R).Still (g i) := by
    obtain ⟨j,_,rfl⟩ := q
    rw [h]
    exact ⟨L.square _,range_still M _⟩
  refine ⟨g,h,⟨d,fun {i} q => iff_of_true (u i q).2 (u i q).1,?_⟩,?_,?_⟩
  · intro i j t w
    exact ((laws M).left (u _ t).2).trans ((d.lt_iff_lt t w).trans (L.left (u _ t).1).symm)
  · rintro _ ⟨_,⟨i,_,rfl⟩,rfl⟩
    rw [h]
    exact ⟨row_multiple M _ _ _,fun e => (e (range_still M _)).elim⟩
  rintro _ _ ⟨i,v,rfl⟩ _
  exact Space.base (u _ v).2

variable (M) in
theorem start_chart (L : Laws V) (a : Orbit V p) :
    ∃ n g, Chart M V p 1 g ∧
      ∀ i, i ≠ 0 → i ≤ p 1 → g (V.J i) = J₀ (row M (p 1) n i) := by
  classical
  have b : (band p 1).Finite := Set.finite_Icc _ _
  let n := 2*b.toFinset.card+1
  obtain ⟨f,q,r,v⟩ := prepared M L a n
  have d : V.J '' band p 0 ⊆ band p 1 := by
    rintro _ ⟨i,z,rfl⟩
    exact a.J z
  have t : p 1 ∈ V.J '' band p 0 := ⟨_,a.left _,a.step _⟩
  have u : p 2 ∈ V.J '' band p 0 := ⟨_,a.right _,a.step _⟩
  obtain ⟨g,e,c,k⟩ := fill (n:=1) L b b.toFinset d t u (fun _ o => o)
    (fun _ o _ => b.mem_toFinset.mpr o) r v
  have l : s 1 ≤ g (p 1) := by
    rw [e t,←a.step 0,q,a.zero,←(jumps M).2.1]
    exact up_strict.monotone (row_high M _ n)
  have j : V.Still (p 1) := (a.step 0) ▸ L.square _
  obtain ⟨w,g₀,g₁,r',s'⟩ := restore L (laws M) c k (a.left 1)
    (fun _ o => o.1) j (high_seed M 0) (show Multiple 1 (s 1) from ⟨_,first_step M 1⟩) l
  refine ⟨n,w,⟨r',s',g₀,?_⟩,?_⟩
  · rw [g₁ _ (a.inc (show 1 < 2 by decide)).ne',e u,←a.step 1,q,row_last]
    exact shift_seed M _ succ_strict 1
  intro i h m
  have h₁ : V.J i ≠ p 1 := fun e => h ((V.jm.injective (e.trans (a.step 0).symm)).trans a.zero)
  have h₂ : V.J i ∈ V.J '' band p 0 := ⟨i,⟨a.zero.le.trans (Nat.zero_le _),m⟩,rfl⟩
  exact (g₁ _ h₁).trans ((e h₂).trans (q i))

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.prepared
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.start_chart
