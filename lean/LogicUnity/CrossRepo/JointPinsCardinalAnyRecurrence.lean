import LogicUnity.CrossRepo.JointPinsCardinalAnyRoom

/-!
# Hypotheses for a commuting left inverse on interval indices

The map P is to be inverted. The maps Q and R describe the two
actions on interval indices. The lower comparison with Q can be
witnessed below its argument in P coordinates. Adding the witnesses
to the test set permits a recursion using only earlier inequalities.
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

namespace AnySlot
open First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


local notation "O" => zero M
variable {a b d t : IterUlt M} {k m : ℕ}

def High (r : I → I) (y : I) := ∀ n : ℕ, Wide (r^[n+1] y)

theorem High.next {r : I → I} (h : High r y) : High r (r y) := fun n => h (n+1)

structure Scale (M : NormalMeasure Ω) (p : ℕ → ℕ) extends Blocks p where
  source : IterUlt M → IterUlt M
  target : IterUlt M → IterUlt M
  src : StrictMono source
  tgt : StrictMono target
  moves : ∀ x, AnySlot.zero M < x → x < source x
  jumps : ∀ x, AnySlot.zero M < x → x < target x
  high : ∀ x y, Next x y → High target y
  commute : ∀ z, source (shift M p mono z) = shift M p mono (target z)
  preimage : ∀ x, source x ∈ Set.range (shift M p mono) → x ∈ Set.range (shift M p mono)
  lower : ∀ x z, shift M p mono z < source x →
    ∃ w, shift M p mono w ≤ x ∧ z < target w

namespace Scale
variable (v : Scale M p)
local notation "P" => shift M p v.mono
local notation "Q" => v.source
local notation "R" => v.target

def Prepared (F : Set I) := ∀ x ∈ F, ∀ z, P z ∈ F → P z < Q x →
  ∃ w, P w ∈ F ∧ P w ≤ x ∧ z < R w

theorem prepare (a : First.Small F) :
    ∃ K : Set I, F ⊆ K ∧ First.Small K ∧ v.Prepared K := by
  classical
  haveI : Nonempty I := ⟨O⟩
  let W (x z : I) := if u : P z < Q x then (v.lower _ _ u).choose else z
  let op (_ : ULift.{u} Unit) (L T _ : List I) :=
    [P (W (L.headD O) (Function.invFun P (T.headD O)))]
  let c := max ℵ₀ (#F)
  have l : ℵ₀ ≤ c := le_max_left _ _
  obtain ⟨K,h,b,d⟩ := small_hull l (mk_le_aleph0.trans l) op (le_max_right _ (#F))
  refine ⟨K,h,b.trans_lt (max_lt (First.lower M) a),?_⟩
  intro x m z u e
  have t : P (W x z) ∈ K := by
    have j := d ⟨()⟩ [x] [P z] [] (by simpa using m) (by simpa using u)
      (by simp) _ List.mem_cons_self
    simpa only [op,List.headD_cons,Function.leftInverse_invFun
      (shift_strictMono M _ v.mono).injective z] using j
  simp only [W,dif_pos e] at t
  exact ⟨_,t,(v.lower _ _ e).choose_spec⟩

theorem above (e : x ∉ Set.range P) : O < x :=
  (least x).lt_of_ne (fun l => e ⟨_,(shift_zero v.mono).trans l⟩)

end Scale
end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Scale.Prepared
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Scale.prepare
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Scale.above
