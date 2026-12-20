import LogicUnity.CrossRepo.JointPinsCardinalAnyInner

/-!
# Removing slot one before the first moved slot

Every valid comparison for this omission satisfies the two
interpolation properties. Hence it admits a commuting inverse for
every test family smaller than the first gap cofinality.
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

namespace Second
variable (v : Comparison n skipSecond q r)
local notation "P" => kShift M
local notation "Q" => shift M q v.src.mono
local notation "R" => shift M r v.tgt.mono
local notation "J" => shift M _ (Later.tail_mono v.src.mono)
local notation "L" => shift M _ (Later.tail_mono v.tgt.mono)

theorem reflects (e : Q x ∈ Set.range P) : x ∈ Set.range P := by
  obtain ⟨z,d⟩ := e
  have h : {a | ∃ w, up M w = slice x a} ∈ M.U := by
    refine Filter.mem_of_superset (M.U.inter_mem (slice_k z)
      (Later.split v.src.mono v.src.zero x)) fun a t => ?_
    exact reflect v ((Eq.symm t.1).trans ((congrArg (fun x => slice x a) d).trans t.2))
  obtain ⟨w,m⟩ := assemble_on (fun a t => up M t = slice x a) h
  refine ⟨w,slice_eq_iff.mpr ?_⟩
  exact Filter.mem_of_superset (M.U.inter_mem (slice_k w) m) fun _ k => Eq.trans k.1 k.2

theorem interp (e : P z < Q x) : ∃ w, P w ≤ x ∧ z < R w := by
  have h : {a | ∃ w, up M w ≤ slice x a ∧ slice z a < L w} ∈ M.U := by
    refine Filter.mem_of_superset (M.U.inter_mem (k_lt.mp e)
      (Later.split v.src.mono v.src.zero x)) fun a t => ?_
    exact lower v (t.1.trans_eq t.2)
  obtain ⟨w,m⟩ := assemble_on (fun a t => up M t ≤ slice x a ∧ slice z a < L t) h
  refine ⟨w,le_of_not_gt fun u => ?_,slice_lt_iff.mpr ?_⟩
  · obtain ⟨a,⟨l,t⟩,d⟩ := M.U.nonempty_of_mem
      (M.U.inter_mem (M.U.inter_mem (slice_lt u) (slice_k w)) m)
    exact (l.trans_eq t).not_ge d.1
  exact Filter.mem_of_superset (M.U.inter_mem m (Later.split v.tgt.mono v.tgt.zero w))
    fun _ b => b.1.2.trans_eq (Eq.symm b.2)

theorem smooth : v.Smooth (M:=M) :=
  ⟨fun _ => reflects v,fun _ _ => interp v⟩

theorem inverse (a : First.Small F) :
    ∃ f : I → I, Function.LeftInverse f P ∧ StrictMonoOn f F ∧ ∀ x ∈ F, f (Q x) = R (f x) :=
  v.inverse (smooth v) a

end Second
end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Second.reflects
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Second.interp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Second.smooth
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Second.inverse
