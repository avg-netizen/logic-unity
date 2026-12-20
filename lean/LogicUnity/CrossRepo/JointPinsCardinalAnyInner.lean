import LogicUnity.CrossRepo.JointPinsCardinalAnyReassemble

/-!
# The first missing slot below a later action

After two slices the source and target actions coincide. The inner
slice then supplies both a range test and a witness to any requested
lower comparison.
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

include v in
theorem at_one : q 1 = 1 := by
  apply v.src.fixed
  have h := v.tgt.positive
  exact (show 1 < skipSecond 1 from Nat.lt_succ_self _).trans_le
    (skipSecond_strict.monotone h)

include v in
theorem later : Later.tail (Later.tail q) = Later.tail r := by
  funext i
  have h := v.on_index (i+1)
  rw [skipSecond] at h
  have a : 0 < r (i+1) := (Nat.succ_pos _).trans_le (v.tgt.mono.id_le _)
  have j : skipSecond (r (i+1)) = r (i+1)+1 := by
    cases e : r (i+1) <;> first | rfl | omega
  rw [j] at h
  change q (i+1+1) = r (i+1)+1 at h
  unfold Later.tail
  rw [h,Nat.add_sub_cancel]

theorem inner (x : I) : {a | slice (J x) a = L (slice x a)} ∈ M.U := by
  have j : Later.tail q 0 = 0 := by rw [Later.tail,at_one v]
  refine Filter.mem_of_superset (Later.split (Later.tail_mono v.src.mono) j x) fun a h => ?_
  exact Eq.trans h ((RealizePair.slot_agree _ _ _).mpr fun i _ => congrFun (later v) i)

theorem reflect (e : up M z = J x) : ∃ w, up M w = x := by
  have j : {a | z = L (slice x a)} ∈ M.U := by
    refine Filter.mem_of_superset (M.U.inter_mem (slice_up z) (inner v x)) fun a k => ?_
    exact (Eq.symm k.1).trans ((congrArg (fun x => slice x a) e).trans k.2)
  obtain ⟨a,h⟩ := M.U.nonempty_of_mem j
  refine ⟨slice x a,slice_eq_iff.mpr ?_⟩
  refine Filter.mem_of_superset (M.U.inter_mem (slice_up (slice x a)) j) fun b k => ?_
  exact Eq.trans k.1 ((shift_strictMono M _ (Later.tail_mono v.tgt.mono)).injective
    ((Eq.symm h).trans k.2))

theorem lower (e : up M z < J x) : ∃ w, up M w ≤ x ∧ z < L w := by
  obtain ⟨a,⟨h,t⟩,k⟩ := M.U.nonempty_of_mem
    (M.U.inter_mem (M.U.inter_mem (up_lt.mp e) (inner v x)) (returning x))
  exact ⟨_,k,h.trans_eq t⟩

theorem assemble_on (f : Ω → I → Prop) (h : {a | ∃ z, f a z} ∈ M.U) :
    ∃ w : I, {a | f a (slice w a)} ∈ M.U := by
  classical
  let g (a : Ω) := if t : ∃ z, f a z then t.choose else O
  obtain ⟨w,b⟩ := assemble g
  refine ⟨w,Filter.mem_of_superset (M.U.inter_mem h b) ?_⟩
  rintro a ⟨e,u⟩
  change ∃ z, f a z at e
  change f a (slice w a)
  rw [show slice w a = _ from u,show g a = e.choose from dif_pos e]
  exact e.choose_spec

end Second
end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Second.at_one
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Second.later
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Second.inner
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Second.reflect
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Second.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Second.assemble_on
