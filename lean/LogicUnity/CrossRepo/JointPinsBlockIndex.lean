import LogicUnity.CrossRepo.JointPinsGapPlacement
import LogicUnity.CrossRepo.RealizePairLeast

/-!
# Replacing a seed by an increasing finite block

The first slot in every block is the old coordinate. Within a block
we follow a common ground function. Block lengths need not be bounded.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}

structure Blocks (p : ℕ → ℕ) : Prop where
  mono : StrictMono p
  zero : p 0 = 0

namespace Blocks

def floor (p : ℕ → ℕ) (i : ℕ) := Nat.findGreatest (fun b => p b ≤ i) i

def col (p : ℕ → ℕ) (i : ℕ) := i - p (floor p i)

theorem short (p : ℕ → ℕ) (i : ℕ) : floor p i ≤ i := Nat.findGreatest_le i

variable (h : Blocks p)
include h

theorem interval (i : ℕ) : p (floor p i) ≤ i ∧ i < p (floor p i+1) := by
  have a : p 0 ≤ i := h.zero.trans_le (Nat.zero_le _)
  refine ⟨Nat.findGreatest_spec (P:=fun b => p b ≤ i) (Nat.zero_le i) a,?_⟩
  by_contra! b
  have m := (h.mono.le_apply (x:=floor p i+1)).trans b
  exact Nat.findGreatest_is_greatest (P:=fun b => p b ≤ i) (Nat.lt_succ_self (floor p i)) m b

theorem floor_eq {i n : ℕ} (a : p n ≤ i) (b : i < p (n+1)) : floor p i = n := by
  have u := h.mono.lt_iff_lt.mp ((h.interval i).1.trans_lt b)
  have v := h.mono.lt_iff_lt.mp (a.trans_lt (h.interval i).2)
  omega

theorem at_base (n : ℕ) : floor p (p n) = n :=
  h.floor_eq le_rfl (h.mono (Nat.lt_succ_self n))

theorem lift_col (growth : RealizePair.Spacing p) (i : ℕ) :
    let a := RealizePair.first p i
    floor p a = floor p i + 1 ∧ col p a = col p i := by
  have w := h.interval i
  have m := h.mono (Nat.lt_succ_self (floor p i))
  have t := growth.interval w.1 w.2
  have l := growth.growth (show floor p i ≤ floor p i + 1 by omega)
  unfold RealizePair.delta at l t
  have e := h.floor_eq (i:=RealizePair.first p i) (n:=floor p i + 1)
    (by unfold RealizePair.first; omega) (by unfold RealizePair.first; omega)
  exact ⟨e,by dsimp only [col]; rw [e]; unfold RealizePair.first;omega⟩



def fill (p : ℕ → ℕ) (u : Ω → Ω) (x : ℕ → Ω) (i : ℕ) : Ω :=
  u^[col p i] (x (floor p i))

theorem project (u : Ω → Ω) (x : ℕ → Ω) : fill p u x ∘ p = x := by
  funext i
  simp [fill,col,h.at_base]

omit h in
theorem supported (p : ℕ → ℕ) (u : Ω → Ω) {x y : ℕ → Ω} {n : ℕ}
    (w : ∀ i < n, x i = y i) : ∀ i < n, fill p u x i = fill p u y i :=
  fun i l => congrArg (u^[col p i]) (w _ ((short p i).trans_lt l))

theorem first (u : Ω → Ω) (x : ℕ → Ω) (growth : RealizePair.Spacing p) :
    fill p u x ∘ RealizePair.first p = fill p u (x ∘ (fun i => i+1)) := by
  funext i
  obtain ⟨a,b⟩ := h.lift_col growth i
  simp only [Function.comp_apply,fill,a,b]

theorem second (u : Ω → Ω) (x : ℕ → Ω) (growth : RealizePair.Spacing p) :
    fill p u x ∘ RealizePair.second p = fill p u (x ∘ skipSecond) := by
  funext i
  by_cases l : i < p 1
  · have e := h.floor_eq (h.zero.trans_le (Nat.zero_le i)) l
    simp only [Function.comp_apply,RealizePair.second,if_pos l,fill,e,skipSecond]
  have a : 0 < floor p i := by
    have v := h.mono.lt_iff_lt.mp ((le_of_not_gt l).trans_lt (h.interval i).2)
    omega
  have e : skipSecond (floor p i) = floor p i + 1 := by
    cases r : floor p i with
    | zero => omega
    | succ => rfl
  have v := congrFun (h.first u x growth) i
  simp only [Function.comp_apply,RealizePair.second,if_neg l]
  exact v.trans (by simp only [fill,Function.comp_apply,e])

end Blocks


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.interval
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.lift_col
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.project
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.supported
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.second
