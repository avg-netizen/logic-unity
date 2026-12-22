import LogicUnity.CrossRepo.RoadCrossRootIncJunk

/-!
# CROSS-ROOT: the pointer at the closing row of a closed step, for any advancing step

The limit lane's `inner_close` is for the epsilon step. Here: for any segment `T'` that adds 1
to the index of a normal function, the tape `U ++ T' j ++ [nodeRow j k, nodeRow k (k+1)]`
(a closing row over the step, then a row pointing at that closing row) has rank the value at
the index plus `ω^ω`.

* `capN_len`, `seq_gen`, `inner_gen`, `inner_jump`: the children and the rank.
* `proper_tail`, `innerW`, `innerW_law`: the clause for the inscribed step of two sources over
  every Mixed-recognized base; the class is a decidable condition on the tape.
* `allCode13`, `all_law13`, `limitLaw_of_rest13`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Order (IsNormal)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

local notation "εF" => (fun a : O => ε_ a)

variable {T' : ℕ → Pat} {F' : O → O} {U : Pat} {α z : O}

/-! ## The children and the rank -/

theorem capN_len (T' : ℕ → Pat) (j : ℕ) : ∀ n, (capN T' n j).length = (T' j).length + n
  | 0 => rfl
  | n+1 => by
    rw [capN_succ,capStep,List.length_append,capN_len T' j n]
    rfl

theorem capN_step (T' : ℕ → Pat) (j n : ℕ) :
    capN T' (n+1) j = capN T' n j ++ [nodeRow j (j + (T' j).length + n)] := by
  rw [capN_succ,capStep,capN_len,Nat.add_assoc]

/-- The children of the tape: the base followed by iterated closings of the step. -/
theorem seq_gen (sg : Segment T') (l : 0 < U.length) : ∀ n,
    Product.sequence (U ++ T' (slot U)) [nodeRow (slot U) (slot (U ++ T' (slot U)))] (n+1) =
      U ++ capN T' (n+1) (slot U) := by
  have j4 : 4 < slot U := slot_gt l
  have k : slot (U ++ T' (slot U)) = slot U + (T' (slot U)).length := slot_add _ _
  have lp : 0 < (T' (slot U)).length := sg.pos j4
  have lift : ∀ d, liftAt (slot (U ++ T' (slot U))) d
      [nodeRow (slot U) (slot (U ++ T' (slot U)))] =
      [nodeRow (slot U) (slot (U ++ T' (slot U)) + d)] := by
    intro d
    rw [lift_row (by omega) (by omega) le_rfl]
    congr 2
    unfold sh
    rw [if_pos (by omega)]
  intro n
  induction n with
  | zero =>
    rw [sequence_step,sequence_zero,lift,capN_step,k]
    simp [capN,List.append_assoc]
  | succ n ih =>
    rw [sequence_step,ih,lift,capN_step T' (slot U) (n+1),k,List.append_assoc]
    simp only [List.length_singleton,Nat.one_mul]

/-- **The rank.** For a segment adding 1 to the index of a normal `F'`, over a base of rank
`F' α`. -/
theorem inner_gen (sg : Segment T') (nF : IsNormal F') (act : Acts T' F' 1)
    (hU : Block U (F' α)) (l : 0 < U.length) :
    Block (closeAt (U ++ T' (slot U)) [nodeRow (slot U) (slot (U ++ T' (slot U)))])
      (F' (α + (ω:O)^(ω:O))) := by
  have rk : ∀ n : ℕ, Block (U ++ capN T' n (slot U)) (F' (α + (ω:O)^n)) := fun n =>
    (capN_acts sg nF act n).2 hU l
  have h1 : Block ((U ++ T' (slot U)) ++ [nodeRow (slot U) (slot (U ++ T' (slot U)))])
      (F' (α + (ω:O)^1)) := by
    have x := rk 1
    rw [capN_step,slot_add] at *
    simpa [capN,List.append_assoc] using x
  have c := Block.close h1 (by simp) (g:=fun m : ℕ => F' (α + (ω:O)^(2^(m+1)))) fun m => by
    have x := rk (2^(m+1))
    have e := seq_gen sg l (2^(m+1)-1)
    rw [Nat.sub_add_cancel Nat.one_le_two_pow] at e
    rwa [← e] at x
  have mono : Monotone (fun n : ℕ => (ω:O)^n) := monotone_nat_of_le_succ fun n => by
    rw [pow_succ]
    exact Ordinal.le_mul_left _ omega0_pos
  have e2 : (⨆ m : ℕ, (ω:O)^(2^(m+1))) = (ω:O)^(ω:O) := by
    rw [← iSup_pow_natCast omega0_pos]
    exact sup_sub (g:=fun n : ℕ => (ω:O)^n) mono (fun m => 2^(m+1)) (fun m => by
      have := Nat.lt_two_pow_self (n:=m+1)
      omega)
  have nH : IsNormal (fun x : O => F' (α + x)) := nF.comp (isNormal_add_right α)
  have s := nH.map_iSup (g:=fun m : ℕ => (ω:O)^(2^(m+1))) bddAbove_of_small
  rw [e2] at s
  rwa [← s] at c

/-- For a jumping step of `G` over any epsilon base. -/
theorem inner_jump {L : ℕ → Pat} {G : O → O} (j : Jumps L G) (hU : Block U z)
    (e : (ω:O)^z = z) (l : 0 < U.length) :
    Block (closeAt (U ++ L (slot U)) [nodeRow (slot U) (slot (U ++ L (slot U)))])
      (G (offset G z + (ω:O)^(ω:O))) := by
  have adv := tail_advances j e (offset_next j.normal z).symm
  have hU0 : Block U (pre z (fun ξ => G (offset G z + ξ)) 0) := by
    rw [pre_zero]
    exact hU
  have c := inner_gen adv.toSegment adv.normal adv.step hU0 l
  have ww : (ω:O) ≤ (ω:O)^(ω:O) := by
    have x : (ω:O)^(1:O) ≤ (ω:O)^(ω:O) := opow_le_opow_right omega0_pos one_lt_omega0.le
    rwa [opow_one] at x
  have ab : 1 + (ω:O)^(ω:O) = (ω:O)^(ω:O) := Ordinal.one_add_of_omega0_le ww
  rwa [zero_add,pre_absorb _ _ ab] at c

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
