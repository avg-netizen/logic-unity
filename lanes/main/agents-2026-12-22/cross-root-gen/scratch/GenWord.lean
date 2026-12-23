import LogicUnity.CrossRepo.RoadCrossRootSymJoint

/-!
# CROSS-ROOT: open words, closed words and interior pointers have one rank law

For a step that adds β to the index: the open word adds β, the closing row adds β·ω, and the
closing row whose pointer goes to the start of the word below it adds β·ω^ω. The pointer may
start at any position of a longer word, since an open word gives again a base.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)

variable {U : Pat} {S : ℕ → Pat} {F' G : O → O} {β α z : O} {L : ℕ → Pat}

inductive Op | opn | cls | inn deriving DecidableEq, Repr

def opRows : Op → Pat → Pat → Pat
  | .opn, U, S => U ++ S
  | .cls, U, S => closeAt U S
  | .inn, U, S => closeAt (U ++ S) [nodeRow (slot U) (slot (U ++ S))]

noncomputable def opAdd : Op → O → O
  | .opn, β => β
  | .cls, β => β * ω
  | .inn, β => β * (ω:O)^(ω:O)

/-- `n` closings of a step that adds β add `β · ω^n`. -/
theorem capN_mul (sg : Segment S) (nF : IsNormal F') (act : Acts S F' β) (p : 0 < β) :
    ∀ n : ℕ, Segment (capN S n) ∧ Acts (capN S n) F' (β * (ω:O)^n)
  | 0 => ⟨sg,by rw [pow_zero,mul_one]; exact act⟩
  | n+1 => by
    obtain ⟨s,a⟩ := capN_mul sg nF act p n
    rw [capN,Function.iterate_succ_apply',pow_succ,← mul_assoc]
    exact ⟨s.cap,cap_acts s nF a (mul_pos p (pow_pos omega0_pos n))⟩

/-- **The interior pointer over any word.** -/
theorem inner_word (sg : Segment S) (nF : IsNormal F') (act : Acts S F' β) (p : 0 < β)
    (hU : Block U (F' α)) (l : 0 < U.length) :
    Block (closeAt (U ++ S (slot U)) [nodeRow (slot U) (slot (U ++ S (slot U)))])
      (F' (α + β * (ω:O)^(ω:O))) := by
  have rk : ∀ n : ℕ, Block (U ++ capN S n (slot U)) (F' (α + β * (ω:O)^n)) := fun n =>
    (capN_mul sg nF act p n).2 hU l
  have h1 : Block ((U ++ S (slot U)) ++ [nodeRow (slot U) (slot (U ++ S (slot U)))])
      (F' (α + β * (ω:O)^1)) := by
    have x := rk 1
    rw [capN_step,slot_add] at *
    simpa [capN,List.append_assoc] using x
  have c := Block.close h1 (by simp) (g:=fun m : ℕ => F' (α + β * (ω:O)^(2^(m+1)))) fun m => by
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
  have nH : IsNormal (fun x : O => F' (α + β * x)) :=
    nF.comp ((isNormal_add_right α).comp (isNormal_mul_right p))
  have s := nH.map_iSup (g:=fun m : ℕ => (ω:O)^(2^(m+1))) bddAbove_of_small
  rw [e2] at s
  rwa [← s] at c

theorem op_rank (o : Op) (sg : Segment S) (nF : IsNormal F') (act : Acts S F' β) (p : 0 < β)
    (hU : Block U (F' α)) (l : 0 < U.length) :
    Block (opRows o U (S (slot U))) (F' (α + opAdd o β)) := by
  cases o with
  | opn => exact act hU l
  | cls => exact acts_close sg nF act p hU l
  | inn => exact inner_word sg nF act p hU l

/-- **Over a jumping step and any base of epsilon rank.** `S` is any word built from `L`. -/
theorem jump_op (j : Jumps L G) (hU : Block U z) (e : (ω:O)^z = z) (l : 0 < U.length) (o : Op)
    (w : ∀ {F' : O → O}, Advances L F' → Segment S ∧ Acts S F' β) (p : 0 < β)
    (om : ω ≤ opAdd o β) :
    Block (opRows o U (S (slot U))) (G (offset G z + opAdd o β)) := by
  have adv := tail_advances j e (offset_next j.normal z).symm
  have hU0 : Block U (pre z (fun ξ => G (offset G z + ξ)) 0) := by
    rw [pre_zero]
    exact hU
  obtain ⟨sg,act⟩ := w adv
  have c := op_rank o sg adv.normal act p hU0 l
  rwa [zero_add,pre_absorb _ _ (Ordinal.one_add_of_omega0_le om)] at c

theorem opRows_len (o : Op) (U S : Pat) (l : 0 < U.length) : 0 < (opRows o U S).length := by
  cases o <;> simp [opRows,closeAt,l]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
