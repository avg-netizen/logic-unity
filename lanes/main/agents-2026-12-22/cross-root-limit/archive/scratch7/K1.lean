import LogicUnity.CrossRepo.RoadCrossRootLimitExpr

/-!
# CROSS-ROOT: one index-step twin for the words in one step

* `SegE.ht`, `inc_bounds`, `inc_omega`: for words in one step (all weights 1) the increment
  times ω is `ω^(ht e + 1)`, where `ht` is the closing depth along the deepest branch.
* `omegaLetter`, `omegaLetter_block`: a letter block of rank `ω^(n+1)`.
* `expr_twin`: over a jumping step and any epsilon base, the closing row over the segment of
  `e` and the index step with the letter `omegaLetter (ht e)` have the same rank.
* `exprTwin`, `expr_law`, `all_law5`, `limitLaw_of_rest5`: the program clause.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {ι : Type} {U : Pat}

theorem wpow_mono : Monotone (fun n : ℕ => (ω:O)^n) :=
  monotone_nat_of_le_succ fun n => by
    rw [pow_succ]
    exact Ordinal.le_mul_left _ omega0_pos

/-- The closing depth along the deepest branch. -/
def SegE.ht : SegE ι → ℕ
  | .atom _ => 0
  | .cat a b => max (SegE.ht a) (SegE.ht b)
  | .rep a _ => SegE.ht a
  | .cap a => SegE.ht a + 1

theorem inc_bounds : ∀ e : SegE ι, (ω:O)^e.ht ≤ e.inc (fun _ => 1) ∧
    ∃ k : ℕ, e.inc (fun _ => 1) ≤ (ω:O)^e.ht * ((k+1 : ℕ) : O)
  | .atom i => ⟨by simp [SegE.ht,SegE.inc],0,by simp [SegE.ht,SegE.inc]⟩
  | .cat a b => by
    obtain ⟨la,ka,ua⟩ := inc_bounds a
    obtain ⟨lb,kb,ub⟩ := inc_bounds b
    have ma : (ω:O)^a.ht ≤ (ω:O)^(max a.ht b.ht) := wpow_mono (le_max_left _ _)
    have mb : (ω:O)^b.ht ≤ (ω:O)^(max a.ht b.ht) := wpow_mono (le_max_right _ _)
    refine ⟨?_,ka+kb+1,?_⟩
    · rcases le_total a.ht b.ht with h|h
      · rw [SegE.ht,max_eq_right h,SegE.inc]
        exact lb.trans le_add_self
      · rw [SegE.ht,max_eq_left h,SegE.inc]
        exact la.trans le_self_add
    · rw [SegE.ht,SegE.inc]
      calc a.inc (fun _ => 1) + b.inc (fun _ => 1)
          ≤ (ω:O)^(max a.ht b.ht) * ((ka+1 : ℕ) : O) + (ω:O)^(max a.ht b.ht) * ((kb+1 : ℕ) : O) :=
            add_le_add (ua.trans (mul_le_mul' ma le_rfl)) (ub.trans (mul_le_mul' mb le_rfl))
        _ = (ω:O)^(max a.ht b.ht) * ((ka+kb+1+1 : ℕ) : O) := by
            rw [← mul_add]
            congr 1
            norm_cast
            omega
  | .rep a m => by
    obtain ⟨la,ka,ua⟩ := inc_bounds a
    refine ⟨?_,ka*m+ka+m,?_⟩
    · rw [SegE.ht,SegE.inc]
      exact la.trans (Ordinal.le_mul_left _ (by exact_mod_cast Nat.succ_pos m))
    · rw [SegE.ht,SegE.inc]
      calc a.inc (fun _ => 1) * ((m+1 : ℕ) : O)
          ≤ (ω:O)^a.ht * ((ka+1 : ℕ) : O) * ((m+1 : ℕ) : O) := mul_le_mul' ua le_rfl
        _ = (ω:O)^a.ht * ((ka*m+ka+m+1 : ℕ) : O) := by
            rw [mul_assoc]
            congr 1
            norm_cast
            ring
  | .cap a => by
    obtain ⟨la,ka,ua⟩ := inc_bounds a
    refine ⟨?_,0,?_⟩
    · rw [SegE.ht,SegE.inc,pow_succ]
      exact mul_le_mul' la le_rfl
    · rw [SegE.ht,SegE.inc]
      calc a.inc (fun _ => 1) * ω
          ≤ (ω:O)^a.ht * ((ka+1 : ℕ) : O) * ω := mul_le_mul' ua le_rfl
        _ = (ω:O)^a.ht * ω := by
            rw [mul_assoc,Ordinal.natCast_mul_omega0 (Nat.succ_pos ka)]
        _ = (ω:O)^(a.ht+1) * ((0+1 : ℕ) : O) := by
            rw [pow_succ]
            simp

/-- **For words in one step, the increment times ω is a power of ω.** -/
theorem inc_omega (e : SegE ι) : e.inc (fun _ => 1) * ω = (ω:O)^(e.ht+1) := by
  obtain ⟨l,k,u⟩ := inc_bounds e
  apply le_antisymm
  · calc e.inc (fun _ => 1) * ω ≤ (ω:O)^e.ht * ((k+1 : ℕ) : O) * ω := mul_le_mul' u le_rfl
      _ = (ω:O)^(e.ht+1) := by
          rw [mul_assoc,Ordinal.natCast_mul_omega0 (Nat.succ_pos k),pow_succ]
  · rw [pow_succ]
    exact mul_le_mul' l le_rfl

/-- A letter block of rank `ω^(n+1)`. -/
def omegaLetter : ℕ → Pat
  | 0 => [nodeRow 3 4]
  | n+1 => omegaLetter n ++ [nodeRow 3 (slot (omegaLetter n))]

theorem omegaLetter_block : ∀ n : ℕ, Block (omegaLetter n) ((ω:O)^(n+1))
  | 0 => by
    have x := Above.Product.unit.first
    rw [one_mul] at x
    rw [zero_add,pow_one]
    exact x
  | n+1 => by
    have f := (omegaLetter_block n).first
    have e1 : (stem ++ omegaLetter n).length + 1 = slot (omegaLetter n) := by
      rw [slot_eq,List.length_append]
      have : stem.length = 3 := rfl
      omega
    rw [e1,← pow_succ] at f
    exact f

/-- **One twin for every word in one jumping step**: the closing row over the segment of `e`
and the index step with the letter `omegaLetter (ht e)`, over the same epsilon base, both
have rank `G (offset G z + ω^(ht e + 1))`. -/
theorem expr_twin {L : ℕ → Pat} {G : O → O} {z : O} (j : Jumps L G) (e : SegE ι)
    (hU : Block U z) (ez : (ω:O)^z = z) (l : 0 < U.length) :
    Block (closeAt U (e.den (fun _ => L) (slot U))) (G (offset G z + (ω:O)^(e.ht+1))) ∧
      Block (U ++ Product.placed L (omegaLetter e.ht) (slot U))
        (G (offset G z + (ω:O)^(e.ht+1))) := by
  have adv := tail_advances j ez (offset_next j.normal z).symm
  have hU0 : Block U (pre z (fun ξ => G (offset G z + ξ)) 0) := by
    rw [pre_zero]
    exact hU
  have ab : 1 + (ω:O)^(e.ht+1) = (ω:O)^(e.ht+1) := by
    apply Ordinal.one_add_of_omega0_le
    have x := wpow_mono (show 1 ≤ e.ht+1 by omega)
    simpa using x
  have c1 := SegE.close (ι:=ι) (A:=fun _ => L) (w:=fun _ => 1) adv.normal
    (fun _ => ⟨adv.toSegment,adv.step,zero_lt_one⟩) e hU0 l
  have c2 := (adv.index (omegaLetter_block e.ht)) hU0 l
  rw [inc_omega,zero_add,pre_absorb _ _ ab] at c1
  rw [zero_add,pre_absorb _ _ ab] at c2
  exact ⟨c1,c2⟩

/-! ## The program clause -/

def exprTry (P : Pat) (p q : Src) (fu : ℕ) (e : SegE Unit) : Option Pat :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧ goodBase (baseOf P) fu = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P))) then
    some (stem ++ (baseOf P ++ Product.placed (gStep p q) (omegaLetter e.ht) (slot (baseOf P))))
  else none

def exprTwin (P : Pat) (n : ℕ) : Option Pat :=
  firstSome (fun c => exprTry P (Src.ofNat c.unpair.1 c.unpair.1)
    (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1) c.unpair.2.unpair.2.unpair.1
    (SegE.ofNat (fun _ => ()) c.unpair.2.unpair.2.unpair.2 c.unpair.2.unpair.2.unpair.2)) n

/-- Closing rows over a word in one inscribed step and its closings, over a tested base, whose
twin (the index step with the letter `omegaLetter (ht e)` on the same base) is a composite
input. -/
def ExprClosing (P : Pat) : Prop := ∃ n Q, exprTwin P n = some Q ∧ CompositeInput Q

theorem exprTry_same {P Q : Pat} {p q : Src} {fu : ℕ} {e : SegE Unit} {x : O}
    (h : exprTry P p q fu e = some Q) (tg : Target P x) : HasRankRaw Q x := by
  have g := epsilon_jump
  unfold exprTry at h
  by_cases cond : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧ goodBase (baseOf P) fu = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P)))
  swap
  · rw [if_neg cond] at h
    cases h
  rw [if_pos cond] at h
  obtain ⟨lp,lq,gb,eP⟩ := cond
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  obtain ⟨z,hU,eU,lU⟩ := goodBase_sound gb
  obtain ⟨c1,c2⟩ := expr_twin (linked_level hV hW g) e hU eU lU
  have r1 : HasRankRaw (stem ++ closeAt (baseOf P)
      (e.den (fun _ => gStep p q) (slot (baseOf P)))) _ := c1.rank
  rw [← eP] at r1
  rw [hasRankRaw_unique tg.2.1 r1,← Option.some.inj h]
  exact c2.rank

theorem expr_law : LimitLawOn ExprClosing (twinCode exprTwin) := by
  refine twin_law (tw:=exprTwin) ?_ fun _ _ _ _ l h => firstSome_mono l h
  intro P n Q x h tg
  obtain ⟨c,hc⟩ := firstSome_some h
  exact exprTry_same hc tg

def allCode5 : LimitCode := orCode allCode4 (twinCode exprTwin)

def Covered5 (P : Pat) : Prop := Covered4 P ∨ ExprClosing P

theorem all_law5 : LimitLawOn Covered5 allCode5 := all_law4.or expr_law

theorem limitLaw_of_rest5 {f : LimitCode}
    (h : LimitLawOn (fun P => ¬ CompositeInput P ∧ ¬ Covered5 P) f) :
    LimitLaw (orCode allCode5 f) := by
  refine limitLaw_iff.mpr ((all_law5.or h).mono fun P n => ?_)
  by_cases c : Covered5 P
  · exact .inl c
  · exact .inr ⟨n,c⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inc_omega
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.omegaLetter_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.expr_twin
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.expr_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law5
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest5
