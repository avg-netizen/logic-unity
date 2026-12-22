import LogicUnity.CrossRepo.RoadCrossRootLimitIter

/-!
# CROSS-ROOT: m copies of a step, and a pointer into the interior of a step

* `limitLaw_of_rest4`: the completion theorem for `Covered4`.
* `many`, `many_close`: the closing row over m+1 copies of one step has the rank of the
  single-step closing row.
* `cap_acts`, `capN_acts`: closing a step that adds β gives a step that adds β·ω; n closings
  of a step that adds 1 give a step that adds ω^n.
* `seq_cap`, `inner_close`: the closing row whose pointer targets the node row of one base
  step: its children are the base followed by iterated closings of the base step, and its
  rank over a base of rank `ε_ α` is `ε_ (α + ω^ω)`.
* `inner_twin`: the index step with a letter of rank `ω^ω` over the same base has that rank.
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

/-- **The residue after the round-4 program.** -/
theorem limitLaw_of_rest4 {f : LimitCode}
    (h : LimitLawOn (fun P => ¬ CompositeInput P ∧ ¬ Covered4 P) f) :
    LimitLaw (orCode allCode4 f) := by
  refine limitLaw_iff.mpr ((all_law4.or h).mono fun P n => ?_)
  by_cases c : Covered4 P
  · exact .inl c
  · exact .inr ⟨n,c⟩

/-! ## m copies of one step -/

variable {S : ℕ → Pat} {f : O → O} {C : Pat → O → Prop} {U : Pat} {z : O}

/-- `many S m` is `m+1` copies of the step `S`. -/
def many (S : ℕ → Pat) : ℕ → ℕ → Pat
  | 0 => S
  | m+1 => two (many S m) S

theorem segment_many (sg : Segment S) : ∀ m, Segment (many S m)
  | 0 => sg
  | m+1 => segment_two (segment_many sg m) sg

theorem many_step (step : ∀ ⦃U z⦄, C U z → C (U ++ S (slot U)) (f z)) :
    ∀ (m : ℕ) ⦃U : Pat⦄ ⦃z : O⦄, C U z → C (U ++ many S m (slot U)) (f^[m+1] z)
  | 0, U, z, k => step k
  | m+1, U, z, k => by
    rw [many,two_at,Function.iterate_succ_apply']
    exact step (many_step step m k)

/-- **m+1 copies of one step** have the rank of the single-step closing row. -/
theorem many_close (sg : Segment S) (blk : ∀ ⦃U z⦄, C U z → Block U z ∧ 0 < U.length)
    (step : ∀ ⦃U z⦄, C U z → C (U ++ S (slot U)) (f z))
    (infl : ∀ n, f^[n] z ≤ f^[n+1] z) (m : ℕ) (h : C U z) :
    Block (closeAt U (many S m (slot U))) (⨆ n : ℕ, f^[n] z) := by
  have mono := monotone_nat_of_le_succ infl
  have ev : ∀ n, (f^[m+1])^[n] z = f^[(m+1)*n] z := fun n => by rw [Function.iterate_mul]
  have c := iter_close (segment_many sg m) blk (many_step step m) (fun n => by
    rw [ev,ev]
    exact mono (Nat.mul_le_mul_left _ (Nat.le_succ n))) h
  have e : (⨆ n : ℕ, (f^[m+1])^[n] z) = ⨆ n : ℕ, f^[n] z := by
    rw [show (fun n : ℕ => (f^[m+1])^[n] z) = fun n => f^[(m+1)*n] z from funext ev]
    exact sup_sub (g:=fun n => f^[n] z) mono (fun n => (m+1)*n)
      (fun n => Nat.le_mul_of_pos_left n (Nat.succ_pos m))
  rwa [e] at c

/-- For a jumping step. -/
theorem many_jump {L : ℕ → Pat} {G : O → O} (j : Jumps L G) (m : ℕ) (k : EpsBase U z) :
    Block (closeAt U (many L m (slot U))) (G (offset G z + ω)) := by
  have c := many_close j.toSegment (fun _ _ k => ⟨k.1,k.2.2⟩) (jump_step j)
    (fun n => by rw [Function.iterate_succ_apply']; exact next_infl j.normal _) m k
  rwa [hasRankRaw_unique (jump_iter j k).rank (jump_close j k.1 k.2.1 k.2.2).rank] at c

/-! ## Closing a step, repeatedly -/

/-- Closing a step that adds β gives a step that adds β·ω. -/
theorem cap_acts {T' : ℕ → Pat} {F' : O → O} {β : O} (sg : Segment T') (nF : IsNormal F')
    (act : Acts T' F' β) (hβ : 0 < β) : Acts (capStep T') F' (β * ω) := by
  intro U a h l
  rw [cap_eq]
  exact acts_close sg nF act hβ h l

/-- `n` closings of a step. -/
def capN (T' : ℕ → Pat) (n : ℕ) : ℕ → Pat := capStep^[n] T'

theorem capN_acts {T' : ℕ → Pat} {F' : O → O} (sg : Segment T') (nF : IsNormal F')
    (act : Acts T' F' 1) : ∀ n, Segment (capN T' n) ∧ Acts (capN T' n) F' ((ω:O)^n)
  | 0 => ⟨sg,by rw [pow_zero]; exact act⟩
  | n+1 => by
    obtain ⟨s,a⟩ := capN_acts sg nF act n
    rw [capN,Function.iterate_succ_apply',pow_succ]
    exact ⟨s.cap,cap_acts s nF a (pow_pos omega0_pos n)⟩

/-! ## The pointer at the node row of one base step -/

theorem capN_succ (T' : ℕ → Pat) (n : ℕ) : capN T' (n+1) = capStep (capN T' n) :=
  Function.iterate_succ_apply' _ _ _

theorem capN_eps_len (n j : ℕ) : (capN epsStep n j).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [capN_succ,capStep,List.length_append,ih]; rfl

theorem capN_eps_succ (n j : ℕ) :
    capN epsStep (n+1) j = capN epsStep n j ++ [nodeRow j (j + (n+2))] := by
  rw [capN_succ,capStep,capN_eps_len]

/-- **The children of the interior-pointer tape**: the base followed by iterated closings of
the base step. -/
theorem seq_cap (U : Pat) (n : ℕ) :
    Product.sequence (U ++ [BOGainMultiplication.stub (slot U)])
        [nodeRow (slot U) (slot U + 1)] (n+1) = U ++ capN epsStep n (slot U) := by
  have sl : slot (U ++ [BOGainMultiplication.stub (slot U)]) = slot U + 1 := by
    rw [slot_add]
    rfl
  have j4 : 4 ≤ slot U := by rw [slot_eq]; omega
  have j0 : slot U ≠ 0 := by omega
  have lift : ∀ d, liftAt (slot U + 1) d [nodeRow (slot U) (slot U + 1)] =
      [nodeRow (slot U) (slot U + 1 + d)] := by
    intro d
    simp [liftAt,mapRow,nodeRow,j0,sh]
    omega
  induction n with
  | zero =>
    rw [sequence_step,sequence_zero,sl,lift]
    simp [capN,epsStep]
  | succ n ih =>
    have e : slot U + 1 + [nodeRow (slot U) (slot U + 1)].length * (n+1) = slot U + (n+2) := by
      simp
      omega
    rw [sequence_step,ih,sl,lift,e,capN_eps_succ,List.append_assoc]

/-- **The closing row whose pointer targets the node row of one base step**, over a base of
rank `ε_ α`: rank `ε_ (α + ω^ω)`. -/
theorem inner_close {α : O} (hU : Block U (ε_ α)) (l : 0 < U.length) :
    Block (closeAt (U ++ [BOGainMultiplication.stub (slot U)])
      [nodeRow (slot U) (slot U + 1)]) (ε_ (α + (ω:O)^(ω:O))) := by
  have nF := base_step.normal
  have rk : ∀ n : ℕ, Block (U ++ capN epsStep n (slot U)) (ε_ (α + (ω:O)^n)) := fun n =>
    (capN_acts base_step.toSegment nF base_step.step n).2 hU l
  have h1 : Block ((U ++ [BOGainMultiplication.stub (slot U)]) ++
      [nodeRow (slot U) (slot U + 1)]) (ε_ (α + (ω:O)^0)) := by
    have x := rk 0
    change Block (U ++ [BOGainMultiplication.stub (slot U),nodeRow (slot U) (slot U + 1)]) _ at x
    rw [List.append_assoc]
    exact x
  have c := Block.close h1 (by simp) (g:=fun m : ℕ => ε_ (α + (ω:O)^(2^(m+1)-1))) fun m => by
    have x := rk (2^(m+1)-1)
    rwa [← seq_cap U (2^(m+1)-1),Nat.sub_add_cancel Nat.one_le_two_pow] at x
  have mono : Monotone (fun n : ℕ => (ω:O)^n) := monotone_nat_of_le_succ fun n => by
    rw [pow_succ]
    exact Ordinal.le_mul_left _ omega0_pos
  have e2 : (⨆ m : ℕ, (ω:O)^(2^(m+1)-1)) = (ω:O)^(ω:O) := by
    rw [← iSup_pow_natCast omega0_pos]
    exact sup_sub (g:=fun n : ℕ => (ω:O)^n) mono (fun m => 2^(m+1)-1) (fun m => by
      have := Nat.lt_two_pow_self (n:=m+1)
      omega)
  have nH : IsNormal (fun x : O => ε_ (α + x)) := nF.comp (isNormal_add_right α)
  have s := nH.map_iSup (g:=fun m : ℕ => (ω:O)^(2^(m+1)-1)) bddAbove_of_small
  rw [e2] at s
  rwa [← s] at c

/-- **A twin**: the index step with a letter of rank `ω^ω` over the same base. -/
theorem inner_twin {α : O} (hU : Block U (ε_ α)) (l : 0 < U.length) :
    Block (U ++ Product.placed epsStep [nodeRow 3 4,nodeRow 4 5] (slot U))
      (ε_ (α + (ω:O)^(ω:O))) := by
  have b1 : Block [nodeRow 3 4] (ω:O) := by
    have x := Above.Product.unit.first
    rw [one_mul] at x
    exact x
  have b2 : Block [nodeRow 3 4,nodeRow 4 5] ((ω:O)^(ω:O)) := b1.omega one_lt_omega0 (by decide)
  exact (base_step.index b2) hU l

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitLaw_of_rest4
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.many_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.many_jump
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.capN_acts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.seq_cap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inner_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.inner_twin
