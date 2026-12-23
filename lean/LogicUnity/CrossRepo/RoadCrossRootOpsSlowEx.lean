import LogicUnity.CrossRepo.RoadCrossRootOpsChainRun

/-!
# CROSS-ROOT: rows of the calls and slow-growing values, on tapes

For all roots `|call n of P| ≤ G_P n + 2` (`rows_call`). Here:

* **`rows_omega`**: for `tapW`, of rank ω, equality holds for every `n`; not for every tape of rank ω. `rows_square`: for `tapW2`, of rank ω², call `n` has `2·2^(n+1)+2` rows and `G = (2^(n+1))²`. **`rows_ww`**: for `wwT`, of rank ω^ω, with `r = rows - 3`, `G = r^r`.
* **`rows_not_value`**: two limit tapes in one chain cone with `G = 16` at `n = 1`, whose calls 1 have 10 and 12 rows. **`rows_not_rank`**: two tapes of one rank in one chain cone, with the same `G`, with 7 and 8 rows.
* **`slow_rows_ex`**: some function of rows and `n` bounds `G` on all ranked valid tapes. Existence only.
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
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open Order (IsSuccLimit)
open RawFrozenSuffixCopy RawIsolatedProduct
variable {P Q : Pat} {x y : O} {k m n : ℕ}

theorem leaf_slow (r : Ranked (base++Above.leaf)) (n : ℕ) : slowT ⟨base++Above.leaf,r⟩ n = 1 := by
  have rb : Ranked base := ⟨0,.zero (by decide)⟩
  rw [slowT_succ r rb (by decide) (by decide),slowT_zero rb (by decide)]

/-- **At one tape of rank ω the bound is attained** for every `n`: call `n` has `2^(n+1)+2` rows and the value is `2^(n+1)`. -/
theorem rows_omega (r : Ranked tapW) (n : ℕ) : slowT ⟨tapW,r⟩ n = 2^(n+1) ∧ ∃ Q, rawStep tapW n = some Q ∧ Q.length = 2^(n+1)+2 := by
  refine ⟨(slow_pointer (D':=Above.leaf) (by decide) leaf_body.valid leaf_body.stable leaf_body.isolated ⟨_,leaf_body.rank⟩ r n).trans (by rw [leaf_slow,Nat.mul_one]),
    _,by simp only [rawStep,show Raw.case tapW = .limit by decide]; exact omega_children (by decide) leaf_body.valid n,?_⟩
  rw [List.length_append,RawTransientClosure.copies_len,show Above.leaf.length = 1 from rfl,show base.length = 2 from rfl]; omega

/-- At one tape of rank ω²: `2·2^(n+1)+2` rows, value `(2^(n+1))²`. -/
theorem rows_square (r : Ranked tapW2) (n : ℕ) : slowT ⟨tapW2,r⟩ n = (2^(n+1))^2 ∧ ∃ Q, rawStep tapW2 n = some Q ∧ Q.length = 2*2^(n+1)+2 := by
  have e := (rows_omega ⟨_,tapWB.rank⟩ n).1
  refine ⟨(slow_pointer (D':=tapW.drop 2) (by decide) tapWB.valid tapWB.stable tapWB.isolated ⟨_,tapWB.rank⟩ r n).trans ?_,
    _,by simp only [rawStep,show Raw.case tapW2 = .limit by decide]; exact omega_children (by decide) tapWB.valid n,?_⟩
  · rw [pow_two]; exact congrArg (2^(n+1) * ·) e
  · rw [List.length_append,RawTransientClosure.copies_len,show (tapW.drop 2).length = 2 by decide,show base.length = 2 from rfl]; omega

/-- **At one tape of rank ω^ω**: with `r = 2^(n+1)`, call `n` has `r+3` rows and the value is `r^r`. -/
theorem rows_ww (r : Ranked wwT) (n : ℕ) : slowT ⟨wwT,r⟩ n = (2^(n+1))^(2^(n+1)) ∧ ∃ Q, rawStep wwT n = some Q ∧ Q.length = 2^(n+1)+3 := by
  refine ⟨?_,_,wwT_call n,by rw [List.length_append,chainN_len,show stem.length = 3 from rfl]; omega⟩
  have r' : HasRankRaw wwT CNam.omW.ord := by rw [CNam.ord_omW]; exact wwT_rank
  exact (CNam.slowT_name ⟨0,wwT_reach 0⟩ r' n).trans (CNam.slow_omW n)

/-- **The rows of the call are not a function of the value.** `N` has rank ω², `A` is its call 1. Both are limit tapes of one chain cone and both have the value 16 at `n = 1`; their calls 1 have 10 and 12 rows. -/
theorem rows_not_value : ∃ N A B : Pat, ∃ (rN : Ranked N) (rA : Ranked A), Reaches (family epsStep 0) N ∧ Reaches (family epsStep 0) A ∧
    Raw.case N = .limit ∧ Raw.case A = .limit ∧ rawStep N 1 = some A ∧ rawStep A 1 = some B ∧
    slowT ⟨N,rN⟩ 1 = 16 ∧ slowT ⟨A,rA⟩ 1 = 16 ∧ A.length = 10 ∧ B.length = 12 := by
  have h := (rootAt epsilon_jump 0).1
  have w : Reaches (family epsStep 0) (stem++chainN 2) := by
    have := (wwT_reach 0).trans (.call ⟨0,wwT_call 0⟩)
    exact this
  have rN : Ranked (stem++chainN 2) := ⟨_,chain_rank 2⟩
  have c : Raw.case (stem++chainN 2) = .limit := by decide
  obtain ⟨A,e⟩ : ∃ A, rawStep (stem++chainN 2) 1 = some A := lim_call c rN.choose_spec 1
  have rA := ranked_call rN e
  have eA : A = ((rawStep (stem++chainN 2) 1).getD []) := by rw [e]; rfl
  have cA : Raw.case A = .limit := by rw [eA]; decide
  obtain ⟨B,f⟩ := lim_call cA rA.choose_spec 1
  have eB : B = ((rawStep ((rawStep (stem++chainN 2) 1).getD []) 1).getD []) := by rw [← eA,f]; rfl
  have g : slowT ⟨stem++chainN 2,rN⟩ 1 = 16 := by
    have r' : HasRankRaw (stem++chainN 2) (CNam.powW 2).ord := by rw [CNam.ord_powW]; exact chain_rank 2
    exact (CNam.slowT_name ⟨0,w⟩ r' 1).trans (CNam.slow_powW 2 1)
  refine ⟨_,A,B,rN,rA,w,w.trans (.call ⟨1,e⟩),c,cA,e,f,g,?_,by rw [eA]; decide,by rw [eB]; decide⟩
  rw [← g]; exact (slowT_same rN rA (by rw [c]; decide) (by rw [c]; decide) (callR_lim c e)).symm

/-- **The rows are not a function of the rank**, even in one cone: a tape with 7 rows and its call under rule 5, which has 8 rows. The ranks and all values are equal. -/
theorem rows_not_rank : ∃ P Q : Pat, ∃ (r : Ranked P) (s : Ranked Q), Reaches (family epsStep 0) P ∧ Reaches (family epsStep 0) Q ∧
    (∃ x, HasRankRaw P x ∧ HasRankRaw Q x) ∧ (∀ n, slowT ⟨P,r⟩ n = slowT ⟨Q,s⟩ n) ∧ P.length = 7 ∧ Q.length = 8 := by
  have h := (rootAt epsilon_jump 0).1
  have w : Reaches (family epsStep 0) (stem++factorRows.take 4) := by
    refine reach_pre h ?_ (by decide)
    refine List.IsPrefix.trans (l₂:=stem++factorRows) (by decide) ?_
    exact ⟨largeRows (lifted epsStep 0) (slot factorRows),by rw [List.append_assoc]; rfl⟩
  have c : Raw.case (stem++factorRows.take 4) = .M := by decide
  obtain ⟨Q,e⟩ : ∃ Q, M (stem++factorRows.take 4) = some Q := Option.isSome_iff_exists.mp (by decide)
  have ec : rawStep (stem++factorRows.take 4) 0 = some Q := by simp [rawStep,c,e]
  have r := (h.reached w).ranked
  obtain ⟨x,rQ⟩ := ranked_call r ec
  refine ⟨_,Q,r,⟨x,rQ⟩,w,w.trans (.call ⟨0,ec⟩),⟨x,.trans c e rQ,rQ⟩,
    fun n => slowT_same r _ (by rw [c]; decide) (by rw [c]; decide) (callR_M c e),by decide,?_⟩
  have : Q = (M (stem++factorRows.take 4)).getD [] := by rw [e]; rfl
  rw [this]; decide

/-- **Some function of the rows and `n` bounds the values** on all ranked valid tapes. It is not computed. -/
theorem slow_rows_ex : ∃ B : ℕ → ℕ → ℕ, ∀ (P : Pat) (r : Ranked P) (n : ℕ), Valid P → slowT ⟨P,r⟩ n ≤ B P.length n := by
  classical
  let f : ℕ → Pat → ℕ := fun n P => if r : Ranked P then slowT ⟨P,r⟩ n else 0
  refine ⟨fun L n => (finite_tapes L).toFinset.sup (f n),fun P r n v => ?_⟩
  have := Finset.le_sup (f:=f n) ((finite_tapes P.length).mem_toFinset.mpr ⟨v,le_rfl⟩)
  rwa [show f n P = slowT ⟨P,r⟩ n from dif_pos r] at this
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rows_not_value
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rows_not_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.slow_rows_ex
