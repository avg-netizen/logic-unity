import LogicUnity.CrossRepo.LineagesTable

/-!
# Effective comparison for repetitions of any decidable closed interval

The bounded benchmark search follows N61 PureRestartCompare. The local test caps
the benchmark at an arbitrary last point, removing the two-row specialization.
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open RnSerialCalibration (rows_le rows_refl hardWall_zero)
open RnAnFamily (rows1_between)
open RnBeyondCore RnBeyondCoreOmegaPowOmega
open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}
open RnBeyondCoreOmegaPowOmegaSq
variable {n k : ℕ}
open RnII3Canonical313 RnGeneralCoreHierarchy HeightWilkenTrace
open Proofs.Dec5.F (exists_firstStrictPair firstStrictPair_horizon)
open RnGeneralKappaRecursion
variable {r m : ℕ}
variable {L p q : Ord}
open Proofs.N56 (existsB existsB_spec forallB forallB_spec primrec_existsB primrec_forallB)
variable {c s i j : ℕ} {δ : Ord}

def localTest (fit : ℕ → Bool) (test : ℕ × ℕ → Bool) (e c : ℕ) : Bool :=
  fit c && (!fit e || test (c,e))

def cycleCompare (fit : ℕ → Bool) (test : ℕ × ℕ → Bool) (c d : ℕ) : Bool :=
  forallB (size d) fun n => forallB (size d) fun s =>
    let e := suffixCode 3 d s
    !(benchmarkCheck fit (localTest fit test e) d n) ||
      benchmarkCheck fit (localTest fit test e) c n

theorem computable_localTest {fit : ℕ → Bool} {test : ℕ × ℕ → Bool}
    (hFit : Computable fit) (hTest : Computable test) : Computable₂ (localTest fit test) :=
  (Primrec.and.to_comp.comp (hFit.comp Computable.snd)
    (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp (hFit.comp Computable.fst))
      (hTest.comp (Computable.snd.pair Computable.fst)))).to₂

theorem computable_cycleCompare {fit : ℕ→Bool} {test : ℕ×ℕ→Bool}
    (hFit : Computable fit) (hTest : Computable test) : Computable₂ (cycleCompare fit test) := by
  let T := ℕ×ℕ
  let U := T×ℕ
  let V := U×ℕ
  change Computable (fun p : T => cycleCompare fit test p.1 p.2)
  apply computable_forallB (primrec_size.to_comp.comp Computable.snd)
  change Computable (fun p : U => forallB (size p.1.2) _)
  apply computable_forallB (primrec_size.to_comp.comp (Computable.snd.comp Computable.fst))
  have hc : Computable (fun p : V => p.1.1.1) := Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hd : Computable (fun p : V => p.1.1.2) := Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hn : Computable (fun p : V => p.1.2) := Computable.snd.comp Computable.fst
  have hs : Computable (fun p : V => p.2) := Computable.snd
  have hSuffix : Computable (fun p : V => suffixCode 3 p.1.1.2 p.2) :=
    (primrec_suffixCode 3).to_comp.comp hd hs
  have hB := computable_benchmarkWith hFit (computable_localTest hFit hTest)
  exact (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp (hB.comp (hSuffix.pair (hd.pair hn))))
    (hB.comp (hSuffix.pair (hc.pair hn)))).to₂


def Reads (θ : Ord) (test : ℕ × ℕ → Bool) := ∀ c d, pattern 3 c → pattern 3 d →
    canonicalValue 3 d < θ → (test (c,d) = true ↔ canonicalValue 3 c ≤ canonicalValue 3 d)

theorem Cycle.read (T : Cycle R b)
    {fit : ℕ → Bool} {test : ℕ × ℕ → Bool}
    (B : FirstFitSpec R b fit) (V : Reads (restartWidth b) test) :
    Reads (restartLimit b) (fun p => cycleCompare fit test p.1 p.2) := by
  intro c d hc hd hdL
  simp only [cycleCompare,forallB_spec,Bool.or_eq_true,Bool.not_eq_true']
  have local_spec (e) (P : pattern 3 e) (i) (Q : pattern 3 i) :
      localTest fit test e i = true ↔ canonicalValue 3 i ≤ min b (canonicalValue 3 e) := by
    rw [localTest,Bool.and_eq_true,B _ Q,firstArenaFit_iff_value_le T.H Q,le_min_iff]
    apply and_congr_right
    intro h
    rw [Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,B _ P,firstArenaFit_iff_value_le T.H P]
    rcases le_or_gt (canonicalValue 3 e) b with u|u
    · rw [or_iff_right (not_not.mpr u)]; exact V i e Q P (Order.lt_succ_iff.mpr u)
    exact iff_of_true (Or.inl u.not_ge) (h.trans u.le)
  have check (i n s : ℕ) (hi : pattern 3 i) (hs : s<size d) :
      benchmarkCheck fit (localTest fit test (suffixCode 3 d s)) i n=true ↔
      canonicalValue 3 i≤restartWidth b*(n : Ord)+min b (canonicalValue 3 (suffixCode 3 d s)) :=
    T.check B (local_spec _ (suffixCode_pattern hd hs)) hi n
  constructor
  · intro hAll
    obtain ⟨n,hn,s,hs,hEq,hF⟩ := T.location hd hdL
    have hV := min_eq_right hF
    have hdB : benchmarkCheck fit (localTest fit test (suffixCode 3 d s)) d n=true :=
      (check d n s hd hs).2 (by rw [hV,← hEq])
    have hcB := (hAll n hn s hs).resolve_left (fun he => Bool.false_ne_true (he.symm.trans hdB))
    have hp := (check c n s hc hs).1 hcB
    rwa [hV,← hEq] at hp
  · intro hC n hn s hs
    cases hh : benchmarkCheck fit (localTest fit test (suffixCode 3 d s)) d n with
    | false => exact Or.inl rfl
    | true => exact Or.inr ((check c n s hc hs).2 (hC.trans ((check d n s hd hs).1 hh)))

#print axioms computable_cycleCompare
#print axioms Cycle.read

end
end LogicUnity.CrossRepo.Lineages
