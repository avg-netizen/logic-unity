import LogicUnity.CrossRepo.SeedTotal
import Proofs.N32.Compare

/-! Supply the III25 freeness implication internally. Totality at the
generator propagates through applications. Thus every term has a live
critical point at all sufficiently high levels. Left subterms then
separate by strict growth of the literal table. -/
namespace LogicUnity.CrossRepo.Seed.Literal
open OriginalProblems.FiniteSyntax Proofs.N32

def evalWord : Word → RowLimit
  | .x => RowLimit.ofNat 1
  | .app a b => limitAction.app (evalWord a) (evalWord b)

def wordLabel (w : Word) (n : ℕ) := label ((evalWord w).atLevel n)

theorem eval_ld {a b : Word} (e : LD a b) : evalWord a = evalWord b := by
  induction e with
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | congr _ _ h k => rw [evalWord,evalWord,h,k]
  | law a b c => exact limitAction.ld (evalWord a) (evalWord b) (evalWord c)

theorem eval_total (hu : Proofs.III25.SourceUnbounded) (w : Word) : Total (evalWord w) := by
  induction w with
  | x => exact generator_total_iff.mpr hu
  | app _ _ h k => exact h.app k

theorem eval_live (hu : Proofs.III25.SourceUnbounded) (w : Word) :
    limitAction.crit (evalWord w) ≠ IndexLimit.top := by
  induction w with
  | x =>
    intro top
    have e := (IndexLimit.eq_top_iff _).mp top 1
    exact (by decide +kernel : (height (row 1 1)).val ≠ 1) e
  | app a b _ hb =>
    rw [evalWord,limitAction.descent]
    exact eval_total hu a _ hb

theorem eventually_live (hu : Proofs.III25.SourceUnbounded) (w : Word) :
    ∃ N, ∀ n ≥ N, wordLabel w n < 2^n := by
  obtain ⟨i,e⟩ := (IndexLimit.classify _).resolve_right (eval_live hu w)
  refine ⟨i+1,fun n hn => ?_⟩
  have live : (height ((evalWord w).atLevel n)).val = min n i :=
    congrArg (fun y : IndexLimit => (y.atLevel n).val) e
  have ne : ((evalWord w).atLevel n).val ≠ 0 := by
    intro zero
    have h := (height_iff_dvd ((evalWord w).atLevel n) le_rfl).mpr (zero ▸ dvd_zero _)
    omega
  unfold wordLabel label
  rw [if_neg ne]
  exact Fin.isLt _

theorem label_op (a b : Word) (n : ℕ) :
    wordLabel (.app a b) n = Proofs.III25.value (2^n) (wordLabel a n) (wordLabel b n) :=
  label_app ((evalWord a).atLevel n) ((evalWord b).atLevel n)

theorem lsub_strict (hu : Proofs.III25.SourceUnbounded) {a b : Word} (h : LSub a b) :
    ∃ N, ∀ n ≥ N, wordLabel a n < wordLabel b n := by
  have step (s t : Word) : ∃ N, ∀ n ≥ N, wordLabel s n < wordLabel (.app s t) n := by
    obtain ⟨N,hN⟩ := eventually_live hu s
    refine ⟨N,fun n hn => ?_⟩
    rw [label_op]
    exact (Proofs.III25.value_range (label_pos _) (label_le _) (label_pos _) (label_le _)).2.2
      (hN n hn)
  induction h with
  | base c => exact step a c
  | @step v c _ ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := step v c
    exact ⟨max N M,fun n hn => (hN n (by omega)).trans (hM n (by omega))⟩

theorem below_strict (hu : Proofs.III25.SourceUnbounded) {a b : Word} (h : Below a b) :
    ∃ N, ∀ n ≥ N, wordLabel a n < wordLabel b n := by
  obtain ⟨c,d,hc,hd,p⟩ := h
  unfold wordLabel
  rw [eval_ld hc,eval_ld hd]
  exact lsub_strict hu p

/-- Comparison from Lineages N32 makes the finite separation test
complete for LD equality under the single period hypothesis. -/
theorem dyadic_complete (hu : Proofs.III25.SourceUnbounded) (a b : Word) :
    (∀ n, wordLabel a n = wordLabel b n) ↔ LD a b := by
  constructor
  · intro eq
    rcases comparison a b with h|h|h
    · exact h
    · obtain ⟨n,e⟩ := below_strict hu h
      exact False.elim ((e n le_rfl).ne (eq n))
    · obtain ⟨n,e⟩ := below_strict hu h
      exact False.elim ((e n le_rfl).ne (eq n).symm)
  · intro e n
    unfold wordLabel
    rw [eval_ld e]

def ofTableWord : Proofs.III25.Word → Word
  | .gen => .x
  | .op a b => .app (ofTableWord a) (ofTableWord b)

theorem label_table (w : Proofs.III25.Word) (n : ℕ) :
    wordLabel (ofTableWord w) n = w.table (2^n) := by
  induction w with
  | gen => exact label_row (by decide : 0<1) (Nat.two_pow_pos n)
  | op a b ih jh => rw [ofTableWord,label_op,ih,jh]; rfl

def rightLength : Word → ℕ
  | .x => 1
  | .app _ b => rightLength b + 1

theorem rightLength_ld {a b : Word} (h : LD a b) : rightLength a = rightLength b := by
  induction h with
  | refl => rfl
  | symm _ e => exact e.symm
  | trans _ _ e f => exact e.trans f
  | congr _ _ _ e => exact congrArg Nat.succ e
  | law => rfl

theorem rightLength_table (a : Proofs.III25.Word) :
    rightLength (ofTableWord a) = a.lift Proofs.III25.rightAdvance := by
  induction a with
  | gen => rfl
  | op _ _ _ ih => exact congrArg Nat.succ ih

theorem dj_supplier : Proofs.III25.DJFreenessSupplier := by
  intro hu a b e
  rw [←rightLength_table,←rightLength_table]
  apply rightLength_ld
  apply (dyadic_complete hu _ _).mp
  intro n
  rw [label_table,label_table,e]

/-- Conversely a uniformly absorbing generator column produces
an explicit collision with the generator at all levels. -/
theorem dyadic_complete_iff :
    (∀ a b : Word, (∀ n, wordLabel a n = wordLabel b n) ↔ LD a b) ↔
    Proofs.III25.SourceUnbounded := by
  refine ⟨?_,fun h => dyadic_complete h⟩
  intro all k hk
  by_contra! collapse
  let c := ofTableWord (Proofs.III25.Word.leftComb (k-1))
  have bad : LD (.app (.app .x c) .x) .x := by
    apply (all _ _).mp
    intro n
    have one : wordLabel .x n = 1 := label_row (by decide : 0<1) (Nat.two_pow_pos n)
    have kc : wordLabel c n = Proofs.III25.PositiveResidue (2^n) k := by
      unfold c
      rw [label_table,Proofs.III25.leftComb_table (Nat.two_pow_pos n),Nat.sub_add_cancel hk]
    rw [label_op,label_op,one,kc,collapse]
    exact (Proofs.III25.value_source _).top (by decide) (Nat.two_pow_pos n)
  exact (by decide : 2 ≠ 1) (rightLength_ld bad)

end LogicUnity.CrossRepo.Seed.Literal
