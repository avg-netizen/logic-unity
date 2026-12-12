import LogicUnity.CrossRepo.SeedFree

/-! Dyadic labels, observable critical indices and the left-division
order. Distinct terms separate persistently on one dyadic progression. -/
namespace LogicUnity.CrossRepo.Seed.Literal
open OriginalProblems.FiniteSyntax Proofs.N32

def advanceWord (w : Word) : ℕ → Word
  | 0 => w
  | i+1 => .app (advanceWord w i) .x

theorem advance_level (w : Word) (i n : ℕ) :
    (evalWord (advanceWord w i)).atLevel n = row n (wordLabel w n + i) := by
  induction i with
  | zero => exact (row_label _).symm
  | succ i ih =>
    change app ((evalWord (advanceWord w i)).atLevel n) (gen n) = _
    rw [ih,next,Nat.add_assoc]

/-- One right extension, of length below the table size, can test
the label of a specified word using only its critical index. -/
theorem critical_test (w : Word) (n : ℕ) :
    ∃ i < 2^n, ∀ v : Word,
      (limitAction.crit (evalWord (advanceWord v i))).atLevel n = (IndexLimit.top.atLevel n) ↔
        wordLabel v n = wordLabel w n := by
  have wp : 0 < wordLabel w n := label_pos _
  have wl : wordLabel w n ≤ 2^n := label_le _
  let i := 2^n-wordLabel w n
  refine ⟨i,by unfold i; omega,fun v => ?_⟩
  change height ((evalWord (advanceWord v i)).atLevel n) = _ ↔ _
  rw [advance_level,Fin.ext_iff]
  change _ = n ↔ _
  have le := Nat.le_of_lt_succ (height (row n (wordLabel v n+i))).isLt
  rw [le_antisymm_iff,and_iff_right le,height_row _ _ le_rfl]
  have vp : 0 < wordLabel v n := label_pos _
  have vl : wordLabel v n ≤ 2^n := label_le _
  have target : wordLabel w n+i = 2^n := by unfold i; omega
  constructor
  · intro d
    have eq := (Nat.modEq_zero_iff_dvd.mpr d).trans
      (Nat.modEq_zero_iff_dvd.mpr (show 2^n ∣ wordLabel w n+i by rw [target])).symm
    have e := Nat.ModEq.add_right_cancel' i eq
    rcases le_total (wordLabel v n) (wordLabel w n) with l|l
    · by_contra ne
      have := Nat.le_of_dvd (by omega : 0 < wordLabel w n-wordLabel v n) ((Nat.modEq_iff_dvd' l).mp e)
      omega
    · by_contra ne
      have := Nat.le_of_dvd (by omega : 0 < wordLabel v n-wordLabel w n) ((Nat.modEq_iff_dvd' l).mp e.symm)
      omega
  · intro e
    rw [e,target]

theorem critical_complete (hu : Proofs.III25.SourceUnbounded) (a b : Word) :
    LD a b ↔ ∀ i, limitAction.crit (evalWord (advanceWord a i)) =
      limitAction.crit (evalWord (advanceWord b i)) := by
  constructor
  · intro h i
    have e : LD (advanceWord a i) (advanceWord b i) := by
      induction i with
      | zero => exact h
      | succ _ ih => exact .congr ih (.refl _)
    rw [eval_ld e]
  · intro all
    apply (dyadic_complete hu _ _).mp
    intro n
    obtain ⟨i,_,test⟩ := critical_test b n
    exact (test a).mp (by rw [all]; exact (test b).mpr rfl)

theorem below_iff_eventual (hu : Proofs.III25.SourceUnbounded) (a b : Word) :
    Below a b ↔ ∃ N, ∀ n ≥ N, wordLabel a n < wordLabel b n := by
  refine ⟨below_strict hu,?_⟩
  rintro ⟨N,h⟩
  rcases comparison a b with e|p|q
  · exact False.elim ((h N le_rfl).ne ((dyadic_complete hu _ _).mpr e N))
  · exact p
  · obtain ⟨M,g⟩ := below_strict hu q
    exact False.elim ((h (max N M) (le_max_left _ _)).not_ge (g _ (le_max_right _ _)).le)

/-- The larger tables here need not satisfy LD. The one pinned
dyadic projection suffices to separate the original terms. -/
theorem separate_progression (hu : Proofs.III25.SourceUnbounded) (a b : Proofs.III25.Word)
    (ne : ¬ LD (ofTableWord a) (ofTableWord b)) :
    ∃ e, ∀ N, 0 < N → 2^e ∣ N → a.table N ≠ b.table N := by
  obtain ⟨e,h⟩ := not_forall.mp (mt (dyadic_complete hu _ _).mp ne)
  rw [label_table,label_table] at h
  refine ⟨e,fun N pos d eq => h ?_⟩
  rw [← Proofs.III25.table_word_projection pos e d a,eq,Proofs.III25.table_word_projection pos e d b]

theorem late_plateaus (n : ℕ) :
    ∃ e ≥ n, Proofs.III25.dyadicPeriod (e+1) = Proofs.III25.dyadicPeriod e :=
  Proofs.III25.arbitrarily_late_dyadic_plateaus dj_supplier n

theorem ratio_search (K : ℕ) : ∃ e, Proofs.III25.ratioThreshold K e = true :=
  Proofs.III25.ratioThreshold_terminates dj_supplier K

end LogicUnity.CrossRepo.Seed.Literal
