import LogicUnity.CrossRepo.RoadPatMatAddGen
import LogicUnity.CrossRepo.RoadPatMatCovFin

/-!
# The matrices (0…0)(1…1)…(k…k) lie above all patterns

Every pattern of order `N` with `k+1` points has at most the value of the matrix `chain N k` (`value_le_chain`), since in a
covering of this matrix all relations hold between all points. So half of the compensation conjecture follows if the
values of these matrices, as ordinals, are at most the length of the core with addition (`half_of_chains`).
-/

namespace LogicUnity.CrossRepo.PatMat

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push

variable {N n c : ℕ}

/-- **A pattern with `k+1` points has at most the value of `(0…0)(1…1)…(k…k)`.** -/
theorem value_le_chain (hc : pattern N c) {k : ℕ} (hk : size c = k + 1) : canonicalValue N c ≤ val (chain N k) := by
  obtain ⟨g, ⟨h1, h2⟩, h3⟩ := exists_cov (chain N k)
  have hl : (chain N k).length = k + 1 := by simp [chain]
  rw [hl] at h1 h2 h3
  have mo : StrictMono fun i : Fin (size c) => g i := fun i j h => h1 i j h (by have := j.2; omega)
  refine ((canonicalValue_spec hc).2 ⟨fun i => g i, ⟨mo, fun r hr i j h => ?_⟩, Add.top_isGreatest mo hc.1⟩).trans
    (h3 _ (by simp only; omega)).le
  have hi := i.2; have hj := j.2
  have hij : i.val ≤ j.val := by
    have key : ∀ r ≤ N, rel c r i j → i.val ≤ j.val := fun r => by
      induction r with
      | zero => intro _ h; simpa [rel] using h
      | succ r ih => intro hr h; exact ih (by omega) ((hc.2 r (by omega) i hi j hj j hj).2.1 h)
    exact key r hr h
  rcases Nat.eq_zero_or_pos r with rfl | r1
  · refine (hRw.1 _ _).2 ?_; exact mo.monotone (Fin.le_def.2 hij)
  rcases hij.eq_or_lt with e | e
  · rw [Fin.ext e]; exact row_reflexive hRw r1 trivial _
  · exact h2 r r1 hr i j (by omega) ((anc_chain_iff hr (by omega)).2 e)

namespace Add

/-- **Half of the compensation conjecture, if each `(0…0)(1…1)…(k…k)` has a value of at most the length of the core.** -/
theorem half_of_chains (H : ∀ k, val (chain (n + 1) k) ≤ canonicalCoreType n true) :
    canonicalAnswer (n + 1) ≤ canonicalCoreType n true := by
  have lt : ∀ x : canonicalRange (n + 1), (x : Ord) < canonicalCoreType n true := by
    rintro ⟨_, c, hc, rfl⟩
    have hs : size c = size c - 1 + 1 := by have := hc.1; omega
    refine (value_le_chain hc hs).trans_lt (lt_of_lt_of_le ?_ (H (size c - 1 + 1)))
    refine val_lt ((le_iff.1 (prefix_le (chain_prefix (n + 1) (Nat.le_succ (size c - 1))))).resolve_left fun e => ?_)
    have := congrArg List.length e
    simp [chain] at this
  rw [← Ordinal.type_toType (canonicalAnswer (n + 1)), ← Ordinal.type_toType (canonicalCoreType n true)]
  refine Ordinal.type_le_iff'.2 ⟨RelEmbedding.ofMonotone (fun x =>
    Ordinal.ToType.mk ⟨_, lt ((canonicalAnswer_iso (n + 1)).symm (Ordinal.ToType.mk.symm x))⟩) fun x y h => ?_⟩
  refine Ordinal.ToType.mk.strictMono (Subtype.mk_lt_mk.2 ?_)
  exact (canonicalAnswer_iso (n + 1)).symm.strictMono (Ordinal.ToType.mk.symm.strictMono h)

#print axioms half_of_chains

end Add

end LogicUnity.CrossRepo.PatMat
