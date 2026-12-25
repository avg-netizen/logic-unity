import LogicUnity.CrossRepo.RoadPatMatCopy

/-!
# The bad root in earlier copies

* `copy_first` (F4): for `k ≤ m₀` the first column of an earlier copy is an ancestor, for `k` rows, of each column of a
  later copy that is the first one or has `r` as an ancestor in `a`.
* `copy_first_iff`: so the columns of a later copy that have an ancestor in the earlier copy `t'` are exactly these.
* `anc_bad` (F1): `r` is an ancestor for one row of each column between `r` and `L`.
* `anc_bad_left` (F2): an ancestor `p < r` of a column between is one of `r` for one row, and for two rows if it is an
  ancestor for two rows or more.
-/

namespace LogicUnity.CrossRepo.PatMat

variable {a : ℕ → ℕ → ℕ} {r L m₀ : ℕ} {i j k p t t' : ℕ}

section
variable (hr : r < L) (hA : Anc a (m₀ + 1) r L)
include hr hA

/-- **(F4)** From the first column of a copy to a later copy. -/
theorem copy_first (hk : k ≤ m₀) (h : t' < t) (hj : j < L - r) (h' : j = 0 ∨ Anc a k r (r + j)) :
    Anc (Ex a r L m₀) k (ps r L t' 0) (ps r L t j) := by
  have c := (laws hr hA k).chain hr hA hk h
  rcases h' with rfl | h'
  · exact c
  · exact c.trans ((copy_within hr hA t (by omega) hj).2 (by rwa [Nat.add_zero]))

/-- Which columns of a later copy have the first column of an earlier copy as an ancestor. -/
theorem copy_first_iff (h : t' < t) (hj : j < L - r) :
    Anc (Ex a r L m₀) k (ps r L t' 0) (ps r L t j) ↔ k ≤ m₀ ∧ (j = 0 ∨ Anc a k r (r + j)) := by
  constructor
  · intro h'
    obtain ⟨h1, -, h2⟩ := copy_cross hr hA h (by omega) hj h'
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact copy_first hr hA h1 h hj h2

/-- **(F1)** -/
theorem anc_bad (hj : 0 < j) (hjL : r + j < L) : Anc a 1 r (r + j) := by
  have h1 : Anc a 1 r L := hA.mono (by omega)
  exact ⟨show r < r + j by omega, h1.min (by omega) (show r + j < L from hjL),
    fun x hx hrx _ => h1.min hrx (show x < L by omega)⟩

/-- **(F2)** -/
theorem anc_bad_left (hp : p < r) (hj : r + j < L) (hk : 1 ≤ k) (h : Anc a k p (r + j)) :
    Anc a (min k 2) p r := by
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · exact h.mono (min_le_left _ _)
  · have h0 := anc_bad hr hA j0 hj
    have h1 : Anc a 1 p r := (h.mono hk).lin h0 hp
    rcases Nat.lt_or_ge k 2 with c | c
    · rwa [show min k 2 = 1 by omega]
    · rw [min_eq_right c]
      exact (h.mono c).of_prev h0 hp
end

end LogicUnity.CrossRepo.PatMat
