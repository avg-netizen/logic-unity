import LogicUnity.CrossRepo.ReflectionCertificatesClean

/-! A certificate over the ordinals bounds the rank: the rank of a certified clean
pattern is strictly below the top point of its certificate.

Every call moves to a pattern whose certificate has a strictly smaller top point
(`cert_step`).  Deletion and `M` keep the rank or add one, and a limit row takes the
supremum of its children; so the rank stays below the top point.  In particular a
certificate of a pattern of rank α needs a point above α: for Qi's p_BO this is above
its rank. -/

namespace LogicUnity.CrossRepo.ReflectionCertificates.CleanRows

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawCallOrder RawMacroLeaves
open RawTransientClosure RawAffineTransient
open LogicUnity.Lanes.AstraA8

variable {Ω : Type*} [LinearOrder Ω]

/-- One call from a certified valid clean pattern lands on a certified pattern with a
strictly smaller top point. -/
theorem cert_step (S : Sys Ω) {P Q : Pat} {θ : ℕ → Ω} (v : Valid P) (cl : Clean P)
    (c : Cert S P θ) {m : ℕ} (hm : rawStep P m = some Q) :
    ∃ θ', Cert S Q θ' ∧ θ' (Q.length + 1) < θ (P.length + 1) := by
  have size : 2 < P.length := by
    have := v.base_len
    by_contra! no
    exact step_zero (by simp [Raw.case, show P.length = 2 by omega]) hm
  cases e : Raw.case P with
  | zero => exact (step_zero e hm).elim
  | del =>
    rw [step_del e hm]
    exact ⟨θ, cert_dropLast c (by omega)⟩
  | successor =>
    rw [step_succ e hm]
    exact ⟨θ, cert_dropLast c (by omega)⟩
  | limit =>
    obtain ⟨Y, a, rfl, pa, le⟩ := limit_node v e
    rw [node_step v pa le] at hm
    cases hm
    have two : 2 ^ (m + 1) = (2 ^ (m + 1) - 1) + 1 := by
      have := Nat.one_le_two_pow (n := m + 1)
      omega
    obtain ⟨θ', c', inv⟩ := cert_copies S v pa le c (2 ^ (m + 1) - 1)
    rw [← two] at c'
    refine ⟨θ', c', ?_⟩
    have lenQ : (Y.take (a - 1) ++ copies a (Y.drop (a - 1)) (2 ^ (m + 1))).length + 1 =
        a + (Y.length + 1 - a) * (2 ^ (m + 1) - 1) + (Y.length + 1 - a) := by
      simp only [List.length_append, List.length_take, copies_len, List.length_drop]
      have e1 : min (a - 1) Y.length = a - 1 := by omega
      rw [e1]
      have e2 : Y.length - (a - 1) = Y.length + 1 - a := by omega
      rw [e2]
      conv_lhs => rw [two, Nat.mul_succ]
      omega
    rw [lenQ, inv _ le_rfl]
    exact c.mono _ _ (by simp; omega) (by simp)
  | M =>
    have run : M P = some Q :=
      (show m = 0 ∧ M P = some Q by simpa [rawStep, e] using hm).2
    rcases nil_or_last P with rfl | ⟨Z, r, rfl⟩
    · simp at size
    have vz : Valid Z := by simpa using v.dropLast size
    have pre : Clean Z := clean_pre cl (List.prefix_append Z [r])
    have t := rowAt_last v
    have a : 3 ≤ hd r := by
      rcases cl r (by simp) (by rw [t.own]; have := vz.base_len; omega) with
        ⟨i, j, rfl⟩ | ⟨q, i, j, pa, rfl⟩ | h
      · exact ((root_case vz.starts).1 e).elim
      · unfold Raw.case at e
        rw [kind_concat (by have := vz.base_len; omega)] at e
        simp at e
        split_ifs at e
      · exact h.1
    have co : copied (Z ++ [r]) ≠ none := by
      intro no
      unfold Raw.case at e
      rw [if_neg size.ne', if_pos no] at e
      contradiction
    have fit := fits_of_copy v a co
    have mr := m_run v pre a fit
    rw [mr] at run
    have cp : copied (Z ++ [r]) = some Q := by
      rw [copied_of_fits v a fit, ← Option.some.inj run]
    exact cert_copied S v cp (fun r' hr' => by
      rw [List.getLast?_concat] at hr'
      exact Option.some.inj hr' ▸ a) c


/-- **Rank bound.** Over the ordinals, the rank of a certified valid clean pattern is
strictly below the top point of the certificate. -/
theorem rank_lt_top (S : Sys Ordinal.{0}) {P : Pat} {α : Ordinal.{0}} (r : HasRankRaw P α) :
    ∀ θ : ℕ → Ordinal.{0}, Valid P → Clean P → Cert S P θ → α < θ (P.length + 1) := by
  induction r with
  | @zero p h =>
    intro θ v _ c
    have b := v.base_len
    exact lt_of_le_of_lt (bot_le (a := θ 0)) (c.mono 0 (p.length + 1) (by omega) le_rfl)
  | @del p a h r ih =>
    intro θ v cl c
    have st : rawStep p 0 = some p.dropLast := by simp [rawStep, h]
    obtain ⟨θ', c', lt⟩ := cert_step S v cl c st
    exact (ih θ' (raw_call_valid v st) (clean_step v cl ⟨0, st⟩) c').trans lt
  | @succ p a h r ih =>
    intro θ v cl c
    have st : rawStep p 0 = some p.dropLast := by simp [rawStep, h]
    obtain ⟨θ', c', lt⟩ := cert_step S v cl c st
    exact lt_of_le_of_lt (Order.add_one_le_of_lt
      (ih θ' (raw_call_valid v st) (clean_step v cl ⟨0, st⟩) c')) lt
  | @trans p q a h hm r ih =>
    intro θ v cl c
    have st : rawStep p 0 = some q := by simp [rawStep, h, hm]
    obtain ⟨θ', c', lt⟩ := cert_step S v cl c st
    exact (ih θ' (raw_call_valid v st) (clean_step v cl ⟨0, st⟩) c').trans lt
  | @lim p f q h child ranks ih =>
    intro θ v cl c
    have size : 2 < p.length := by
      have := v.base_len
      by_contra! no
      simp [Raw.case, show p.length = 2 by omega] at h
    -- every child is certified below the own point of the limit row
    have each : ∀ k, f k < θ p.length := by
      intro k
      have st : rawStep p k = some (q k) := by simpa [rawStep, h] using child k
      obtain ⟨Y, a, rfl, pa, le⟩ := limit_node v h
      have hm := st
      rw [node_step v pa le] at hm
      have eq := Option.some.inj hm
      have two : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by
        have := Nat.one_le_two_pow (n := k + 1)
        omega
      obtain ⟨θ', c', inv⟩ := cert_copies S v pa le c (2 ^ (k + 1) - 1)
      rw [← two, eq] at c'
      have bound := ih k θ' (raw_call_valid v st) (clean_step v cl ⟨k, st⟩) c'
      have lenQ : (q k).length + 1 =
          a + (Y.length + 1 - a) * (2 ^ (k + 1) - 1) + (Y.length + 1 - a) := by
        rw [← eq]
        simp only [List.length_append, List.length_take, copies_len, List.length_drop]
        have e1 : min (a - 1) Y.length = a - 1 := by omega
        rw [e1]
        have e2 : Y.length - (a - 1) = Y.length + 1 - a := by omega
        rw [e2]
        conv_lhs => rw [two, Nat.mul_succ]
        omega
      rw [lenQ, inv _ le_rfl] at bound
      have own : a + (Y.length + 1 - a) = (Y ++ [nodeRow a (Y.length + 1)]).length := by
        simp; omega
      rwa [own] at bound
    have top : θ p.length < θ (p.length + 1) := c.mono _ _ (lt_add_one _) le_rfl
    exact lt_of_le_of_lt (Ordinal.iSup_le (fun k => (each k).le)) top

end LogicUnity.CrossRepo.ReflectionCertificates.CleanRows

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.cert_step
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.rank_lt_top
