import LogicUnity.CrossRepo.SubtleIneffable
import LogicUnity.CrossRepo.ReflectionCompletion

/-! Raw calls without a genuine completion terminate on every valid pattern.

`PlainStep` is the raw call relation with one kind of call removed: an `M` call whose
completion inserts something, so that `M P` differs from the plain copy of `P`.
No restriction is placed on the rows: base movers, roots, suitable rows and limit rows
are all allowed.  With `n`-ineffable cardinals for every `n` the relation is
well-founded on valid patterns (`plain_acc`), hence an infinite raw call path
performs genuine completions infinitely often (`completions_unbounded`).  Rank
existence therefore rests on completion alone. -/

namespace LogicUnity.CrossRepo.SubtleReflection

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawCallOrder RawMacroLeaves
open RawTransientClosure RawAffineTransient LogicUnity.Lanes.AstraA8
open ReflectionCertificates

universe u

/-- A raw call that is not a genuine completion. -/
def PlainStep (Q P : Pat) : Prop :=
  StepR rawStep Q P ∧ (Raw.case P = .M → copied P = some Q)

/-- A plain call lowers the top of a certificate, for an arbitrary valid pattern. -/
theorem cert_plain {Ω : Type*} [LinearOrder Ω] (S : Sys Ω) {P Q : Pat} {θ : ℕ → Ω}
    (v : Valid P) (c : Cert S P θ) (go : PlainStep Q P) :
    ∃ θ', Cert S Q θ' ∧ θ' (Q.length + 1) < θ (P.length + 1) := by
  obtain ⟨⟨m, hm⟩, plain⟩ := go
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
  | M => exact cert_copied S v (plain e) c

theorem plain_acc_of_cert {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] (S : Sys Ω)
    {P : Pat} {θ : ℕ → Ω} (v : Valid P) (c : Cert S P θ) : Acc PlainStep P := by
  suffices H : ∀ cap : Ω, ∀ P θ, θ (P.length + 1) = cap → Valid P → Cert S P θ →
      Acc PlainStep P from H _ P θ rfl v c
  intro cap
  induction cap using WellFoundedLT.induction with
  | ind cap ih =>
    intro P θ top v c
    refine .intro P ?_
    intro Q go
    obtain ⟨θ', c', lt⟩ := cert_plain S v c go
    obtain ⟨⟨_, hm⟩, _⟩ := go
    exact ih _ (top ▸ lt) Q θ' rfl (raw_call_valid v hm) c'

/-- A single `(L+2)`-ineffable cardinal handles a pattern of length `L`, together with
all later plain calls, whose patterns have unbounded length. -/
theorem plain_acc_at {P : Pat} (v : Valid P) {κ : Cardinal.{u}}
    (h : Ineffable κ (P.length + 2)) : Acc PlainStep P := by
  obtain ⟨X, c⟩ := full_cert_at v h
  exact plain_acc_of_cert _ v c

/-- **Plain calls terminate on every valid pattern.** -/
theorem plain_acc (large : ∀ n : ℕ, ∃ κ : Cardinal.{u}, Ineffable κ n) {P : Pat}
    (v : Valid P) : Acc PlainStep P := by
  obtain ⟨κ, h⟩ := large (P.length + 2)
  exact plain_acc_at v h

/-- **Every infinite raw call path performs genuine completions infinitely often.** -/
theorem completions_unbounded (large : ∀ n : ℕ, ∃ κ : Cardinal.{u}, Ineffable κ n)
    (p : ℕ → Pat) (v : Valid (p 0)) (path : ∀ n, StepR rawStep (p (n + 1)) (p n)) (n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ Raw.case (p n) = .M ∧ M (p n) = some (p (n + 1)) ∧
      copied (p n) ≠ some (p (n + 1)) := by
  have valid (n : ℕ) : Valid (p n) := by
    induction n with
    | zero => exact v
    | succ n ih =>
      obtain ⟨m, hm⟩ := path n
      exact raw_call_valid ih hm
  by_contra! no
  have all (n : ℕ) : PlainStep (p (n₀ + (n + 1))) (p (n₀ + n)) := by
    refine ⟨path (n₀ + n), fun e => ?_⟩
    obtain ⟨m, hm⟩ := path (n₀ + n)
    have run : M (p (n₀ + n)) = some (p (n₀ + n + 1)) :=
      (show m = 0 ∧ M (p (n₀ + n)) = some (p (n₀ + n + 1)) by simpa [rawStep, e] using hm).2
    exact no _ (by omega) e run
  have acc := plain_acc large (valid n₀)
  have bad : ∀ P, Acc PlainStep P → ∀ n, p (n₀ + n) ≠ P := by
    intro P a
    induction a with
    | intro P _ ih =>
      rintro n rfl
      exact ih _ (all n) (n + 1) rfl
  exact bad _ acc 0 rfl

end LogicUnity.CrossRepo.SubtleReflection

#print axioms LogicUnity.CrossRepo.SubtleReflection.cert_plain
#print axioms LogicUnity.CrossRepo.SubtleReflection.plain_acc_at
#print axioms LogicUnity.CrossRepo.SubtleReflection.plain_acc
#print axioms LogicUnity.CrossRepo.SubtleReflection.completions_unbounded
