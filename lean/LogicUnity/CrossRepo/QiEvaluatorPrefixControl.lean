import LogicUnity.CrossRepo.QiEvaluatorTotality
import LogicUnity.CrossRepo.RawLimitCofinal
import LogicUnity.CrossRepo.RawStablePrefixAccess

/-! Numeric prefix and input control for the *partial* evaluator.
There is no call-totality or ordinal rank hypothesis in this file. -/
namespace LogicUnity.CrossRepo.QiEvaluator

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder CheckedRawCallOrder
open RawStableFrontier RawStablePrefixAccess RawLimitCofinal
open RawPersistentPrefix RawStableCopy RawCompletionLocality

private theorem trace_le {g : ℕ → ℕ} {N : ℕ} (step : ∀ i < N, g i < g (i+1))
    {i j : ℕ} (ij : i ≤ j) (jN : j ≤ N) : g i ≤ g j := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    rw [e]
  | succ j ih =>
    by_cases h : i ≤ j
    · exact (ih h (by omega)).trans (step j (by omega)).le
    · have e : i = j + 1 := by omega
      rw [e]

private theorem trace_lt {g : ℕ → ℕ} {N : ℕ} (step : ∀ i < N, g i < g (i+1))
    {i j : ℕ} (ij : i < j) (jN : j ≤ N) : g i < g j :=
  (step i (ij.trans_le jN)).trans_le (trace_le step (Nat.succ_le_of_lt ij) jN)

theorem Computes.input_lt_output {p : Pat} {m v : ℕ} (h : Computes p m v) : m < v := by
  induction h with
  | @zero _ m _ hm =>
    have two : 1 < (2 : ℕ)^m := one_lt_pow₀ (by decide) hm.ne'
    simpa using Nat.mul_lt_mul_of_pos_left two hm
  | del _ _ ih => exact ih
  | lim _ _ _ ih => exact ih
  | trans _ _ _ ih => exact ih
  | @succ p m v tag g start step finish ih =>
    rw [← start, ← finish]
    exact trace_lt ih (by positivity) le_rfl

private theorem drop_of_proper_prefix {P Q : Pat} (pr : Q <+: P) (ne : Q ≠ P) :
    Q <+: P.dropLast := by
  have len : Q.length < P.length := lt_of_le_of_ne pr.length_le (fun h => ne (pr.eq_of_length h))
  have fit : Q.length ≤ P.length - 1 := by omega
  rw [List.dropLast_eq_take]
  simpa [List.take_of_length_le fit] using pr.take (P.length - 1)

private theorem build_shorter_trace {p : Pat} {g : ℕ → ℕ} {m N : ℕ}
    (hm : 0 < m) (start : m ≤ g 0)
    (step : ∀ i < N, ∀ x > 0, x ≤ g i → ∃ y, Computes p x y ∧ y ≤ g (i+1)) :
    ∃ f : ℕ → ℕ, f 0 = m ∧ (∀ i ≤ N, 0 < f i ∧ f i ≤ g i) ∧
      ∀ i < N, Computes p (f i) (f (i+1)) := by
  induction N with
  | zero => exact ⟨fun _ => m,rfl,fun i hi => by simpa [show i=0 by omega] using And.intro hm start,
      fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨f,h0,bd,move⟩ := ih (fun i hi => step i (hi.trans (Nat.lt_succ_self n)))
    obtain ⟨y,hy,ybd⟩ := step n (Nat.lt_succ_self n) _ (bd n le_rfl).1 (bd n le_rfl).2
    let f' (i : ℕ) := if i ≤ n then f i else y
    refine ⟨f',by simp [f',h0],?_,?_⟩
    · intro i hi
      by_cases old : i ≤ n
      · simpa [f',old] using bd i old
      · have eq : i = n+1 := by omega
        subst i
        simpa [f'] using And.intro hy.positive.2 ybd
    · intro i hi
      by_cases old : i < n
      · simpa [f',old.le,show i+1 ≤ n by omega] using move i old
      · have eq : i = n := by omega
        subst i
        simpa [f'] using hy

/-- A successful computation on a complete tape controls *all*
shorter prefixes and smaller positive inputs, even without rank.
Dropping the input strictly drops the output, also across a limit
where the smaller input selects a different literal child. -/
theorem Computes.prefix_input_down {P : Pat} {n v : ℕ} (big : Computes P n v)
    (valid : Valid P) (complete : Stable P)
    {Q : Pat} (pr : Q <+: P) (baseQ : 2 ≤ Q.length)
    {m : ℕ} (hm : 0 < m) (mn : m ≤ n) :
    ∃ w, Computes Q m w ∧ w ≤ v ∧ (m < n → w < v) := by
  induction big generalizing Q m with
  | @zero P n tag hn =>
    have length : P.length = 2 := by
      by_contra hn2
      unfold Raw.case at tag
      rw [if_neg hn2] at tag
      split at tag
      · contradiction
      · cases last : P.getLast? with
        | none => simp [kind,hn2,last] at tag
        | some row =>
          rcases row with ⟨s,l⟩
          simp only [kind, hn2, if_false, last] at tag
          split at tag
          · contradiction
          · split at tag <;> contradiction
    obtain rfl : Q = P := pr.eq_of_length (by have := pr.length_le; omega)
    have pows : 2^m ≤ 2^n := Nat.pow_le_pow_right (by decide) mn
    refine ⟨_,.zero tag hm,Nat.mul_le_mul mn pows,?_⟩
    intro mn'
    exact (Nat.mul_lt_mul_of_pos_right mn' (by positivity)).trans_le
      (Nat.mul_le_mul_left n pows)
  | @del P n v tag sub ih =>
    have step : rawStep P 0 = some P.dropLast := by simp [rawStep,tag]
    have v' := raw_call_valid valid step
    have s' := raw_stable valid complete ⟨0,step⟩
    by_cases eq : Q = P
    · subst Q
      obtain ⟨w,h,le,lt⟩ := ih v' s' List.prefix_rfl v'.base_len hm mn
      exact ⟨w,.del tag h,le,lt⟩
    · exact ih v' s' (drop_of_proper_prefix pr eq) baseQ hm mn
  | @succ P n v tag g start steps finish ih =>
    have step : rawStep P 0 = some P.dropLast := by simp [rawStep,tag]
    have v' := raw_call_valid valid step
    have s' := raw_stable valid complete ⟨0,step⟩
    have upper : ∀ i < 2^n, g i < g (i+1) := fun i hi => (steps i hi).input_lt_output
    have first : 0 < 2^n := by positivity
    by_cases eq : Q = P
    · subst Q
      have pows : 2^m ≤ 2^n := Nat.pow_le_pow_right (by decide) mn
      obtain ⟨f,h0,bd,move⟩ := build_shorter_trace (p := P.dropLast) (g := g) (N := 2^m) hm
        (by simpa [start] using mn) (fun i hi x hx le => by
          obtain ⟨y,hy,ybd,_⟩ := ih i (hi.trans_le pows) v' s' List.prefix_rfl v'.base_len hx le
          exact ⟨y,hy,ybd⟩)
      refine ⟨_,.succ tag f h0 move rfl,?_ ,?_⟩
      · rw [← finish]
        exact (bd _ le_rfl).2.trans (trace_le upper pows le_rfl)
      · intro small
        have lt : 2^m < 2^n := Nat.pow_lt_pow_right (by decide) small
        rw [← finish]
        exact (bd _ le_rfl).2.trans_lt (trace_lt upper lt le_rfl)
    · obtain ⟨w,hw,wle,wlt⟩ := ih 0 first v' s' (drop_of_proper_prefix pr eq) baseQ hm
        (by simpa [start] using mn)
      have last : g 1 ≤ v := finish ▸ trace_le upper (by omega : 1 ≤ 2^n) le_rfl
      exact ⟨w,hw,wle.trans last,fun small => (wlt (by simpa [start] using small)).trans_le last⟩
  | @lim P R n v tag openAt sub ih =>
    have hn := sub.positive.1
    have ne : n-1+1 = n := by omega
    have step : rawStep P (n-1) = some R := by simpa [rawStep,tag,ne] using openAt
    have v' := raw_call_valid valid step
    have s' := raw_stable valid complete ⟨_,step⟩
    by_cases eq : Q = P
    · subst Q
      obtain ⟨S,e,vs⟩ := required_valid_call valid (i := m-1) (Or.inl tag)
      have nested := children_nested valid tag (show m-1 ≤ n-1 by omega) e step
      obtain ⟨w,hw,wl,ws⟩ := ih v' s' nested vs.base_len hm mn
      have me : m-1+1 = m := by omega
      exact ⟨w,.lim tag (by simpa [rawStep,tag,me] using e) hw,wl,ws⟩
    · have pre := (drop_of_proper_prefix pr eq).trans (stable_step_prefix valid complete ⟨_,step⟩)
      exact ih v' s' pre baseQ hm mn
  | @trans P R n v tag move sub ih =>
    have step : rawStep P 0 = some R := by simp [rawStep,tag,move]
    have v' := raw_call_valid valid step
    have s' := raw_stable valid complete ⟨0,step⟩
    by_cases eq : Q = P
    · subst Q
      obtain ⟨w,hw,wl,ws⟩ := ih v' s' List.prefix_rfl v'.base_len hm mn
      exact ⟨w,.trans tag move hw,wl,ws⟩
    · have pre := (drop_of_proper_prefix pr eq).trans (stable_step_prefix valid complete ⟨0,step⟩)
      exact ih v' s' pre baseQ hm mn

theorem Computes.input_strictMono {P : Pat} {m n v w : ℕ}
    (first : Computes P m v) (second : Computes P n w)
    (valid : Valid P) (complete : Stable P) (small : m < n) : v < w := by
  obtain ⟨u,hu,_,lt⟩ := second.prefix_input_down valid complete List.prefix_rfl valid.base_len
    first.positive.1 small.le
  exact (first.functional hu).symm ▸ lt small

end LogicUnity.CrossRepo.QiEvaluator

#print axioms LogicUnity.CrossRepo.QiEvaluator.Computes.input_lt_output
#print axioms LogicUnity.CrossRepo.QiEvaluator.Computes.prefix_input_down
#print axioms LogicUnity.CrossRepo.QiEvaluator.Computes.input_strictMono
