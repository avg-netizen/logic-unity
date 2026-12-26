import LogicUnity.CrossRepo.RoadCrossRootFoothillLimit
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Veblen

/-!
# How large a quantity must be that falls with every limit

A proof by limits goes from an endless run to another one, its limit, and needs a quantity that falls.

* `run`: every endless descent `t 0 > t 1 > …` in a linear order, well-founded or not, is itself the
  limit of an endless run of words over that order that begins with `t 0 t 0`. So one limit undoes one
  exponential `ω^·`, and what comes after it is arbitrary below the exponent.
* Suppose generally that a step leads from descents below `a` to arbitrary descents below `b` whenever
  `f b < a`, for a normal function `f` (one limit: `f = ω^·`; as many limits as one likes, one after
  the other, but uniformly: `f = ε`, and so on along the functions of Veblen). The least quantity that
  falls is `Q f`.
* `Q_deriv_le`: at the fixed point number `c` of `f` it is at most `ω·(1 + c)`.
* `Q_fixed`: at the fixed points of the derivative it is **as large as the ordinal itself**.
* `Q_gamma`: so at `Γ₀` no step from the functions of Veblen below `Γ₀` saves anything.
-/

namespace LogicUnity.FoothillFall
open Ordinal Order

section words
open LogicUnity.CrossRepo.RoadFootBack LogicUnity.FoothillLimit
variable {A : Type*} [LinearOrder A] {F : A → List A → Prop}

/-- `t 0 … t (i-1) t i t i`. -/
def wd (t : ℕ → A) (i : ℕ) : List A := (List.range (i + 1)).map t ++ [t i]

/-- **Every descent is the limit of a run**, if nothing need be copied but the new letter. -/
theorem run (h0 : ∀ b, F b []) {t : ℕ → A} (ht : ∀ i, t (i + 1) < t i) (i : ℕ) :
    Cp F (wd t (i + 1)) (wd t i) ∧ ∀ p ≤ i, (wd t i)[p]? = some (t p) := by
  constructor
  · have := Cp.cp ((List.range (i + 1)).map t) [] (t i) (t (i + 1)) 1 (ht i) (h0 _)
    simpa [wd, cp, List.range_succ] using this
  · intro p hp
    have : p < i + 1 := by omega
    rw [wd, List.getElem?_append_left (by simpa using this)]
    simp [this]
end words

variable {f : Ordinal.{0} → Ordinal.{0}}

/-- `μ` falls with every step: a step leads from below `a` to anything below `b`, if `f b < a`. -/
def Falls (f μ : Ordinal.{0} → Ordinal.{0}) : Prop := ∀ a b, f b < a → μ b < μ a

/-- The least quantity that falls with every step. -/
noncomputable def Q (f : Ordinal.{0} → Ordinal.{0}) (a : Ordinal.{0}) : Ordinal.{0} :=
  sInf {o | ∃ μ, Falls f μ ∧ μ a = o}

/-- Every quantity that falls is at least this one. -/
theorem Q_min {μ : Ordinal.{0} → Ordinal.{0}} (h : Falls f μ) (a) : Q f a ≤ μ a := csInf_le' ⟨μ, h, rfl⟩

variable (hf : StrictMono f)
include hf
theorem Q_lt {a b} (h : f b < a) : Q f b < Q f a := by
  obtain ⟨μ, h1, h2⟩ := csInf_mem (s := {o | ∃ μ, Falls f μ ∧ μ a = o})
    ⟨_, id, fun _ _ h => hf.le_apply.trans_lt h, rfl⟩
  exact (Q_min h1 b).trans_lt ((h1 a b h).trans_eq h2)
theorem Q_le {a o} (h : ∀ b, f b < a → Q f b < o) : Q f a ≤ o := by
  classical
  have : Falls f fun x => if x ≤ a then min (Q f x) o else Q f x := by
    intro x b hb
    have le : (if b ≤ a then min (Q f b) o else Q f b) ≤ Q f b := by split_ifs <;> simp
    refine le.trans_lt ?_
    by_cases c : x ≤ a
    · simp only [if_pos c]; exact lt_min (Q_lt hf hb) (h b (hb.trans_le c))
    · simp only [if_neg c]; exact Q_lt hf hb
  exact (Q_min this a).trans (by simp)
theorem Q_self (a) : Q f a ≤ a := Q_min (μ := id) (fun _ _ h => hf.le_apply.trans_lt h) a
theorem Q_mono {a b} (h : a ≤ b) : Q f a ≤ Q f b := Q_le hf fun _ hc => Q_lt hf (hc.trans_le h)

theorem Q_iter {b : Ordinal.{0}} : ∀ (n : ℕ) {a}, a ≤ f^[n] b → Q f a ≤ Q f b + n
  | 0, a, h => by simpa using Q_mono hf h
  | n + 1, a, h => Q_le hf fun c hc => by
    rw [Function.iterate_succ_apply'] at h
    have := Q_iter n (hf.lt_iff_lt.1 (hc.trans_le h)).le
    refine this.trans_lt ?_
    exact (add_lt_add_iff_left _).2 (by exact_mod_cast n.lt_succ_self)

/-- **Where something is saved.** -/
theorem Q_deriv_le (c : Ordinal.{0}) : Q f (deriv f c) ≤ ω * (1 + c) := by
  induction c using Ordinal.limitRecOn with
  | zero =>
    refine Q_le hf fun b hb => ?_
    rw [deriv_zero_right, lt_nfp_iff] at hb
    obtain ⟨n, hn⟩ := hb
    have := Q_iter hf n (hf.le_apply.trans hn.le)
    have q : Q f 0 = 0 := le_antisymm (Q_self hf 0) zero_le
    rw [q, zero_add] at this
    simpa using this.trans_lt (natCast_lt_omega0 n)
  | add_one c ih =>
    refine Q_le hf fun b hb => ?_
    rw [deriv_add_one, ← succ_eq_add_one, lt_nfp_iff] at hb
    obtain ⟨n, hn⟩ := hb
    have h1 := Q_iter hf n (hf.le_apply.trans hn.le)
    have h2 : Q f (succ (deriv f c)) ≤ Q f (deriv f c) + 1 := Q_le hf fun x hx =>
      (Q_mono hf (hf.le_apply.trans (lt_succ_iff.1 hx))).trans_lt (lt_add_one _)
    have h3 : ω * (1 + (c + 1)) = ω * (1 + c) + ω := by
      rw [← add_assoc, mul_add, mul_one]
    rw [h3]
    calc Q f b ≤ Q f (deriv f c) + 1 + n := h1.trans (by gcongr)
      _ ≤ ω * (1 + c) + 1 + n := by gcongr
      _ = ω * (1 + c) + ((1 + n : ℕ) : Ordinal.{0}) := by push_cast; rw [add_assoc]
      _ < _ := (add_lt_add_iff_left _).2 (natCast_lt_omega0 _)
  | limit c hc ih =>
    refine Q_le hf fun b hb => ?_
    obtain ⟨d, hd, h⟩ := ((isNormal_deriv f).lt_iff_exists_lt hc).1 hb
    exact ((Q_mono hf (hf.le_apply.trans h.le)).trans (ih d hd)).trans_lt
      ((mul_lt_mul_iff_right₀ omega0_pos).2 ((add_lt_add_iff_left _).2 hd))

omit hf in
/-- At the fixed point number `c` at least `c` is needed. -/
theorem le_Q (hn : IsNormal f) (c : Ordinal.{0}) : c ≤ Q f (deriv f c) := by
  induction c using WellFoundedLT.induction with
  | _ c ih =>
    refine le_of_forall_lt fun d hd => (ih d hd).trans_lt (Q_lt hn.strictMono ?_)
    rw [deriv_fp hn]; exact deriv_strictMono f hd

omit hf in
/-- **Where nothing is saved.** -/
theorem Q_fixed (hn : IsNormal f) {a} (h : deriv f a = a) : Q f a = a :=
  (Q_self hn.strictMono a).antisymm (by simpa [h] using le_Q hn a)

omit hf in
/-- Steps as strong as the function number `e` of Veblen. -/
theorem Q_veblen {e a : Ordinal.{0}} (h : veblen (e + 1) a = a) :
    Q (veblen e) a = a := Q_fixed (isNormal_veblen e) (by rw [← veblen_add_one]; exact h)
omit hf in
theorem Q_veblen_le (e c : Ordinal.{0}) :
    Q (veblen e) (veblen (e + 1) c) ≤ ω * (1 + c) := by
  rw [veblen_add_one]; exact Q_deriv_le (isNormal_veblen e).strictMono c

omit hf in
/-- At `Γ₀` none of these steps saves anything. -/
theorem Q_gamma {e : Ordinal.{0}} (he : e < Γ₀) : Q (veblen e) Γ₀ = Γ₀ :=
  Q_veblen (by
    have h : e + 1 < Γ₀ := by
      obtain ⟨n, hn⟩ := lt_gamma_zero.1 he
      rw [lt_gamma_zero]
      exact ⟨n + 1, by
        rw [Function.iterate_succ_apply']
        exact (add_one_le_of_lt hn).trans_lt ((left_le_veblen _ 0).lt_of_ne fun q =>
          absurd (gamma_zero_le_of_veblen_le q.ge) (not_le.2 (iterate_veblen_lt_gamma_zero n)))⟩
    nth_rewrite 1 [← veblen_gamma_zero 0]
    rw [veblen_veblen_of_lt h, veblen_gamma_zero])

end LogicUnity.FoothillFall

#print axioms LogicUnity.FoothillFall.run
#print axioms LogicUnity.FoothillFall.Q_deriv_le
#print axioms LogicUnity.FoothillFall.Q_gamma
