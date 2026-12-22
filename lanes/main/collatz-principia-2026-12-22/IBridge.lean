import Arithmetic
import Reversals
import Visibility
import LogicUnity.CrossRepo.CompilerUniformJump

/-! What the order-two compiler gives to the ternary return problem. -/
namespace TernaryReturn.I1

open LogicUnity.CrossRepo LogicUnity.CrossRepo.CompilerUniformJump
open Ordinal Proofs.N61
open EffectiveSelfIndexedEpsilon
open scoped Ordinal

abbrev O := Ordinal.{0}

/-- The only interface a proposed generator has to satisfy at a single nonempty word. -/
def checkAt (r : Word → Code) (w : Word) : Bool :=
  EffectiveSelfIndexedEpsilon.valid (r w) &&
    if w.isEmpty then decide (r w = .zero) else less (r (R w)) (r w)

def WellFormed (r : Word → Code) : Prop := (∀ w, (r w).Good) ∧ r [] = .zero

noncomputable def compiled (r : Word → Code) (w : Word) :=
  canonicalValue 2 (compileAll (r w))

theorem agree {r : Word → Code} (h : ∀ w, (r w).Good) (a b : Word) :
    compiled r a < compiled r b ↔ eval (r a) < eval (r b) := by
  unfold compiled
  rw [← compileAll_comparator_preserved (h a) (h b) (eval_below_top (h a))
    (eval_below_top (h b))]
  exact (semantic_lt_and_eq _ _ (h a) (h b)).1

theorem audit (r : Word → Code) :
    (∀ w, checkAt r w = true) ↔ WellFormed r ∧ Descends (compiled r) := by
  constructor
  · intro h
    have hg : ∀ w, (r w).Good := fun w =>
      (valid_iff _).mp (Bool.and_eq_true_iff.mp (h w)).1
    have hz := (Bool.and_eq_true_iff.mp (h [])).2
    refine ⟨⟨hg, by simpa using hz⟩, ?_⟩
    intro w hw
    apply (agree hg _ _).mpr
    apply (semantic_lt_and_eq _ _ (hg _) (hg _)).1.mp
    have hl := (Bool.and_eq_true_iff.mp (h w)).2
    cases w with
    | nil => contradiction
    | cons d u => exact hl
  · rintro ⟨⟨hg,hz⟩,hd⟩ w
    refine Bool.and_eq_true_iff.mpr ⟨(valid_iff _).mpr (hg w), ?_⟩
    cases w with
    | nil => simp [hz]
    | cons d u =>
      exact (semantic_lt_and_eq _ _ (hg _) (hg _)).1.mpr
        ((agree hg _ _).mp (hd (d :: u) (by simp)))

theorem termination {r : Word → Code} (h : ∀ w, checkAt r w = true) : Converges := by
  obtain ⟨⟨hg,_⟩,hd⟩ := (audit r).mp h
  intro w
  induction w using (InvImage.wf (fun v => eval (r v)) Ordinal.lt_wf).induction with
  | h w ih =>
    by_cases hw : w = []
    · exact ⟨0, hw⟩
    · exact (ih (R w) ((agree hg _ _).mp (hd w hw))).prepend

def numeral : ℕ → Code
  | 0 => .zero
  | n+1 => .node .zero (n+1) .zero

theorem finite (n : ℕ) : (numeral n).Good ∧ eval (numeral n) = (n : O) := by
  cases n <;> simp [numeral, Code.Good, Code.IsAtom, eval]

theorem complete (h : Converges) :
    ∃ r : Word → Code, (∀ w, checkAt r w = true) ∧ ∀ w, eval (r w) < ω := by
  let t (w : Word) := Nat.find (h w)
  have ht (w : Word) : R^[t w] w = [] := Nat.find_spec (h w)
  have step (w : Word) (hw : w ≠ []) : t (R w) < t w := by
    have e := ht w
    cases he : t w with
    | zero => rw [he] at e; exact (hw e).elim
    | succ n =>
      rw [he, Function.iterate_succ_apply] at e
      exact Nat.lt_succ_of_le (Nat.find_min' (h (R w)) e)
  let r (w : Word) := numeral (t w)
  have hg (w : Word) : (r w).Good := (finite _).1
  have he (w : Word) : eval (r w) = (t w : O) := (finite _).2
  refine ⟨r, (audit _).mpr ⟨⟨hg, ?_⟩, ?_⟩, ?_⟩
  · have hz : t [] ≤ 0 := Nat.find_min' (h []) (m := 0) rfl
    change numeral (t []) = .zero
    rw [Nat.eq_zero_of_le_zero hz]
    rfl
  · intro w hw
    rw [agree hg, he, he]
    exact_mod_cast step w hw
  · intro w
    rw [he]
    exact natCast_lt_omega0 _

theorem collatz_iff_compiled :
    (∀ n : ℕ, n > 0 → ∃ m : ℕ, ordinary^[m] n = 1) ↔
      ∃ r : Word → Code, WellFormed r ∧ Descends (compiled r) := by
  rw [collatz_iff]
  constructor
  · intro h
    obtain ⟨r,hr,_⟩ := complete h
    exact ⟨r, (audit r).mp hr⟩
  · rintro ⟨r,hr⟩
    exact termination ((audit r).mpr hr)

/-- Even ordinary noncommutative ordinal sums fail with an independent head summand.
    The ordinal context on either side may use the entire suffix. -/
theorem no_sandwich (r : Word → Code) (hg : ∀ w, (r w).Good)
    (v : Fin 3 → O) (L U : Word → O)
    (ht : ∀ d u, u.length = 3 → eval (r (d :: u)) = L u + v d + U u) :
    ¬ Descends (compiled r) := by
  intro hd
  apply no_mono_head (fun w => eval (r w)) v (fun u x => L u + x + U u) ht
  · intro u _ a b hab
    exact add_le_add_left (add_le_add_right hab _) _
  · exact fun w hw => (agree hg _ _).mp (hd w hw)

/-- Even an arbitrary ordinal generator accepted by the actual compiler must
    distinguish some inputs that agree at both visible ends and on all visible
    prefix registers. This is unconditional in the generator. -/
theorem compiled_visibility (r : Word → Code) (ok : ∀ w, checkAt r w = true) (h c : ℕ) :
    ∃ g : ℕ, 0 < g ∧ g ≤ (c+1)*(6*3^h)+c+2 ∧
    ∀ p : ℕ, 3^h ≤ p → p < 2*3^h → ∀ b : ℕ,
      ∃ w u : Word, Visibility.SameView h g b c p w u ∧ less (r u) (r w) = true := by
  obtain ⟨⟨good,_⟩,hd⟩ := (audit r).mp ok
  obtain ⟨g,lo,hi,H⟩ := Visibility.distinguish (f := compiled r) (M := 0)
    (fun w hw _ => hd w hw) h c
  refine ⟨g,lo,hi,?_⟩
  intro p hp hp' b
  obtain ⟨w,u,v,lt⟩ := H p hp hp' b (Nat.zero_le _)
  exact ⟨w,u,v,(semantic_lt_and_eq _ _ (good _) (good _)).1.mpr
    ((agree good _ _).mp lt)⟩

#print axioms compiled_visibility
#print axioms audit
#print axioms complete
#print axioms collatz_iff_compiled
#print axioms no_sandwich
end TernaryReturn.I1
