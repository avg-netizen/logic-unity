-- Origin: logic-lineages, module Proofs.N61.ScaleCoefficients; 58 of 81 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.AdditiveScalePlan

/-! # ScaleCoefficients

10 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61.AddScale:
`exists_coefficient`, `Proofs.N61.epsilon_mul_principal`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

namespace AddScale

noncomputable def optValue (a : Ord) (s : Option AddScale) : Ord :=
  (s.map (value a)).getD 0

def optAdd (s t : Option AddScale) : Option AddScale :=
  match s,t with
  | none,t => t
  | s,none => s
  | some s,some t => some (.sum s t)

theorem optAdd_value (a : Ord) (s t : Option AddScale) :
    optValue a (optAdd s t)=optValue a s+optValue a t := by
  cases s <;> cases t <;> simp [optAdd,optValue,value]

def monomial : ℕ → AddScale
  | 0 => .base
  | n+1 => .growth (monomial n)

theorem monomial_value (a : Ord) (n : ℕ) : (monomial n).value a=a*ω^(n : Ord) := by
  induction n with
  | zero => simp [monomial,value]
  | succ n ih =>
    rw [monomial,value,ih,Nat.cast_succ,opow_add,opow_one,mul_assoc]

def copies (s : AddScale) : ℕ → Option AddScale
  | 0 => none
  | n+1 => optAdd (copies s n) (some s)

theorem copies_value (a : Ord) (s : AddScale) (n : ℕ) :
    optValue a (copies s n)=s.value a*(n : Ord) := by
  induction n with
  | zero => simp [copies,optValue]
  | succ n ih =>
    rw [copies,optAdd_value,ih,Nat.cast_succ,mul_add,mul_one]
    rfl

theorem exists_opt_coefficient (n : ℕ) (b : Ord) (hb : b < ω^(n : Ord)) :
    ∃ s : Option AddScale, ∀ a : Ord, optValue a s=a*b := by
  induction n generalizing b with
  | zero =>
    have b0 : b=0 := Order.lt_one_iff.mp (by simpa using hb)
    exact ⟨none,fun a => by simp [b0,optValue]⟩
  | succ n ih =>
    let E : Ord := ω^(n : Ord)
    have hE : E≠0 := opow_ne_zero _ omega0_ne_zero
    have hB : b < E*ω := by simpa only [Nat.cast_succ,opow_add,opow_one] using hb
    have hQ : b/E < ω := (Ordinal.div_lt hE).mpr hB
    obtain ⟨k,hk⟩ := Ordinal.lt_omega0.mp hQ
    have hR : b%E < E := Ordinal.mod_lt _ hE
    obtain ⟨q,hq⟩ := ih _ hR
    refine ⟨optAdd (copies (monomial n) k) q,fun a => ?_⟩
    rw [optAdd_value,copies_value,monomial_value,hq,mul_assoc,← mul_add,← hk,Ordinal.div_add_mod]

theorem exists_coefficient {b : Ord} (h0 : 0 < b) (hB : b < ω^ω) :
    ∃ s : AddScale, ∀ a : Ord, s.value a=a*b := by
  obtain ⟨e,he,hE⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt isSuccLimit_omega0).mp hB
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp he
  obtain ⟨s,hs⟩ := exists_opt_coefficient n b hE
  cases s with
  | none =>
    have he : 0=b := by simpa [optValue] using hs 1
    exact False.elim (h0.ne' he.symm)
  | some s =>
    exact ⟨s,fun a => hs a⟩

end AddScale

theorem epsilon_mul_principal {b : Ord} (h : (ω : Ord)^b=b) : IsPrincipal (· * ·) b := by
  have he : (ω : Ord)^((ω : Ord)^b)=b := by rw [h,h]
  exact he ▸ isPrincipal_mul_omega0_opow_opow b

end Proofs.N61
