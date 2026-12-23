import Mathlib.SetTheory.Ordinal.Arithmetic

namespace LogicUnity.CrossRepo.DotRecoverFullDigits
open Ordinal Order
universe u

noncomputable def encode (B : Ordinal.{u}) : List Ordinal.{u}→Ordinal.{u}
  | [] => 0
  | d::s => B^s.length*d+encode B s

def lex : List Ordinal.{u}→List Ordinal.{u}→Prop
  | a::s,b::t => a<b ∨ a=b ∧ lex s t
  | _,_ => False

theorem power_pos {B : Ordinal.{u}} (H : 0<B) (n : ℕ) : 0<B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact mul_pos ih H

theorem encode_bound {B : Ordinal.{u}} (H : 0<B) {l : List Ordinal.{u}}
    (L : ∀ a∈l,a<B) : encode B l<B^l.length := by
  induction l with
  | nil => simp [encode]
  | cons d l IH =>
    have T := IH (fun a M=>L a (List.mem_cons_of_mem _ M))
    have D := L d (by simp)
    calc
      encode B (d::l) = B^l.length*d+encode B l := rfl
      _ < B^l.length*d+B^l.length := (Ordinal.isNormal_add_right _).strictMono T
      _ = B^l.length*(d+1) := by rw [mul_add,mul_one]
      _ ≤ B^l.length*B := (Ordinal.isNormal_mul_right (power_pos H l.length)).monotone (Order.add_one_le_of_lt D)
      _ = B^(d::l).length := by rw [List.length_cons,pow_succ]

theorem encode_lt_of_head {B a b : Ordinal.{u}} {l r : List Ordinal.{u}}
    (H : 0<B) (L : l.length=r.length) (D : ∀ d∈l,d<B) (X : a<b) :
    encode B (a::l)<encode B (b::r) := by
  calc
    encode B (a::l) = B^l.length*a+encode B l := rfl
    _ < B^l.length*a+B^l.length := (Ordinal.isNormal_add_right _).strictMono (encode_bound H D)
    _ = B^l.length*(a+1) := by rw [mul_add,mul_one]
    _ ≤ B^l.length*b := (Ordinal.isNormal_mul_right (power_pos H l.length)).monotone (Order.add_one_le_of_lt X)
    _ ≤ encode B (b::r) := by rw [encode,L];exact le_self_add

/-- Ordinal radix coding gives exact lexicographic comparison for
equal-length finite lists of digits below a positive base. No
assumption of finite ordinals or any named Veblen band. -/
theorem encode_lex {B : Ordinal.{u}} (H : 0<B) {l r : List Ordinal.{u}}
    (N : l.length=r.length) (L : ∀ a∈l,a<B) (R : ∀ a∈r,a<B) :
    encode B l<encode B r ↔ lex l r := by
  induction l generalizing r with
  | nil =>
    have E : r=[] := List.length_eq_zero_iff.mp N.symm
    subst r;simp [encode,lex]
  | cons a l IH =>
    cases r with
    | nil => simp at N
    | cons b r =>
      have E : l.length=r.length := by simpa using N
      have L' : ∀ a∈l,a<B := fun a M=>L a (List.mem_cons_of_mem _ M)
      have R' : ∀ a∈r,a<B := fun a M=>R a (List.mem_cons_of_mem _ M)
      rcases lt_trichotomy a b with G|G|G
      · exact iff_of_true (encode_lt_of_head H E L' G) (Or.inl G)
      · subst b
        rw [encode,encode,E,(Ordinal.isNormal_add_right _).strictMono.lt_iff_lt]
        simpa [lex] using IH E L' R'
      · exact iff_of_false (encode_lt_of_head H E.symm R' G).not_gt
          (by simp [lex,G.not_gt,G.ne'])

theorem encode_inj {B : Ordinal.{u}} (H : 0<B) {l r : List Ordinal.{u}}
    (N : l.length=r.length) (L : ∀ a∈l,a<B) (R : ∀ a∈r,a<B) :
    encode B l=encode B r ↔ l=r := by
  constructor
  · intro E
    induction l generalizing r with
    | nil => exact (List.length_eq_zero_iff.mp N.symm).symm
    | cons a l IH =>
      cases r with
      | nil => simp at N
      | cons b r =>
        have K : l.length=r.length := by simpa using N
        have L' : ∀ a∈l,a<B := fun a M=>L a (List.mem_cons_of_mem _ M)
        have R' : ∀ a∈r,a<B := fun a M=>R a (List.mem_cons_of_mem _ M)
        have AB : a=b := by
          rcases lt_trichotomy a b with X|X|X
          · exact ((encode_lt_of_head H K L' X).ne E).elim
          · exact X
          · exact ((encode_lt_of_head H K.symm R' X).ne E.symm).elim
        subst b
        have T : encode B l=encode B r := by
          rw [encode,encode,K] at E
          exact (Ordinal.isNormal_add_right _).strictMono.injective E
        rw [IH K L' R' T]
  · rintro rfl;rfl

#print axioms encode_bound
#print axioms encode_lex
#print axioms encode_inj
end LogicUnity.CrossRepo.DotRecoverFullDigits
