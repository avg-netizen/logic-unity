import LogicUnity.CrossRepo.DotWilkenListPrefixFirst

namespace LogicUnity.CrossRepo.DotWilkenListPrefixBudget
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenFiniteDegreeGrid DotWilkenPolynomialGrid DotWilkenDegreeExhaustDigits
open DotWilkenShiftedDegreeRaw
open DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord
open DotWilkenCompositeCoefficientWord
noncomputable section
set_option maxHeartbeats 10000000

structure Place where
  degree : ℕ
  coeff : O
  tags : List Tag

def Place.term (v : Place) : Term := (v.degree,v.coeff)
def Place.bump (v : Place) : Place := ⟨v.degree,v.coeff+1,v.tags⟩
def terms (l : List Place) : List Term := l.map Place.term
def prefixValue (a p : O) (l : List Place) : O := polysum a p (terms l)

def lastDegree : List Place→ℕ
  | []=>0
  | [v]=>v.degree
  | _::v::l=>lastDegree (v::l)

def bumpLast : List Place→List Place
  | []=>[]
  | [v]=>[v.bump]
  | v::s::l=>v::bumpLast (s::l)

def DigitsOK (a : O) (N : ℕ) (l : List Place) : Prop :=
  l.Pairwise (fun v w=>w.degree < v.degree) ∧
  ∀ v∈l,0 < v.degree ∧ v.degree ≤ N ∧ 0 < v.coeff ∧ v.coeff < a

theorem prefix_cons (a p : O) (v : Place) (l : List Place) :
    prefixValue a p (v::l)=prefixValue a (shiftedExp a p v.degree v.coeff) l := rfl

theorem prefix_nil (a p : O) : prefixValue a p []=p := rfl

theorem prefix_shift (a p q : O) (l : List Place) :
    prefixValue a (p+q) l=p+prefixValue a q l := polysum_add a p q _

theorem prefix_le_value (a p : O) (l : List Place) : p ≤ prefixValue a p l := by
  have E : prefixValue a p l=p+prefixValue a 0 l := by simpa only [add_zero] using prefix_shift a p 0 l
  rw [E]
  exact le_self_add

theorem prefix_mono (a : O) (l : List Place) : Monotone (fun p=>prefixValue a p l) := by
  induction l with
  | nil => exact monotone_id
  | cons v l IH =>
    intro p q P
    change prefixValue a p (v::l) ≤ prefixValue a q (v::l)
    rw [prefix_cons,prefix_cons]
    exact IH (add_le_add_left P _)

theorem prefix_before_degree {a : O} (E : IsEps a) {d : ℕ} {l : List Place}
    (B : ∀ v∈l,v.degree < d ∧ v.coeff < a) : prefixValue a 0 l < degreeFactor a d := by
  induction l with
  | nil => exact degree_factor_pos a d
  | cons v l IH =>
    have K := B v List.mem_cons_self
    have T := IH (fun u U=>B u (List.mem_cons_of_mem _ U))
    have V : degreeFactor a v.degree*v.coeff < degreeFactor a d := by
      exact (((isNormal_mul_right (degree_factor_pos a v.degree)).strictMono K.2).trans_eq
        (degree_factor_succ E v.degree).symm).trans_le (degree_factor_mono E (Nat.succ_le_of_lt K.1))
    rw [prefix_cons,shiftedExp,zero_add,←add_zero (degreeFactor a v.degree*v.coeff),prefix_shift]
    exact (isPrincipal_add_omega0_opow _) V T

theorem digit_tail {a : O} {N : ℕ} {v : Place} {l : List Place} (H : DigitsOK a N (v::l)) : DigitsOK a N l :=
  ⟨(List.pairwise_cons.1 H.1).2,fun u U=>H.2 u (List.mem_cons_of_mem _ U)⟩

theorem bump_degrees {l : List Place} {d : ℕ}
    (H : ∀ v∈l,v.degree < d) : ∀ v∈bumpLast l,v.degree < d := by
  induction l with
  | nil => simp only [bumpLast,List.not_mem_nil]; exact fun _ t=>t.elim
  | cons v l IH =>
    cases l with
    | nil =>
      intro t T
      have K := H v (by simp)
      simp only [bumpLast,List.mem_singleton] at T
      rw [T]
      exact K
    | cons u l =>
      intro t T
      change t∈v::bumpLast (u::l) at T
      rcases List.mem_cons.1 T with rfl|T
      · exact H _ List.mem_cons_self
      · exact IH (fun v V=>H v (List.mem_cons_of_mem _ V)) t T

theorem bump_coeffs {a : O} (E : IsEps a) {l : List Place}
    (H : ∀ v∈l,v.coeff < a) : ∀ v∈bumpLast l,v.coeff < a := by
  induction l with
  | nil => simp only [bumpLast,List.not_mem_nil]; exact fun _ t=>t.elim
  | cons v l IH =>
    cases l with
    | nil =>
      intro t T
      simp only [bumpLast,List.mem_singleton] at T
      rw [T]
      exact (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt (H v (by simp))
    | cons u l =>
      intro t T
      change t∈v::bumpLast (u::l) at T
      rcases List.mem_cons.1 T with rfl|T
      · exact H _ List.mem_cons_self
      · exact IH (fun v V=>H v (List.mem_cons_of_mem _ V)) t T

theorem bump_value_mono (a p : O) (l : List Place) :
    prefixValue a p l ≤ prefixValue a p (bumpLast l) := by
  induction l generalizing p with
  | nil => exact le_rfl
  | cons v l IH =>
    cases l with
    | nil =>
      simp only [bumpLast,prefix_cons,prefix_nil,Place.bump,shiftedExp]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right (lt_add_one _).le _)
    | cons u l => exact IH _

theorem bump_value_lt_degree {a : O} (E : IsEps a) {N : ℕ} {l : List Place}
    (OK : DigitsOK a N l) : prefixValue a 0 (bumpLast l) < degreeFactor a (N+1) :=
  prefix_before_degree E (fun v V=>⟨bump_degrees (fun u U=>Nat.lt_succ_of_le (OK.2 u U).2.1) v V,
    bump_coeffs E (fun u U=>(OK.2 u U).2.2.2) v V⟩)

theorem bump_below_head_succ {a p : O} (E : IsEps a) {N : ℕ}
    {v : Place} {l : List Place} (OK : DigitsOK a N (v::l)) :
    prefixValue a p (bumpLast (v::l)) ≤ shiftedExp a p v.degree (v.coeff+1) := by
  cases l with
  | nil => exact le_rfl
  | cons u l =>
    have D := (List.pairwise_cons.1 OK.1).1
    have B := prefix_before_degree E (d:=v.degree) (l:=bumpLast (u::l)) (fun z Z=>⟨
      bump_degrees D z Z,bump_coeffs E (fun t T=>(OK.2 t (List.mem_cons_of_mem _ T)).2.2.2) z Z⟩)
    change prefixValue a (shiftedExp a p v.degree v.coeff) (bumpLast (u::l)) ≤ _
    have J : prefixValue a (shiftedExp a p v.degree v.coeff) (bumpLast (u::l))=
        shiftedExp a p v.degree v.coeff+prefixValue a 0 (bumpLast (u::l)) := by
      simpa only [add_zero] using prefix_shift a (shiftedExp a p v.degree v.coeff) 0 (bumpLast (u::l))
    rw [J,shiftedExp,shiftedExp,mul_add_one,add_assoc]
    exact ((add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 B)).le

#print axioms prefix_before_degree
#print axioms bump_below_head_succ
end
end LogicUnity.CrossRepo.DotWilkenListPrefixBudget
