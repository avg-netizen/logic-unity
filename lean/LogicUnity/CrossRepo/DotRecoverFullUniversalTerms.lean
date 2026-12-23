import LogicUnity.CrossRepo.DotRecoverFullDigits
namespace LogicUnity.CrossRepo.DotRecoverFullUniversalTerms
open Ordinal Order Function DotRecoverFullDigits
universe u v

/-- A sequence of large ordinal cuts, closed under the finite
arithmetic used in literal radix expressions. These are the only
properties of the cuts needed by this model. -/
structure Cuts where
  B : ℕ→Ordinal.{u}
  mono : StrictMono B
  large : ∀ t,ω<B t
  plus : ∀ t {a b},a<B t→b<B t→a+b<B t
  times : ∀ t {a b},a<B t→b<B t→a*b<B t

/-- Height-indexed finite radix trees: leaves are literal natural
numbers. An internal node has a critical-name index as base and
an ordered finite list of lower-base children. -/
def Term : ℕ→Type
  | 0 => ℕ
  | h+1 => ℕ ⊕ (ℕ×List (Term h))

def Below : (h : ℕ)→ℕ→Term h→Prop
  | 0,_,_ => True
  | _+1,t,.inl _ => True
  | _+1,t,.inr (s,_) => s<t

def Valid : (h : ℕ)→Term h→Prop
  | 0,_ => True
  | _+1,.inl _ => True
  | h+1,.inr (t,l) => ∀ a∈l,Valid h a ∧ Below h t a

noncomputable def value (C : Cuts.{u}) : (h : ℕ)→Term h→Ordinal.{u}
  | 0,n => (show ℕ from n)
  | _+1,.inl n => n
  | h+1,.inr (t,l) => (C.B t)^(l.length+1)+encode (C.B t) (l.map (value C h))

theorem base_pos (C : Cuts.{u}) (t : ℕ) : 0<C.B t := omega0_pos.trans (C.large t)
theorem base_one (C : Cuts.{u}) (t : ℕ) : 1<C.B t := one_lt_omega0.trans (C.large t)

theorem pow_mono_exp {B : Ordinal.{u}} (H : 1≤B) : Monotone (fun n : ℕ=>B^n) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [pow_succ]
  have L := mul_le_mul_left' H (B^n)
  simpa using L

theorem pow_floor (C : Cuts.{u}) (t k : ℕ) : C.B t≤(C.B t)^(k+1) := by
  have H := pow_mono_exp (base_one C t).le (show 1≤k+1 by omega)
  simpa using H

theorem pow_roof (C : Cuts.{u}) (t k : ℕ) : (C.B t)^k<C.B (t+1) := by
  induction k with
  | zero => simpa using base_one C (t+1)
  | succ k IH => rw [pow_succ];exact C.times _ IH (C.mono (Nat.lt_succ_self _))

theorem node_floor (C : Cuts.{u}) (h t : ℕ) (l : List (Term h)) :
    C.B t≤value C (h+1) (.inr (t,l)) := (pow_floor C t l.length).trans le_self_add

theorem value_bound (C : Cuts.{u}) (h : ℕ) :
    ∀ a : Term h,Valid h a→∀ t,Below h t a→value C h a<C.B t := by
  induction h with
  | zero =>
    intro n _ t _
    change ((show ℕ from n):Ordinal.{u})<C.B t
    exact (natCast_lt_omega0 n).trans (C.large t)
  | succ h IH =>
    rintro (n|⟨s,l⟩) V t H
    · exact (natCast_lt_omega0 n).trans (C.large t)
    · change s<t at H
      have D : ∀ d∈l.map (value C h),d<C.B s := by
        intro d M
        obtain ⟨a,A,rfl⟩:=List.mem_map.mp M
        exact IH a (V a A).1 s (V a A).2
      have E := encode_bound (base_pos C s) D
      simp only [List.length_map] at E
      have B := C.plus (s+1) (pow_roof C s (l.length+1)) (E.trans (pow_roof C s l.length))
      exact B.trans_le (C.mono.monotone (show s+1≤t by omega))

theorem node_roof (C : Cuts.{u}) {h s : ℕ} {l : List (Term h)}
    (H : Valid (h+1) (.inr (s,l))) :
    value C (h+1) (.inr (s,l))<C.B (s+1) :=
  value_bound C _ _ H _ (Nat.lt_succ_self _)

/-- The length header separates radix words of different length,
even when leading digits are zero. -/
theorem node_short (C : Cuts.{u}) {h s : ℕ} {l r : List (Term h)}
    (V : Valid (h+1) (.inr (s,l))) (L : l.length<r.length) :
    value C (h+1) (.inr (s,l))<value C (h+1) (.inr (s,r)) := by
  have D : ∀ d∈l.map (value C h),d<C.B s := by
    intro d M
    obtain ⟨a,A,rfl⟩:=List.mem_map.mp M
    exact value_bound C h a (V a A).1 s (V a A).2
  have E := encode_bound (base_pos C s) D
  simp only [List.length_map] at E
  have P : (C.B s)^l.length≤(C.B s)^(l.length+1) :=
    pow_mono_exp (base_one C s).le (Nat.le_succ _)
  change (C.B s)^(l.length+1)+encode (C.B s) (l.map (value C h)) <
    (C.B s)^(r.length+1)+encode (C.B s) (r.map (value C h))
  calc
    _ < (C.B s)^(l.length+1)+(C.B s)^(l.length+1) :=
      (Ordinal.isNormal_add_right _).strictMono (E.trans_le P)
    _ = (C.B s)^(l.length+1)*2 := by rw [←one_add_one_eq_two,mul_add,mul_one]
    _ ≤ (C.B s)^(l.length+1)*C.B s := by
      exact (Ordinal.isNormal_mul_right (power_pos (base_pos C s) _)).monotone
        (by simpa only [one_add_one_eq_two] using Order.add_one_le_of_lt (base_one C s))
    _ = (C.B s)^(l.length+2) := (pow_succ _ (l.length+1)).symm
    _ ≤ (C.B s)^(r.length+1) := pow_mono_exp (base_one C s).le (by omega)
    _ ≤ _ := le_self_add

theorem node_equal_len (C : Cuts.{u}) {h s : ℕ} {l r : List (Term h)}
    (VL : Valid (h+1) (.inr (s,l))) (VR : Valid (h+1) (.inr (s,r)))
    (L : l.length=r.length) :
    value C (h+1) (.inr (s,l))<value C (h+1) (.inr (s,r)) ↔
      lex (l.map (value C h)) (r.map (value C h)) := by
  change (C.B s)^(l.length+1)+encode (C.B s) (l.map (value C h)) <
    (C.B s)^(r.length+1)+encode (C.B s) (r.map (value C h)) ↔ _
  rw [L,(Ordinal.isNormal_add_right _).strictMono.lt_iff_lt]
  apply encode_lex (base_pos C s) (by simpa using L)
  · intro d M
    obtain ⟨a,A,rfl⟩:=List.mem_map.mp M
    exact value_bound C h a (VL a A).1 s (VL a A).2
  · intro d M
    obtain ⟨a,A,rfl⟩:=List.mem_map.mp M
    exact value_bound C h a (VR a A).1 s (VR a A).2

theorem lex_transfer {α : Type*} {f : α→Ordinal.{u}} {g : α→Ordinal.{v}}
    {P : α→Prop} {l r : List α}
    (L : ∀ a∈l,P a) (R : ∀ a∈r,P a)
    (H : ∀ a b,P a→P b→(f a<f b↔g a<g b)) :
    lex (l.map f) (r.map f) ↔ lex (l.map g) (r.map g) := by
  induction l generalizing r with
  | nil => cases r <;> rfl
  | cons a l IH =>
    cases r with
    | nil => rfl
    | cons b r =>
      have A := L a (by simp)
      have B := R b (by simp)
      have Eq : f a=f b↔g a=g b := by
        constructor
        · intro E
          apply le_antisymm
          · exact le_of_not_gt (fun L=>(lt_irrefl _) (E▸(H b a B A).mpr L))
          · exact le_of_not_gt (fun L=>(lt_irrefl _) (E▸(H a b A B).mpr L))
        · intro E
          apply le_antisymm
          · exact le_of_not_gt (fun L=>(lt_irrefl _) (E▸(H b a B A).mp L))
          · exact le_of_not_gt (fun L=>(lt_irrefl _) (E▸(H a b A B).mp L))
      simp only [List.map_cons,lex,H a b A B,Eq]
      rw [IH (fun x M=>L x (List.mem_cons_of_mem _ M)) (fun x M=>R x (List.mem_cons_of_mem _ M))]

/-- Universal comparison of all valid finite radix trees under
any two admissible sequences of ordinal cuts. -/
theorem compare_values (C : Cuts.{u}) (D : Cuts.{v}) (h : ℕ) :
    ∀ a b : Term h,Valid h a→Valid h b→
      (value C h a<value C h b↔value D h a<value D h b) := by
  induction h with
  | zero =>
    intro a b _ _
    change ℕ at a b
    change (a:Ordinal.{u})<(b:Ordinal.{u}) ↔ (a:Ordinal.{v})<(b:Ordinal.{v})
    exact_mod_cast Iff.rfl
  | succ h IH =>
    rintro (a|⟨s,l⟩) (b|⟨t,r⟩) A B
    · change (a:Ordinal.{u})<(b:Ordinal.{u}) ↔ (a:Ordinal.{v})<(b:Ordinal.{v})
      exact_mod_cast Iff.rfl
    · have X : value C (h+1) (.inl a)<value C (h+1) (.inr (t,r)) :=
        ((natCast_lt_omega0 a).trans (C.large t)).trans_le (node_floor C h t r)
      have Y : value D (h+1) (.inl a)<value D (h+1) (.inr (t,r)) :=
        ((natCast_lt_omega0 a).trans (D.large t)).trans_le (node_floor D h t r)
      exact iff_of_true X Y
    · have X : value C (h+1) (.inl b)<value C (h+1) (.inr (s,l)) :=
        ((natCast_lt_omega0 b).trans (C.large s)).trans_le (node_floor C h s l)
      have Y : value D (h+1) (.inl b)<value D (h+1) (.inr (s,l)) :=
        ((natCast_lt_omega0 b).trans (D.large s)).trans_le (node_floor D h s l)
      exact iff_of_false X.not_gt Y.not_gt
    · rcases lt_trichotomy s t with L|E|G
      · have X := (node_roof C A).trans_le ((C.mono.monotone (show s+1≤t by omega)).trans (node_floor C h t r))
        have Y := (node_roof D A).trans_le ((D.mono.monotone (show s+1≤t by omega)).trans (node_floor D h t r))
        exact iff_of_true X Y
      · subst t
        rcases lt_trichotomy l.length r.length with L|E|G
        · exact iff_of_true (node_short C A L) (node_short D A L)
        · rw [node_equal_len C A B E,node_equal_len D A B E]
          exact lex_transfer (fun a M=>(A a M).1) (fun b M=>(B b M).1) IH
        · exact iff_of_false (node_short C B G).not_gt (node_short D B G).not_gt
      · have X := (node_roof C B).trans_le ((C.mono.monotone (show t+1≤s by omega)).trans (node_floor C h s l))
        have Y := (node_roof D B).trans_le ((D.mono.monotone (show t+1≤s by omega)).trans (node_floor D h s l))
        exact iff_of_false X.not_gt Y.not_gt

#print axioms value_bound
#print axioms node_short
#print axioms compare_values
end LogicUnity.CrossRepo.DotRecoverFullUniversalTerms
