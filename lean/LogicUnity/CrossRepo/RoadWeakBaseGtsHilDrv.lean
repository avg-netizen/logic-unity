import LogicUnity.CrossRepo.RoadWeakBaseGtsHilFm

/-!
# WEAK BASE: derivations of the usual second-order arithmetic with comprehension axioms, as codes, and their translation to S, inside every model of RCA₀

**The system** (formulas: `Hf` in `RoadWeakBaseGtsHilFm`, with set variables and without set terms). The numbers are those of `UsualPa.PA` in `RoadWeakBaseGtzStdRef` (Kleene's), now for all formulas with number and set variables:
* 1a, 1b, 8 (propositional axioms), 2 (modus ponens), 9 and 10 (∀x), 14–21 (arithmetic, with 16 and 17 for =).
* **13, induction: A(0) → (∀x(A(x) → A(Sx)) → ∀xA(x)) for every formula A, also with quantifiers over sets**, free variables of both sorts allowed.
* `hder_xall`: ∀X F(X) → F(Y), Y a set variable; `hGnX`: from C → F(Y) to C → ∀X F(X), Y not free in C or F.
* `hder_xeq`: s = t → (s ∈ Y → t ∈ Y).
* **`hder_comp`, comprehension: ¬∀X¬∀x(x ∈ X ↔ A(x)) for every formula A in which no quantifier over sets occurs** (`sh A = 0`). A may have free variables of both sorts; X does not occur in A, because in the code A has no open place for a set.

* `axf`, `axc`: the axiom as a formula, and the condition on the data. **`fml d`**: the formula that d derives. **`HDer d`**: d is a derivation. `hder_ax`, `hder_mp`, `hder_gen`, `hder_gnx`: what this says at each node; `hder_k1a`, …: the axioms one by one; `hder_cases`: there are no other nodes; `hder_hf`: what is derived is a formula.
* **`hder_der`**: if `HDer d`, there is e with `Der e` (a derivation of S) whose end sequent has at most the translation of `fml d`. **`hder_bot`**: if `fml d` is ⊥, S has a derivation with empty end sequent.
* Not claimed: that S derives no more than this system.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐]
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The system -/

/-- **The comprehension axiom for A**: ¬∀X¬∀x(x ∈ X ↔ A(x)). -/
abbrev cax (A : 𝔐.N) : 𝔐.N := Nt (As (Nt (Al (Eqv (El (bv 0) (bX 0)) A))))
open Classical in
/-- **The axiom number i**, with the data a, b, c. -/
noncomputable def axf (i a b c : 𝔐.N) : 𝔐.N :=
  if i = L 0 then Im a (Im b a)
  else if i = L 1 then Im (Im a b) (Im (Im a (Im b c)) (Im a c))
  else if i = L 2 then Im (Im (Im a Fa) Fa) a
  else if i = L 3 then Im (Al a) (ins false b 0 a)
  else if i = L 4 then Im (ins false (cst 0) 0 a) (Im (Al (Im a (nxt 0 a))) (Al a))
  else if i = L 5 then Im (Eq' (Sc a) (Sc b)) (Eq' a b)
  else if i = L 6 then Im (Eq' (Sc a) (cst 0)) Fa
  else if i = L 7 then Im (Eq' a b) (Im (Eq' a c) (Eq' b c))
  else if i = L 8 then Im (Eq' a b) (Eq' (Sc a) (Sc b))
  else if i = L 9 then Eq' (Ad a (cst 0)) a
  else if i = L 10 then Eq' (Ad a (Sc b)) (Sc (Ad a b))
  else if i = L 11 then Eq' (Mu a (cst 0)) (cst 0)
  else if i = L 12 then Eq' (Mu a (Sc b)) (Ad (Mu a b) a)
  else if i = L 13 then Im (As a) (ins true (fX b) 0 a)
  else if i = L 14 then Im (Eq' a b) (Im (El a c) (El b c))
  else cax a
theorem fn_axf : Fn fun v : Fin 4 → 𝔐.N => axf (v 0) (v 1) (v 2) (v 3) := by unfold axf; gdd [(fn_ins _).app3, fn_nxt.app2]
/-- **The condition on the data**: formulas in 1a, 1b, 8; A(x) and a term in 10; A(x) in 13; terms in 14–21; F(X) in ∀X F → F(Y); two terms and a set variable in s = t → (s ∈ Y → t ∈ Y);
A(x) **without quantifiers over sets** in comprehension. -/
def axc (i a b c : 𝔐.N) : Prop :=
  (i = L 0 ∧ Hf 0 0 a ∧ Hf 0 0 b) ∨ (i = L 1 ∧ Hf 0 0 a ∧ Hf 0 0 b ∧ Hf 0 0 c) ∨ (i = L 2 ∧ Hf 0 0 a) ∨ (i = L 3 ∧ Hf 1 0 a ∧ Tm 0 b) ∨ (i = L 4 ∧ Hf 1 0 a) ∨
  ((i = L 5 ∨ i = L 6 ∨ i = L 7 ∨ i = L 8 ∨ i = L 9 ∨ i = L 10 ∨ i = L 11 ∨ i = L 12) ∧ Tm 0 a ∧ Tm 0 b ∧ Tm 0 c) ∨
  (i = L 13 ∧ Hf 0 1 a) ∨ (i = L 14 ∧ Tm 0 a ∧ Tm 0 b ∧ Vb 0 c) ∨ (i = L 15 ∧ Hf 1 0 a ∧ sh a = 0)

/-- The axiom number i. -/
abbrev hAx (i a b c : 𝔐.N) : 𝔐.N := dn 0 i a b c 0
/-- 2, modus ponens: from A (derived by d) and A → B (derived by e) to B. -/
abbrev hMp (A B d e : 𝔐.N) : 𝔐.N := dn 1 A B 0 d e
/-- 9, generalization: from C → A(a) (derived by d) to C → ∀xA(x). -/
abbrev hGen (C A a d : 𝔐.N) : 𝔐.N := dn 2 C A a d 0
/-- Generalization for sets: from C → F(Y) (derived by d) to C → ∀X F(X); a is the number of the variable Y. -/
abbrev hGnX (C F a d : 𝔐.N) : 𝔐.N := dn 3 C F a d 0

open Classical in
/-- **The formula that d derives.** -/
noncomputable def fml (d : 𝔐.N) : 𝔐.N := if hd d = L 0 then axf (q1 d) (q2 d) (q3 d) (q4 d) else if hd d = L 1 then q2 d else if hd d = L 2 then Im (q1 d) (Al (q2 d)) else Im (q1 d) (As (q2 d))
theorem fn_fml : Fn fun v : Fin 1 → 𝔐.N => fml (v 0) := by unfold fml; ddd [fn_axf.app4]
section
variable {i a b c A B C d e : 𝔐.N}
@[simp] theorem fml_ax : fml (hAx i a b c) = axf i a b c := by simp [fml]
@[simp] theorem fml_mp : fml (hMp A B d e) = B := by simp [fml]
@[simp] theorem fml_gen : fml (hGen C A a d) = Im C (Al A) := by simp [fml]
@[simp] theorem fml_gnx : fml (hGnX C A a d) = Im C (As A) := by simp [fml]
end

/-- One step of `HDer`: D says it of the premises. -/
def HDerT (D : 𝔐.N → Prop) (x : 𝔐.N) : Prop :=
  (x = hAx (q1 x) (q2 x) (q3 x) (q4 x) ∧ axc (q1 x) (q2 x) (q3 x) (q4 x)) ∨
  (x = hMp (q1 x) (q2 x) (q4 x) (q5 x) ∧ Hf 0 0 (q1 x) ∧ Hf 0 0 (q2 x) ∧ (D (q4 x) ∧ fml (q4 x) = q1 x) ∧ D (q5 x) ∧ fml (q5 x) = Im (q1 x) (q2 x)) ∨
  (x = hGen (q1 x) (q2 x) (q3 x) (q4 x) ∧ Hf 0 0 (q1 x) ∧ Hf 1 0 (q2 x) ∧ (¬ Oc (fv (q3 x)) (q1 x) ∧ ¬ Oc (fv (q3 x)) (q2 x)) ∧ D (q4 x) ∧ fml (q4 x) = Im (q1 x) (ins false (fv (q3 x)) 0 (q2 x))) ∨
  (x = hGnX (q1 x) (q2 x) (q3 x) (q4 x) ∧ Hf 0 0 (q1 x) ∧ Hf 0 1 (q2 x) ∧ (¬ Oc (fX (q3 x)) (q1 x) ∧ ¬ Oc (fX (q3 x)) (q2 x)) ∧ D (q4 x) ∧ fml (q4 x) = Im (q1 x) (ins true (fX (q3 x)) 0 (q2 x)))
theorem hderT_zero {D : 𝔐.N → Prop} : ¬ HDerT D 0 := by simp [HDerT]
theorem hderT_loc {D D' : 𝔐.N → Prop} {x : 𝔐.N} (h : ∀ y, y < x → (D y ↔ D' y)) : HDerT D x ↔ HDerT D' x := by
  by_cases e : x = 0
  · subst e; exact iff_of_false hderT_zero hderT_zero
  · unfold HDerT; rw [h _ (q4_lt e), h _ (q5_lt e)]
theorem hder_ex : ∃ R : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => R (v 0)) ∧ ∀ x, R x ↔ HDerT R x := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun _ _ x s => HDerT (fun y => ent s (pair 0 (pair 0 y)) = 1) x)
    (by unfold HDerT axc; ddd [sig_tm.ap2, sig_vb.ap2, fn_sh.app1, sig_hf.ap3, sig_oc.ap2, fn_fml.app1, (fn_ins _).app3])
  refine ⟨fun x => R 0 0 x, hR.ap3 (.const 0) (.const 0) (.var 0), fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e 0 0 x
  beta_reduce; rw [h]
  exact hderT_loc fun y l => val _ _ zero_le l
/-- **d is a derivation of the usual system.** -/
def HDer (d : 𝔐.N) : Prop := hder_ex.choose d
theorem sig_hder : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => HDer (v 0) := hder_ex.choose_spec.1
theorem hder_iff {d : 𝔐.N} : HDer d ↔ HDerT HDer d := hder_ex.choose_spec.2 d

section
variable {i a b c s t r A B C d e : 𝔐.N}
/-- **What `HDer` says at each node.** -/
theorem hder_ax : HDer (hAx i a b c) ↔ axc i a b c := by rw [hder_iff]; simp [HDerT]
theorem hder_mp : HDer (hMp A B d e) ↔ Hf 0 0 A ∧ Hf 0 0 B ∧ (HDer d ∧ fml d = A) ∧ HDer e ∧ fml e = Im A B := by rw [hder_iff]; simp [HDerT]
theorem hder_gen : HDer (hGen C A a d) ↔ Hf 0 0 C ∧ Hf 1 0 A ∧ (¬ Oc (fv a) C ∧ ¬ Oc (fv a) A) ∧ HDer d ∧ fml d = Im C (ins false (fv a) 0 A) := by rw [hder_iff]; simp [HDerT]
theorem hder_gnx : HDer (hGnX C A a d) ↔ Hf 0 0 C ∧ Hf 0 1 A ∧ (¬ Oc (fX a) C ∧ ¬ Oc (fX a) A) ∧ HDer d ∧ fml d = Im C (ins true (fX a) 0 A) := by rw [hder_iff]; simp [HDerT]
/-- **There are no other derivations.** -/
theorem hder_cases (h : HDer d) : (∃ i a b c, d = hAx i a b c) ∨ (∃ A B e f, d = hMp A B e f) ∨ (∃ C A a e, d = hGen C A a e) ∨ ∃ C A a e, d = hGnX C A a e := by
  rcases hder_iff.mp h with h | h | h | h
  exacts [.inl ⟨_, _, _, _, h.1⟩, .inr (.inl ⟨_, _, _, _, h.1⟩), .inr (.inr (.inl ⟨_, _, _, _, h.1⟩)), .inr (.inr (.inr ⟨_, _, _, _, h.1⟩))]

/-- **The axioms one by one**: the condition, and the formula. 1a: A → (B → A). -/
theorem hder_k1a : (HDer (hAx (L 0) A B c) ↔ Hf 0 0 A ∧ Hf 0 0 B) ∧ fml (hAx (L 0) A B c) = Im A (Im B A) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- 1b: (A → B) → ((A → (B → C)) → (A → C)). -/
theorem hder_k1b : (HDer (hAx (L 1) A B C) ↔ Hf 0 0 A ∧ Hf 0 0 B ∧ Hf 0 0 C) ∧ fml (hAx (L 1) A B C) = Im (Im A B) (Im (Im A (Im B C)) (Im A C)) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- 8: ¬¬A → A. -/
theorem hder_k8 : (HDer (hAx (L 2) A b c) ↔ Hf 0 0 A) ∧ fml (hAx (L 2) A b c) = Im (Im (Im A Fa) Fa) A := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- 10: ∀xA(x) → A(t). -/
theorem hder_k10 : (HDer (hAx (L 3) A t c) ↔ Hf 1 0 A ∧ Tm 0 t) ∧ fml (hAx (L 3) A t c) = Im (Al A) (ins false t 0 A) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- 13, induction for every formula A(x), other free variables allowed: A(0) → (∀x(A(x) → A(Sx)) → ∀xA(x)). -/
theorem hder_k13 : (HDer (hAx (L 4) A b c) ↔ Hf 1 0 A) ∧ fml (hAx (L 4) A b c) = Im (ins false (cst 0) 0 A) (Im (Al (Im A (nxt 0 A))) (Al A)) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- 14: Ss = St → s = t. -/
theorem hder_k14 : (HDer (hAx (L 5) s t c) ↔ Tm 0 s ∧ Tm 0 t ∧ Tm 0 c) ∧ fml (hAx (L 5) s t c) = Im (Eq' (Sc s) (Sc t)) (Eq' s t) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- 15: ¬ Ss = 0. -/
theorem hder_k15 : (HDer (hAx (L 6) s b c) ↔ Tm 0 s ∧ Tm 0 b ∧ Tm 0 c) ∧ fml (hAx (L 6) s b c) = Im (Eq' (Sc s) (cst 0)) Fa := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- 16: r = s → (r = t → s = t). -/
theorem hder_k16 : (HDer (hAx (L 7) r s t) ↔ Tm 0 r ∧ Tm 0 s ∧ Tm 0 t) ∧ fml (hAx (L 7) r s t) = Im (Eq' r s) (Im (Eq' r t) (Eq' s t)) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- 17: s = t → Ss = St. -/
theorem hder_k17 : (HDer (hAx (L 8) s t c) ↔ Tm 0 s ∧ Tm 0 t ∧ Tm 0 c) ∧ fml (hAx (L 8) s t c) = Im (Eq' s t) (Eq' (Sc s) (Sc t)) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- 18: s + 0 = s. -/
theorem hder_k18 : (HDer (hAx (L 9) s b c) ↔ Tm 0 s ∧ Tm 0 b ∧ Tm 0 c) ∧ fml (hAx (L 9) s b c) = Eq' (Ad s (cst 0)) s := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- 19: s + St = S(s + t). -/
theorem hder_k19 : (HDer (hAx (L 10) s t c) ↔ Tm 0 s ∧ Tm 0 t ∧ Tm 0 c) ∧ fml (hAx (L 10) s t c) = Eq' (Ad s (Sc t)) (Sc (Ad s t)) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- 20: s·0 = 0. -/
theorem hder_k20 : (HDer (hAx (L 11) s b c) ↔ Tm 0 s ∧ Tm 0 b ∧ Tm 0 c) ∧ fml (hAx (L 11) s b c) = Eq' (Mu s (cst 0)) (cst 0) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- 21: s·St = s·t + s. -/
theorem hder_k21 : (HDer (hAx (L 12) s t c) ↔ Tm 0 s ∧ Tm 0 t ∧ Tm 0 c) ∧ fml (hAx (L 12) s t c) = Eq' (Mu s (Sc t)) (Ad (Mu s t) s) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- ∀X F(X) → F(Y), for every formula F(X) and every free set variable Y; a is its number. -/
theorem hder_xall : (HDer (hAx (L 13) A a c) ↔ Hf 0 1 A) ∧ fml (hAx (L 13) A a c) = Im (As A) (ins true (fX a) 0 A) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- s = t → (s ∈ Y → t ∈ Y). -/
theorem hder_xeq : (HDer (hAx (L 14) s t C) ↔ Tm 0 s ∧ Tm 0 t ∧ Vb 0 C) ∧ fml (hAx (L 14) s t C) = Im (Eq' s t) (Im (El s C) (El t C)) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
/-- **Comprehension: ¬∀X¬∀x(x ∈ X ↔ A(x)), for every formula A(x) without quantifiers over sets.** -/
theorem hder_comp : (HDer (hAx (L 15) A b c) ↔ Hf 1 0 A ∧ sh A = 0) ∧ fml (hAx (L 15) A b c) = Nt (As (Nt (Al (Eqv (El (bv 0) (bX 0)) A)))) := ⟨by rw [hder_ax]; simp [axc], by simp [axf]⟩
end

/-- **What is derived is a formula** of the usual language, without open places. -/
theorem hder_hf {d : 𝔐.N} (h : HDer d) : Hf 0 0 (fml d) := by
  have o : (0 : 𝔐.N) < 1 := by simpa using lt_succ_self (0 : 𝔐.N)
  have z := tm_zero (𝔐 := 𝔐) (k := 0)
  have e : (0 : 𝔐.N) + 1 = 1 := _root_.zero_add _
  rcases hder_cases h with ⟨i, a, b, c, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨C, A, a, e, rfl⟩ | ⟨C, A, a, e, rfl⟩
  · rw [fml_ax]
    rcases hder_ax.mp h with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb, hc⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha, ht⟩ | ⟨rfl, ha⟩ | ⟨h, ha, hb, hc⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha, hb, hc⟩ | ⟨rfl, ha, -⟩
    · simp [axf, ha, hb]
    · simp [axf, ha, hb, hc]
    · simp [axf, ha]
    · simpa [axf, ha] using hf_ins ht (k := 0) (by rwa [e])
    · simpa [axf, ha, hf_nxt ha o] using hf_ins z (k := 0) (by rwa [e])
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [axf, ha, hb, hc]
    · simpa [axf, ha] using hf_insX b (j := 0) (by rwa [e])
    · simp [axf, ha, hb, hc]
    · have hb : Hf 1 1 a := by have := hf_mono ha; rwa [e] at this
      simp [axf, hb, o]
  · rw [fml_mp]; exact (hder_mp.mp h).2.1
  · obtain ⟨hC, hA, -⟩ := hder_gen.mp h
    simp [hC, hA]
  · obtain ⟨hC, hA, -⟩ := hder_gnx.mp h
    simp [hC, hA]

/-! ### The axioms in S -/

section
variable {A B C F N Y r s t K J : 𝔐.N}
/-- What the rules for → need. -/
structure Fo (A : 𝔐.N) : Prop where
  f : Fm 0 0 A
  g : Fm 0 0 (ng A)
  nn : ng (ng A) = A
  idn : Dv {A, ng A}
theorem fo_fm (h : Fm 0 0 A) : Fo A := ⟨h, (w_ng _ _ _ h).1, (w_ng _ _ _ h).2.1, idn_fm h⟩
theorem fm_Ip (a : Fm K J A) (b : Fm K J B) : Fm K J (Ip A B) := w_Or.mpr ⟨(w_ng _ _ _ a).1, b⟩
theorem ins_Ip {b : Bool} {c k : 𝔐.N} (f : Fm K J A) : ins b c k (Ip A B) = Ip (ins b c k A) (ins b c k B) := by unfold Ip; rw [ins_Or, ins_ng f]
/-- → on the right, → on the left, and from A → B to ¬A, B. -/
theorem ipI {Γ : Set 𝔐.N} (h : Dv (insert (ng A) (insert B Γ))) (a : Fo A) (b : Fo B) : Dv (insert (Ip A B) Γ) := Dv.impI h a.f b.f
theorem ipL {Γ : Set 𝔐.N} (h : Dv (insert A Γ)) (k : Dv (insert (ng B) Γ)) (a : Fo A) (b : Fo B) : Dv (insert (ng (Ip A B)) Γ) := Dv.impL h k a.f b.f
theorem ipE {Γ : Set 𝔐.N} (h : Dv (insert (Ip A B) Γ)) (a : Fo A) (b : Fo B) : Dv (insert (ng A) (insert B Γ)) := Dv.impE h a.f b.f
theorem Fo.ip (a : Fo A) (b : Fo B) : Fo (Ip A B) := fo_fm (fm_Ip a.f b.f)
theorem dv_1a (a : Fo A) (b : Fo B) : Dv {Ip A (Ip B A)} := by
  refine (ipI (Γ := ∅) ?_ a (Fo.ip b a)).mono (by simp)
  refine (ipI (Γ := {ng A}) ?_ b a).mono (by intro X; simp; tauto)
  exact a.idn.mono (by intro X; simp; tauto)
theorem dv_1b (a : Fo A) (b : Fo B) (c : Fo C) : Dv {Ip (Ip A B) (Ip (Ip A (Ip B C)) (Ip A C))} := by
  have ab := Fo.ip a b
  have bc := Fo.ip b c
  have abc := Fo.ip a bc
  have ac := Fo.ip a c
  refine (ipI (Γ := ∅) ?_ ab (Fo.ip abc ac)).mono (by simp)
  refine (ipI (Γ := {ng (Ip A B)}) ?_ abc ac).mono (by intro X; simp; tauto)
  refine (ipI (Γ := {ng (Ip A B), ng (Ip A (Ip B C))}) ?_ a c).mono (by intro X; simp; tauto)
  refine (ipL (Γ := {ng (Ip A (Ip B C)), ng A, C}) ?_ ?_ a b).mono (by intro X; simp; tauto)
  · exact a.idn.mono (by intro X; simp; tauto)
  refine (ipL (Γ := {ng B, ng A, C}) ?_ ?_ a bc).mono (by intro X; simp; tauto)
  · exact a.idn.mono (by intro X; simp; tauto)
  refine (ipL (Γ := {ng B, ng A, C}) ?_ ?_ b c).mono (by intro X; simp)
  · exact b.idn.mono (by intro X; simp; tauto)
  · exact c.idn.mono (by intro X; simp; tauto)
theorem fo_bot : Fo (Ne' (cst 0) (cst 0) : 𝔐.N) := fo_fm (w_Ne.mpr ⟨tm_zero, tm_zero⟩)
theorem dv_00 {Γ : Set 𝔐.N} (h : ng (Ne' (cst 0) (cst 0)) ∈ Γ) : Dv Γ := by
  rw [ng_Ne] at h
  exact Dv.ax (s := cst 0) (t := cst 0) (u := cst 0) (v := cst 0) 1 (by simp [Ix]) tm_zero tm_zero tm_zero tm_zero fun X m => by simp [axl] at m; exact m ▸ h
theorem dv_8 (a : Fo A) : Dv {Ip (Ip (Ip A (Ne' (cst 0) (cst 0))) (Ne' (cst 0) (cst 0))) A} := by
  have n := Fo.ip a fo_bot
  refine (ipI (Γ := ∅) ?_ (Fo.ip n fo_bot) a).mono (by simp)
  refine (ipL (Γ := {A}) ?_ ?_ n fo_bot).mono (by intro X; simp)
  · refine (ipI (Γ := {A}) ?_ a fo_bot).mono (by intro X; simp)
    exact a.idn.mono (by intro X; simp; tauto)
  · exact dv_00 (.inl rfl)
theorem fm_al (f : Fm 1 0 A) : Fm 0 0 (Al A) := w_Al.mpr (by rwa [_root_.zero_add])
theorem fm_as (f : Fm 0 1 A) : Fm 0 0 (As A) := w_As.mpr (by rwa [_root_.zero_add])
theorem dv_10 (f : Fm 1 0 A) (ht : Tm 0 t) : Dv {Ip (Al A) (ins false t 0 A)} := by
  have c := fo_fm (fm_ins0 ht f)
  refine (ipI (Γ := ∅) ?_ (fo_fm (fm_al f)) c).mono (by simp)
  have g := (w_ng _ _ _ (fm_al f)).1
  rw [ng_Al] at g ⊢
  refine (Dv.exi (t := t) (A := ng A) (Γ := {ins false t 0 A}) ?_ g ht).mono (by intro X; simp)
  rw [ins_ng f]
  exact c.idn.mono (by intro X; simp; tauto)
/-- Induction; N is A(Sx). -/
theorem dv_13 (f : Fm 1 0 A) (g : Fm 1 0 N) (hN : ∀ a, ins false (fv a) 0 N = ins false (Sc (fv a)) 0 A) : Dv {Ip (ins false (cst 0) 0 A) (Ip (Al (Ip A N)) (Al A))} := by
  have fz := fo_fm (fm_ins0 tm_zero f)
  have fB : Fm 1 0 (Ip A N) := fm_Ip f g
  have aB := fo_fm (fm_al fB)
  have aA := fo_fm (fm_al f)
  refine (ipI (Γ := ∅) ?_ fz (Fo.ip aB aA)).mono (by simp)
  refine (ipI (Γ := {ng (ins false (cst 0) 0 A)}) ?_ aB aA).mono (by intro X; simp; tauto)
  have h := aB.g
  rw [ng_Al] at h ⊢
  let a : 𝔐.N := A + Ex' (ng (Ip A N)) + ng (ins false (cst 0) 0 A)
  have o1 : ¬ Oc (fv a) A := fun o => (oc_lt (b := false) o).not_ge (le_self_add.trans le_self_add)
  have o2 : ∀ X ∈ ({Ex' (ng (Ip A N)), ng (ins false (cst 0) 0 A)} : Set 𝔐.N), ¬ Oc (fv a) X := by
    rintro X (rfl | rfl) o
    · exact (oc_lt (b := false) o).not_ge (le_add_self.trans le_self_add)
    · exact (oc_lt (b := false) o).not_ge le_add_self
  have c := fo_fm (fm_ins0 (tm_fv (a := a)) f)
  have cs := fo_fm (fm_ins0 (tm_Sc.mpr (tm_fv (a := a))) f)
  refine (Dv.all (a := a) (A := A) (Γ := {Ex' (ng (Ip A N)), ng (ins false (cst 0) 0 A)}) ?_ aA.f o1 o2).mono (by intro X; simp; tauto)
  refine Dv.ind (a := a) (t := fv a) ?_ ?_ f tm_fv o1 o2
  · exact fz.idn.mono (by intro X; simp; tauto)
  · refine (Dv.exi (t := fv a) (A := ng (Ip A N)) (Γ := {ng (ins false (fv a) 0 A), ins false (Sc (fv a)) 0 A}) ?_ h tm_fv).mono (by intro X; simp; tauto)
    rw [ins_ng fB, ins_Ip f, hN]
    exact ipL (c.idn.mono (by intro X; simp; tauto)) (cs.idn.mono (by intro X; simp; tauto)) c cs
theorem dv_mp (a : Fo A) (b : Fo B) (h : Dv {A}) (k : Dv {Ip A B}) : Dv {B} := by
  have k := ipE (Γ := ∅) (k.mono (by simp)) a b
  exact Dv.cut (C := A) (h.mono (by intro X; simp; tauto)) (k.mono (by intro X; simp)) a.f
theorem dv_gen {a : 𝔐.N} (c : Fo C) (f : Fm 1 0 A) (oC : ¬ Oc (fv a) C) (oA : ¬ Oc (fv a) A) (h : Dv {Ip C (ins false (fv a) 0 A)}) : Dv {Ip C (Al A)} := by
  have h := ipE (Γ := ∅) (h.mono (by simp)) c (fo_fm (fm_ins0 (tm_fv (a := a)) f))
  refine (ipI (Γ := ∅) ?_ c (fo_fm (fm_al f))).mono (by simp)
  refine (Dv.all (a := a) (A := A) (Γ := {ng C}) (h.mono (by intro X; simp; tauto)) (fm_al f) oA ?_).mono (by intro X; simp; tauto)
  intro X hX; rw [Set.mem_singleton_iff.mp hX, oc_ng _ _ _ c.f]; exact oC
theorem fo_eq (hs : Tm 0 s) (ht : Tm 0 t) : Fo (Eq' s t) := fo_fm (w_Eq.mpr ⟨hs, ht⟩)
theorem dv_14 (hs : Tm 0 s) (ht : Tm 0 t) : Dv {Ip (Eq' (Sc s) (Sc t)) (Eq' s t)} := by
  refine (ipI (Γ := ∅) ?_ (fo_eq (tm_Sc.mpr hs) (tm_Sc.mpr ht)) (fo_eq hs ht)).mono (by simp)
  rw [ng_Eq]; exact Dv.ax 7 (by simp [Ix]) hs ht tm_zero tm_zero fun X m => by simpa [axl] using m
theorem dv_15 (hs : Tm 0 s) : Dv {Ip (Eq' (Sc s) (cst 0)) (Ne' (cst 0) (cst 0))} := by
  refine (ipI (Γ := ∅) ?_ (fo_eq (tm_Sc.mpr hs) tm_zero) fo_bot).mono (by simp)
  rw [ng_Eq]; exact Dv.ax 6 (by simp [Ix]) hs tm_zero tm_zero tm_zero fun X m => by simp [axl] at m ⊢; exact .inl m
theorem dv_16 (hr : Tm 0 r) (hs : Tm 0 s) (ht : Tm 0 t) : Dv {Ip (Eq' r s) (Ip (Eq' r t) (Eq' s t))} := by
  have a := fo_eq hr ht
  have b := fo_eq hs ht
  refine (ipI (Γ := ∅) ?_ (fo_eq hr hs) (Fo.ip a b)).mono (by simp)
  refine (ipI (Γ := {ng (Eq' r s)}) ?_ a b).mono (by intro X; simp; tauto)
  rw [ng_Eq, ng_Eq]; exact Dv.ax 2 (by simp [Ix]) hr hs ht tm_zero fun X m => by simp [axl] at m ⊢; tauto
theorem dv_17 (hs : Tm 0 s) (ht : Tm 0 t) : Dv {Ip (Eq' s t) (Eq' (Sc s) (Sc t))} := by
  refine (ipI (Γ := ∅) ?_ (fo_eq hs ht) (fo_eq (tm_Sc.mpr hs) (tm_Sc.mpr ht))).mono (by simp)
  rw [ng_Eq]; exact Dv.ax 3 (by simp [Ix]) hs ht tm_zero tm_zero fun X m => by simpa [axl] using m
/-! ### The axioms and the rule for sets -/

theorem dv_gnx {a : 𝔐.N} (c : Fo C) (f : Fm 0 1 F) (oC : ¬ Oc (fX a) C) (oF : ¬ Oc (fX a) F) (h : Dv {Ip C (ins true (fX a) 0 F)}) : Dv {Ip C (As F)} := by
  have h := ipE (Γ := ∅) (h.mono (by simp)) c (fo_fm (fm_insX0 a f))
  refine (ipI (Γ := ∅) ?_ c (fo_fm (fm_as f))).mono (by simp)
  refine (Dv.als (a := a) (F := F) (Γ := {ng C}) (h.mono (by intro X; simp; tauto)) (fm_as f) oF ?_).mono (by intro X; simp; tauto)
  intro X hX; rw [Set.mem_singleton_iff.mp hX, oc_ng _ _ _ c.f]; exact oC
theorem dv_xall (f : Fm 0 1 F) (a : 𝔐.N) : Dv {Ip (As F) (ins true (fX a) 0 F)} := by
  have c := fo_fm (fm_insX0 a f)
  refine (ipI (Γ := ∅) ?_ (fo_fm (fm_as f)) c).mono (by simp)
  have g := (w_ng _ _ _ (fm_as f)).1
  rw [ng_As] at g ⊢
  refine (Dv.exs (T := fX a) (F := ng F) (Γ := {ins true (fX a) 0 F}) ?_ g (sw_fX.mpr rfl)).mono (by intro X; simp)
  rw [ins_ng f]
  exact c.idn.mono (by intro X; simp; tauto)
theorem dv_xeq (hs : Tm 0 s) (ht : Tm 0 t) (hY : St 0 0 Y) : Dv {Ip (Eq' s t) (Ip (El s Y) (El t Y))} := by
  have a := fo_fm (w_El.mpr ⟨hs, hY⟩ : Fm 0 0 (El s Y))
  have b := fo_fm (w_El.mpr ⟨ht, hY⟩ : Fm 0 0 (El t Y))
  refine (ipI (Γ := ∅) ?_ (fo_eq hs ht) (Fo.ip a b)).mono (by simp)
  refine (ipI (Γ := {ng (Eq' s t)}) ?_ a b).mono (by intro X; simp; tauto)
  rw [ng_Eq, ng_El]; exact (Dv.xs hs ht hY).mono (by intro X; simp; tauto)
/-- ↔, translated; B₀ is the translation of ⊥. -/
noncomputable def Bt : 𝔐.N := Ne' (cst 0) (cst 0)
noncomputable def Iq (A B : 𝔐.N) : 𝔐.N := Ip (Ip (Ip A B) (Ip (Ip B A) Bt)) Bt
theorem fm_Bt : Fm K J Bt := w_Ne.mpr ⟨tm_zero, tm_zero⟩
theorem fm_Iq (a : Fm K J A) (b : Fm K J B) : Fm K J (Iq A B) := fm_Ip (fm_Ip (fm_Ip a b) (fm_Ip (fm_Ip b a) fm_Bt)) fm_Bt
theorem ins_Bt {b : Bool} {c k : 𝔐.N} : ins b c k Bt = Bt := by rw [Bt, ins_Ne, ins_cst]
theorem ins_Iq {b : Bool} {c k : 𝔐.N} (f : Fm K J A) (g : Fm K J B) : ins b c k (Iq A B) = Iq (ins b c k A) (ins b c k B) := by
  unfold Iq; rw [ins_Ip (fm_Ip (fm_Ip f g) (fm_Ip (fm_Ip g f) fm_Bt)), ins_Ip (fm_Ip f g), ins_Ip (fm_Ip g f), ins_Ip f, ins_Ip g, ins_Bt]
theorem dv_bt {Γ : Set 𝔐.N} (h : ng Bt ∈ Γ) : Dv Γ := dv_00 h
theorem dv_iq (a : Fo A) (b : Fo B) (h : Dv {ng A, B}) (k : Dv {ng B, A}) : Dv {Iq A B} := by
  have ab := Fo.ip a b
  have ba := Fo.ip b a
  have z : Fo (Bt : 𝔐.N) := fo_bot
  have n := Fo.ip ba z
  refine (ipI (Γ := ∅) ?_ (Fo.ip ab n) z).mono (by simp [Iq])
  refine (ipL (Γ := {Bt}) ?_ ?_ ab n).mono (by intro X; simp)
  · exact (ipI (Γ := {Bt}) (h.mono (by intro X; simp; tauto)) a b).mono (by intro X; simp)
  refine (ipL (Γ := {Bt}) ?_ (dv_bt (.inl rfl)) ba z).mono (by intro X; simp)
  exact (ipI (Γ := {Bt}) (k.mono (by intro X; simp; tauto)) b a).mono (by intro X; simp)
/-- Nothing changes when something is put for a place that is not open. -/
theorem ins_idT {v t : 𝔐.N} (h : Tm K t) : ins false v K t = t := by
  refine tm_ind (R := fun t K => ins false v K t = t) (by gdd [(fn_ins _).app3]) ?_ ?_ ?_ ?_ ?_ t K h
  · intro _; rw [ins_cst]
  · intro _ _; rw [ins_fv]
  · intro a _ l; rw [ins_bv, if_neg l.ne]
  · intro t _ _ a; rw [ins_Sc, a]
  · intro s t _ _ _ a b; rw [ins_Ad, ins_Mu, a, b]; exact ⟨rfl, rfl⟩
theorem ins_id {v : 𝔐.N} (h : Fm K J A) : ins false v K A = A ∧ ins true v J A = A := by
  refine w_ind (R := fun A K J => ins false v K A = A ∧ ins true v J A = A) (by gdd [(fn_ins _).app3]) ?_ ?_ ?_ ?_ ?_ A K J h
  · intro K J s t h h'; simp only [ins_Eq, ins_Ne]; rw [ins_idT h, ins_idT h', ins_tm h, ins_tm h']; simp
  · intro K J t X h h' a
    have : ins false v K X = X ∧ ins true v J X = X := by
      rcases sw_cases h' with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, w⟩
      · exact ⟨ins_fX _ _ _ _, ins_fX _ _ _ _⟩
      · exact ⟨ins_bX' _ _ _, by rw [ins_bX, if_neg l.ne]⟩
      · have := a A rfl; rw [ins_Cm, ins_Cm, ic_n3, ic_s3, _root_.add_zero, this.1, this.2]; exact ⟨rfl, rfl⟩
    simp only [ins_El, ins_Nl]; rw [ins_idT h, ins_tm h, this.1, this.2]; simp
  · intro K J A B _ _ a b; simp [a, b]
  · intro K J F _ a; simp [a]
  · intro K J F _ a; simp [a]
/-- One more open place for a number may be allowed. -/
theorem fm_up (h : Fm K J A) : Fm (K + 1) J A := by
  refine w_ind (R := fun A K J => Fm (K + 1) J A) (by gdd [(sig_w _).ap3]) ?_ ?_ ?_ ?_ ?_ A K J h
  · intro K J s t h h'; have a := tm_mono h (lt_succ_self K).le; have b := tm_mono h' (lt_succ_self K).le; exact ⟨w_Eq.mpr ⟨a, b⟩, w_Ne.mpr ⟨a, b⟩⟩
  · intro K J t X h h' a
    have b := tm_mono h (lt_succ_self K).le
    have : St (K + 1) J X := by
      rcases sw_cases h' with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, w⟩
      exacts [sw_fX.mpr rfl, sw_bX.mpr l, sw_Cm.mpr ⟨s, a A rfl⟩]
    exact ⟨w_El.mpr ⟨b, this⟩, w_Nl.mpr ⟨b, this⟩⟩
  · intro K J A B _ _ a b; exact ⟨w_An.mpr ⟨a, b⟩, w_Or.mpr ⟨a, b⟩⟩
  · intro K J F _ a; exact ⟨w_Al.mpr a, w_Ex.mpr a⟩
  · intro K J F _ a; exact ⟨w_As.mpr a, w_Es.mpr a⟩
/-- **Comprehension in S**, with the set term {x : A}. A has no quantifier over sets; this is needed for {x : A} to be a set term. -/
theorem dv_comp (f : Fm 1 0 A) (f' : Fm 1 1 A) (s0 : sh A = 0) : Dv {Ip (As (Ip (Al (Iq (El (bv 0) (bX 0)) A)) Bt)) Bt} := by
  have o : (0 : 𝔐.N) < 1 := by simpa using lt_succ_self (0 : 𝔐.N)
  have e1 : (0 : 𝔐.N) + 1 = 1 := _root_.zero_add _
  have z : Fo (Bt : 𝔐.N) := fo_bot
  have T : St 0 0 (Cm A) := sw_Cm.mpr ⟨s0, by rwa [e1]⟩
  have T1 : St 1 0 (Cm A) := sw_Cm.mpr ⟨s0, fm_up f⟩
  have b0 : Tm 1 (bv 0 : 𝔐.N) := tm_bv.mpr o
  have E : Fm 1 1 (El (bv 0) (bX 0) : 𝔐.N) := w_El.mpr ⟨b0, sw_bX.mpr o⟩
  have E' : Fm 1 0 (El (bv 0) (Cm A)) := w_El.mpr ⟨b0, T1⟩
  have G : Fm 0 1 (Al (Iq (El (bv 0) (bX 0)) A)) := w_Al.mpr (by rw [e1]; exact fm_Iq E f')
  have G' : Fm 1 0 (Iq (El (bv 0) (Cm A)) A) := fm_Iq E' f
  have H : Fm 0 1 (Ip (Al (Iq (El (bv 0) (bX 0)) A)) Bt) := fm_Ip G fm_Bt
  have aH := fm_as H
  refine (ipI (Γ := ∅) ?_ (fo_fm aH) z).mono (by simp)
  have g := (w_ng _ _ _ aH).1
  rw [ng_As] at g ⊢
  refine (Dv.exs (T := Cm A) (Γ := {Bt}) ?_ g T).mono (by intro X; simp)
  rw [ins_ng H, ins_Ip G, ins_Bt, ins_Al, ic_s1, _root_.add_zero, ins_Iq E f', ins_El, ins_bv', ins_bX, if_pos rfl, (ins_id f).2]
  refine ipL ?_ (dv_bt (.inl rfl)) (fo_fm (fm_al G')) z
  let a : 𝔐.N := Iq (El (bv 0) (Cm A)) A
  refine (Dv.all (a := a) (Γ := ∅) ?_ (fm_al G') (oc_new false le_rfl) (by simp)).mono (by intro X; simp; tauto)
  have hv := tm_fv (𝔐 := 𝔐) (k := 0) (a := a)
  rw [ins_Iq E' f, ins_El, ins_bv, if_pos rfl, ins_Cm, ic_n3, e1, (ins_id f).1]
  have fA := fo_fm (fm_ins0 hv f)
  have fE : Fm 0 0 (El (fv a) (Cm A)) := w_El.mpr ⟨hv, T⟩
  refine (dv_iq (fo_fm fE) fA ?_ ?_).mono (by simp)
  · rw [ng_El]; exact Dv.nm (Γ := {ins false (fv a) 0 A}) (fA.idn.mono (by intro X; simp; tauto)) (w_Nl.mpr ⟨hv, T⟩)
  · exact (Dv.me (Γ := {ng (ins false (fv a) 0 A)}) (fA.idn.mono (by intro X; simp)) fE).mono (by intro X; simp; tauto)
end

/-- A usual formula A(x) with one open place, translated. -/
theorem tr_ins0 {c A : 𝔐.N} (hc : Tm 0 c) (h : Hf 1 0 A) : tr (ins false c 0 A) = ins false c 0 (tr A) := tr_ins hc h 0
/-- **S derives the translation of each axiom.** -/
theorem ax_dv {i a b c : 𝔐.N} (h : axc i a b c) : Dv {tr (axf i a b c)} := by
  rcases h with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb, hc⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha, ht⟩ | ⟨rfl, ha⟩ | ⟨h, ha, hb, hc⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha, hb, hc⟩ | ⟨rfl, ha, h0⟩
  · have := dv_1a (fo_fm (fm_tr ha)) (fo_fm (fm_tr hb)); simpa [axf] using this
  · have := dv_1b (fo_fm (fm_tr ha)) (fo_fm (fm_tr hb)) (fo_fm (fm_tr hc)); simpa [axf] using this
  · have := dv_8 (fo_fm (fm_tr ha)); simpa [axf] using this
  · have := dv_10 (fm_tr ha) ht; simpa [axf, tr_ins0 ht ha] using this
  · have hn : Hf 1 0 (nxt 0 a) := hf_nxt ha (by simpa using lt_succ_self (0 : 𝔐.N))
    have := dv_13 (fm_tr ha) (fm_tr hn) fun x => by rw [← tr_ins0 tm_fv hn, ins_nxt a 0, tr_ins0 (tm_Sc.mpr tm_fv) ha]
    simpa [axf, tr_ins0 tm_zero ha] using this
  · have e : ∀ {s t : 𝔐.N}, Tm 0 s → Tm 0 t → tr (Eq' s t) = Eq' s t := tr_Eq
    have sa := tm_Sc.mpr ha
    have sb := tm_Sc.mpr hb
    have z := tm_zero (𝔐 := 𝔐) (k := 0)
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := dv_14 ha hb; simpa [axf, e sa sb, e ha hb] using this
    · have := dv_15 ha; simpa [axf, e sa z] using this
    · have := dv_16 ha hb hc; simpa [axf, e ha hb, e ha hc, e hb hc] using this
    · have := dv_17 ha hb; simpa [axf, e sa sb, e ha hb] using this
    · rw [show axf (L 9) a b c = Eq' (Ad a (cst 0)) a by simp [axf], e (tm_Ad.mpr ⟨ha, z⟩) ha]; exact Dv.ax 8 (by simp [Ix]) tm_zero ha tm_zero tm_zero fun X m => by simpa [axl] using m
    · rw [show axf (L 10) a b c = Eq' (Ad a (Sc b)) (Sc (Ad a b)) by simp [axf], e (tm_Ad.mpr ⟨ha, sb⟩) (tm_Sc.mpr (tm_Ad.mpr ⟨ha, hb⟩))]; exact Dv.ax 9 (by simp [Ix]) tm_zero ha hb tm_zero fun X m => by simpa [axl] using m
    · rw [show axf (L 11) a b c = Eq' (Mu a (cst 0)) (cst 0) by simp [axf], e (tm_Mu.mpr ⟨ha, z⟩) z]; exact Dv.ax 10 (by simp [Ix]) tm_zero ha tm_zero tm_zero fun X m => by simpa [axl] using m
    · rw [show axf (L 12) a b c = Eq' (Mu a (Sc b)) (Ad (Mu a b) a) by simp [axf], e (tm_Mu.mpr ⟨ha, sb⟩) (tm_Ad.mpr ⟨tm_Mu.mpr ⟨ha, hb⟩, ha⟩)]; exact Dv.ax 11 (by simp [Ix]) tm_zero ha hb tm_zero fun X m => by simpa [axl] using m
  · have := dv_xall (fm_tr ha) b; simpa [axf, tr_insX b ha] using this
  · have e : tr (El a c) = El a c ∧ tr (El b c) = El b c := ⟨tr_El ha hc, tr_El hb hc⟩
    have := dv_xeq ha hb (vb_st hc); simpa [axf, e, tr_Eq ha hb] using this
  · have o : (0 : 𝔐.N) < 1 := by simpa using lt_succ_self (0 : 𝔐.N)
    have e : tr (El (bv 0) (bX 0) : 𝔐.N) = El (bv 0) (bX 0) := tr_El (K := 1) (J := 1) (tm_bv.mpr o) (vb_bX.mpr o)
    have := dv_comp (fm_tr ha) (fm_tr (by have := hf_mono ha; rwa [_root_.zero_add] at this)) (by rwa [sh_tr ha]); simpa [axf, e, Iq, Bt] using this

theorem dv_iff1 {A : 𝔐.N} : Dv {A} ↔ ∃ e, Der e ∧ ∀ X, X < need e → Mem X (need e) → X = A :=
  exists_congr fun _ => and_congr_right fun _ => ⟨fun h X _ m => h X m, fun h X m => h X (mem_lt m) m⟩
/-- **What the coded usual system derives, S derives**, inside the model. -/
theorem hder_dv {d : 𝔐.N} (h : HDer d) : Dv {tr (fml d)} := by
  let R : 𝔐.N → 𝔐.N → 𝔐.N → Prop := fun x _ e => HDer x → Der e ∧ ∀ X, X < need e → Mem X (need e) → X = tr (fml x)
  suffices S : ∀ x, (∀ y, y < x → ∀ k, k + y ≤ d → ∃ e, R y k e) → ∀ k, k + x ≤ d → ∃ e, R x k e by
    obtain ⟨e, r⟩ := Gtz.Hil.ex_ind (R := R) (by simp only [R]; gdd [sig_hder.ap1, sig_der.ap1, fn_need.app1, sig_mem.ap2, fn_tr.app1, fn_fml.app1]) d S d 0 (by rw [zero_add])
    exact dv_iff1.mpr ⟨e, r h⟩
  intro x ih k lk
  by_cases H : HDer x
  swap
  · exact ⟨0, fun a => absurd a H⟩
  suffices D : Dv {tr (fml x)} by
    obtain ⟨e, r⟩ := dv_iff1.mp D
    exact ⟨e, fun _ => r⟩
  have ih : ∀ y, y < x → HDer y → Dv {tr (fml y)} := fun y l hy => by
    obtain ⟨e, r⟩ := ih y l k ((add_le_add_right l.le k).trans lk)
    exact dv_iff1.mpr ⟨e, r hy⟩
  have l4 : ∀ {j a b c e f}, x = dn j a b c e f → e < x := fun {j a b c e f} g => by
    have := q4_lt (x := x) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q4 x = e by rw [g]; simp] at this
  have l5 : ∀ {j a b c e f}, x = dn j a b c e f → f < x := fun {j a b c e f} g => by
    have := q5_lt (x := x) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q5 x = f by rw [g]; simp] at this
  rcases hder_cases H with ⟨i, a, b, c, g⟩ | ⟨A, B, e, f, g⟩ | ⟨C, A, a, e, g⟩ | ⟨C, A, a, e, g⟩ <;> rw [g] at H ⊢
  · rw [fml_ax]; exact ax_dv (hder_ax.mp H)
  · obtain ⟨hA, hB, ⟨he, eA⟩, hf, eB⟩ := hder_mp.mp H
    have a := ih e (l4 g) he
    have b := ih f (l5 g) hf
    rw [eA] at a
    rw [eB, tr_Im] at b
    have fA := fo_fm (fm_tr hA)
    rw [fml_mp]; exact dv_mp fA (fo_fm (fm_tr hB)) a b
  · obtain ⟨hC, hA, ⟨oC, oA⟩, he, eq⟩ := hder_gen.mp H
    have b := ih e (l4 g) he
    have fC := fo_fm (fm_tr hC)
    have fA := fm_tr hA
    rw [eq, tr_Im, tr_ins0 tm_fv hA] at b
    rw [fml_gen, tr_Im, tr_Al]
    exact dv_gen fC fA (fun h => oC ((oc_tr hC).mp h)) (fun h => oA ((oc_tr hA).mp h)) b
  · obtain ⟨hC, hA, ⟨oC, oA⟩, he, eq⟩ := hder_gnx.mp H
    have b := ih e (l4 g) he
    have fC := fo_fm (fm_tr hC)
    have fA := fm_tr hA
    rw [eq, tr_Im, tr_insX a hA] at b
    rw [fml_gnx, tr_Im, tr_As]
    exact dv_gnx fC fA (fun h => oC ((oc_tr hC).mp h)) (fun h => oA ((oc_tr hA).mp h)) b
/-- The same, written out. -/
theorem hder_der {d : 𝔐.N} (h : HDer d) : ∃ e, Der e ∧ ∀ X, Mem X (need e) → X = tr (fml d) := hder_dv h
/-- **If the coded usual system derives ⊥, S has a derivation with empty end sequent.** -/
theorem hder_bot {d : 𝔐.N} (h : HDer d) (b : fml d = Fa) : ∃ e : 𝔐.N, Der e ∧ need e = 0 := by
  have := hder_dv h
  rw [b, tr_Fa] at this
  exact Dv.empty (Dv.cut (C := Ne' (cst 0) (cst 0)) (this.mono (by simp)) (dv_00 (.inl rfl)) fo_bot.f)
end LogicUnity.CrossRepo.WeakBase.Gts.Hil
