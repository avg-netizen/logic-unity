import LogicUnity.CrossRepo.RoadWeakBaseRasRed
import LogicUnity.CrossRepo.RoadWeakBaseLopSen

/-!
# WEAK BASE: the list V of the clauses for the order of the sums, as sequents of S + TI, in every model of RCA₀

* `Tt`: terms in 0, S, +, ·, χ and variables, as a data type of Lean; `tc` is the code of such a term, `val E σ` its value. A clause is a list of equations and inequations.
* **`cla`**: the finite list of the clauses. `cl e` says, for all x, what the value of the expression e of `RoadWeakBaseRasTab` at x is, from the values of its parts; the value + 2 is χ(⟨e, x⟩, 0). Then: x ≺ y is the value 1 of the function number 11.
  So the clauses are the recursion equations of the comparator, with variables; they are not a list of single instances. **`sat_chi`**: they hold.
* **`VK K`**: the code of the list of these clauses, and of "the constant n + 1 is S of the constant n" for n < K. **`val_VK`**: it is a list of valid sequents.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ras
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐]

open Pg (evl bd mem_sub)
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Terms and clauses -/

/-- Terms with variables v 0, v 1, … . -/
inductive Tt where
  | v (i : ℕ) | z | s (t : Tt) | ad (s t : Tt) | mu (s t : Tt) | xc (s t : Tt)
namespace Tt
/-- The value, with E for χ. -/
def val (E : 𝔐.N → 𝔐.N → 𝔐.N) (σ : ℕ → 𝔐.N) : Tt → 𝔐.N
  | .v i => σ i | .z => 0 | .s x => val E σ x + 1 | .ad x y => val E σ x + val E σ y | .mu x y => val E σ x * val E σ y | .xc x y => E (val E σ x) (val E σ y)
/-- The codes of pairs, of φ(a,b,c) + r and φ(a,b,c), and `np k j`, as terms. -/
def cT (s t : Tt) : Tt := .s (.ad (.mu (.ad s t) (.ad s t)) s)
def nT (k j : Tt) : Tt := .ad (.ad (.mu (.s (.ad k j)) (.s (.ad k j))) (.s (.ad k j))) (.s k)
/-- An equation (true) or an inequation (false). -/
abbrev Li := Bool × Tt × Tt
def eq (s t : Tt) : Li := (true, s, t)
def ne (s t : Tt) : Li := (false, s, t)
/-- x ≺ y and ¬ x ≺ y. -/
def lt (s t : Tt) : Li := (true, .xc s t, .s .z)
def nl (s t : Tt) : Li := (false, .xc s t, .s .z)
/-- The numeral, and the code of an expression as a closed term. -/
def numT : ℕ → Tt | 0 => .z | k + 1 => .s (numT k)
def ct : Pg → Tt
  | .a => cT (numT 0) .z | .n k => cT (numT 1) (numT k) | .s e => cT (numT 2) (ct e) | .p e => cT (numT 3) (ct e) | .c e q => cT (numT 4) (cT (ct e) (ct q)) | .h e => cT (numT 5) (ct e) | .t e => cT (numT 6) (ct e)
  | .l x1 x2 x3 x4 => cT (numT 7) (cT (ct x1) (cT (ct x2) (cT (ct x3) (ct x4)))) | .f j e => cT (numT 8) (cT (numT j) (ct e))
/-- t + 2, and the entry "the value of e at t" of the table: χ(the pair of the code of e and t, 0). It is this value + 2. -/
def up2 (t : Tt) : Tt := .s (.s t)
def en (e : Pg) (t : Tt) : Tt := .xc (cT (ct e) t) .z
/-- "The value of e at x is t", "… is not t"; x is the variable v 0. -/
def is (e : Pg) (t : Tt) : Li := eq (en e (v 0)) (up2 t)
def no (e : Pg) (t : Tt) : Li := ne (en e (v 0)) (up2 t)
/-- **The clauses for the values of the expression e**, for all x: what the value is, from the values of the parts. A call of the function number j is the value of the body `bd j` at the argument. -/
def cl : Pg → List (List Li)
  | .a => [[is .a (v 0)]]
  | .n k => [[is (.n k) (numT k)]]
  | .s e => [[no e (v 1), is (.s e) (.s (v 1))]]
  | .p e => [[no e z, is (.p e) z], [no e (.s (v 1)), is (.p e) (v 1)]]
  | .c e q => [[no e (v 1), no q (v 2), is (.c e q) (cT (v 1) (v 2))]]
  | .h e => [[no e z, is (.h e) z], [no e (cT (v 1) (v 2)), is (.h e) (v 1)], [no e (.s (nT (v 1) (v 2))), is (.h e) z]]
  | .t e => [[no e z, is (.t e) z], [no e (cT (v 1) (v 2)), is (.t e) (v 2)], [no e (.s (nT (v 1) (v 2))), is (.t e) z]]
  | .l x1 x2 x3 x4 => [[no x1 (v 1), no x2 (.s (.ad (v 1) (v 2))), no x3 (v 3), is (.l x1 x2 x3 x4) (v 3)], [no x1 (.ad (v 1) (v 2)), no x2 (v 1), no x4 (v 3), is (.l x1 x2 x3 x4) (v 3)]]
  | .f j e => [[no e (v 1), ne (en (bd j) (v 1)) (up2 (v 2)), is (.f j e) (v 2)]]
end Tt
open Tt in
/-- **The clauses for ≺**: the clauses for all expressions that occur in the bodies; "a ≺ b" is the value 1 of the function number 11 at the pair of a and b; congruence of χ; ≺ is irreflexive and transitive. -/
def cla : List (List Li) :=
  let T (s t : Tt) := en (bd 11) (cT s t)
  pgs.flatMap cl ++ [[ne (T (v 0) (v 1)) (up2 (.s z)), lt (v 0) (v 1)], [ne (T (v 0) (v 1)) (up2 z), nl (v 0) (v 1)], [eq (T (v 0) (.s (v 1))) (up2 (.s z)), eq (xc (v 0) (.s (v 1))) z],
    [ne (v 0) (v 1), ne (v 2) (v 3), eq (xc (v 0) (v 2)) (xc (v 1) (v 3))], [nl (v 0) (v 0)], [nl (v 0) (v 1), nl (v 1) (v 2), lt (v 0) (v 2)]]

/-! ### Values -/

section
open Tt
variable (E : 𝔐.N → 𝔐.N → 𝔐.N) (σ : ℕ → 𝔐.N)
/-- The equation or inequation holds. -/
def Lh (l : Li) : Prop := if l.1 then l.2.1.val E σ = l.2.2.val E σ else l.2.1.val E σ ≠ l.2.2.val E σ
/-- Some member of the clause holds. -/
def Ch' (c : List Li) : Prop := ∃ l ∈ c, Lh E σ l
/-- **E satisfies the clauses.** -/
def Sat : Prop := ∀ c ∈ cla, ∀ σ : ℕ → 𝔐.N, Ch' E σ c
@[simp] theorem ch_nil : ¬ Ch' E σ [] := by simp [Ch']
@[simp] theorem ch_cons (l : Li) (c : List Li) : Ch' E σ (l :: c) ↔ Lh E σ l ∨ Ch' E σ c := by simp [Ch']
variable (s t a b c r k j : Tt)
@[simp] theorem lh_eq : Lh E σ (eq s t) ↔ s.val E σ = t.val E σ := by simp [Lh, eq]
@[simp] theorem lh_ne : Lh E σ (ne s t) ↔ s.val E σ ≠ t.val E σ := by simp [Lh, ne]
@[simp] theorem lh_lt : Lh E σ (lt s t) ↔ E (s.val E σ) (t.val E σ) = 1 := by simp [Lh, lt, val]
@[simp] theorem lh_nl : Lh E σ (nl s t) ↔ E (s.val E σ) (t.val E σ) ≠ 1 := by simp [Lh, nl, val]
@[simp] theorem val_v (i : ℕ) : (v i).val E σ = σ i := rfl
@[simp] theorem val_z : Tt.z.val E σ = 0 := rfl
@[simp] theorem val_s : (Tt.s t).val E σ = t.val E σ + 1 := rfl
@[simp] theorem val_ch : (xc s t).val E σ = E (s.val E σ) (t.val E σ) := rfl
@[simp] theorem val_co : (cT s t).val E σ = cons (s.val E σ) (t.val E σ) := rfl
@[simp] theorem val_np : (nT k j).val E σ = Ram.np (k.val E σ) (j.val E σ) := rfl
@[simp] theorem val_ad (s t : Tt) : (Tt.ad s t).val E σ = s.val E σ + t.val E σ := rfl
theorem val_numT (k : ℕ) : (numT k).val E σ = L k := by
  induction k with
  | zero => simp [numT, L]
  | succ k h => rw [numT, val_s, h]; simp [L]
theorem val_ct (e : Pg) : (ct e).val E σ = cd e := by induction e <;> simp_all [ct, cd, val_numT]
@[simp] theorem val_up (t : Tt) : (up2 t).val E σ = t.val E σ + (1 + 1) := add_assoc _ _ _
@[simp] theorem val_en (e : Pg) (t : Tt) : (en e t).val E σ = E (cons (cd e) (t.val E σ)) 0 := by simp [en, val_ct]
end
/-! ### The clauses hold -/

/-- The entries of the table. -/
theorem chi_tab (p : 𝔐.N) : chi p 0 = tab p + (1 + 1) := by
  have h : ¬ (Vn p ∧ Vn (0 : 𝔐.N) ∧ vLt p 0) := fun h => by
    have := cC_zero_le p
    rw [cC_swap, show cC p 0 = .lt from h.2.2] at this; exact this rfl
  rw [chi, if_neg h, if_pos rfl]
theorem chi_en {e : Pg} (h : e ∈ pgs) (x : 𝔐.N) : chi (cons (cd e) x) 0 = evl Fs x e + (1 + 1) := by rw [chi_tab, tab_cd h]
theorem sub_sub {e q : Pg} (h : e ∈ Pg.sub q) : ∀ {r}, r ∈ Pg.sub e → r ∈ Pg.sub q := by
  intro r hr
  induction q <;> rcases List.mem_cons.mp (show e ∈ _ :: _ from h) with rfl | k <;> first | exact hr | (simp only [Pg.sub, List.mem_cons, List.mem_append, List.not_mem_nil] at k ⊢) <;> tauto
theorem pgs_sub {e r : Pg} (h : e ∈ pgs) (hr : r ∈ Pg.sub e) : r ∈ pgs := by
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h; exact List.mem_flatMap.mpr ⟨j, hj, sub_sub h hr⟩
/-- Only the functions with numbers below 12 are called. -/
def Pg.jok : Pg → Bool | .f j _ => decide (j < 12) | _ => true
set_option maxRecDepth 100000 in
theorem jok_pgs : ∀ e ∈ pgs, Pg.jok e = true := List.all_eq_true.mp (by decide)
theorem two_inj {a b : 𝔐.N} : a + (1 + 1) = b + (1 + 1) ↔ a = b := add_left_inj _
theorem lt_succ_add (a b : 𝔐.N) : a < a + b + 1 := (le_self_add : a ≤ a + b).trans_lt (lt_succ_self _)
theorem np_fst (k j : 𝔐.N) : hd (Ram.np k j + 1) = 0 ∧ tl (Ram.np k j + 1) = 0 := by
  have h : ¬ ∃ x y, Ram.np k j = pair x y := fun ⟨x, y, h⟩ => Ram.np_not x y k j h.symm
  rw [hd, tl, pd_succ, fst_none h, snd_none h]; exact ⟨rfl, rfl⟩
/-- **The clauses for the table hold.** -/
theorem sat_cl {e : Pg} (h : e ∈ pgs) (σ : ℕ → 𝔐.N) : ∀ c ∈ Tt.cl e, Ch' chi σ c := by
  have m {r : Pg} (hr : r ∈ Pg.sub e) := chi_en (pgs_sub h hr) (σ 0)
  have me := chi_en h (σ 0)
  cases e with
  | a => simp [Tt.cl, Tt.is, me, evl]
  | n k => simp [Tt.cl, Tt.is, me, evl, val_numT]
  | s e => simp only [Tt.cl, List.forall_mem_singleton, Tt.is, Tt.no, ch_cons, ch_nil, lh_eq, lh_ne, val_up, val_en, val_v, val_s, me, m (r := e) (by simp [Pg.sub, mem_sub]), evl, ne_eq, two_inj, add_left_inj]; tauto
  | p e =>
    simp only [Tt.cl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Tt.is, Tt.no, ch_cons, ch_nil, lh_eq, lh_ne, val_up, val_en, val_v, val_s, val_z, me, m (r := e) (by simp [Pg.sub, mem_sub]), evl, ne_eq, two_inj, or_false]
    exact ⟨or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h, pd_zero], or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h, pd_succ]⟩
  | c e q =>
    simp only [Tt.cl, List.forall_mem_singleton, Tt.is, Tt.no, ch_cons, ch_nil, lh_eq, lh_ne, val_up, val_en, val_v, val_co, me, m (r := e) (by simp [Pg.sub, mem_sub]), m (r := q) (by simp [Pg.sub, mem_sub]), evl, ne_eq, two_inj, or_false]
    by_cases a : evl Fs (σ 0) e = σ 1
    · by_cases b : evl Fs (σ 0) q = σ 2; exacts [.inr (.inr (by rw [a, b])), .inr (.inl b)]
    · exact .inl a
  | h e =>
    simp only [Tt.cl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Tt.is, Tt.no, ch_cons, ch_nil, lh_eq, lh_ne, val_up, val_en, val_v, val_s, val_z, val_co, val_np, me, m (r := e) (by simp [Pg.sub, mem_sub]), evl, ne_eq, two_inj, or_false]
    exact ⟨or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h]; exact le_antisymm (hd_le 0) _root_.zero_le, or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h, hd_cons], or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h, (np_fst _ _).1]⟩
  | t e =>
    simp only [Tt.cl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Tt.is, Tt.no, ch_cons, ch_nil, lh_eq, lh_ne, val_up, val_en, val_v, val_s, val_z, val_co, val_np, me, m (r := e) (by simp [Pg.sub, mem_sub]), evl, ne_eq, two_inj, or_false]
    exact ⟨or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h]; exact le_antisymm (tl_le 0) _root_.zero_le, or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h, tl_cons], or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h, (np_fst _ _).2]⟩
  | l x1 x2 x3 x4 =>
    simp only [Tt.cl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Tt.is, Tt.no, ch_cons, ch_nil, lh_eq, lh_ne, val_up, val_en, val_v, val_s, val_ad, me, m (r := x1) (by simp [Pg.sub, mem_sub]), m (r := x2) (by simp [Pg.sub, mem_sub]), m (r := x3) (by simp [Pg.sub, mem_sub]), m (r := x4) (by simp [Pg.sub, mem_sub]), evl, ne_eq, two_inj, or_false]
    refine ⟨or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun k => or_iff_not_imp_left.mpr fun i => ?_, or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun k => or_iff_not_imp_left.mpr fun i => ?_⟩
    · rw [not_not.mp h, not_not.mp k, if_pos (lt_succ_add _ _), not_not.mp i]
    · rw [not_not.mp h, not_not.mp k, if_neg (not_lt.mpr le_self_add), not_not.mp i]
  | f j e =>
    have hj : j < 12 := of_decide_eq_true (jok_pgs _ h)
    simp only [Tt.cl, List.forall_mem_singleton, Tt.is, Tt.no, ch_cons, ch_nil, lh_eq, lh_ne, val_up, val_en, val_v, me, m (r := e) (by simp [Pg.sub, mem_sub]), chi_en (bd_mem hj), ← fs_bd, evl, ne_eq, two_inj, or_false]
    by_cases a : evl Fs (σ 0) e = σ 1
    · rw [a]; by_cases b : Fs j (σ 1) = σ 2; exacts [.inr (.inr b), .inr (.inl b)]
    · exact .inl a
theorem chi_lt (x y : 𝔐.N) : chi (cons (cd (bd 11)) (cons x y)) 0 = ind (Vn x ∧ Vn y ∧ vLt x y) + (1 + 1) := by rw [chi_tab, tab_lt]
/-- **χ satisfies the clauses.** -/
theorem sat_chi : Sat (chi : 𝔐.N → 𝔐.N → 𝔐.N) := by
  unfold Sat cla
  simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨fun c hc σ => ?_, fun σ => ?_, fun σ => ?_, fun σ => ?_, fun σ => ?_, fun σ => ?_, fun σ => ?_⟩
  · obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc; exact sat_cl he σ c hc
  · simp only [ch_cons, ch_nil, or_false, lh_ne, lh_lt, val_en, val_up, val_co, val_v, val_s, val_z, chi_lt, ne_eq, two_inj, _root_.zero_add, ind_one, chi_one]; tauto
  · simp only [ch_cons, ch_nil, or_false, lh_ne, lh_nl, val_en, val_up, val_co, val_v, val_z, chi_lt, ne_eq, two_inj, chi_one]
    by_cases h : Vn (σ 0) ∧ Vn (σ 1) ∧ vLt (σ 0) (σ 1)
    · exact .inl (by rw [ind, if_pos h]; exact one_ne)
    · exact .inr h
  · simp only [ch_cons, ch_nil, or_false, lh_eq, val_en, val_up, val_co, val_v, val_s, val_z, val_ch, chi_lt, two_inj, _root_.zero_add, ind_one]
    by_cases h : Vn (σ 0) ∧ Vn (σ 1 + 1) ∧ vLt (σ 0) (σ 1 + 1)
    · exact .inl h
    · exact .inr (by rw [chi, if_neg h, if_neg (succ_ne_zero _)])
  · simp only [ch_cons, ch_nil, or_false, lh_eq, lh_ne, val_v, val_ch]
    by_cases a : σ 0 = σ 1
    · by_cases b : σ 2 = σ 3; exacts [.inr (.inr (by rw [a, b])), .inr (.inl b)]
    · exact .inl a
  · simp only [ch_cons, ch_nil, or_false, lh_nl, val_v, ne_eq, chi_one]; exact fun h => vLt_irr h.2.2
  · simp only [ch_cons, ch_nil, or_false, lh_nl, lh_lt, val_v, ne_eq, chi_one]
    by_cases h : Vn (σ 0) ∧ Vn (σ 1) ∧ vLt (σ 0) (σ 1)
    · by_cases k : Vn (σ 1) ∧ Vn (σ 2) ∧ vLt (σ 1) (σ 2)
      · exact .inr (.inr ⟨h.1, k.2.1, vLt_tr h.2.2 k.2.2⟩)
      · exact .inr (.inl k)
    · exact .inl h

/-! ### Codes -/

/-- The code of a term; the variable v i is the free number variable i. -/
def tc : Tt → 𝔐.N
  | .v i => fv (L i) | .z => cst 0 | .s x => Sc (tc x) | .ad x y => Ad (tc x) (tc y) | .mu x y => Mu (tc x) (tc y) | .xc x y => Ch (tc x) (tc y)
/-- The code of an equation or inequation, of a clause, of a list of clauses. -/
def lc (l : Tt.Li) : 𝔐.N := if l.1 then Eq' (tc l.2.1) (tc l.2.2) else Ne' (tc l.2.1) (tc l.2.2)
def cc (c : List Tt.Li) : 𝔐.N := c.foldr (fun l x => cons (lc l) x) 0
def kc (k : List (List Tt.Li)) : 𝔐.N := k.foldr (fun c x => cons (cc c) x) 0
theorem tm_tc (t : Tt) : Tm 0 (tc t : 𝔐.N) := by induction t <;> simp_all [tc]
theorem ev_tc (ρ : 𝔐.N) (t : Tt) : ev ρ (tc t) = cst (t.val chi fun i => get ρ (fv (L i))) := by
  induction t with
  | v i => exact ev_fv ρ _
  | z => exact ev_cst ρ 0
  | s x h => exact ev_Sc h
  | ad x y h k => exact ev_Ad h k
  | mu x y h k => exact ev_Mu h k
  | xc x y h k => exact ev_Ch h k
theorem mem_cc {c : List Tt.Li} {X : 𝔐.N} : Mem X (cc c) ↔ ∃ l ∈ c, X = lc l := by
  induction c with
  | nil => simp [cc]
  | cons l c h => rw [show cc (l :: c) = cons (lc l) (cc c : 𝔐.N) from rfl, mem_cons, h]; simp
theorem mem_kc {k : List (List Tt.Li)} {G : 𝔐.N} : Mem G (kc k) ↔ ∃ c ∈ k, G = cc c := by
  induction k with
  | nil => simp [kc]
  | cons l c h => rw [show kc (l :: c) = cons (cc l) (kc c : 𝔐.N) from rfl, mem_cons, h]; simp
theorem tru_lc (ρ : 𝔐.N) (l : Tt.Li) : Tru (ev ρ (lc l)) ↔ Lh chi (fun i => get ρ (fv (L i))) l := by
  obtain ⟨b, s, t⟩ := l; cases b
  · simp [lc, Lh, ev_tc]
  · simp [lc, Lh, ev_tc]
/-- **The clauses are valid sequents.** -/
theorem val_cla : Val (kc cla : 𝔐.N) := fun G m ρ => by
  obtain ⟨c, hc, rfl⟩ := mem_kc.mp m
  obtain ⟨l, hl, h⟩ := sat_chi c hc fun i => get ρ (fv (L i))
  exact ⟨lc l, mem_cc.mpr ⟨l, hl, rfl⟩, (tru_lc ρ l).mpr h⟩

/-- The sequent "the constant n + 1 is S of the constant n". -/
def nsq (n : 𝔐.N) : 𝔐.N := cons (Eq' (cst (n + 1)) (Sc (cst n))) 0
theorem fn_nsq : Fn fun v : Fin 1 → 𝔐.N => nsq (v 0) := by unfold nsq cst; gdd
open Classical in
theorem vK_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then kc cla else cons (nsq (pd x)) (F (pd x)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then kc cla else cons (nsq (pd x)) (ent s (pd x))) (by ddd [fn_nsq.app1])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]
  by_cases x0 : x = 0
  · simp [x0]
  · rw [if_neg x0, if_neg x0, val _ (pd_lt x0)]
/-- **The list V**: the clauses, and that the constant n + 1 is S of the constant n, for all n < K. -/
noncomputable def VK (K : 𝔐.N) : 𝔐.N := vK_ex.choose K
theorem fn_VK : Fn fun v : Fin 1 → 𝔐.N => VK (v 0) := vK_ex.choose_spec.1
open Classical in
theorem VK_def (x : 𝔐.N) : VK x = if x = 0 then kc cla else cons (nsq (pd x)) (VK (pd x)) := vK_ex.choose_spec.2 x
theorem VK_zero : VK (0 : 𝔐.N) = kc cla := by rw [VK_def, if_pos rfl]
theorem VK_succ (K : 𝔐.N) : VK (K + 1) = cons (nsq K) (VK K) := by rw [VK_def, if_neg (succ_ne_zero _), pd_succ]
/-- **What is in V.** -/
theorem mem_VK {G K : 𝔐.N} : Mem G (VK K) ↔ Mem G (kc cla) ∨ ∃ n, n < K ∧ G = nsq n := by
  suffices H : ∀ G, Mem G (VK K) ↔ Mem G (kc cla) ∨ ∃ n, n < K ∧ G = nsq n from H G
  refine RCA0.pi_induction (P := fun K => ∀ G, Mem G (VK K) ↔ Mem G (kc cla) ∨ ∃ n, n < K ∧ G = nsq n) ?_ (fun G => ?_) (fun K h G => ?_) K
  · exact Pi1.mk (R := fun v G => Mem G (VK (v 0)) ↔ Mem G (kc cla) ∨ ∃ n, n < v 0 ∧ G = nsq n) (by gdd [sig_mem.ap2, fn_VK.app1, fn_nsq.app1])
  · rw [VK_zero]; simp
  · rw [VK_succ, mem_cons, h G]
    constructor
    · rintro (rfl | h | ⟨n, l, rfl⟩)
      exacts [.inr ⟨K, lt_succ_self K, rfl⟩, .inl h, .inr ⟨n, l.trans (lt_succ_self K), rfl⟩]
    · rintro (h | ⟨n, l, rfl⟩)
      · exact .inr (.inl h)
      · rcases (lt_succ _ _).mp l with l | rfl
        exacts [.inr (.inr ⟨n, l, rfl⟩), .inl rfl]
/-- **V is a list of valid sequents.** -/
theorem val_VK (K : 𝔐.N) : Val (VK K) := fun G m ρ => by
  rcases mem_VK.mp m with m | ⟨n, -, rfl⟩
  · exact val_cla G m ρ
  · exact ⟨_, mem_cons.mpr (.inl rfl), by rw [ev_Eq, ev_cst, ev_Sc (ev_cst ρ n), tru_Eq]⟩
end LogicUnity.CrossRepo.WeakBase.Ras
