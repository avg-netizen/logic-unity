import RoadWeakBaseRacRed
import LogicUnity.CrossRepo.RoadWeakBaseLopSen

/-!
# WEAK BASE: the list V for the order of the canonical codes, as sequents of S + TI along codes, in every model of RCA₀

* `Tt`: terms in 0, S, +, ·, χ and variables, as a data type of Lean; `tc` is the code of such a term, `val E σ` its value. A clause is a list of equations and inequations.
* `cla`: five clauses with variables: congruence of χ, its values are 0 and 1, and ≺ is a linear order. `sat_chi`: they hold.
* **`VK K`**: these clauses, and for all p < K: "the constant p + 1 is S of the constant p" and, for p the pair of m and n, **the sequent `dsq p`: "m ≺ n" if the code m is before the code n, else "not m ≺ n"**. So V holds the true
  closed instances of ≺, not the rules by which codes are compared; that is a computable list. **`val_VK`**: it is a list of valid sequents.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rac
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐]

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
/-- An equation (true) or an inequation (false). -/
abbrev Li := Bool × Tt × Tt
def eq (s t : Tt) : Li := (true, s, t)
def ne (s t : Tt) : Li := (false, s, t)
/-- x ≺ y and ¬ x ≺ y. -/
def lt (s t : Tt) : Li := (true, .xc s t, .s .z)
def nl (s t : Tt) : Li := (false, .xc s t, .s .z)
end Tt
open Tt in
/-- **The clauses for ≺**: congruence of χ; its values are 0 and 1; ≺ is irreflexive and transitive; any two numbers that have a larger one are comparable or equal. (Each canonical code has a larger one.) -/
def cla : List (List Li) :=
  let a := v 0; let b := v 1; let c := v 2; let d := v 3
  [[ne a b, ne c d, eq (xc a c) (xc b d)], [eq (xc a b) z, lt a b], [nl a a], [nl a b, nl b c, lt a c], [nl a c, nl b d, lt a b, eq a b, lt b a]]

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
end
/-- **χ satisfies the clauses.** -/
theorem sat_chi : Sat (chi : 𝔐.N → 𝔐.N → 𝔐.N) := by
  unfold Sat cla
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ch_cons, ch_nil, or_false, lh_eq, lh_ne, lh_lt, lh_nl, val_v, val_z, val_ch, ne_eq, chi_one]
  refine ⟨fun σ => ?_, fun σ => ?_, fun σ h => kLt_irr h.2.2, fun σ => ?_, fun σ => ?_⟩
  · by_cases a : σ 0 = σ 1
    · by_cases b : σ 2 = σ 3; exacts [.inr (.inr (by rw [a, b])), .inr (.inl b)]
    · exact .inl a
  · unfold chi; split_ifs with h; exacts [.inr h, .inl rfl]
  · by_cases h : Kn (σ 0) ∧ Kn (σ 1) ∧ kLt (σ 0) (σ 1)
    · by_cases k : Kn (σ 1) ∧ Kn (σ 2) ∧ kLt (σ 1) (σ 2)
      · exact .inr (.inr ⟨h.1, k.2.1, kLt_tr h.2.2 k.2.2⟩)
      · exact .inr (.inl k)
    · exact .inl h
  · by_cases h : Kn (σ 0)
    · by_cases k : Kn (σ 1)
      · rcases cod_total h k with l | l | l
        exacts [.inr (.inr (.inl ⟨h, k, l⟩)), .inr (.inr (.inr (.inl l))), .inr (.inr (.inr (.inr ⟨k, h, l⟩)))]
      · exact .inr (.inl fun c => k c.1)
    · exact .inl fun c => h c.1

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
/-- **The sequent "m ≺ n" if this is true, else "not m ≺ n"**, for the constants m, n; p is the pair. -/
noncomputable def dsq (p : 𝔐.N) : 𝔐.N := cons (if chi (fst p) (snd p) = 1 then Lt' (cst (fst p)) (cst (snd p)) else Nt' (cst (fst p)) (cst (snd p))) 0
theorem fn_dsq : Fn fun v : Fin 1 → 𝔐.N => dsq (v 0) := by unfold dsq cst; gdd [fn_chi.app2]
attribute [local irreducible] nsq dsq kc in
open Classical in
theorem vK_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then kc cla else cons (nsq (pd x)) (cons (dsq (pd x)) (F (pd x))) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then kc cla else cons (nsq (pd x)) (cons (dsq (pd x)) (ent s (pd x)))) (by ddd [fn_nsq.app1, fn_dsq.app1])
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
theorem VK_def (x : 𝔐.N) : VK x = if x = 0 then kc cla else cons (nsq (pd x)) (cons (dsq (pd x)) (VK (pd x))) := vK_ex.choose_spec.2 x
theorem VK_zero : VK (0 : 𝔐.N) = kc cla := by rw [VK_def, if_pos rfl]
theorem VK_succ (K : 𝔐.N) : VK (K + 1) = cons (nsq K) (cons (dsq K) (VK K)) := by rw [VK_def, if_neg (succ_ne_zero _), pd_succ]
/-- **What is in V.** -/
theorem mem_VK {G K : 𝔐.N} : Mem G (VK K) ↔ Mem G (kc cla) ∨ ∃ n, n < K ∧ (G = nsq n ∨ G = dsq n) := by
  suffices H : ∀ G, Mem G (VK K) ↔ Mem G (kc cla) ∨ ∃ n, n < K ∧ (G = nsq n ∨ G = dsq n) from H G
  refine RCA0.pi_induction (P := fun K => ∀ G, Mem G (VK K) ↔ Mem G (kc cla) ∨ ∃ n, n < K ∧ (G = nsq n ∨ G = dsq n)) ?_ (fun G => ?_) (fun K h G => ?_) K
  · exact Pi1.mk (R := fun v G => Mem G (VK (v 0)) ↔ Mem G (kc cla) ∨ ∃ n, n < v 0 ∧ (G = nsq n ∨ G = dsq n)) (by gdd [sig_mem.ap2, fn_VK.app1, fn_nsq.app1, fn_dsq.app1])
  · rw [VK_zero]; simp
  · rw [VK_succ, mem_cons, mem_cons, h G]
    constructor
    · rintro (rfl | rfl | h | ⟨n, l, h⟩)
      exacts [.inr ⟨K, lt_succ_self K, .inl rfl⟩, .inr ⟨K, lt_succ_self K, .inr rfl⟩, .inl h, .inr ⟨n, l.trans (lt_succ_self K), h⟩]
    · rintro (g | ⟨n, l, g⟩)
      · exact .inr (.inr (.inl g))
      · rcases (lt_succ _ _).mp l with l | rfl
        exacts [.inr (.inr (.inr ⟨n, l, g⟩)), g.imp id .inl]
/-- **V is a list of valid sequents.** -/
theorem val_VK (K : 𝔐.N) : Val (VK K) := fun G m ρ => by
  rcases mem_VK.mp m with m | ⟨n, -, rfl | rfl⟩
  · exact val_cla G m ρ
  · exact ⟨_, mem_cons.mpr (.inl rfl), by rw [ev_Eq, ev_cst, ev_Sc (ev_cst ρ n), tru_Eq]⟩
  · refine ⟨_, mem_cons.mpr (.inl rfl), ?_⟩
    split_ifs with h
    · exact (tru_Lt (ev_cst ρ _) (ev_cst ρ _)).mpr (chi_one.mp h)
    · exact (tru_Nt (ev_cst ρ _) (ev_cst ρ _)).mpr fun c => h (chi_one.mpr c)
end LogicUnity.CrossRepo.WeakBase.Rac
