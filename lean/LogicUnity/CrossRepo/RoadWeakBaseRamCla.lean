import LogicUnity.CrossRepo.RoadWeakBaseRamAx
import LogicUnity.CrossRepo.RoadWeakBaseRamSen

/-!
# WEAK BASE: the list V of the clauses for ≺ as sequents of S + TI, in every model of RCA₀

* `Tt`: terms in 0, S, +, ·, χ and variables, as a data type of Lean; `tc` is the code of such a term in the language of S + TI, `val E σ` its value. A clause is a list of equations and inequations.
* **`cla`**: the finite list of the clauses, 48 of them ("if a is a notation" makes two of one). `Sat E`: they hold for E in the place of χ. **`sat_iff`**: this is `Ax E` of `RoadWeakBaseRamAx`. So **`sat_chi`**, and **`sat_unique`**: no other function of the model satisfies them.
* **`VK K`**: the code of the list of these clauses, and of "the constant n + 1 is S of the constant n" for n < K. (S + TI has a constant for each number, and the rule for transfinite induction up to N speaks of the constant N; no finite list
  can say what all constants are.) **`val_VK`**: it is a list of valid sequents.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ram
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
/-- The codes of pairs, of φ(a,b,c) + r and φ(a,b,c), and `np k j`, as terms. -/
def cT (s t : Tt) : Tt := .s (.ad (.mu (.ad s t) (.ad s t)) s)
def tT (a b c r : Tt) : Tt := cT (cT a (cT b c)) r
def pT (a b c : Tt) : Tt := tT a b c z
def nT (k j : Tt) : Tt := .ad (.ad (.mu (.s (.ad k j)) (.s (.ad k j))) (.s (.ad k j))) (.s k)
/-- An equation (true) or an inequation (false). -/
abbrev Li := Bool × Tt × Tt
def eq (s t : Tt) : Li := (true, s, t)
def ne (s t : Tt) : Li := (false, s, t)
/-- x ≺ y and ¬ x ≺ y. -/
def lt (s t : Tt) : Li := (true, .xc s t, .s .z)
def nl (s t : Tt) : Li := (false, .xc s t, .s .z)
/-- "If a is a notation, then c": two clauses. The same for a and b: four. -/
def wN (a : Tt) (c : List Li) : List (List Li) := [ne a z :: c, nl z a :: c]
def wM (a b : Tt) (c : List Li) : List (List Li) := wN a (ne b z :: c) ++ wN a (nl z b :: c)
end Tt
open Tt in
/-- **The clauses for ≺.** The variables a, b, c, r, a', b', c', r' are v 0 to v 7. The names are those of `Ax`. -/
def cla : List (List Li) :=
  let a := v 0; let b := v 1; let c := v 2; let r := v 3; let a' := v 4; let b' := v 5; let c' := v 6; let r' := v 7
  let P := pT a b c; let P' := pT a' b' c'; let X := tT a b c r; let X' := tT a' b' c' r'; let Q := pT a b' c'
  -- χ is a function with the values 0 and 1; ≺ is a linear order on its field
  [[ne a b, ne c r, eq (xc a c) (xc b r)], [eq (xc a b) z, lt a b], [nl a a], [nl a b, nl b c, lt a c], [nl z a, nl z b, lt a b, eq a b, lt b a], [nl a b, lt z b], [nl a b, eq a z, lt z a],
  -- what a notation φ(a,b,c) + r is
  [nl z X, lt a P], [nl z X, lt b P], [nl z X, lt c P], [nl z X, eq r z, lt z r], [nl z (tT a b c X'), nl P P'], [nl z P, nl z X', lt P P', lt z (tT a b c X')]] ++
  -- when φ(a,b,c) is one
  wN a [lt z (pT a z z)] ++ wN a [nl z X', eq r' z, lt z (pT a X' z)] ++ wN a [nl z P', lt a a', lt z (pT a P' z)] ++ [[nl a a', nl z (pT a P' z)]] ++
  wM a b [nl z X', eq r' z, lt z (pT a b X')] ++ wM a b [nl z P', nl a a', lt b P', lt z (pT a b P')] ++ wM a b [nl z Q, lt b b', lt z (pT a b Q)] ++ wM a b [nl z P', nl a' a, lt z (pT a b P')] ++
  [[nl a a', nl b P', nl z (pT a b P')], [nl b b', nl z (pT a b Q)],
  -- the comparison
  [nl z P, nl a a', nl b P', nl c P', lt P P'], [nl z P, nl b b', nl c Q, lt P Q], [nl z P, nl z (pT a b c'), nl c c', lt P (pT a b c')], [nl z X, nl z X', nl P P', lt X X'],
  [nl z X, nl z (tT a b c r'), nl r r', lt X (tT a b c r')],
  -- all other numbers are no notations
  [nl z (.s (nT a b))], [nl z (cT z a)], [nl z (cT (.s (nT a b)) c)], [nl z (cT (cT a z) b)], [nl z (cT (cT a (.s (nT b c))) r)]]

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
@[simp] theorem val_tv : (tT a b c r).val E σ = WeakBase.tv (a.val E σ) (b.val E σ) (c.val E σ) (r.val E σ) := rfl
@[simp] theorem val_p : (pT a b c).val E σ = p3 (a.val E σ) (b.val E σ) (c.val E σ) := rfl
@[simp] theorem val_np : (nT k j).val E σ = Ram.np (k.val E σ) (j.val E σ) := rfl
theorem all_wN {a : Tt} {c : List Li} : (∀ d ∈ wN a c, ∀ σ : ℕ → 𝔐.N, Ch' E σ d) ↔ ∀ σ : ℕ → 𝔐.N, Nn E (a.val E σ) → Ch' E σ c := by
  simp only [wN, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ch_cons, lh_ne, lh_nl, val_z, Nn, ← forall_and]
  exact forall_congr' fun σ => by tauto
theorem all_wM {a b : Tt} {c : List Li} : (∀ d ∈ wM a b c, ∀ σ : ℕ → 𝔐.N, Ch' E σ d) ↔ ∀ σ : ℕ → 𝔐.N, Nn E (a.val E σ) → Nn E (b.val E σ) → Ch' E σ c := by
  simp only [wM, List.forall_mem_append, all_wN, ← forall_and, ch_cons, lh_ne, lh_nl, val_z]
  exact forall_congr' fun σ => by unfold Nn; tauto
end
/-- Eight values. -/
def f8 (a b c r a' b' c' r' : 𝔐.N) : ℕ → 𝔐.N | 0 => a | 1 => b | 2 => c | 3 => r | 4 => a' | 5 => b' | 6 => c' | 7 => r' | _ => 0
/-- **The list says what `Ax` says.** -/
theorem sat_iff {E : 𝔐.N → 𝔐.N → 𝔐.N} : Sat E ↔ Ax E := by
  unfold Sat cla
  simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, all_wN, all_wM, ch_cons, ch_nil, or_false,
    lh_eq, lh_ne, lh_lt, lh_nl, val_v, val_z, val_s, val_ch, val_co, val_tv, val_p, val_np, and_assoc]
  constructor
  · rintro ⟨-, h_two, h_irr, h_tr, h_lin, h_fl, h_fr, h_pa, h_pb, h_pc, h_pr, h_dec, h_add, h_nz, h_nb1, h_nb2, h_nb3, h_nc1, h_nc2, h_nc3, h_nc4, h_nc5, h_nc6, h_l1, h_l2, h_l3, h_t1, h_t2, h_j1, h_j2, h_j3, h_j4, h_j5⟩
    exact {
      two u0 u1 := by have := h_two (f8 u0 u1 0 0 0 0 0 0); simp only [f8] at this; tauto
      irr u0 := by have := h_irr (f8 u0 0 0 0 0 0 0 0); simp only [f8] at this; tauto
      tr u0 u1 u2 := by have := h_tr (f8 u0 u1 u2 0 0 0 0 0); simp only [f8] at this; tauto
      lin u0 u1 := by have := h_lin (f8 u0 u1 0 0 0 0 0 0); simp only [f8] at this; tauto
      fl u0 u1 := by have := h_fl (f8 u0 u1 0 0 0 0 0 0); simp only [f8] at this; tauto
      fr u0 u1 := by have := h_fr (f8 u0 u1 0 0 0 0 0 0); simp only [f8] at this; tauto
      pa u0 u1 u2 u3 := by have := h_pa (f8 u0 u1 u2 u3 0 0 0 0); simp only [f8] at this; tauto
      pb u0 u1 u2 u3 := by have := h_pb (f8 u0 u1 u2 u3 0 0 0 0); simp only [f8] at this; tauto
      pc u0 u1 u2 u3 := by have := h_pc (f8 u0 u1 u2 u3 0 0 0 0); simp only [f8] at this; tauto
      pr u0 u1 u2 u3 := by have := h_pr (f8 u0 u1 u2 u3 0 0 0 0); simp only [f8] at this; tauto
      dec u0 u1 u2 u4 u5 u6 u7 := by have := h_dec (f8 u0 u1 u2 0 u4 u5 u6 u7); simp only [f8] at this; tauto
      add u0 u1 u2 u4 u5 u6 u7 := by have := h_add (f8 u0 u1 u2 0 u4 u5 u6 u7); simp only [f8] at this; tauto
      nz u0 := by have := h_nz (f8 u0 0 0 0 0 0 0 0); simp only [f8] at this; tauto
      nb1 u0 u4 u5 u6 u7 := by have := h_nb1 (f8 u0 0 0 0 u4 u5 u6 u7); simp only [f8] at this; tauto
      nb2 u0 u4 u5 u6 := by have := h_nb2 (f8 u0 0 0 0 u4 u5 u6 0); simp only [f8] at this; tauto
      nb3 u0 u4 u5 u6 := by have := h_nb3 (f8 u0 0 0 0 u4 u5 u6 0); simp only [f8] at this; tauto
      nc1 u0 u1 u4 u5 u6 u7 := by have := h_nc1 (f8 u0 u1 0 0 u4 u5 u6 u7); simp only [f8] at this; tauto
      nc2 u0 u1 u4 u5 u6 := by have := h_nc2 (f8 u0 u1 0 0 u4 u5 u6 0); simp only [f8] at this; tauto
      nc3 u0 u1 u5 u6 := by have := h_nc3 (f8 u0 u1 0 0 0 u5 u6 0); simp only [f8] at this; tauto
      nc4 u0 u1 u4 u5 u6 := by have := h_nc4 (f8 u0 u1 0 0 u4 u5 u6 0); simp only [f8] at this; tauto
      nc5 u0 u1 u4 u5 u6 := by have := h_nc5 (f8 u0 u1 0 0 u4 u5 u6 0); simp only [f8] at this; tauto
      nc6 u0 u1 u5 u6 := by have := h_nc6 (f8 u0 u1 0 0 0 u5 u6 0); simp only [f8] at this; tauto
      l1 u0 u1 u2 u4 u5 u6 := by have := h_l1 (f8 u0 u1 u2 0 u4 u5 u6 0); simp only [f8] at this; tauto
      l2 u0 u1 u2 u5 u6 := by have := h_l2 (f8 u0 u1 u2 0 0 u5 u6 0); simp only [f8] at this; tauto
      l3 u0 u1 u2 u6 := by have := h_l3 (f8 u0 u1 u2 0 0 0 u6 0); simp only [f8] at this; tauto
      t1 u0 u1 u2 u3 u4 u5 u6 u7 := by have := h_t1 (f8 u0 u1 u2 u3 u4 u5 u6 u7); simp only [f8] at this; tauto
      t2 u0 u1 u2 u3 u7 := by have := h_t2 (f8 u0 u1 u2 u3 0 0 0 u7); simp only [f8] at this; tauto
      j1 u0 u1 := by have := h_j1 (f8 u0 u1 0 0 0 0 0 0); simp only [f8] at this; tauto
      j2 u0 := by have := h_j2 (f8 u0 0 0 0 0 0 0 0); simp only [f8] at this; tauto
      j3 u0 u1 u2 := by have := h_j3 (f8 u0 u1 u2 0 0 0 0 0); simp only [f8] at this; tauto
      j4 u0 u1 := by have := h_j4 (f8 u0 u1 0 0 0 0 0 0); simp only [f8] at this; tauto
      j5 u0 u1 u2 u3 := by have := h_j5 (f8 u0 u1 u2 u3 0 0 0 0); simp only [f8] at this; tauto
    }
  · intro h
    refine ⟨fun σ => ?_, fun σ => by have := h.two (σ 0) (σ 1); tauto,
      fun σ => by have := h.irr (σ 0); tauto,
      fun σ => by have := h.tr (σ 0) (σ 1) (σ 2); tauto,
      fun σ => by have := h.lin (σ 0) (σ 1); tauto,
      fun σ => by have := h.fl (σ 0) (σ 1); tauto,
      fun σ => by have := h.fr (σ 0) (σ 1); tauto,
      fun σ => by have := h.pa (σ 0) (σ 1) (σ 2) (σ 3); tauto,
      fun σ => by have := h.pb (σ 0) (σ 1) (σ 2) (σ 3); tauto,
      fun σ => by have := h.pc (σ 0) (σ 1) (σ 2) (σ 3); tauto,
      fun σ => by have := h.pr (σ 0) (σ 1) (σ 2) (σ 3); tauto,
      fun σ => by have := h.dec (σ 0) (σ 1) (σ 2) (σ 4) (σ 5) (σ 6) (σ 7); tauto,
      fun σ => by have := h.add (σ 0) (σ 1) (σ 2) (σ 4) (σ 5) (σ 6) (σ 7); tauto,
      fun σ => by have := h.nz (σ 0); tauto,
      fun σ => by have := h.nb1 (σ 0) (σ 4) (σ 5) (σ 6) (σ 7); tauto,
      fun σ => by have := h.nb2 (σ 0) (σ 4) (σ 5) (σ 6); tauto,
      fun σ => by have := h.nb3 (σ 0) (σ 4) (σ 5) (σ 6); tauto,
      fun σ => by have := h.nc1 (σ 0) (σ 1) (σ 4) (σ 5) (σ 6) (σ 7); tauto,
      fun σ => by have := h.nc2 (σ 0) (σ 1) (σ 4) (σ 5) (σ 6); tauto,
      fun σ => by have := h.nc3 (σ 0) (σ 1) (σ 5) (σ 6); tauto,
      fun σ => by have := h.nc4 (σ 0) (σ 1) (σ 4) (σ 5) (σ 6); tauto,
      fun σ => by have := h.nc5 (σ 0) (σ 1) (σ 4) (σ 5) (σ 6); tauto,
      fun σ => by have := h.nc6 (σ 0) (σ 1) (σ 5) (σ 6); tauto,
      fun σ => by have := h.l1 (σ 0) (σ 1) (σ 2) (σ 4) (σ 5) (σ 6); tauto,
      fun σ => by have := h.l2 (σ 0) (σ 1) (σ 2) (σ 5) (σ 6); tauto,
      fun σ => by have := h.l3 (σ 0) (σ 1) (σ 2) (σ 6); tauto,
      fun σ => by have := h.t1 (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7); tauto,
      fun σ => by have := h.t2 (σ 0) (σ 1) (σ 2) (σ 3) (σ 7); tauto,
      fun σ => by have := h.j1 (σ 0) (σ 1); tauto,
      fun σ => by have := h.j2 (σ 0); tauto,
      fun σ => by have := h.j3 (σ 0) (σ 1) (σ 2); tauto,
      fun σ => by have := h.j4 (σ 0) (σ 1); tauto,
      fun σ => by have := h.j5 (σ 0) (σ 1) (σ 2) (σ 3); tauto⟩
    by_cases a : σ 0 = σ 1
    · by_cases b : σ 2 = σ 3; exacts [.inr (.inr (by rw [a, b])), .inr (.inl b)]
    · exact .inl a
theorem sat_chi : Sat (chi : 𝔐.N → 𝔐.N → 𝔐.N) := sat_iff.mpr ax_chi
/-- **χ is the only function of the model that satisfies the clauses.** -/
theorem sat_unique {E : 𝔐.N → 𝔐.N → 𝔐.N} (hE : Fn fun v : Fin 2 → 𝔐.N => E (v 0) (v 1)) (h : Sat E) (x y : 𝔐.N) : E x y = chi x y := ax_unique hE (sat_iff.mp h) x y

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
theorem vk_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then kc cla else cons (nsq (pd x)) (F (pd x)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then kc cla else cons (nsq (pd x)) (ent s (pd x))) (by ddd [fn_nsq.app1])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]
  by_cases x0 : x = 0
  · simp [x0]
  · rw [if_neg x0, if_neg x0, val _ (pd_lt x0)]
/-- **The list V**: the clauses, and that the constant n + 1 is S of the constant n, for all n < K. -/
noncomputable def VK (K : 𝔐.N) : 𝔐.N := vk_ex.choose K
theorem fn_VK : Fn fun v : Fin 1 → 𝔐.N => VK (v 0) := vk_ex.choose_spec.1
open Classical in
theorem VK_def (x : 𝔐.N) : VK x = if x = 0 then kc cla else cons (nsq (pd x)) (VK (pd x)) := vk_ex.choose_spec.2 x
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
end LogicUnity.CrossRepo.WeakBase.Ram
