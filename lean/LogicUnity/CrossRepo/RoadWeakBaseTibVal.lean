import LogicUnity.CrossRepo.RoadWeakBaseTibPath
import LogicUnity.CrossRepo.RoadWeakBaseUnpTiCode
import LogicUnity.CrossRepo.RoadWeakBaseSoundVal

/-!
# WEAK BASE, the system S + TI: derivable existential formulas are true, in every model of RCA₀ with the finite form of Kruskal's theorem

`RoadWeakBaseSoundVal` for the system S + TI, with the codes `gC` of `RoadWeakBaseUnpTiCode`.
* `E v φ`: the code of φ with constants for the numbers v, evaluated. `ev_gC`: the same for any closed terms with the values v. `part`: the part m of ∀x φ is the code of φ at (m, v).
* `Own φ v`: the one of the codes of φ and ¬φ that is false at v. **`fam`**: for each bounded formula θ without set variables there is a set of false formulas (`Cls`) that contains `Own θ v` for all v, with one Σ⁰₀ definition and one constant C for all v.
* **`dv_true`**: let θ be bounded, without set variables. If the formula ∃x θ, with closed terms for the numbers v, has a derivation in S + TI from a valid list Λ, then ∃x θ holds at v; hypothesis: `Fin3 Tgf`, the finite form of Kruskal's theorem for the terms
  over c, g, f.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ram.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (L_zero L_succ L_lt')
open LogicUnity.CrossRepo.WeakBase.Unprov (cT bnd)
open LogicUnity.CrossRepo.WeakBase.Ram.Unp
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_zero pw_succ pw_one pw_add pw_mul one_le_pw pw_le pw_base lt_pw)
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3)
open LogicUnity.CrossRepo.WeakBase.Kcn (Tgf)
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Rules for the conditions -/

section
variable {p C C' : 𝔐.N}
theorem one_le_two : (1 : 𝔐.N) ≤ 1 + 1 := le_self_add
theorem Cls.wide {W : 𝔐.N → 𝔐.N → Prop} (h : Cls p C W) (p2 : 1 + 1 ≤ p) (l : C ≤ C') : Cls p C' W where
  mono := h.mono
  ntru := h.ntru
  cj a c := (h.cj a c).imp fun _ ⟨a, b⟩ => ⟨a.trans (pw_le (one_le_two.trans (p2.trans le_add_self)) l), b⟩
  dj := h.dj
theorem Cls.or {W W' : 𝔐.N → 𝔐.N → Prop} (h : Cls p C W) (k : Cls p C W') : Cls p C fun S X => W S X ∨ W' S X where
  mono l := Or.imp (h.mono l) (k.mono l)
  ntru := Or.rec h.ntru k.ntru
  cj := by
    rintro S P (a | a) c
    · obtain ⟨m, l, b⟩ := h.cj a c; exact ⟨m, l, .inl b⟩
    · obtain ⟨m, l, b⟩ := k.cj a c; exact ⟨m, l, .inr b⟩
  dj := by
    rintro S P (a | a) c m
    · exact .inl (h.dj a c m)
    · exact .inr (k.dj a c m)
/-- One number x ≤ S as a parameter. -/
theorem Cls.ex {W : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (p2 : 1 + 1 ≤ p) (h : ∀ x, Cls (p + x) C (W x)) : Cls p (C + C) fun S X => ∃ x, x ≤ S ∧ W x S X where
  mono l := fun ⟨x, a, b⟩ => ⟨x, a.trans l, (h x).mono l b⟩
  ntru := fun ⟨x, _, b⟩ => (h x).ntru b
  cj := by
    rintro S P ⟨x, a, b⟩ c
    obtain ⟨m, l, b⟩ := (h x).cj b c
    refine ⟨m, l.trans ?_, x, a.trans le_self_add, b⟩
    obtain ⟨q, rfl⟩ := (le_iff _ _).mp p2
    have s : S + (1 + 1 + q + x) ≤ pw (S + (1 + 1 + q)) (1 + 1) := by
      rw [Gts.Fns.pw_two]
      exact (add_le_add_right (add_le_add_right a _) _).trans ((le_iff _ _).mpr ⟨S * S + (1 + 1) * S + (1 + 1) * (S * q) + q * q + (1 + 1 + 1) * q + (1 + 1), by ring⟩)
    refine (pw_base s C).trans ?_
    rw [pw_mul]; exact pw_le (one_le_two.trans (le_self_add.trans le_add_self)) (le_of_eq (by ring))
  dj := fun ⟨x, a, b⟩ c m => ⟨x, a.trans le_self_add, (h x).dj b c m⟩
/-- New formulas whose parts are there. -/
theorem Cls.add {W : 𝔐.N → 𝔐.N → Prop} (_ : 1 + 1 ≤ p) (h : Cls p C W) {U : 𝔐.N → Prop} (nt : ∀ X, U X → ¬ Tru X) (cj : ∀ P, U P → Cj P → ∃ m, m ≤ pw p C ∧ W m (Sub P m)) (dj : ∀ P, U P → Dj P → ∀ m, W m (Sub P m)) :
    Cls p C fun S X => U X ∨ W S X where
  mono l := Or.imp id (h.mono l)
  ntru := Or.rec (nt _) h.ntru
  cj := by
    rintro S P (a | a) c
    · obtain ⟨m, l, b⟩ := cj P a c; exact ⟨m, l.trans (pw_base le_add_self C), .inr (h.mono le_add_self b)⟩
    · obtain ⟨m, l, b⟩ := h.cj a c; exact ⟨m, l, .inr b⟩
  dj := by
    rintro S P (a | a) c m
    · exact .inr (h.mono le_add_self (dj P a c m))
    · exact .inr (h.dj a c m)
end

/-! ### The evaluated codes -/

/-- The value of a term is at most p^c, if the numbers are at most p. -/
theorem tm_pw (t : Syn.Tm n) : ∃ c : 𝔐.N, ∀ (p : 𝔐.N) (v : Fin n → 𝔐.N), 1 + 1 ≤ p → (∀ i, v i ≤ p) → Syn.ev t v ≤ pw p c := by
  have o {p : 𝔐.N} (h : 1 + 1 ≤ p) (c : 𝔐.N) : 1 ≤ pw p c := one_le_pw (one_le_two.trans h) c
  induction t with
  | var i => exact ⟨1, fun p v _ h => by rw [pw_one]; exact h i⟩
  | zero => exact ⟨0, fun p v _ _ => zero_le⟩
  | one => exact ⟨0, fun p v h _ => o h 0⟩
  | add s t a b =>
    obtain ⟨c, a⟩ := a; obtain ⟨c', b⟩ := b
    refine ⟨c + c' + 1, fun p v h l => ?_⟩
    change Syn.ev s v + Syn.ev t v ≤ _
    have o1 := o h c; have o2 := o h c'
    rw [pw_succ, pw_add]
    refine (add_le_add (a p v h l) (b p v h l)).trans ((Fnf.add_le_mul_succ o1 o2).trans (le_trans ?_ (mul_le _ _ _ _ le_rfl h)))
    exact (add_le_add_right (Fnf.mul_one_le o1 o2) _).trans (le_of_eq (by ring))
  | mul s t a b =>
    obtain ⟨c, a⟩ := a; obtain ⟨c', b⟩ := b
    refine ⟨c + c', fun p v h l => ?_⟩
    change Syn.ev s v * Syn.ev t v ≤ _
    rw [pw_add]; exact mul_le _ _ _ _ (a p v h l) (b p v h l)

theorem ev_cT {c v : Fin n → 𝔐.N} (h : ∀ i, Ram.ev 0 (c i) = cst (v i)) (t : Syn.Tm n) : Ram.ev 0 (cT c t) = cst (Syn.ev t v) := by
  induction t with
  | var i => exact h i
  | zero => exact Ram.ev_cst _ _
  | one => rw [cT, ev_Sc (Ram.ev_cst _ _), _root_.zero_add]; rfl
  | add _ _ a b => exact ev_Ad a b
  | mul _ _ a b => exact ev_Mu a b
theorem ev_cT' {e e' : Fin n → 𝔐.N} (h : ∀ i, Ram.ev 0 (e i) = Ram.ev 0 (e' i)) (t : Syn.Tm n) : Ram.ev 0 (cT e t) = Ram.ev 0 (cT e' t) := by
  induction t with
  | var i => exact h i
  | zero | one => rfl
  | add _ _ a b => simp only [cT, ev_A, a, b]
  | mul _ _ a b => simp only [cT, ev_M, a, b]
/-- The value of a code depends on the values of the terms in it. -/
theorem ev_cG {n k : ℕ} (φ : Fml Syn.Tm n k) : ∀ {e e' : Fin n → ℕ → 𝔐.N} {F : Fin k → ℕ → 𝔐.N} {d D : ℕ}, (∀ i j, Ram.ev 0 (e i j) = Ram.ev 0 (e' i j)) → Ram.ev 0 (cG e F d D φ) = Ram.ev 0 (cG e' F d D φ) := by
  induction φ with
  | eq s t => intro e e' F d D h; simp only [cG, ev_Eq, ev_cT' (fun i => h i d)]
  | lt s t => intro e e' F d D h; simp only [cG, ev_Ex, ev_Eq, ev_A, ev_cT' (fun i => h i (d+1))]
  | mem t X => intro e e' F d D h; simp only [cG, ev_El, ev_cT' (fun i => h i d)]
  | not φ a => intro e e' F d D h; simp only [cG, ev_ng, a h]
  | and φ ψ a b => intro e e' F d D h; simp only [cG, ev_An, a h, b h]
  | all φ a => intro e e' F d D h; simp only [cG, ev_Al]; rw [a fun i j => ?_]; exact Fin.cases rfl (fun i => h i j) i
  | allS φ a => intro e e' F d D h; simp only [cG, ev_As, a h]
theorem fn_cT {m : ℕ} {e : Fin n → (Fin m → 𝔐.N) → 𝔐.N} (h : ∀ i, Fn (e i)) (t : Syn.Tm n) : Fn fun w => cT (fun i => e i w) t := by
  induction t with
  | var i => exact h i
  | zero => exact .const _
  | one => exact .const _
  | add _ _ a b => simp only [cT]; gdd [a, b]
  | mul _ _ a b => simp only [cT]; gdd [a, b]
theorem fn_cG {n k : ℕ} (φ : Fml Syn.Tm n k) : ∀ {m : ℕ} {e : Fin n → ℕ → (Fin m → 𝔐.N) → 𝔐.N} {F : Fin k → ℕ → 𝔐.N} {d D : ℕ}, (∀ i j, Fn (e i j)) → Fn fun w => cG (fun i j => e i j w) F d D φ := by
  induction φ with
  | eq s t => intro m e F d D h; simp only [cG]; have a := fun t => fn_cT (fun i => h i d) t; gdd [a s, a t]
  | lt s t => intro m e F d D h; simp only [cG]; have a := fun t => fn_cT (fun i => h i (d+1)) t; gdd [a s, a t]
  | mem t X => intro m e F d D h; simp only [cG]; have a := fun t => fn_cT (fun i => h i d) t; gdd [a t]
  | not φ a => intro m e F d D h; simp only [cG]; exact fn_ng.app1 (a h)
  | and φ ψ a b => intro m e F d D h; simp only [cG]; have a := a (F := F) (d := d) (D := D) h; have b := b (F := F) (d := d) (D := D) h; gdd [a, b]
  | all φ a =>
    intro m e F d D h; simp only [cG]
    have a := a (e := fun i j w => (Fin.cons (bnd d) (fun i j => e i j w) : Fin (_+1) → ℕ → 𝔐.N) i j) (F := F) (d := d+1) (D := D) fun i j => Fin.cases (.const _) (fun i => h i j) i
    gdd [a]
  | allS φ a =>
    intro m e F d D h; simp only [cG]
    have a := a (F := Fin.cons (bnX D) F) (d := d) (D := D+1) h
    gdd [a]

/-- **The code of φ with constants for the numbers v, evaluated.** For formulas without set variables; the set terms C do not matter. -/
noncomputable def E (C : Fin k → 𝔐.N) (v : Fin n → 𝔐.N) (φ : Fml Syn.Tm n k) : 𝔐.N := Ram.ev 0 (gC C (fun i => cst (v i)) φ)
/-- The same for closed terms with these values. -/
theorem ev_gC {C : Fin k → 𝔐.N} {c v : Fin n → 𝔐.N} (h : ∀ i, Ram.ev 0 (c i) = cst (v i)) (φ : Fml Syn.Tm n k) : Ram.ev 0 (gC C c φ) = E C v φ := ev_cG φ fun i _ => (h i).trans (Ram.ev_cst _ _).symm
theorem cst_cons (x : 𝔐.N) (v : Fin n → 𝔐.N) : (Fin.cons (cst x) fun i => cst (v i) : Fin (n+1) → 𝔐.N) = fun i => cst ((cns x v : Fin (n+1) → 𝔐.N) i) := funext fun i => Fin.cases rfl (fun _ => rfl) i
section
variable (C : Fin k → 𝔐.N) (v : Fin n → 𝔐.N) (s t : Syn.Tm n) (φ ψ : Fml Syn.Tm n k) (χ : Fml Syn.Tm (n+1) k) (m : 𝔐.N)
theorem ev_cc (t : Syn.Tm n) : Ram.ev 0 (cT (fun i => cst (v i)) t) = cst (Syn.ev t v) := ev_cT (fun _ => Ram.ev_cst _ _) t
theorem E_eq : E C v (s ≐ t : Fml Syn.Tm n k) = Eq' (cst (Syn.ev s v)) (cst (Syn.ev t v)) := by rw [E, gC_eq, Ram.ev_Eq, ev_cc, ev_cc]
theorem E_not : E C v ∼φ = ng (E C v φ) := by rw [E, gC_not, Ram.ev_ng, E]
theorem ng_ng_E : ng (ng (E C v φ)) = E C v φ := by rw [E, ← Ram.ev_ng, ← Ram.ev_ng, nn_gC]
theorem E_and : E C v (φ ⋏ ψ) = An (E C v φ) (E C v ψ) := by rw [E, gC_and, Ram.ev_An, E, E]
theorem E_all : E C v χ.all = Al (Ram.ev 0 (gn C (fun i => cst (v i)) χ)) := by rw [E, gC_all, Ram.ev_Al]
theorem E_ex : E C v χ.ex = Ex' (Ram.ev 0 (gn C (fun i => cst (v i)) χ)) := by
  rw [Fml.ex, E_not, E_all, ng_Al]
  change Ex' (ng (Ram.ev 0 (ng (gn C (fun i => cst (v i)) χ)))) = _
  rw [← Ram.ev_ng]; exact congrArg (fun x => Ex' (Ram.ev 0 x)) (ng_ng_cG χ)
/-- **The part m.** -/
theorem part (H : ∀ i, CdX (C i)) : rep false (cst m) 0 (Ram.ev 0 (gn C (fun i => cst (v i)) χ)) = E C (cns m v) χ := by
  rw [← Ram.ev_ins (Ram.ev_cst _ m), (ins_gn (fun i => cd_tm tm_cst) H χ (cst m)).1, cst_cons, E]
theorem E_lt : E C v (s ≺ t : Fml Syn.Tm n k) = Ex' (Eq' (Ram.mk (L 4) (cst (Syn.ev s v)) (Ram.mk (L 3) (bv 0) 0)) (cst (Syn.ev t v))) := by
  rw [E, gC_lt, Ram.ev_Ex, Ram.ev_Eq, ev_cc, ev_A, ev_cc, ev_S, Ram.ev_bv]
theorem part_lt : rep false (cst m) 0 (Eq' (Ram.mk (L 4) (cst (Syn.ev s v)) (Ram.mk (L 3) (bv 0) 0)) (cst (Syn.ev t v))) = Eq' (cst (Syn.ev s v + (m + 1))) (cst (Syn.ev t v)) := by
  rw [Ram.rep_Eq, rep_mk (by simp), rep_mk (by simp), Ram.rep_cst, Ram.rep_cst, Ram.rep_bv, if_pos rfl, Ram.mk_S, Ram.mk_A]
end
theorem fn_E (C : Fin k → 𝔐.N) (φ : Fml Syn.Tm n k) : Fn fun v : Fin n → 𝔐.N => E C v φ := by
  unfold E gC
  exact Ram.fn_ev.app2 (.const 0) (fn_cG φ (e := fun i _ v => cst (v i)) fun i _ => by gdd)

/-! ### The false one of φ and ¬φ -/

/-- **The one of the codes of φ and ¬φ that is false at v.** -/
def Own (C : Fin k → 𝔐.N) (V : Fin k → 𝔐.sets) (φ : Fml Syn.Tm n k) (v : Fin n → 𝔐.N) (X : 𝔐.N) : Prop := (X = E C v φ ∧ ¬ Syn.Sat φ v V) ∨ (X = ng (E C v φ) ∧ Syn.Sat φ v V)
section
variable {C : Fin k → 𝔐.N} {V : Fin k → 𝔐.sets}
theorem own_not {φ : Fml Syn.Tm n k} {v : Fin n → 𝔐.N} {X : 𝔐.N} : Own C V ∼φ v X ↔ Own C V φ v X := by
  unfold Own; rw [E_not, ng_ng_E, sat_not, not_not]; exact or_comm
theorem own_sig {φ : Fml Syn.Tm n k} (b : Bdd φ) {m : ℕ} {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} (h : ∀ i, Fn (σ i)) {F : (Fin m → 𝔐.N) → 𝔐.N} (hF : Fn F) : Sig0 𝔐 fun w => Own C V φ (fun i => σ i w) (F w) := by
  have a : Sig0 𝔐 fun w => Syn.Sat φ (fun i => σ i w) V := (b.sig0 V).fn h
  have e : Fn fun w => E C (fun i => σ i w) φ := (fn_E C φ).comp h
  exact ((Fn.eqF hF e).and a.not).or ((Fn.eqF hF (Ram.fn_ng.app1 e)).and a)

/-- **A family of sets of false formulas for θ**, with one constant B. -/
structure Fam (C : Fin k → 𝔐.N) (V : Fin k → 𝔐.sets) (θ : Fml Syn.Tm n k) (B : 𝔐.N) (Q : 𝔐.N → (Fin n → 𝔐.N) → 𝔐.N → Prop) : Prop where
  sig : Sig0 𝔐 fun w : Fin (n+2) → 𝔐.N => Q (w 0) (fun i => w i.succ.succ) (w 1)
  cls : ∀ p v, 1 + 1 ≤ p → (∀ i, v i ≤ p) → Cls p B fun S X => Q S v X
  own : ∀ S v X, Own C V θ v X → Q S v X
/-- The family with other functions as arguments. -/
theorem Fam.app {θ : Fml Syn.Tm n k} {B : 𝔐.N} {Q : 𝔐.N → (Fin n → 𝔐.N) → 𝔐.N → Prop} (h : Fam C V θ B Q) {m : ℕ} {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} (hσ : ∀ i, Fn (σ i)) {F G : (Fin m → 𝔐.N) → 𝔐.N} (hF : Fn F) (hG : Fn G) :
    Sig0 𝔐 fun w => Q (F w) (fun i => σ i w) (G w) :=
  h.sig.fn (σ := Fin.cons F (Fin.cons G σ)) fun i => Fin.cases hF (fun i => Fin.cases hG hσ i) i

theorem lit_ncj {a b : 𝔐.N} : ¬ Cj (Eq' a b) ∧ ¬ Dj (Eq' a b) ∧ ¬ Cj (Ne' a b) ∧ ¬ Dj (Ne' a b) := by simp [Cj, Dj]
/-- A false equation or inequation has no parts. -/
theorem lit_cls {p B : 𝔐.N} {U : 𝔐.N → Prop} (h : ∀ X, U X → ∃ a b, (X = Eq' (cst a) (cst b) ∧ a ≠ b) ∨ (X = Ne' (cst a) (cst b) ∧ a = b)) : Cls p B fun _ X => U X where
  mono _ := id
  ntru u := by obtain ⟨a, b, ⟨rfl, k⟩ | ⟨rfl, k⟩⟩ := h _ u <;> simpa using k
  cj u c := by obtain ⟨a, b, ⟨rfl, k⟩ | ⟨rfl, k⟩⟩ := h _ u; exacts [absurd c lit_ncj.1, absurd c lit_ncj.2.2.1]
  dj u c := by obtain ⟨a, b, ⟨rfl, k⟩ | ⟨rfl, k⟩⟩ := h _ u; exacts [absurd c lit_ncj.2.1, absurd c lit_ncj.2.2.2]

theorem fam_eq (s t : Syn.Tm n) : Fam C V (s ≐ t) 0 fun _ v X => Own C V (s ≐ t) v X where
  sig := own_sig (.eq s t) (fun i => .var _) (.var _)
  cls p v _ _ := lit_cls fun X u => ⟨Syn.ev s v, Syn.ev t v, by
    rcases u with ⟨e, k⟩ | ⟨e, k⟩
    · exact .inl ⟨e.trans (E_eq C v s t), k⟩
    · exact .inr ⟨e.trans (by rw [E_eq, ng_Eq]), k⟩⟩
  own _ _ _ := id
theorem fam_not {φ : Fml Syn.Tm n k} {B : 𝔐.N} {Q : 𝔐.N → (Fin n → 𝔐.N) → 𝔐.N → Prop} (h : Fam C V φ B Q) : Fam C V ∼φ B Q := ⟨h.sig, h.cls, fun S v X u => h.own S v X (own_not.mp u)⟩
theorem fam_and {φ ψ : Fml Syn.Tm n k} (bφ : Bdd φ) (bψ : Bdd ψ) {B B' : 𝔐.N} {Q Q' : 𝔐.N → (Fin n → 𝔐.N) → 𝔐.N → Prop} (h : Fam C V φ B Q) (h' : Fam C V ψ B' Q') :
    Fam C V (φ ⋏ ψ) (B + B') fun S v X => Own C V (φ ⋏ ψ) v X ∨ (Q S v X ∨ Q' S v X) where
  sig := (own_sig (.and bφ bψ) (fun i => .var _) (.var _)).or (h.sig.or h'.sig)
  cls p v p2 l := by
    refine (((h.cls p v p2 l).wide p2 le_self_add).or ((h'.cls p v p2 l).wide p2 le_add_self)).add p2 ?_ ?_ ?_
    · rintro X (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · rw [E_and]; exact cj_ntru (.inl cj_An)
      · rw [E_and, ng_An]; exact cj_ntru (.inr dj_Or)
    · rintro P (⟨rfl, k⟩ | ⟨rfl, -⟩) c
      · rw [E_and] at c ⊢
        by_cases a : Syn.Sat φ v V
        · exact ⟨1, one_le_pw (one_le_two.trans p2) _, .inr (h'.own _ _ _ (.inl ⟨by rw [sub_An, if_neg one_ne], fun b => k ⟨a, b⟩⟩))⟩
        · exact ⟨0, zero_le, .inl (h.own _ _ _ (.inl ⟨by rw [sub_An, if_pos rfl], a⟩))⟩
      · rw [E_and, ng_An] at c; exact absurd dj_Or (cj_dj c)
    · rintro P (⟨rfl, k⟩ | ⟨rfl, a, b⟩) c m
      · rw [E_and] at c; exact absurd c (cj_dj cj_An)
      · rw [E_and, ng_An, sub_Or]
        by_cases m0 : m = 0
        · rw [if_pos m0]; exact .inl (h.own _ _ _ (.inr ⟨rfl, a⟩))
        · rw [if_neg m0]; exact .inr (h'.own _ _ _ (.inr ⟨rfl, b⟩))
  own _ _ _ := .inl
/-- A quantifier; p^B' bounds the number for which χ is false. -/
theorem fam_all (H : ∀ i, CdX (C i)) {χ : Fml Syn.Tm (n+1) k} (s : ∀ {m : ℕ} {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} {F : (Fin m → 𝔐.N) → 𝔐.N}, (∀ i, Fn (σ i)) → Fn F → Sig0 𝔐 fun w => Own C V χ.all (fun i => σ i w) (F w))
    {B B' : 𝔐.N} (bd : ∀ (p : 𝔐.N) (v : Fin n → 𝔐.N), 1 + 1 ≤ p → (∀ i, v i ≤ p) → ¬ Syn.Sat χ.all v V → ∃ m, m ≤ pw p B' ∧ ¬ Syn.Sat χ (cns m v) V) {Q : 𝔐.N → (Fin (n+1) → 𝔐.N) → 𝔐.N → Prop} (h : Fam C V χ B Q) :
    Fam C V χ.all (B + B + B') fun S v X => Own C V χ.all v X ∨ ∃ x, x ≤ S ∧ Q S (cns x v) X where
  sig := by
    refine (s (fun i => .var _) (.var _)).or ?_
    refine (Fn.exF (F := fun w : Fin (n+2) → 𝔐.N => w 0 + 1) (.add (.var 0) (.const 1)) (R := fun w x => Q (w 0) (cns x fun i => w i.succ.succ) (w 1)) ?_).of_iff fun w => ?_
    · refine (h.app (σ := Fin.cons (fun w : Fin (n+3) → 𝔐.N => w 0) fun i w => w i.succ.succ.succ) (fun i => Fin.cases (.var 0) (fun i => .var _) i) (.var 1) (.var 2)).of_iff fun w => ?_
      exact iff_of_eq (congrArg (fun u => Q (w 1) u (w 2)) (funext fun i => Fin.cases rfl (fun _ => rfl) i))
    · exact exists_congr fun x => and_congr_left fun _ => (lt_succ_le _ _).symm
  cls p v p2 l := by
    refine ((Cls.ex (W := fun x S X => Q S (cns x v) X) p2 fun x => h.cls (p + x) (cns x v) (p2.trans le_self_add) fun i => Fin.cases le_add_self (fun i => (l i).trans le_self_add) i).wide p2 le_self_add).add p2 ?_ ?_ ?_
    · rintro X (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · rw [E_all]; exact cj_ntru (.inl cj_Al)
      · rw [E_all, ng_Al]; exact cj_ntru (.inr dj_Ex)
    · rintro P (⟨rfl, a⟩ | ⟨rfl, -⟩) c
      · obtain ⟨m, l, a⟩ := bd p v p2 l a
        refine ⟨m, l.trans (pw_le (one_le_two.trans p2) le_add_self), m, le_rfl, h.own _ _ _ (.inl ⟨?_, a⟩)⟩
        rw [E_all, sub_Al, part _ _ _ _ H]
      · rw [E_all, ng_Al] at c; exact absurd dj_Ex (cj_dj c)
    · rintro P (⟨rfl, -⟩ | ⟨rfl, a⟩) c m
      · rw [E_all] at c; exact absurd c (cj_dj cj_Al)
      · refine ⟨m, le_rfl, h.own _ _ _ (.inr ⟨?_, a m⟩)⟩
        rw [E_all, ng_Al, sub_Ex, rep_ng (ng_lab (hd_nd _ _ _) (by norm_num)), part _ _ _ _ H]
  own _ _ _ := .inl

/-- The parts of s < t: the equations a + (m + 1) = b, one for each m. -/
def Pl (a b m X : 𝔐.N) : Prop := (X = Eq' (cst (a + (m + 1))) (cst b) ∧ a + (m + 1) ≠ b) ∨ (X = Ne' (cst (a + (m + 1))) (cst b) ∧ a + (m + 1) = b)
theorem fam_lt (s t : Syn.Tm n) : ∃ B, Fam C V (s ≺ t) B fun S v X => Own C V (s ≺ t) v X ∨ ∃ m, m ≤ S ∧ Pl (Syn.ev s v) (Syn.ev t v) m X := by
  obtain ⟨B, hB⟩ := tm_pw (𝔐 := 𝔐) t
  refine ⟨B + B, ?_, fun p v p2 l => ?_, fun _ _ _ => .inl⟩
  · refine (own_sig (.lt s t) (fun i => .var _) (.var _)).or ?_
    have f (t : Syn.Tm n) : Fn fun w : Fin (n+2) → 𝔐.N => Syn.ev t fun i => w i.succ.succ := ⟨Sig0.eq (.var 0) ((termFn t).subst fun i => .var _)⟩
    have p : Sig0 𝔐 fun w : Fin 4 → 𝔐.N => Pl (w 0) (w 1) (w 2) (w 3) := by unfold Pl; simp only [ne_eq]; gdd
    have q : Sig0 𝔐 fun w : Fin 4 → 𝔐.N => ∃ m, m ≤ w 0 ∧ Pl (w 1) (w 2) m (w 3) :=
      (Fn.exF (F := fun w : Fin 4 → 𝔐.N => w 0 + 1) (.add (.var 0) (.const 1)) (R := fun w m => Pl (w 1) (w 2) m (w 3)) (Sig0.fn (σ := ![fun w : Fin 5 → 𝔐.N => w 2, fun w => w 3, fun w => w 0, fun w => w 4]) (by intro i; fin_cases i; exacts [.var 2, .var 3, .var 0, .var 4]) p)).of_iff fun w => exists_congr fun m => and_congr_left fun _ => (lt_succ_le _ _).symm
    exact q.fn (σ := ![fun w : Fin (n+2) → 𝔐.N => w 0, fun w => Syn.ev s fun i => w i.succ.succ, fun w => Syn.ev t fun i => w i.succ.succ, fun w => w 1]) (by intro i; fin_cases i; exacts [.var 0, f s, f t, .var 1])
  · refine (Cls.ex (W := fun m _ X => Pl (Syn.ev s v) (Syn.ev t v) m X) p2 fun m => lit_cls (B := B) fun X u => ⟨_, _, u⟩).add p2 ?_ ?_ ?_
    · rintro X (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · rw [E_lt]; exact cj_ntru (.inr dj_Ex)
      · rw [E_lt, ng_Ex]; exact cj_ntru (.inl cj_Al)
    · rintro P (⟨rfl, -⟩ | ⟨rfl, a⟩) c
      · rw [E_lt] at c; exact absurd dj_Ex (cj_dj c)
      · obtain ⟨m, e⟩ := (lt_iff _ _).mp a
        rw [_root_.add_assoc] at e; have e := e.symm
        refine ⟨m, ?_, m, le_rfl, .inr ⟨?_, e⟩⟩
        · have l' : m ≤ Syn.ev t v := by rw [← e]; exact le_self_add.trans le_add_self
          exact (l'.trans (hB p v p2 l)).trans (pw_le (one_le_two.trans p2) le_self_add)
        · rw [E_lt, ng_Ex, sub_Al, rep_ng (ng_lab (hd_nd _ _ _) (by norm_num)), part_lt, ng_Eq]
    · rintro P (⟨rfl, a⟩ | ⟨rfl, -⟩) c m
      · refine ⟨m, le_rfl, .inl ⟨?_, fun e => a ?_⟩⟩
        · rw [E_lt, sub_Ex, part_lt]
        · exact (lt_iff _ _).mpr ⟨m, by rw [_root_.add_assoc]; exact e.symm⟩
      · rw [E_lt, ng_Ex] at c; exact absurd c (cj_dj cj_Al)

/-- **Each bounded formula without set variables has a family of sets of false formulas.** -/
theorem fam {θ : Fml Syn.Tm n k} (b : Bdd θ) : (Fin k → False) → ∀ {C : Fin k → 𝔐.N} {V : Fin k → 𝔐.sets}, ∃ B Q, Fam C V θ B Q := by
  induction b with
  | eq s t => exact fun _ {_ _} => ⟨_, _, fam_eq s t⟩
  | lt s t => exact fun _ {_ _} => (fam_lt s t).imp fun _ h => ⟨_, h⟩
  | mem t X => exact fun h => (h X).elim
  | not _ a => intro h C V; obtain ⟨B, Q, q⟩ := a h (C := C) (V := V); exact ⟨B, Q, fam_not q⟩
  | and bφ bψ a b => intro h C V; obtain ⟨B, Q, q⟩ := a h (C := C) (V := V); obtain ⟨B', Q', q'⟩ := b h (C := C) (V := V); exact ⟨_, _, fam_and bφ bψ q q'⟩
  | @ball n k t φ bφ a =>
    intro h C V
    obtain ⟨B, Q, q⟩ := a h (C := C) (V := V)
    have b1 : Bdd (Fml.lt (v0 : Syn.Tm (n+1)) (Syn.up t) : Fml Syn.Tm (n+1) k) := .lt _ _
    obtain ⟨B1, q1⟩ := fam_lt (C := C) (V := V) v0 (Syn.up t)
    have q' := fam_not (fam_and b1 (.not bφ) q1 (fam_not q))
    obtain ⟨B2, hB⟩ := tm_pw (𝔐 := 𝔐) t
    refine ⟨_, _, fam_all (fun i => (h i).elim) (fun hσ hF => own_sig (.ball t bφ) hσ hF) (B' := B2) (fun p v p2 l H => ?_) q'⟩
    have H' : ¬ Syn.Sat (φ.ball t) v V := H
    rw [sat_ball] at H'; push Not at H'
    obtain ⟨m, l', H'⟩ := H'
    refine ⟨m, l'.le.trans (hB p v p2 l), fun H => H' ?_⟩
    exact sat_imp.mp H (by rw [sat_lt, ev_up, ev_v0]; exact l')

/-! ### The theorem -/

/-- **What has a derivation in S + TI is true**, for ∃x θ with θ bounded and closed terms c for the numbers v, in a model of RCA₀ with the finite form of Kruskal's theorem for the terms over c, g, f. Λ is a valid list of further axioms. No set variables. -/
theorem dv_true (f : Fin3 (𝔐 := 𝔐) Tgf) {Λ : 𝔐.N} (hΛ : Val Λ) {θ : Fml Syn.Tm (n+1) k} (b : Bdd θ) (h : Fin k → False) {c v : Fin n → 𝔐.N} (hc : ∀ i, Ram.ev 0 (c i) = cst (v i)) (d : DV Λ {gC C c θ.ex}) : Syn.Sat θ.ex v V := by
  by_contra H
  rw [sat_ex] at H; push Not at H
  have HC : ∀ i, CdX (C i) := fun i => (h i).elim
  obtain ⟨B, Q, q⟩ := fam b h (C := C) (V := V)
  have ee : E C v θ.ex = Ex' (Ram.ev 0 (gn C (fun i => cst (v i)) θ)) := E_ex C v θ
  -- a bound for the numbers v
  obtain ⟨p, p2, hp⟩ : ∃ p : 𝔐.N, 1 + 1 ≤ p ∧ ∀ i, v i ≤ p := by
    clear * -
    induction n with
    | zero => exact ⟨_, le_rfl, fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨p, a, b⟩ := ih (v := fun i => v i.succ)
      exact ⟨p + v 0, a.trans le_self_add, fun i => Fin.cases le_add_self (fun i => (b i).trans le_self_add) i⟩
  refine no_safe f (p := p) (C := B + B) (W := fun S X => X = E C v θ.ex ∨ ∃ x, x ≤ S ∧ Q S (cns x v) X) ⟨?_, ?_⟩ hΛ ?_
  · refine (Cls.ex (W := fun x S X => Q S (cns x v) X) p2 fun x => q.cls (p + x) (cns x v) (p2.trans le_self_add) fun i => Fin.cases le_add_self (fun i => (hp i).trans le_self_add) i).add p2 ?_ ?_ ?_
    · rintro X rfl; rw [ee]; exact cj_ntru (.inr dj_Ex)
    · rintro P rfl c; rw [ee] at c; exact absurd dj_Ex (cj_dj c)
    · rintro P rfl c m
      exact ⟨m, le_rfl, q.own _ _ _ (.inl ⟨by rw [ee, sub_Ex, part _ _ _ _ HC], H m⟩)⟩
  · refine (Fn.eqF (.var 1) (.const _)).or ((Fn.exF (F := fun w : Fin 2 → 𝔐.N => w 0 + 1) (.add (.var 0) (.const 1)) (R := fun w x => Q (w 0) (cns x v) (w 1)) ?_).of_iff fun w => exists_congr fun x => and_congr_left fun _ => (lt_succ_le _ _).symm)
    refine (q.app (σ := Fin.cons (fun w : Fin 3 → 𝔐.N => w 0) fun i _ => v i) (fun i => Fin.cases (.var 0) (fun i => .const _) i) (.var 1) (.var 2)).of_iff fun w => ?_
    exact iff_of_eq (congrArg (fun u => Q (w 1) u (w 2)) (funext fun i => Fin.cases rfl (fun _ => rfl) i))
  · obtain ⟨d, hd, m⟩ := d
    exact ⟨d, hd, fun Y y => .inl (by rw [show Y = _ from m Y y, ev_gC hc])⟩
end
end LogicUnity.CrossRepo.WeakBase.Ram.Tib
