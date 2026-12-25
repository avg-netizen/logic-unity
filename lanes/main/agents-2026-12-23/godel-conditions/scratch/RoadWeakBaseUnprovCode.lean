import LogicUnity.CrossRepo.RoadWeakBaseUnprovCons
import LogicUnity.CrossRepo.RoadWeakBaseGtzStdPa
import LogicUnity.CrossRepo.RoadWeakBaseGtzHilIdn

/-!
# WEAK BASE: the formulas of `Fml` as codes of the system PAT

* `cT`, **`cF`**: the code of a term and of a formula. `cF e d φ` is φ below d quantifiers, where the variable i has the code `e i j` below j quantifiers. = and ∀ are taken over, ¬ is the operation `ng`; s < t is ∃z s + Sz = t; 1 is S0. 
  **Set variables are read as the empty set, and ∀X is dropped. So a code is claimed to say what the formula says only for formulas without set variables (`Ar φ = true`).** For the others the laws below are only laws of this translation.
* `gc c φ`: φ with codes c of closed terms for its variables; `cS φ` for a sentence. **`gc_all`**, `gc_at`, `gc_upN`, `gc_next`: quantifiers and substitution.
* `ins_cF`, `fm_cF`, `ng_ng_cF`: a term in place of a variable; codes are formulas of PAT; ¬¬A = A.
* **`nm x`**: the numeral of a number x of the model: nm 0 = 0, nm (x+1) = nm x + S0. `nT m`: the same as a term, for a natural number m.

Everything in every model of RCA₀.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Unprov
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The codes -/

/-- **The code of a term**, with the code e i for the variable i. -/
def cT {n : ℕ} (e : Fin n → 𝔐.N) : Syn.Tm n → 𝔐.N
  | .var i => e i
  | .zero => cst 0
  | .one => Sc (cst 0)
  | .add s t => Ad (cT e s) (cT e t)
  | .mul s t => Mu (cT e s) (cT e t)
/-- The variable bound by the quantifier number l, seen below j quantifiers. -/
def bnd (l j : ℕ) : 𝔐.N := bv (L (j - l - 1))
/-- **The code of a formula** below d quantifiers. -/
noncomputable def cF : {n k : ℕ} → (Fin n → ℕ → 𝔐.N) → ℕ → Fml Syn.Tm n k → 𝔐.N
  | _, _, e, d, .eq s t => Eq' (cT (fun i => e i d) s) (cT (fun i => e i d) t)
  | _, _, e, d, .lt s t => Ex' (Eq' (Ad (cT (fun i => e i (d+1)) s) (Sc (bv (L 0)))) (cT (fun i => e i (d+1)) t))
  | _, _, _, _, .mem _ _ => Ne' (cst 0) (cst 0)
  | _, _, e, d, .not φ => ng (cF e d φ)
  | _, _, e, d, .and φ ψ => An (cF e d φ) (cF e d ψ)
  | _, _, e, d, .all φ => Al (cF (Fin.cons (bnd d) e) (d+1) φ)
  | _, _, e, d, .allS φ => cF e d φ

theorem ng_ng_cF {n k : ℕ} (φ : Fml Syn.Tm n k) : ∀ {e : Fin n → ℕ → 𝔐.N} {d : ℕ}, ng (ng (cF e d φ)) = cF e d φ := by
  induction φ with
  | eq | lt | mem => intro e d; simp [cF]
  | not φ h => intro e d; simp only [cF, h]
  | and φ ψ h k => intro e d; simp [cF, h, k]
  | all φ h => intro e d; simp [cF, h]
  | allS φ h => intro e d; exact h

theorem ins_cT {n : ℕ} {s k : 𝔐.N} {e e' : Fin n → 𝔐.N} (h : ∀ i, Gtz.ins s k (e i) = e' i) (t : Syn.Tm n) : Gtz.ins s k (cT e t) = cT e' t := by
  induction t with
  | var i => exact h i
  | zero | one => simp [cT]
  | add _ _ a b => simp [cT, a, b]
  | mul _ _ a b => simp [cT, a, b]
theorem tm_cT {n : ℕ} {k : 𝔐.N} {e : Fin n → 𝔐.N} (h : ∀ i, Gtz.Tm k (e i)) (t : Syn.Tm n) : Gtz.Tm k (cT e t) := by
  induction t with
  | var i => exact h i
  | zero | one => simp [cT]
  | add _ _ a b => simp [cT, a, b]
  | mul _ _ a b => simp [cT, a, b]
theorem cT_sub {n m : ℕ} (e : Fin m → 𝔐.N) (σ : Fin n → Syn.Tm m) (t : Syn.Tm n) : cT e (t.sub σ) = cT (fun i => cT e (σ i)) t := by
  induction t with
  | var | zero | one => rfl
  | add _ _ a b => exact congrArg₂ (fun x y => Ad x y) a b
  | mul _ _ a b => exact congrArg₂ (fun x y => Mu x y) a b

theorem ins_bnd {s : 𝔐.N} {d j : ℕ} (l : d + 1 ≤ j) : Gtz.ins s (L j) (bnd (d+1) (j+1)) = bnd d j := by
  unfold bnd
  rw [ins_bv_other _ _ _ (by rw [Ne, L_inj]; omega)]
  congr 2; omega
theorem tm_bnd {d j : ℕ} (l : d + 1 ≤ j) : Gtz.Tm (L j) (bnd d j : 𝔐.N) := by rw [bnd, tm_bv, L_lt']; omega

/-- **A term in place of the outermost open variable.** -/
theorem ins_cF {s : 𝔐.N} {n k : ℕ} (φ : Fml Syn.Tm n k) : ∀ {e e' : Fin n → ℕ → 𝔐.N} {d : ℕ}, (∀ i j, d ≤ j → Gtz.ins s (L j) (e i (j+1)) = e' i j) →
    Gtz.ins s (L d) (cF e (d+1) φ) = cF e' d φ ∧ Gtz.ins s (L d) (ng (cF e (d+1) φ)) = ng (cF e' d φ) := by
  induction φ with
  | eq s t => intro e e' d h; simp [cF, ins_cT (fun i => h i d le_rfl)]
  | lt a t =>
    intro e e' d h
    have q := ins_bv_other s (L (d+1)) (L 0 : 𝔐.N) (by rw [Ne, L_inj]; omega)
    simp only [cF, ng_Ex, ng_Eq, ins_Ex, ins_Al, ins_Eq, ins_Ne, ins_Ad, ins_Sc, ← L_succ, q, ins_cT (fun i => h i (d+1) (by omega)), and_self]
  | mem => intro e e' d h; simp [cF]
  | not φ a => intro e e' d h; simp only [cF, ng_ng_cF]; exact (a h).symm
  | and φ ψ a b => intro e e' d h; simp [cF, a h, b h]
  | all φ a =>
    intro e e' d h
    have q := a (e := Fin.cons (bnd (d+1)) e) (e' := Fin.cons (bnd d) e') (d := d+1) fun i j l => by
      induction i using Fin.cases with
      | zero => exact ins_bnd l
      | succ i => exact h i j (by omega)
    simp only [cF, ng_Al, ins_Al, ins_Ex, ← L_succ, q, and_self]
  | allS φ a => intro e e' d h; exact a h

/-- **Codes are formulas of PAT**, also the negations. -/
theorem fm_cF {n k : ℕ} (φ : Fml Syn.Tm n k) : ∀ {e : Fin n → ℕ → 𝔐.N} {d : ℕ}, (∀ i j, d ≤ j → Gtz.Tm (L j) (e i j)) → Fm (L d) (cF e d φ) ∧ Fm (L d) (ng (cF e d φ)) := by
  induction φ with
  | eq s t => intro e d h; simp [cF, tm_cT (fun i => h i d le_rfl)]
  | lt s t =>
    intro e d h
    have q : Gtz.Tm (L (d+1)) (bv (L 0) : 𝔐.N) := by rw [tm_bv, L_lt']; omega
    simp only [cF, ng_Ex, ng_Eq, fm_Ex, fm_Al, fm_Eq, fm_Ne, tm_Ad, tm_Sc, ← L_succ, q, tm_cT (fun i => h i (d+1) (by omega)), and_self]
  | mem => intro e d h; simp [cF]
  | not φ a => intro e d h; simp only [cF, ng_ng_cF]; exact (a h).symm
  | and φ ψ a b => intro e d h; simp [cF, a h, b h]
  | all φ a =>
    intro e d h
    have q := a (e := Fin.cons (bnd d) e) (d := d+1) fun i j l => by
      induction i using Fin.cases with
      | zero => exact tm_bnd l
      | succ i => exact h i j (by omega)
    simpa only [cF, ng_Al, fm_Al, fm_Ex, ← L_succ] using q
  | allS φ a => intro e d h; exact a h

/-- **Substitution.** What is put in for a set variable does not matter. -/
theorem cF_sub {n k : ℕ} (φ : Fml Syn.Tm n k) : ∀ {m l : ℕ} (σ : Fin n → Syn.Tm m) (τ : Fin k → Fin l) (e : Fin m → ℕ → 𝔐.N) (d : ℕ), cF e d (φ.sub σ τ) = cF (fun i j => cT (fun a => e a j) (σ i)) d φ := by
  induction φ with
  | eq s t => intro m l σ τ e d; simp only [Fml.sub, cF, cT_sub]
  | lt s t => intro m l σ τ e d; simp only [Fml.sub, cF, cT_sub]
  | mem => intro m l σ τ e d; rfl
  | not φ a => intro m l σ τ e d; simp only [Fml.sub, cF, a]
  | and φ ψ a b => intro m l σ τ e d; simp only [Fml.sub, cF, a, b]
  | all φ a =>
    intro m l σ τ e d
    simp only [Fml.sub, cF, a]
    congr 2; funext i j
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact cT_sub _ _ _
  | allS φ a => intro m l σ τ e d; exact a _ _ _ _

/-! ### Closed codes for the variables -/

/-- **φ with the codes c for its variables.** -/
noncomputable def gc {n k : ℕ} (c : Fin n → 𝔐.N) (φ : Fml Syn.Tm n k) : 𝔐.N := cF (fun i _ => c i) 0 φ
/-- **The code of a sentence.** -/
noncomputable def cS (φ : Sentence) : 𝔐.N := gc nil φ
/-- φ with the variable 0 open, for the place of a quantifier. -/
noncomputable def go {n k : ℕ} (c : Fin n → 𝔐.N) (φ : Fml Syn.Tm (n+1) k) : 𝔐.N := cF (Fin.cons (bnd 0) fun i _ => c i) 1 φ

section
variable {n k : ℕ} {c : Fin n → 𝔐.N} {x : 𝔐.N}
theorem cd_cons (h : ∀ i, Cd (c i)) (hx : Cd x) : ∀ i, Cd ((Fin.cons x c : Fin (n+1) → 𝔐.N) i) := fun i => Fin.cases hx h i
theorem cd_cT (h : ∀ i, Cd (c i)) (t : Syn.Tm n) : Cd (cT c t) := ⟨fun j => tm_cT (fun i => (h i).tm j) t, fun s k => ins_cT (fun i => (h i).ins s k) t⟩
theorem gc_not (φ : Fml Syn.Tm n k) : gc c (∼φ) = ng (gc c φ) := rfl
theorem gc_and (φ ψ : Fml Syn.Tm n k) : gc c (φ ⋏ ψ) = An (gc c φ) (gc c ψ) := rfl
theorem gc_eq (s t : Syn.Tm n) : gc c (.eq s t : Fml Syn.Tm n k) = Eq' (cT c s) (cT c t) := rfl
/-- s < t is ∃z s + Sz = t. -/
theorem gc_lt (s t : Syn.Tm n) : gc c (.lt s t : Fml Syn.Tm n k) = Ex' (Eq' (Ad (cT c s) (Sc (bv 0))) (cT c t)) := by rw [← L_zero]; rfl
theorem gc_all (φ : Fml Syn.Tm (n+1) k) : gc c φ.all = Al (go c φ) := by
  simp only [gc, cF, go]
theorem gc_allS (φ : Fml Syn.Tm n (k+1)) : gc c φ.allS = gc c φ := rfl
theorem nn_gc (φ : Fml Syn.Tm n k) : ng (ng (gc c φ)) = gc c φ := ng_ng_cF φ
theorem gc_ex (φ : Fml Syn.Tm (n+1) k) : gc c φ.ex = Ex' (go c φ) := by
  rw [Fml.ex, gc_not, gc_all, ng_Al]; exact congrArg (fun x => Ex' x) (ng_ng_cF φ)
/-- **A closed term in place of the open variable.** -/
theorem ins_go (h : ∀ i, Cd (c i)) (φ : Fml Syn.Tm (n+1) k) (x : 𝔐.N) : Gtz.ins x 0 (go c φ) = gc (Fin.cons x c) φ ∧ Gtz.ins x 0 (ng (go c φ)) = ng (gc (Fin.cons x c) φ) := by
  rw [← L_zero]
  refine ins_cF φ fun i j _ => ?_
  induction i using Fin.cases with
  | zero => exact ins_bv_same _ _
  | succ i => exact (h i).ins _ _
theorem gc_sub {m l : ℕ} (σ : Fin m → Syn.Tm n) (τ : Fin l → Fin k) (φ : Fml Syn.Tm m l) : gc c (φ.sub σ τ) = gc (fun i => cT c (σ i)) φ := cF_sub φ _ _ _ _
theorem gc_at (φ : Fml Syn.Tm (n+1) k) (t : Syn.Tm n) : gc c (φ.at t) = gc (Fin.cons (cT c t) c) φ := by
  refine (gc_sub _ _ φ).trans (congrArg (gc · φ) (funext fun i => ?_)); exact Fin.cases rfl (fun _ => rfl) i
theorem gc_next (φ : Fml Syn.Tm (n+1) k) : gc (Fin.cons x c) φ.next = gc (Fin.cons (Ad x (Sc (cst 0))) c) φ := by
  refine (gc_sub _ _ φ).trans (congrArg (gc · φ) (funext fun i => ?_)); exact Fin.cases rfl (fun _ => rfl) i
theorem gc_upN (φ : Fml Syn.Tm n k) : gc (Fin.cons x c) φ.upN = gc c φ := gc_sub _ _ φ
theorem gc_upS (φ : Fml Syn.Tm n k) : gc c φ.upS = gc c φ := gc_sub _ _ φ
theorem gc_atS (φ : Fml Syn.Tm n (k+1)) (X : Fin k) : gc c (φ.atS X) = gc c φ := gc_sub _ _ φ
theorem fm_gc (h : ∀ i, Cd (c i)) (φ : Fml Syn.Tm n k) : Fm 0 (gc c φ) := by rw [← L_zero]; exact (fm_cF φ fun i j _ => (h i).tm j).1
theorem fm_go (h : ∀ i, Cd (c i)) (φ : Fml Syn.Tm (n+1) k) : Fm 1 (go c φ) ∧ Fm 1 (ng (go c φ)) := by
  have := fm_cF (𝔐 := 𝔐) (e := Fin.cons (bnd 0) fun i _ => c i) (d := 1) φ fun i j l => by
    induction i using Fin.cases with
    | zero => exact tm_bnd l
    | succ i => exact (h i).tm j
  rwa [show (L 1 : 𝔐.N) = 1 by simp [L]] at this
end

/-! ### Numerals -/

theorem nm_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = open Classical in if x = 0 then cst 0 else Ad (F (pd x)) (Sc (cst 0)) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then cst 0 else Ad (ent s (pd x)) (Sc (cst 0))) (by gdd [fn_pd.app1])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]
  by_cases x0 : x = 0
  · simp [x0]
  · obtain ⟨y, rfl⟩ := (zero_or_succ x).resolve_left x0
    simp only [if_neg x0]; rw [val _ (by rw [pd_succ]; exact lt_succ_self y)]
/-- **The numeral of x.** -/
noncomputable def nm (x : 𝔐.N) : 𝔐.N := nm_ex.choose x
theorem fn_nm : Fn fun v : Fin 1 → 𝔐.N => nm (v 0) := nm_ex.choose_spec.1
@[simp] theorem nm_zero : nm (0 : 𝔐.N) = cst 0 := by rw [nm, nm_ex.choose_spec.2, if_pos rfl]
theorem nm_succ (x : 𝔐.N) : nm (x + 1) = Ad (nm x) (Sc (cst 0)) := by rw [nm, nm_ex.choose_spec.2, if_neg (succ_ne_zero x), pd_succ]; rfl
theorem cd_nm (x : 𝔐.N) : Cd (nm x) := by
  have a (x : 𝔐.N) : Gtz.Tm 0 (nm x) := by
    refine ind0 (P := fun x => Gtz.Tm 0 (nm x)) (by simp) (fun x h => by rw [nm_succ]; simp [h]) x (sig_tm.ap2 (.const _) (fn_nm.app1 (.var 0)))
  have b (s k x : 𝔐.N) : Gtz.ins s k (nm x) = nm x :=
    ind0 (P := fun x => Gtz.ins s k (nm x) = nm x) (by simp) (fun x h => by rw [nm_succ]; simp [h]) x (by gdd [Gtz.fn_ins.app3, fn_nm.app1])
  exact ⟨fun j => Hil.tm_mono (a x) zero_le, fun s k => b s k x⟩
/-- The numeral of a natural number, as a term. -/
def nT : ℕ → Syn.Tm 0
  | 0 => .zero
  | m+1 => .add (nT m) .one
theorem cT_nT (c : Fin 0 → 𝔐.N) : ∀ m : ℕ, cT c (nT m) = nm (L m)
  | 0 => by rw [L_zero, nm_zero]; rfl
  | m+1 => by rw [L_succ, nm_succ, ← cT_nT c m]; rfl
theorem ev_nT (v : Fin 0 → 𝔐.N) : ∀ m : ℕ, (nT m).val v = L m
  | 0 => L_zero.symm
  | m+1 => by rw [L_succ, ← ev_nT v m]; rfl
end LogicUnity.CrossRepo.WeakBase.Unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.cd_nm
