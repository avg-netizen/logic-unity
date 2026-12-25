import LogicUnity.CrossRepo.RoadWeakBaseFinSepEmb
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetDrv

/-!
# WEAK BASE, transfinite induction along all canonical codes with heights in M: codes of formulas

A's calculus S + TI (`RoadWeakBaseTibCCod`) with the heights of `RoadWeakBaseFinSepSum`, in every model of RCA₀.

The function symbol χ gives 1 if the height of the first number is below that of the second (`kLt`); the number n + 1 stands for the canonical code n, the number 0 for a point above all codes. So transfinite induction up to 0 is induction along ALL canonical codes.
Made by a script (`finite-separation/scratch/mk.py`) from the module named, with the same names, in the namespace `Fsp.Tib`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fsp.Tib.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Fsp RCA0
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k t A F K J : 𝔐.N}
set_option autoImplicit false
/-- A term does not change when something is put for a set variable. -/
theorem ins_tm {Y : 𝔐.N} (h : Tm K t) : ins true Y j t = t := so_tm (hG := fn_insG) (lc_ins true) h

/-- Nothing changes when something is put for a place that is not open. -/
theorem ins_idT {v t : 𝔐.N} (h : Tm K t) : ins false v K t = t := by
  refine tm_ind (R := fun t K => ins false v K t = t) (by gdd [(fn_ins _).app3]) ?_ ?_ ?_ ?_ ?_ t K h
  · intro _ _; rw [ins_cst]
  · intro _ _; rw [ins_fv]
  · intro a _ l; rw [ins_bv, if_neg l.ne]
  · intro t _ _ a; rw [ins_Sc, a]
  · intro s t _ _ _ a b; rw [ins_Ad, ins_Mu, ins_Ch, a, b]; exact ⟨rfl, rfl, rfl⟩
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
end LogicUnity.CrossRepo.WeakBase.Fsp.Tib.Hil

namespace LogicUnity.CrossRepo.WeakBase.Fsp.Tib.Unp
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (L_zero L_succ L_lt')
open LogicUnity.CrossRepo.WeakBase.Unprov (cT cT_sub bnd SOx)
variable {𝔐 : Model.{0}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Terms -/

theorem tm_cT {n : ℕ} {k : 𝔐.N} {e : Fin n → 𝔐.N} (h : ∀ i, Tm k (e i)) (t : Syn.Tm n) : Tm k (cT e t) := by
  induction t with
  | var i => exact h i
  | zero | one => simp [cT]
  | add _ _ a b => simp [cT, a, b]
  | mul _ _ a b => simp [cT, a, b]
theorem tm_bnd {d j : ℕ} (l : d + 1 ≤ j) : Tm (L j) (bnd d j : 𝔐.N) := by rw [bnd, tm_bv, L_lt']; omega
/-- **A term without bound variables**: substitution does not change it. -/
structure Cd (c : 𝔐.N) : Prop where
  tm : ∀ j : ℕ, Tm (L j) c
  ins : ∀ b s k, Fsp.ins b s k c = c
theorem Cd.tm0 {c : 𝔐.N} (h : Cd c) : Tm 0 c := by have := h.tm 0; rwa [L_zero] at this
theorem insb_cd {c : 𝔐.N} (h : Cd c) (b : Bool) (s k : 𝔐.N) : ins b s k c = c := h.ins b s k
theorem cd_tm {c : 𝔐.N} (h : Tm 0 c) : Cd c := by
  refine ⟨fun j => tm_mono h zero_le, fun b s k => ?_⟩
  refine tm_ind (R := fun t K => K = 0 → Fsp.ins b s k t = t) (by gdd [(fn_ins _).app3]) ?_ ?_ ?_ ?_ ?_ c 0 h rfl
  · intro n _ _; rw [ins_cst]
  · intro _ _ _; rw [ins_fv]
  · rintro a K l rfl; exact absurd l not_lt_zero
  · intro t _ _ a e; rw [ins_Sc, a e]
  · intro s t _ _ _ a b; rw [← forall_and, ← forall_and]; intro e; rw [ins_Ad, ins_Mu, ins_Ch, a e, b e]; exact ⟨rfl, rfl, rfl⟩
theorem cd_fv (a : 𝔐.N) : Cd (fv a) := cd_tm tm_fv
theorem cd_zero : Cd (cst 0 : 𝔐.N) := cd_tm tm_cst
section
variable {n : ℕ} {c : Fin n → 𝔐.N} {x : 𝔐.N}
theorem cd_cons (h : ∀ i, Cd (c i)) (hx : Cd x) : ∀ i, Cd ((Fin.cons x c : Fin (n+1) → 𝔐.N) i) := fun i => Fin.cases hx h i
theorem cd_cT (h : ∀ i, Cd (c i)) (t : Syn.Tm n) : Cd (cT c t) := cd_tm (tm_cT (fun i => (h i).tm0) t)
end

/-! ### Codes -/

/-- The set variable bound by the quantifier number l, seen below j quantifiers over sets. -/
def bnX (l j : ℕ) : 𝔐.N := bX (L (j - l - 1))
/-- **The code of a formula with set variables.** -/
noncomputable def cG : {n k : ℕ} → (Fin n → ℕ → 𝔐.N) → (Fin k → ℕ → 𝔐.N) → ℕ → ℕ → Fml Syn.Tm n k → 𝔐.N
  | _, _, e, _, d, _, .eq s t => Eq' (cT (fun i => e i d) s) (cT (fun i => e i d) t)
  | _, _, e, _, d, _, .lt s t => Ex' (Eq' (Ad (cT (fun i => e i (d+1)) s) (Sc (bv (L 0)))) (cT (fun i => e i (d+1)) t))
  | _, _, e, E, d, D, .mem t X => El (cT (fun i => e i d) t) (E X D)
  | _, _, e, E, d, D, .not φ => ng (cG e E d D φ)
  | _, _, e, E, d, D, .and φ ψ => An (cG e E d D φ) (cG e E d D ψ)
  | _, _, e, E, d, D, .all φ => Al (cG (Fin.cons (bnd d) e) E (d+1) D φ)
  | _, _, e, E, d, D, .allS φ => As (cG e (Fin.cons (bnX D) E) d (D+1) φ)

theorem ng_ng_cG {n k : ℕ} (φ : Fml Syn.Tm n k) : ∀ {e : Fin n → ℕ → 𝔐.N} {E : Fin k → ℕ → 𝔐.N} {d D : ℕ}, ng (ng (cG e E d D φ)) = cG e E d D φ := by
  induction φ with
  | eq | lt | mem => intro e E d D; simp [cG]
  | not φ h => intro e E d D; simp only [cG, h]
  | and φ ψ h k => intro e E d D; simp [cG, h, k]
  | all φ h => intro e E d D; simp [cG, h]
  | allS φ h => intro e E d D; simp [cG, h]

theorem insG_cT {n : ℕ} {b : Bool} {s k : 𝔐.N} {e e' : Fin n → 𝔐.N} (h : ∀ i, ins b s k (e i) = e' i) (t : Syn.Tm n) : ins b s k (cT e t) = cT e' t := by
  induction t with
  | var i => exact h i
  | zero | one => simp [cT]
  | add _ _ a b => simp [cT, a, b]
  | mul _ _ a b => simp [cT, a, b]
theorem insn_bnd {s : 𝔐.N} {d j : ℕ} (l : d + 1 ≤ j) : ins false s (L j) (bnd (d+1) (j+1)) = bnd d j := by
  unfold bnd
  rw [ins_bv, if_neg (by rw [L_inj]; omega)]
  congr 2; omega
theorem inss_bnX {s : 𝔐.N} {d j : ℕ} (l : d + 1 ≤ j) : ins true s (L j) (bnX (d+1) (j+1)) = bnX d j := by
  unfold bnX
  rw [ins_bX, if_neg (by rw [L_inj]; omega)]
  congr 2; omega

/-- **A term in place of the outermost open number variable.** -/
theorem insn_cG {s : 𝔐.N} {n k : ℕ} (φ : Fml Syn.Tm n k) : ∀ {e e' : Fin n → ℕ → 𝔐.N} {E : Fin k → ℕ → 𝔐.N} {d D : ℕ}, (∀ i j, d ≤ j → ins false s (L j) (e i (j+1)) = e' i j) →
    (∀ i j k, ins false s k (E i j) = E i j) →
    ins false s (L d) (cG e E (d+1) D φ) = cG e' E d D φ ∧ ins false s (L d) (ng (cG e E (d+1) D φ)) = ng (cG e' E d D φ) := by
  induction φ with
  | eq s t => intro e e' E d D h H; simp [cG, insG_cT (fun i => h i d le_rfl)]
  | lt a t =>
    intro e e' E d D h H
    have q : ins false s (L (d+1)) (bv (L 0)) = (bv (L 0) : 𝔐.N) := by rw [ins_bv, if_neg (by rw [L_inj]; omega)]
    simp only [cG, ng_Ex, ng_Eq, ins_Ex, ins_Al, ins_Eq, ins_Ne, ins_Ad, ins_Sc, ic_n1, ic_n2, ← L_succ, q, insG_cT (fun i => h i (d+1) (by omega)), and_self]
  | mem t X => intro e e' E d D h H; simp [cG, insG_cT (fun i => h i d le_rfl), H]
  | not φ a => intro e e' E d D h H; simp only [cG, ng_ng_cG]; exact (a h H).symm
  | and φ ψ a b => intro e e' E d D h H; simp [cG, a h H, b h H]
  | all φ a =>
    intro e e' E d D h H
    have q := a (e := Fin.cons (bnd (d+1)) e) (e' := Fin.cons (bnd d) e') (E := E) (d := d+1) (D := D) (fun i j l => by
      induction i using Fin.cases with
      | zero => exact insn_bnd l
      | succ i => exact h i j (by omega)) H
    simp only [cG, ng_Al, ins_Al, ins_Ex, ic_n1, ic_n2, ← L_succ, q, and_self]
  | allS φ a =>
    intro e e' E d D h H
    have q := a (E := Fin.cons (bnX D) E) (D := D+1) h fun i j k => by
      induction i using Fin.cases with
      | zero => exact ins_bX' _ _ _
      | succ i => exact H i j k
    simp only [cG, ng_As, ins_As, ins_Es, ic_n4, ic_n5, _root_.add_zero, q, and_self]
/-- **A set term in place of the outermost open set variable.** -/
theorem inss_cG {s : 𝔐.N} {n k : ℕ} (φ : Fml Syn.Tm n k) : ∀ {e : Fin n → ℕ → 𝔐.N} {E E' : Fin k → ℕ → 𝔐.N} {d D : ℕ}, (∀ i j, D ≤ j → ins true s (L j) (E i (j+1)) = E' i j) →
    (∀ i j k, ins true s k (e i j) = e i j) →
    ins true s (L D) (cG e E d (D+1) φ) = cG e E' d D φ ∧ ins true s (L D) (ng (cG e E d (D+1) φ)) = ng (cG e E' d D φ) := by
  induction φ with
  | eq s t => intro e E E' d D h H; simp [cG, insG_cT (fun i => H i d _)]
  | lt a t =>
    intro e E E' d D h H
    simp only [cG, ng_Ex, ng_Eq, ins_Ex, ins_Al, ins_Eq, ins_Ne, ins_Ad, ins_Sc, ins_bv', insG_cT (fun i => H i (d+1) _), and_self]
  | mem t X => intro e E E' d D h H; simp [cG, insG_cT (fun i => H i d _), h X D le_rfl]
  | not φ a => intro e E E' d D h H; simp only [cG, ng_ng_cG]; exact (a h H).symm
  | and φ ψ a b => intro e E E' d D h H; simp [cG, a h H, b h H]
  | all φ a =>
    intro e E E' d D h H
    have q := a (e := Fin.cons (bnd d) e) (d := d+1) h fun i j k => by
      induction i using Fin.cases with
      | zero => exact ins_bv' _ _ _
      | succ i => exact H i j k
    simp only [cG, ng_Al, ins_Al, ins_Ex, ic_s1, ic_s2, _root_.add_zero, q, and_self]
  | allS φ a =>
    intro e E E' d D h H
    have q := a (e := e) (E := Fin.cons (bnX (D+1)) E) (E' := Fin.cons (bnX D) E') (d := d) (D := D+1) (fun i j l => by
      induction i using Fin.cases with
      | zero => exact inss_bnX l
      | succ i => exact h i j (by omega)) H
    simp only [cG, ng_As, ins_As, ins_Es, ic_s4, ic_s5, ← L_succ, q, and_self]

/-- **Codes are formulas of S**, also the negations. -/
theorem fm_cG {n k : ℕ} (φ : Fml Syn.Tm n k) : ∀ {e : Fin n → ℕ → 𝔐.N} {E : Fin k → ℕ → 𝔐.N} {d D : ℕ}, (∀ i j, d ≤ j → Tm (L j) (e i j)) → (∀ i j J, d ≤ j → D ≤ J → St (L j) (L J) (E i J)) →
    Fm (L d) (L D) (cG e E d D φ) := by
  induction φ with
  | eq s t => intro e E d D h H; exact w_Eq.mpr ⟨tm_cT (fun i => h i d le_rfl) s, tm_cT (fun i => h i d le_rfl) t⟩
  | lt s t =>
    intro e E d D h H
    have q : Tm (L (d+1)) (bv (L 0) : 𝔐.N) := by rw [tm_bv, L_lt']; omega
    have a := fun t => tm_cT (fun i => h i (d+1) (by omega)) t
    refine w_Ex.mpr (w_Eq.mpr ?_)
    rw [← L_succ]
    exact ⟨tm_Ad.mpr ⟨a s, tm_Sc.mpr q⟩, a t⟩
  | mem t X => intro e E d D h H; exact w_El.mpr ⟨tm_cT (fun i => h i d le_rfl) t, H X d D le_rfl le_rfl⟩
  | not φ a => intro e E d D h H; exact (w_ng _ _ _ (a h H)).1
  | and φ ψ a b => intro e E d D h H; exact w_An.mpr ⟨a h H, b h H⟩
  | all φ a =>
    intro e E d D h H
    refine w_Al.mpr ?_
    rw [← L_succ]
    refine a (fun i j l => ?_) fun i j J l l' => H i j J (by omega) l'
    induction i using Fin.cases with
    | zero => exact tm_bnd l
    | succ i => exact h i j (by omega)
  | allS φ a =>
    intro e E d D h H
    refine w_As.mpr ?_
    rw [← L_succ]
    refine a h fun i j J l l' => ?_
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero, bnX]; exact sw_bX.mpr (by rw [L_lt']; omega)
    | succ i => exact H i j J l (by omega)

/-- **Substitution**, for number variables and set variables. -/
theorem cG_sub {n k : ℕ} (φ : Fml Syn.Tm n k) : ∀ {m l : ℕ} (σ : Fin n → Syn.Tm m) (τ : Fin k → Fin l) (e : Fin m → ℕ → 𝔐.N) (E : Fin l → ℕ → 𝔐.N) (d D : ℕ),
    cG e E d D (φ.sub σ τ) = cG (fun i j => cT (fun a => e a j) (σ i)) (fun i => E (τ i)) d D φ := by
  induction φ with
  | eq s t => intro m l σ τ e E d D; simp only [Fml.sub, cG, cT_sub]
  | lt s t => intro m l σ τ e E d D; simp only [Fml.sub, cG, cT_sub]
  | mem t X => intro m l σ τ e E d D; simp only [Fml.sub, cG, cT_sub]
  | not φ a => intro m l σ τ e E d D; simp only [Fml.sub, cG, a]
  | and φ ψ a b => intro m l σ τ e E d D; simp only [Fml.sub, cG, a, b]
  | all φ a =>
    intro m l σ τ e E d D
    simp only [Fml.sub, cG, a]
    congr 2; funext i j
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact cT_sub _ _ _
  | allS φ a =>
    intro m l σ τ e E d D
    simp only [Fml.sub, cG, a]
    congr 2; funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl

/-- **An arithmetical formula has a code without quantifiers over sets.** -/
theorem sh_cG {n k : ℕ} (φ : Fml Syn.Tm n k) (a : Arith φ) : ∀ {e : Fin n → ℕ → 𝔐.N} {E : Fin k → ℕ → 𝔐.N} {d D : ℕ}, sh (cG e E d D φ) = 0 ∧ sh (ng (cG e E d D φ)) = 0 := by
  induction a with
  | eq | lt | mem => intro e E d D; simp [cG]
  | not _ h => intro e E d D; simp only [cG, ng_ng_cG]; exact h.symm
  | and _ _ h k => intro e E d D; simp [cG, h, k]
  | all _ h => intro e E d D; simp [cG, h]

/-! ### Closed codes for the variables -/

/-- **A set term without open bound variables**: substitution does not change it. -/
structure CdX (X : 𝔐.N) : Prop where
  st : ∀ k j, St k j X
  ins : ∀ b s k, Fsp.ins b s k X = X
theorem cdX_fX (a : 𝔐.N) : CdX (fX a) := ⟨fun _ _ => sw_fX.mpr rfl, fun _ _ _ => by simp⟩
/-- **φ with the codes c for its number variables and C for its set variables.** -/
noncomputable def gC {n k : ℕ} (C : Fin k → 𝔐.N) (c : Fin n → 𝔐.N) (φ : Fml Syn.Tm n k) : 𝔐.N := cG (fun i _ => c i) (fun i _ => C i) 0 0 φ
/-- The number variable 0 open. -/
noncomputable def gn {n k : ℕ} (C : Fin k → 𝔐.N) (c : Fin n → 𝔐.N) (φ : Fml Syn.Tm (n+1) k) : 𝔐.N := cG (Fin.cons (bnd 0) fun i _ => c i) (fun i _ => C i) 1 0 φ
/-- The set variable 0 open. -/
noncomputable def gO {n k : ℕ} (C : Fin k → 𝔐.N) (c : Fin n → 𝔐.N) (φ : Fml Syn.Tm n (k+1)) : 𝔐.N := cG (fun i _ => c i) (Fin.cons (bnX 0) fun i _ => C i) 0 1 φ

section
variable {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N} {x X : 𝔐.N}
theorem cdX_cons (h : ∀ i, CdX (C i)) (hx : CdX X) : ∀ i, CdX ((Fin.cons X C : Fin (k+1) → 𝔐.N) i) := fun i => Fin.cases hx h i
theorem gC_not (φ : Fml Syn.Tm n k) : gC C c (∼φ) = ng (gC C c φ) := rfl
theorem gC_and (φ ψ : Fml Syn.Tm n k) : gC C c (φ ⋏ ψ) = An (gC C c φ) (gC C c ψ) := rfl
theorem gC_eq (s t : Syn.Tm n) : gC C c (.eq s t : Fml Syn.Tm n k) = Eq' (cT c s) (cT c t) := rfl
theorem gC_mem (t : Syn.Tm n) (X : Fin k) : gC C c (.mem t X : Fml Syn.Tm n k) = El (cT c t) (C X) := rfl
theorem gC_lt (s t : Syn.Tm n) : gC C c (.lt s t : Fml Syn.Tm n k) = Ex' (Eq' (Ad (cT c s) (Sc (bv 0))) (cT c t)) := by rw [← L_zero]; rfl
theorem gC_all (φ : Fml Syn.Tm (n+1) k) : gC C c φ.all = Al (gn C c φ) := by simp only [gC, cG, gn]
theorem gC_allS (φ : Fml Syn.Tm n (k+1)) : gC C c φ.allS = As (gO C c φ) := by simp only [gC, cG, gO]
theorem nn_gC (φ : Fml Syn.Tm n k) : ng (ng (gC C c φ)) = gC C c φ := ng_ng_cG φ
theorem gC_exS (φ : Fml Syn.Tm n (k+1)) : gC C c φ.exS = Es (gO C c φ) := by
  rw [Fml.exS, gC_not, gC_allS, ng_As]; exact congrArg (fun x => Es x) (ng_ng_cG φ)
/-- **A closed term in place of the open number variable.** -/
theorem ins_gn (h : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm (n+1) k) (x : 𝔐.N) : ins false x 0 (gn C c φ) = gC C (Fin.cons x c) φ ∧ ins false x 0 (ng (gn C c φ)) = ng (gC C (Fin.cons x c) φ) := by
  rw [← L_zero]
  refine insn_cG φ (fun i j _ => ?_) fun i _ k => (H i).ins _ _ _
  induction i using Fin.cases with
  | zero => exact (ins_bv _ _ _).trans (if_pos (by congr 1))
  | succ i => exact insb_cd (h i) _ _ _
/-- **A closed set term in place of the open set variable.** -/
theorem ins_gO (h : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm n (k+1)) (X : 𝔐.N) : ins true X 0 (gO C c φ) = gC (Fin.cons X C) c φ ∧ ins true X 0 (ng (gO C c φ)) = ng (gC (Fin.cons X C) c φ) := by
  rw [← L_zero]
  refine inss_cG φ (fun i j _ => ?_) fun i _ k => insb_cd (h i) _ _ _
  induction i using Fin.cases with
  | zero => exact (ins_bX _ _ _).trans (if_pos (by congr 1))
  | succ i => exact (H i).ins _ _ _
theorem gC_sub {m l : ℕ} (σ : Fin m → Syn.Tm n) (τ : Fin l → Fin k) (φ : Fml Syn.Tm m l) : gC C c (φ.sub σ τ) = gC (fun i => C (τ i)) (fun i => cT c (σ i)) φ := cG_sub φ _ _ _ _ _ _
theorem gC_at (φ : Fml Syn.Tm (n+1) k) (t : Syn.Tm n) : gC C c (φ.at t) = gC C (Fin.cons (cT c t) c) φ := by
  refine (gC_sub _ _ φ).trans (congrArg (gC C · φ) (funext fun i => ?_)); exact Fin.cases rfl (fun _ => rfl) i
theorem gC_next (φ : Fml Syn.Tm (n+1) k) : gC C (Fin.cons x c) φ.next = gC C (Fin.cons (Ad x (Sc (cst 0))) c) φ := by
  refine (gC_sub _ _ φ).trans (congrArg (gC C · φ) (funext fun i => ?_)); exact Fin.cases rfl (fun _ => rfl) i
theorem gC_upN (φ : Fml Syn.Tm n k) : gC C (Fin.cons x c) φ.upN = gC C c φ := gC_sub _ _ φ
theorem gC_upS (φ : Fml Syn.Tm n k) : gC (Fin.cons X C) c φ.upS = gC C c φ := gC_sub _ _ φ
theorem gC_atS (φ : Fml Syn.Tm n (k+1)) (Y : Fin k) : gC C c (φ.atS Y) = gC (Fin.cons (C Y) C) c φ := by
  refine (gC_sub _ _ φ).trans (congrArg (gC · c φ) (funext fun i => ?_)); exact Fin.cases rfl (fun _ => rfl) i
theorem fm_gC (h : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm n k) : Fm 0 0 (gC C c φ) := by
  have := fm_cG (𝔐 := 𝔐) (d := 0) (D := 0) φ (fun i j _ => (h i).tm j) fun i j J _ _ => (H i).st _ _
  rwa [L_zero] at this
theorem fm_gn (h : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm (n+1) k) : Fm 1 0 (gn C c φ) := by
  have := fm_gC h H φ.all
  rw [gC_all] at this
  have := w_Al.mp this
  rwa [zero_add] at this
end

/-! ### Rules on codes -/

section
variable {V : 𝔐.N} {Γ Δ : Set 𝔐.N} {A B s t u s' t' a x y : 𝔐.N}
attribute [local simp] tt_tm

/-- Inclusions between sets that are written out. -/
local macro "stt" : tactic => `(tactic| (intro X; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]; tauto))

/-! ### Bounded sets of codes, new variables -/

def Bd (Γ : Set 𝔐.N) : Prop := ∃ b, ∀ X ∈ Γ, X ≤ b
theorem bd_empty : Bd (∅ : Set 𝔐.N) := ⟨0, fun _ h => h.elim⟩
theorem Bd.ins (h : Bd Γ) (A : 𝔐.N) : Bd (insert A Γ) := by
  obtain ⟨b, h⟩ := h
  refine ⟨b + A, ?_⟩
  rintro X (rfl | m)
  exacts [le_add_self, (h X m).trans le_self_add]
/-- A variable for numbers and one for sets that occur in no formula of Γ. -/
theorem Bd.new (h : Bd Γ) : ∃ a, ∀ X ∈ Γ, ¬ Oc (fv a) X ∧ ¬ Oc (fX a) X := by
  obtain ⟨b, h⟩ := h; exact ⟨b, fun X m => ⟨oc_new false (h X m), oc_new true (h X m)⟩⟩
/-- A formula and its negation, both without open variables. -/
structure Fo (A : 𝔐.N) : Prop where
  f : Fm 0 0 A
  g : Fm 0 0 (ng A)
theorem Fo.mk' (h : Fm 0 0 A) : Fo A := ⟨h, (w_ng _ _ _ h).1⟩
theorem Fo.idn (h : Fo A) : DV V {A, ng A} := idn_fm h.f

/-! ### Equality -/

theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.idm (h : Fo A) (p : A ∈ Γ) (q : ng A ∈ Γ) : DV V Γ := h.idn.mono (by rintro X (rfl | rfl); exacts [p, q])
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.refl (hs : Tm 0 s) (p : Eq' s s ∈ Γ) : DV V Γ :=
  DV.ax (s := s) (t := cst 0) (u := cst 0) (v := cst 0) 1 (by simp [Ix]) hs tm_zero tm_zero tm_zero fun X m => by simp [axl] at m; exact m ▸ p
/-- s = t, s = u ⊢ t = u. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.eucl (hs : Tm 0 s) (ht : Tm 0 t) (hu : Tm 0 u) (h : DV V (insert (Eq' s t) Γ)) (k : DV V (insert (Eq' s u) Γ)) : DV V (insert (Eq' t u) Γ) := by
  refine DV.cut (C := Eq' s t) (h.mono (by stt)) ?_ (by simp [hs, ht])
  refine DV.cut (C := Eq' s u) (k.mono (by stt)) ?_ (by simp [hs, hu])
  rw [ng_Eq, ng_Eq]
  exact DV.ax (s := s) (t := t) (u := u) (v := cst 0) 2 (by simp [Ix]) hs ht hu tm_zero fun X m => by simp [axl] at m ⊢; tauto
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.symm (hs : Tm 0 s) (ht : Tm 0 t) (h : DV V (insert (Eq' s t) Γ)) : DV V (insert (Eq' t s) Γ) := .eucl hs ht hs h (.refl hs (.inl rfl))
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.trans (hs : Tm 0 s) (ht : Tm 0 t) (hu : Tm 0 u) (h : DV V (insert (Eq' s t) Γ)) (k : DV V (insert (Eq' t u) Γ)) : DV V (insert (Eq' s u) Γ) := .eucl ht hs hu (h.symm hs ht) k
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.sc (hs : Tm 0 s) (ht : Tm 0 t) (h : DV V (insert (Eq' s t) Γ)) : DV V (insert (Eq' (Sc s) (Sc t)) Γ) := by
  refine DV.cut (C := Eq' s t) (h.mono (by stt)) ?_ (by simp [hs, ht])
  rw [ng_Eq]
  exact DV.ax (s := s) (t := t) (u := cst 0) (v := cst 0) 3 (by simp [Ix]) hs ht tm_zero tm_zero fun X m => by simp [axl] at m ⊢; tauto
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.ad (hs : Tm 0 s) (ht : Tm 0 t) (hs' : Tm 0 s') (ht' : Tm 0 t') (h : DV V (insert (Eq' s t) Γ)) (k : DV V (insert (Eq' s' t') Γ)) : DV V (insert (Eq' (Ad s s') (Ad t t')) Γ) := by
  refine DV.cut (C := Eq' s t) (h.mono (by stt)) ?_ (by simp [hs, ht])
  refine DV.cut (C := Eq' s' t') (k.mono (by stt)) ?_ (by simp [hs', ht'])
  rw [ng_Eq, ng_Eq]
  exact DV.ax (s := s) (t := t) (u := s') (v := t') 4 (by simp [Ix]) hs ht hs' ht' fun X m => by simp [axl] at m ⊢; tauto
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.mu (hs : Tm 0 s) (ht : Tm 0 t) (hs' : Tm 0 s') (ht' : Tm 0 t') (h : DV V (insert (Eq' s t) Γ)) (k : DV V (insert (Eq' s' t') Γ)) : DV V (insert (Eq' (Mu s s') (Mu t t')) Γ) := by
  refine DV.cut (C := Eq' s t) (h.mono (by stt)) ?_ (by simp [hs, ht])
  refine DV.cut (C := Eq' s' t') (k.mono (by stt)) ?_ (by simp [hs', ht'])
  rw [ng_Eq, ng_Eq]
  exact DV.ax (s := s) (t := t) (u := s') (v := t') 5 (by simp [Ix]) hs ht hs' ht' fun X m => by simp [axl] at m ⊢; tauto
/-- An equation from its negation in the set. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.hyp (hs : Tm 0 s) (ht : Tm 0 t) (p : Ne' s t ∈ Γ) : DV V (insert (Eq' s t) Γ) :=
  DV.ax (s := s) (t := t) (u := cst 0) (v := cst 0) 0 (by simp [Ix]) hs ht tm_zero tm_zero fun X m => by
    simp [axl] at m; rcases m with rfl | rfl; exacts [.inl rfl, .inr p]

section
variable {n k : ℕ} {c c' : Fin n → 𝔐.N} {C : Fin k → 𝔐.N}
theorem fo_gd (h : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm n k) : Fo (gC C c φ) := .mk' (fm_gC h H φ)
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.cT_congr (h : ∀ i, Cd (c i)) (h' : ∀ i, Cd (c' i)) (e : ∀ i, DV V (insert (Eq' (c i) (c' i)) Γ)) (t : Syn.Tm n) : DV V (insert (Eq' (cT c t) (cT c' t)) Γ) := by
  have T := fun t => (cd_cT h t).tm0
  have T' := fun t => (cd_cT h' t).tm0
  induction t with
  | var i => exact e i
  | zero => exact .refl (T .zero) (.inl rfl)
  | one => exact .refl (T .one) (.inl rfl)
  | add s t a b => exact .ad (T s) (T' s) (T t) (T' t) a b
  | mul s t a b => exact .mu (T s) (T' s) (T t) (T' t) a b

/-- s < t: a closed term in place of z. -/
theorem ins_lt (hs : Cd s) (ht : Cd t) : ins false x 0 (Eq' (Ad s (Sc (bv 0))) t) = Eq' (Ad s (Sc x)) t ∧ ins false x 0 (Ne' (Ad s (Sc (bv 0))) t) = Ne' (Ad s (Sc x)) t := by
  simp only [ins_Eq, ins_Ne, ins_Ad, ins_Sc, insb_cd hs, insb_cd ht, ins_bv, if_true, and_self]
theorem fm_lt (hs : Cd s) (ht : Cd t) : Fm 0 0 (Ex' (Eq' (Ad s (Sc (bv 0))) t)) ∧ Fm 0 0 (Al (Ne' (Ad s (Sc (bv 0))) t)) := by
  have a := hs.tm 1; have b := ht.tm 1
  rw [show (L 1 : 𝔐.N) = 1 by simp [L]] at a b
  have z : (0 : 𝔐.N) < 1 := by have := lt_succ_self (0 : 𝔐.N); rwa [zero_add] at this
  simp [a, b, z]
/-- From the premise with a new variable, for ∀. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.alln {F : 𝔐.N} (b : Bd Γ) (f : Fm 0 0 (Al F)) (h : ∀ a, DV V (insert (ins false (fv a) 0 F) Γ)) : DV V (insert (Al F) Γ) := by
  obtain ⟨a, n⟩ := (b.ins F).new
  exact (h a).all f (n F (.inl rfl)).1 fun X m => (n X (.inr m)).1
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.alsn {F : 𝔐.N} (b : Bd Γ) (f : Fm 0 0 (As F)) (h : ∀ a, DV V (insert (ins true (fX a) 0 F) Γ)) : DV V (insert (As F) Γ) := by
  obtain ⟨a, n⟩ := (b.ins F).new
  exact (h a).als f (n F (.inl rfl)).2 fun X m => (n X (.inr m)).2

/-- **Equal terms may be replaced.** -/
theorem leib (φ : Fml Syn.Tm n k) : ∀ {C : Fin k → 𝔐.N} {c c' : Fin n → 𝔐.N} {Γ : Set 𝔐.N}, (∀ i, CdX (C i)) → (∀ i, Cd (c i)) → (∀ i, Cd (c' i)) → Bd Γ → (∀ i, DV V (insert (Eq' (c i) (c' i)) Γ)) →
    DV V (insert (ng (gC C c φ)) (insert (gC C c' φ) Γ)) := by
  induction φ with
  | eq s t =>
    intro C c c' Γ H h h' b e
    have T := fun t => (cd_cT h t).tm0
    have T' := fun t => (cd_cT h' t).tm0
    rw [gC_eq, gC_eq, ng_Eq]
    have m : Γ ⊆ insert (Ne' (cT c s) (cT c t)) Γ := Set.subset_insert _ _
    have a := (DV.cT_congr h h' e s).mono (Set.insert_subset_insert m)
    have b := (DV.cT_congr h h' e t).mono (Set.insert_subset_insert m)
    exact ((a.symm (T s) (T' s)).trans (T' s) (T s) (T' t) ((DV.hyp (T s) (T t) (.inl rfl)).trans (T s) (T t) (T' t) b)).mono (by stt)
  | lt s t =>
    intro C c c' Γ H h h' b e
    have K := fun t => cd_cT h t
    have K' := fun t => cd_cT h' t
    rw [gC_lt, gC_lt, ng_Ex, ng_Eq]
    refine DV.alln (b.ins _) (fm_lt (K s) (K t)).2 fun a => ?_
    rw [(ins_lt (K s) (K t)).2]
    refine (DV.exi (t := fv a) (A := Eq' (Ad (cT c' s) (Sc (bv 0))) (cT c' t)) (Γ := insert (Ne' (Ad (cT c s) (Sc (fv a))) (cT c t)) Γ) ?_ (fm_lt (K' s) (K' t)).1 tm_fv).mono (by stt)
    rw [(ins_lt (K' s) (K' t)).1]
    have m : Γ ⊆ insert (Ne' (Ad (cT c s) (Sc (fv a))) (cT c t)) Γ := Set.subset_insert _ _
    have p := (DV.cT_congr h h' e s).mono (Set.insert_subset_insert m)
    have q := (DV.cT_congr h h' e t).mono (Set.insert_subset_insert m)
    have z : Tm 0 (Sc (fv a)) := tm_Sc.mpr tm_fv
    have l : Tm 0 (Ad (cT c s) (Sc (fv a))) := by simp [(K s).tm0]
    have l' : Tm 0 (Ad (cT c' s) (Sc (fv a))) := by simp [(K' s).tm0]
    exact ((DV.ad (K s).tm0 (K' s).tm0 z z p (.refl z (.inl rfl))).symm l l').trans l' l (K' t).tm0 ((DV.hyp l (K t).tm0 (.inl rfl)).trans l (K t).tm0 (K' t).tm0 q)
  | mem t X =>
    intro C c c' Γ H h h' b e
    have T := (cd_cT h t).tm0
    have T' := (cd_cT h' t).tm0
    rw [gC_mem, gC_mem, ng_El]
    refine DV.cut (C := Eq' (cT c t) (cT c' t)) ((DV.cT_congr h h' e t).mono (by stt)) ?_ (w_Eq.mpr ⟨T, T'⟩)
    rw [ng_Eq]
    exact (DV.xs T T' ((H X).st 0 0)).mono (by stt)
  | not φ a =>
    intro C c c' Γ H h h' b e
    rw [gC_not, gC_not, nn_gC]
    exact (a H h' h b fun i => (e i).symm (h i).tm0 (h' i).tm0).mono (by stt)
  | and φ ψ p q =>
    intro C c c' Γ H h h' b e
    have F := fo_gd h H (φ ⋏ ψ)
    have F' := fo_gd h' H (φ ⋏ ψ)
    have g := F.g
    rw [gC_and, ng_An] at g ⊢
    rw [gC_and]
    refine (DV.and (Γ := insert (Or' (ng (gC C c φ)) (ng (gC C c ψ))) Γ) ?_ ?_ F'.f).mono (by stt)
    · exact (DV.orl (Γ := insert (gC C c' φ) Γ) (p H h h' b e) g).mono (by stt)
    · exact (DV.orr (Γ := insert (gC C c' ψ) Γ) (q H h h' b e) g).mono (by stt)
  | all φ p =>
    intro C c c' Γ H h h' b e
    have g := (fo_gd h H φ.all).g
    have f' := (fo_gd h' H φ.all).f
    rw [gC_all, ng_Al] at g ⊢
    rw [gC_all] at f' ⊢
    refine (DV.alln (F := gn C c' φ) (b.ins (Ex' (ng (gn C c φ)))) f' fun a => ?_).mono (by stt)
    rw [(ins_gn h' H φ _).1]
    refine (DV.exi (t := fv a) (A := ng (gn C c φ)) (Γ := insert (gC C (Fin.cons (fv a) c') φ) Γ) ?_ g tm_fv).mono (by stt)
    rw [(ins_gn h H φ _).2]
    exact p H (cd_cons h (cd_fv a)) (cd_cons h' (cd_fv a)) b fun i => Fin.cases (.refl tm_fv (.inl rfl)) e i
  | allS φ p =>
    intro C c c' Γ H h h' b e
    have g := (fo_gd h H φ.allS).g
    have f' := (fo_gd h' H φ.allS).f
    rw [gC_allS, ng_As] at g ⊢
    rw [gC_allS] at f' ⊢
    refine (DV.alsn (F := gO C c' φ) (b.ins (Es (ng (gO C c φ)))) f' fun a => ?_).mono (by stt)
    rw [(ins_gO h' H φ _).1]
    refine (DV.exs (T := fX a) (F := ng (gO C c φ)) (Γ := insert (gC (Fin.cons (fX a) C) c' φ) Γ) ?_ g ((cdX_fX a).st 0 0)).mono (by stt)
    rw [(ins_gO h H φ _).2]
    exact p (cdX_cons H (cdX_fX a)) h h' b e

/-! ### The rules -/

theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.andl (h : DV V (insert (An A B) Γ)) (a : Fo A) (b : Fo B) : DV V (insert A Γ) := by
  refine DV.cut (C := An A B) (h.mono (by stt)) ?_ (by simp [a.f, b.f])
  rw [ng_An]; exact DV.orl (DV.idm a (by simp) (by simp)) (by simp [a.g, b.g])
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.andr (h : DV V (insert (An A B) Γ)) (a : Fo A) (b : Fo B) : DV V (insert B Γ) := by
  refine DV.cut (C := An A B) (h.mono (by stt)) ?_ (by simp [a.f, b.f])
  rw [ng_An]; exact DV.orr (DV.idm b (by simp) (by simp)) (by simp [a.g, b.g])
/-- ∀E. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.inst (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm (n+1) k) (hx : Cd x) (h : DV V (insert (gC C c φ.all) Γ)) : DV V (insert (gC C (Fin.cons x c) φ) Γ) := by
  have F := fo_gd hc H φ.all
  refine DV.cut (C := gC C c φ.all) (h.mono (by stt)) ?_ F.f
  have g := F.g
  rw [gC_all, ng_Al] at g ⊢
  refine DV.exi (t := x) ?_ g hx.tm0
  rw [(ins_gn hc H φ _).2]
  exact DV.idm (fo_gd (cd_cons hc hx) H φ) (by simp) (by simp)
/-- ∀I. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.gen (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (b : Bd Γ) (φ : Fml Syn.Tm (n+1) k) (h : ∀ x, Cd x → DV V (insert (gC C (Fin.cons x c) φ) Γ)) : DV V (insert (gC C c φ.all) Γ) := by
  have f := (fo_gd hc H φ.all).f
  rw [gC_all] at f ⊢
  exact DV.alln b f fun a => by rw [(ins_gn hc H φ _).1]; exact h _ (cd_fv a)

/-- ∀E for sets. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.instS {Y : 𝔐.N} (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm n (k+1)) (hY : CdX Y) (h : DV V (insert (gC C c φ.allS) Γ)) : DV V (insert (gC (Fin.cons Y C) c φ) Γ) := by
  have F := fo_gd hc H φ.allS
  refine DV.cut (C := gC C c φ.allS) (h.mono (by stt)) ?_ F.f
  have g := F.g
  rw [gC_allS, ng_As] at g ⊢
  refine DV.exs (T := Y) ?_ g (hY.st 0 0)
  rw [(ins_gO hc H φ _).2]
  exact DV.idm (fo_gd hc (cdX_cons H hY) φ) (by simp) (by simp)
/-- ∀I for sets. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fsp.Tib.DV.genS (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (b : Bd Γ) (φ : Fml Syn.Tm n (k+1)) (h : ∀ Y, CdX Y → DV V (insert (gC (Fin.cons Y C) c φ) Γ)) : DV V (insert (gC C c φ.allS) Γ) := by
  have f := (fo_gd hc H φ.allS).f
  rw [gC_allS] at f ⊢
  exact DV.alsn b f fun a => by rw [(ins_gO hc H φ _).1]; exact h _ (cdX_fX a)

end

theorem gC_imp {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N} (φ ψ : Fml Syn.Tm n k) : gC C c (φ ⟹ ψ) = Or' (ng (gC C c φ)) (gC C c ψ) := by
  rw [Fml.imp, gC_not, gC_and, gC_not, ng_An, nn_gC]
theorem gC_or {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N} (φ ψ : Fml Syn.Tm n k) : gC C c (φ ⋎ ψ) = Or' (gC C c φ) (gC C c ψ) := by
  rw [Fml.or, gC_not, gC_and, gC_not, gC_not, ng_An, nn_gC, nn_gC]
theorem gC_iff {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N} (φ ψ : Fml Syn.Tm n k) : gC C c (φ ⟺ ψ) = An (gC C c (φ ⟹ ψ)) (gC C c (ψ ⟹ φ)) := rfl

section
variable {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N}
/-- The closure of a formula. -/
theorem dv_clN : ∀ {n : ℕ} (φ : Fml Syn.Tm n k), (H : ∀ i, CdX (C i)) → (∀ c : Fin n → 𝔐.N, (∀ i, Cd (c i)) → DV V {gC C c φ}) → ∀ c : Fin 0 → 𝔐.N, DV V {gC C c φ.clN}
  | 0, φ, H, h, c => h c fun i => i.elim0
  | n+1, φ, H, h, c => dv_clN φ.all H (fun c hc => (DV.gen (Γ := ∅) hc H bd_empty φ fun x hx => (h _ (cd_cons hc hx)).mono (by stt)).mono (by stt)) c
end
theorem tm_weak {i k t : 𝔐.N} (h : Tm k t) : Tm (k + i) t := tm_mono h le_self_add
/-- More open variables may be allowed. -/
theorem fm_weak {i i' : 𝔐.N} : ∀ A k j : 𝔐.N, Fm k j A → Fm (k + i) (j + i') A := by
  have c (k i : 𝔐.N) : k + 1 + i = k + i + 1 := by rw [add_assoc, add_comm 1 i, add_assoc]
  refine w_ind (R := fun A k j => Fm (k + i) (j + i') A) (by gdd [(sig_w _).ap3]) ?_ ?_ ?_ ?_ ?_
  · intro k j s t h h'; simp only [w_Eq, w_Ne]; exact ⟨⟨tm_weak h, tm_weak h'⟩, tm_weak h, tm_weak h'⟩
  · intro k j t X h h' a
    have : St (k + i) (j + i') X := by
      rcases sw_cases h' with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, -⟩
      · exact sw_fX.mpr rfl
      · exact sw_bX.mpr (l.trans_le le_self_add)
      · exact sw_Cm.mpr ⟨s, by rw [← c]; exact a A rfl⟩
    simp only [w_El, w_Nl]; exact ⟨⟨tm_weak h, this⟩, tm_weak h, this⟩
  · intro k j A B _ _ a b; simp only [w_An, w_Or]; exact ⟨⟨a, b⟩, a, b⟩
  · intro k j F _ a; rw [c] at a; simp only [w_Al, w_Ex]; exact ⟨a, a⟩
  · intro k j F _ a; rw [c] at a; simp only [w_As, w_Es]; exact ⟨a, a⟩
/-- **The set term {x : A(x)}** has no open variables, if A has only x. -/
theorem cdX_Cm (h : Fm 1 0 A) (s : sh A = 0) : CdX (Cm A) := by
  have w (k j : 𝔐.N) : Fm (k + 1) j A := by have := fm_weak (i := k) (i' := j) A 1 0 h; rwa [zero_add, add_comm 1 k] at this
  refine ⟨fun k j => sw_Cm.mpr ⟨s, w k j⟩, fun b c k => ?_⟩
  cases b
  · rw [ins_Cm, ic_n3]; exact congrArg (nd 12 · 0) (Hil.ins_id (w k 0)).1
  · rw [ins_Cm, ic_s3, _root_.add_zero]; exact congrArg (nd 12 · 0) (Hil.ins_id (w 0 k)).2

/-- The closure of a formula, for both kinds of variables. -/
theorem dv_clS : ∀ {k : ℕ} (φ : Fml Syn.Tm 0 k), (∀ C : Fin k → 𝔐.N, (∀ i, CdX (C i)) → DV V {gC C (nil : Fin 0 → 𝔐.N) φ}) → DV V {gC (nil : Fin 0 → 𝔐.N) (nil : Fin 0 → 𝔐.N) φ.clS}
  | 0, φ, h => h nil fun i => i.elim0
  | k+1, φ, h => dv_clS φ.allS fun C H => (DV.genS (Γ := ∅) (fun i => i.elim0) H bd_empty φ fun Y hY => (h _ (cdX_cons H hY)).mono (by stt)).mono (by stt)
theorem dv_cl {n k : ℕ} (φ : Fml Syn.Tm n k) (h : ∀ (C : Fin k → 𝔐.N) (c : Fin n → 𝔐.N), (∀ i, CdX (C i)) → (∀ i, Cd (c i)) → DV V {gC C c φ}) : DV V {gC (nil : Fin 0 → 𝔐.N) (nil : Fin 0 → 𝔐.N) φ.cl} :=
  dv_clS _ fun C H => dv_clN φ H (fun c hc => h C c H hc) nil

/-- **D2 on codes.** -/
theorem dv_mp {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N} (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) {φ ψ : Fml Syn.Tm n k} (h : DV V {gC C c (φ ⟹ ψ)}) (k : DV V {gC C c φ}) : DV V {gC C c ψ} := by
  rw [gC_imp] at h
  refine DV.cut (k.mono (by stt)) ((DV.impE (Γ := ∅) (h.mono (by stt)) (fm_gC hc H φ) (fm_gC hc H ψ)).mono (by stt)) (fm_gC hc H φ)
end

/-! ### What SOx derives -/

/-- **For formulas with codes in S the code is the same.** -/
theorem cG_emb {n k : ℕ} (φ : Fml Syn.Tm n k) : ∀ {e : Fin n → ℕ → 𝔐.N} {E : Fin k → ℕ → 𝔐.N} {d D : ℕ}, (∀ i j, d ≤ j → Gtz.Tm (L j) (e i j)) → (∀ i j J, d ≤ j → D ≤ J → Gts.St (L j) (L J) (E i J)) →
    cG e E d D φ = Gts.Unp.cG e E d D φ := by
  induction φ with
  | eq | lt | mem => intro e E d D _ _; rfl
  | not φ h => intro e E d D q Q; simp only [cG, Gts.Unp.cG, h q Q]; exact ng_emb (Gts.Unp.fm_cG φ q Q)
  | and φ ψ h k => intro e E d D q Q; simp only [cG, Gts.Unp.cG, h q Q, k q Q]
  | all φ h =>
    intro e E d D q Q
    simp only [cG, Gts.Unp.cG]; rw [h (fun i j l => ?_) fun i j J l l' => Q i j J (by omega) l']
    induction i using Fin.cases with
    | zero => exact Unprov.tm_bnd l
    | succ i => exact q i j (by omega)
  | allS φ h =>
    intro e E d D q Q
    simp only [cG, Gts.Unp.cG]; rw [h q fun i j J l l' => ?_]; rfl
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero, bnX]; exact Gts.sw_bX.mpr (by rw [L_lt']; omega)
    | succ i => exact Q i j J l (by omega)
/-- **The code of a sentence.** -/
noncomputable def sC (φ : Sentence) : 𝔐.N := gC nil nil φ
theorem sC_emb (φ : Sentence) : (sC φ : 𝔐.N) = Gts.Unp.sC φ := cG_emb φ (fun i => i.elim0) fun i => i.elim0
/-- **What ACA₀ with induction for all formulas derives, S + TI derives on codes.** -/
theorem dv_of_sox {V : 𝔐.N} {φ : Sentence} (p : Prv SOx φ) : DV V {(sC φ : 𝔐.N)} := by rw [sC_emb]; exact dv_emb (Gts.Unp.dv_of_prv p)
end LogicUnity.CrossRepo.WeakBase.Fsp.Tib.Unp
