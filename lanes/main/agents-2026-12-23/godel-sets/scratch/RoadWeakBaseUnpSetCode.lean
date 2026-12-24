import LogicUnity.CrossRepo.RoadWeakBaseUnpSetEmb
import LogicUnity.CrossRepo.RoadWeakBaseUnprovDrv

/-!
# WEAK BASE: codes of formulas with set variables, in the system S

* **`cG e E d D φ`**: the code of φ below d quantifiers over numbers and D over sets, with the codes e for its number variables and E for its set variables. `gC C c φ`: φ with closed codes c, C; `go'`, `gO`: with the number variable 0, the set variable 0 open, for the place of a quantifier.
* The laws: `ins_gn`, `ins_gO` (a closed term, a closed set term in place of the open variable), `fm_gC` (codes are formulas of S), `gC_sub` and its cases, `sh_cG` (no quantifier over sets in the code of an arithmetical formula).
* **`gC_ar`**: for a formula without set variables the code is that of `RoadWeakBaseUnprovCode`, a formula of PAT.

Everything in every model of RCA₀.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts.Unp
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (Cd cd_fv cd_zero L_zero L_succ L_lt')
open LogicUnity.CrossRepo.WeakBase.Unprov (cT cT_sub bnd cF gc go tm_cT tm_bnd cd_cons cd_cT fm_cF)
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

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
theorem fm_cG {n k : ℕ} (φ : Fml Syn.Tm n k) : ∀ {e : Fin n → ℕ → 𝔐.N} {E : Fin k → ℕ → 𝔐.N} {d D : ℕ}, (∀ i j, d ≤ j → Gtz.Tm (L j) (e i j)) → (∀ i j J, d ≤ j → D ≤ J → St (L j) (L J) (E i J)) →
    Fm (L d) (L D) (cG e E d D φ) := by
  induction φ with
  | eq s t => intro e E d D h H; exact w_Eq.mpr ⟨tm_cT (fun i => h i d le_rfl) s, tm_cT (fun i => h i d le_rfl) t⟩
  | lt s t =>
    intro e E d D h H
    have q : Gtz.Tm (L (d+1)) (bv (L 0) : 𝔐.N) := by rw [tm_bv, L_lt']; omega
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

/-- **Without set variables: the code in PAT.** -/
theorem cG_ar {n k : ℕ} (φ : Fml Syn.Tm n k) (a : Ar φ = true) : ∀ {e : Fin n → ℕ → 𝔐.N} {E : Fin k → ℕ → 𝔐.N} {d D : ℕ}, (∀ i j, d ≤ j → Gtz.Tm (L j) (e i j)) → cG e E d D φ = cF e d φ := by
  induction φ with
  | eq | lt => intro e E d D _; rfl
  | mem => simp [Ar] at a
  | not φ h => intro e E d D q; simp only [cG, cF, h a q]; exact ng_emb (fm_cF φ q).1
  | and φ ψ h k => intro e E d D q; simp only [Ar, Bool.and_eq_true] at a; simp only [cG, cF, h a.1 q, k a.2 q]
  | all φ h =>
    intro e E d D q
    simp only [cG, cF]; rw [h a]
    intro i j l
    induction i using Fin.cases with
    | zero => exact tm_bnd l
    | succ i => exact q i j (by omega)
  | allS => simp [Ar] at a

/-! ### Closed codes for the variables -/

/-- **A set term without open bound variables**: substitution does not change it. -/
structure CdX (X : 𝔐.N) : Prop where
  st : ∀ k j, St k j X
  ins : ∀ b s k, Gts.ins b s k X = X
theorem cdX_fX (a : 𝔐.N) : CdX (fX a) := ⟨fun _ _ => sw_fX.mpr rfl, fun _ _ _ => by simp⟩
theorem insb_cd {c : 𝔐.N} (h : Cd c) (b : Bool) (s k : 𝔐.N) : ins b s k c = c := by
  cases b
  · rw [insT_emb (h.tm 0)]; exact h.ins s k
  · exact so_tm (hG := fn_insG) (lc_ins true) (h.tm 0)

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
theorem gC_ar (h : ∀ i, Cd (c i)) (φ : Fml Syn.Tm n k) (a : Ar φ = true) : gC C c φ = gc c φ := cG_ar φ a fun i j _ => (h i).tm j
end
end LogicUnity.CrossRepo.WeakBase.Gts.Unp
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.gC_ar
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.ins_gO
