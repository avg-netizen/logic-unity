import RoadWeakBaseSepFGThy
import RoadWeakBaseSepFGPi
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetMain
import LogicUnity.CrossRepo.RoadWeakBaseCovOrdSen
import LogicUnity.CrossRepo.RoadWeakBaseSocTree

/-!
# WEAK BASE: Gödel's second theorem for ACA₀ with induction for all formulas and transfinite induction along the canonical codes

* `Dt Γ`: some derivation of S with the rule TI along the canonical codes (`Gts.SepF.Der`) has its end sequent in Γ. `dt_dv`: what S derives, this system derives. `Dt.ti`: the rule.
* **`dt_ti`**: each axiom of transfinite induction of `TCo` has a derivation, on codes. **`dt_of_prv`**: so what `TCo` derives, this system derives on codes.
* `Bc φ`: "the code of φ has a derivation in this system", a sentence ∃z θ, θ bounded. **`condTC`**: all the conditions `Cond TCo Bc tcPi1`.
* **`tco_con`**: so `TCo` does not derive `tcPi1`, "no derivation of the system has the empty end sequent". `tco_not`: nor a sentence from which RCA₀ derives `tcPi1`.
* **`full_red`**: a statement on the reduction (`ConF`) gives that ACA₀ with induction for all formulas derives none of the implications from `gfSent`, `ndSent`, `codSent` to `moSent`, `swSent`, `foSent`, `covcSent`, `ntSent`, `ktSent`.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepFG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (Mem nil_iff mem_lt Or' An Al Eq' fv cst L tm_zero Ar Ne' ng)
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (Cd cd_fv)
open LogicUnity.CrossRepo.WeakBase.Gts.SepF (lam ar_lam hyp lc lc_eq hyp_eq need_ti der_ti dTi der_s need_s)
open LogicUnity.CrossRepo.WeakBase.Gts.SepF.Pit (pDer pnee tcPi1 tru_tcPi1 ar_tcPi1)
open LogicUnity.CrossRepo.WeakBase.Gts.Unp (gC gn gO sC sC_ar gC_all gC_allS gC_imp gC_upN fm_gC fm_gn ins_gn ins_gO CdX cdX_fX cdX_cons Bd bd_empty fo_gd dv_of_prv dv_of_drv cG cG_ar cG_sub ng_ng_cG)
open LogicUnity.CrossRepo.WeakBase.Unprov (SOx Cond bot ar_and cS L_cN L_oN go gc_at cT_nT ins_go cd_cons pB tru_pB ar_pB pB_shape diag dD nm sig_comp_sent gen cF cF_sub bnd tm_bnd)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Inclusions between sets that are written out. -/
local macro "stt" : tactic => `(tactic| (intro X; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]; tauto))

noncomputable section

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- **A derivation of the system with TI whose end sequent lies in Γ.** -/
def Dt (Γ : Set 𝔐.N) : Prop := ∃ d, SepF.Der d ∧ ∀ X, Mem X (SepF.need d) → X ∈ Γ
/-- What S derives. -/
theorem dt_dv {Γ : Set 𝔐.N} (h : Dv Γ) : Dt Γ := by obtain ⟨d, h, m⟩ := h; exact ⟨d, der_s d h, by rwa [need_s d h]⟩
namespace Dt
variable {Γ Δ : Set 𝔐.N} {A B C F t a : 𝔐.N}
theorem mono (h : Dt Γ) (k : Γ ⊆ Δ) : Dt Δ := by obtain ⟨d, h, m⟩ := h; exact ⟨d, h, fun X x => k (m X x)⟩
theorem orl (h : Dt (insert A Γ)) (f : Gts.Fm 0 0 (Or' A B)) : Dt (insert (Or' A B) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨Gtz.dOr 0 A B d, SepF.der_or.mpr ⟨.inl rfl, f, h⟩, fun X x => ?_⟩
  rcases SepF.need_or.mp x with e | ⟨x, n⟩
  · exact .inl e
  · rw [if_pos rfl] at n; exact .inr ((m X x).resolve_left n)
theorem orr (h : Dt (insert B Γ)) (f : Gts.Fm 0 0 (Or' A B)) : Dt (insert (Or' A B) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨Gtz.dOr 1 A B d, SepF.der_or.mpr ⟨.inr rfl, f, h⟩, fun X x => ?_⟩
  rcases SepF.need_or.mp x with e | ⟨x, n⟩
  · exact .inl e
  · rw [if_neg one_ne] at n; exact .inr ((m X x).resolve_left n)
theorem or (h : Dt (insert A (insert B Γ))) (f : Gts.Fm 0 0 (Or' A B)) : Dt (insert (Or' A B) Γ) :=
  (((h.orl f).mono (Set.insert_comm _ _ _).subset).orr f).mono (by simp)
theorem all (h : Dt (insert (Gts.ins false (fv a) 0 A) Γ)) (f : Gts.Fm 0 0 (Al A)) (oA : ¬ Gts.Oc (fv a) A) (o : ∀ X ∈ Γ, ¬ Gts.Oc (fv a) X) : Dt (insert (Al A) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨Gtz.dAl A a d, SepF.der_all.mpr ⟨f, h, oA, fun X x q => o X ((m X x).resolve_left q)⟩, fun X x => ?_⟩
  rcases SepF.need_all.mp x with e | ⟨x, q⟩
  exacts [.inl e, .inr ((m X x).resolve_left q)]
theorem als (h : Dt (insert (Gts.ins true (fX a) 0 F) Γ)) (f : Gts.Fm 0 0 (As F)) (oA : ¬ Gts.Oc (fX a) F) (o : ∀ X ∈ Γ, ¬ Gts.Oc (fX a) X) : Dt (insert (As F) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dAs F a d, SepF.der_as.mpr ⟨f, h, oA, fun X x q => o X ((m X x).resolve_left q)⟩, fun X x => ?_⟩
  rcases SepF.need_as.mp x with e | ⟨x, q⟩
  exacts [.inl e, .inr ((m X x).resolve_left q)]
theorem cut (h : Dt (insert C Γ)) (k : Dt (insert (Gts.ng C) Γ)) (f : Gts.Fm 0 0 C) : Dt Γ := by
  obtain ⟨d, h, m⟩ := h
  obtain ⟨e, k, n⟩ := k
  refine ⟨Gtz.dCut C d e, SepF.der_cut.mpr ⟨f, h, k⟩, fun X x => ?_⟩
  rcases SepF.need_cut.mp x with ⟨x, q⟩ | ⟨x, q⟩
  exacts [(m X x).resolve_left q, (n X x).resolve_left q]
/-- **Transfinite induction along the canonical codes**: from ¬∀y(y before a → A(y)), A(a) to A(t), a new. -/
theorem ti (h : Dt (insert (Gts.ng (hyp A (fv a))) (insert (Gts.ins false (fv a) 0 A) Γ))) (f : Gts.Fm 1 0 A) (ht : Gtz.Tm 0 t) (oA : ¬ Gts.Oc (fv a) A) (o : ∀ X ∈ Γ, ¬ Gts.Oc (fv a) X) : Dt (insert (Gts.ins false t 0 A) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dTi A a t d, der_ti.mpr ⟨f, ht, h, oA, fun X x q q' => o X (((m X x).resolve_left q).resolve_left q')⟩, fun X x => ?_⟩
  rcases need_ti.mp x with e | ⟨x, q, q'⟩
  exacts [.inl e, .inr (((m X x).resolve_left q).resolve_left q')]
theorem empty (h : Dt (∅ : Set 𝔐.N)) : ∃ d : 𝔐.N, SepF.Der d ∧ SepF.need d = 0 := by
  obtain ⟨d, h, m⟩ := h
  exact ⟨d, h, nil_iff.mpr fun X x => m X x⟩
end Dt

/-! ### Transfinite induction on codes -/

section
variable {n m k : ℕ} {Γ : Set 𝔐.N}
theorem Dt.gen {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N} (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (b : Bd Γ) (φ : Fml Tm (n+1) k) (h : ∀ x, Cd x → Dt (insert (gC C (Fin.cons x c) φ) Γ)) : Dt (insert (gC C c φ.all) Γ) := by
  have F := fm_gC hc H φ.all
  rw [gC_all] at F ⊢
  obtain ⟨a, na⟩ := (b.ins (gn C c φ)).new
  refine Dt.all (a := a) ?_ F (na _ (.inl rfl)).1 fun X m => (na X (.inr m)).1
  rw [(ins_gn hc H φ _).1]; exact h _ (cd_fv a)
theorem Dt.genS {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N} (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (b : Bd Γ) (φ : Fml Tm n (k+1)) (h : ∀ Y, CdX Y → Dt (insert (gC (Fin.cons Y C) c φ) Γ)) : Dt (insert (gC C c φ.allS) Γ) := by
  have F := fm_gC hc H φ.allS
  rw [gC_allS] at F ⊢
  obtain ⟨a, na⟩ := (b.ins (gO C c φ)).new
  refine Dt.als (a := a) ?_ F (na _ (.inl rfl)).2 fun X m => (na X (.inr m)).2
  rw [(ins_gO hc H φ _).1]; exact h _ (cdX_fX a)
/-- The closure of a formula. -/
theorem dt_clN {C : Fin k → 𝔐.N} (H : ∀ i, CdX (C i)) : ∀ {n : ℕ} (φ : Fml Tm n k), (∀ c : Fin n → 𝔐.N, (∀ i, Cd (c i)) → Dt {gC C c φ}) → ∀ c : Fin 0 → 𝔐.N, Dt {gC C c φ.clN}
  | 0, φ, h, c => h c fun i => i.elim0
  | n+1, φ, h, c => dt_clN H φ.all (fun c hc => (Dt.gen (Γ := ∅) hc H bd_empty φ fun x hx => (h _ (cd_cons hc hx)).mono (by stt)).mono (by stt)) c
theorem dt_clS : ∀ {k : ℕ} (φ : Fml Tm 0 k), (∀ C : Fin k → 𝔐.N, (∀ i, CdX (C i)) → Dt {gC C (nil : Fin 0 → 𝔐.N) φ}) → Dt {gC (nil : Fin 0 → 𝔐.N) (nil : Fin 0 → 𝔐.N) φ.clS}
  | 0, φ, h => h nil fun i => i.elim0
  | k+1, φ, h => dt_clS φ.allS fun C H => (Dt.genS (Γ := ∅) (fun i => i.elim0) H bd_empty φ fun Y hY => (h _ (cdX_cons H hY)).mono (by stt)).mono (by stt)
theorem dt_cl {n k : ℕ} (φ : Fml Tm n k) (h : ∀ (C : Fin k → 𝔐.N) (c : Fin n → 𝔐.N), (∀ i, CdX (C i)) → (∀ i, Cd (c i)) → Dt {gC C c φ}) : Dt {(sC φ.cl : 𝔐.N)} :=
  dt_clS _ fun C H => dt_clN H φ (fun c hc => h C c H hc) nil

/-- The code of ∀y(y before x → φ(y)). -/
theorem gC_hyp (φ : Fml Tm (m+1) k) {c : Fin m → 𝔐.N} {C : Fin k → 𝔐.N} (hc : ∀ i, Cd (c i)) {x : 𝔐.N} (hx : Cd x) :
    gC C (Fin.cons x c) (.all (lm (.var 0) (.var 1) ⟹ wk1 φ)) = hyp (gn C c φ) x := by
  have e2 : cG (Fin.cons (bnd 0) fun i _ => (Fin.cons x c : Fin (m+1) → 𝔐.N) i) (fun i _ => C i) 1 0 (lm (.var 0) (.var 1) : Fml Tm (m+2) k) = go (cns x nil) lam := by
    refine (cG_ar _ (ar_lm _ _) fun i j l => ?_).trans ?_
    · induction i using Fin.cases with
      | zero => exact tm_bnd l
      | succ i => exact (cd_cons hc hx i).tm j
    · refine (cF_sub lam _ _ _ _).trans (congrArg (cF · 1 lam) (funext fun i => funext fun j => ?_))
      exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i
  have e3 : cG (Fin.cons (bnd 0) fun i _ => (Fin.cons x c : Fin (m+1) → 𝔐.N) i) (fun i _ => C i) 1 0 (wk1 φ) = gn C c φ := by
    refine (cG_sub φ _ _ _ _ _ _).trans (congrArg (cG · (fun i _ => C i) 1 0 φ) (funext fun i => funext fun j => ?_))
    exact Fin.cases rfl (fun _ => rfl) i
  rw [gC_all, hyp_eq, lc_eq, ← e2, ← e3]
  congr 1
  change Gts.ng (An _ (Gts.ng _)) = _
  rw [Gts.ng_An, ng_ng_cG]
/-- **The axiom for φ on codes**, for closed codes in place of its variables. -/
theorem dt_tiF (φ : Fml Tm (m+1) k) {c : Fin m → 𝔐.N} {C : Fin k → 𝔐.N} (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) : Dt {gC C c (tiF φ)} := by
  have F := fm_gC hc H (tiF φ)
  have FA := fm_gC hc H φ.all
  rw [tiF, gC_imp] at F ⊢
  refine (Dt.or (Γ := ∅) ?_ F).mono (by stt)
  obtain ⟨a, na⟩ := (((bd_empty (𝔐 := 𝔐)).ins (Gts.ng (gC C c (prog φ)))).ins (gn C c φ)).new
  rw [gC_all] at FA ⊢
  have h' := cd_cons hc (cd_fv a)
  refine (Dt.all (Γ := {Gts.ng (gC C c (prog φ))}) (a := a) ?_ FA (na _ (.inl rfl)).1 fun X m => (na X (.inr (.inl m))).1).mono (by stt)
  refine Dt.ti (Γ := {Gts.ng (gC C c (prog φ))}) (a := a) ?_ (fm_gn hc H φ) Gtz.tm_fv (na _ (.inl rfl)).1 fun X m => (na X (.inr (.inl m))).1
  rw [← gC_hyp φ hc (cd_fv a), (ins_gn hc H φ _).1]
  -- the rest is logic: from prog φ and ∀y(y before a → φ(y)) follows φ(a)
  have d : Dv (insert (gC C c (prog φ)) {Gts.ng (gC C c (prog φ))}) := (fo_gd hc H (prog φ)).idn
  have d := Dv.inst hc H _ (cd_fv a) d
  rw [gC_imp] at d
  exact dt_dv (Dv.impE d (fm_gC h' H _) (fm_gC h' H φ))
end
/-- **Each axiom of transfinite induction, on codes.** -/
theorem dt_ti {m k : ℕ} (φ : Fml Tm (m+1) k) : Dt {(sC (tiF φ).cl : 𝔐.N)} := dt_cl _ fun _ _ H hc => dt_tiF φ hc H
/-- **Modus ponens.** -/
theorem dt_mp {φ ψ : Sentence} (h : Dt {(sC (φ ⟹ ψ) : 𝔐.N)}) (k : Dt {(sC φ : 𝔐.N)}) : Dt {(sC ψ : 𝔐.N)} := by
  have hc : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  have H : ∀ i, CdX ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  have d : Drv [φ ⟹ ψ, φ] ψ := by
    refine .raa (φ := ψ) (ψ := φ ⋏ ∼ψ) (.andI (.ax (by simp)) (.ax (by simp))) (.ax (by simp [Fml.imp]))
  have d := dt_dv (dv_of_drv (𝔐 := 𝔐) d H hc)
  refine Dt.cut (C := sC φ) (k.mono (by stt)) (Dt.cut (C := sC (φ ⟹ ψ)) (h.mono (by stt)) (d.mono ?_) (fm_gC hc H _)) (fm_gC hc H _)
  rintro X (rfl | ⟨χ, m, rfl⟩)
  · exact .inr (.inr rfl)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl)]
end
/-- From φ, Γ ⊢ ψ to Γ ⊢ φ → ψ. -/
theorem drv_imp {n k : ℕ} {Γ : List (Fml Tm n k)} {φ ψ : Fml Tm n k} (d : Drv (φ :: Γ) ψ) : Drv Γ (φ ⟹ ψ) := by
  have a : Drv ((φ ⋏ ∼ψ) :: Γ) φ := .andL (ψ := ∼ψ) (.ax (by simp))
  have b : Drv ((φ ⋏ ∼ψ) :: Γ) (∼φ) := .notI (d.weak (by intro X; simp; tauto)) (.andR (φ := φ) (.ax (by simp)))
  exact .notI (φ := φ ⋏ ∼ψ) a b
/-- **D1: what `TCo` derives, the system derives on codes**, in every model of RCA₀. -/
theorem dt_of_prv {𝔐 : Model.{0}} [RCA0 𝔐] {φ : Sentence} (p : Prv TCo φ) : Dt {(sC φ : 𝔐.N)} := by
  obtain ⟨l, m, d⟩ := p
  induction l generalizing φ with
  | nil => exact dt_dv (dv_of_prv ⟨[], by simp, d⟩)
  | cons ψ l ih =>
    refine dt_mp (ih (fun χ h => m χ (by simp [h])) (drv_imp d)) ?_
    rcases m ψ (by simp) with h | ⟨a, k, χ, rfl⟩
    · exact dt_dv (dv_of_prv ⟨[ψ], by simpa using h, .ax (by simp)⟩)
    · exact dt_ti χ

/-! ### The predicate -/

/-- "The system derives c." -/
def prC : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => Dt {(v 0 : 𝔐.N)} :=
  (Sg.ex (n := 1) (k := 0) (R := fun 𝔐 _ v d _ => SepF.Der d ∧ ∀ X, X < SepF.Pit.nee d → Mem X (SepF.Pit.nee d) → X = v 0)
    (Pf.and (.ap1 (P := fun _ _ x => SepF.Der x) pDer (.var 0))
      (Pf.ball (B := fun 𝔐 _ w _ => SepF.Pit.nee (w 0)) (R := fun 𝔐 _ w X _ => Mem X (SepF.Pit.nee (w 0)) → X = w 1) (pnee (.var 0))
        (Pf.imp (Fnf.Pit.afMem (.var 0) (pnee (.var 1))) (.eqF (.var 0) (.var 2))))).pos).cast fun 𝔐 _ v _ =>
    exists_congr fun d => and_congr_right fun hd => by
      rw [← SepF.Pit.der_nee _ hd]
      exact ⟨fun h X m => h X (mem_lt m) m, fun h X _ m => h X m⟩
/-- **"The code of φ has a derivation in S with TI along the canonical codes."** -/
def Bc (φ : Sentence) : Sentence := pB (P := fun _ _ x => Dt {x}) prC Unprov.cN φ
theorem tru_Bc (𝔐 : Model.{0}) [RCA0 𝔐] {φ : Sentence} (a : Ar φ = true) : Syn.Tru 𝔐 (Bc φ) ↔ Dt {(sC φ : 𝔐.N)} := by
  rw [sC_ar a, ← L_cN]; exact tru_pB (P := fun _ _ x => Dt {x}) prC Unprov.cN 𝔐 φ
theorem ar_Bc (φ : Sentence) : Ar (Bc φ) = true := ar_pB (P := fun _ _ x => Dt {x}) prC Unprov.cN φ
theorem Bc_shape (φ : Sentence) : ∃ θ : Fml Tm 1 0, Bdd θ ∧ Bc φ = θ.ex := pB_shape (P := fun _ _ x => Dt {x}) prC Unprov.cN φ
theorem Bc_D1 {φ : Sentence} (a : Ar φ = true) (p : Prv TCo φ) : Prv TCo (Bc φ) := of_rca (rca_prv.{0} fun 𝔐 _ => (tru_Bc 𝔐 a).mpr (dt_of_prv p))
theorem Bc_D2 {φ ψ : Sentence} (a : Ar φ = true) (b : Ar ψ = true) : Prv TCo (Bc (φ ⟹ ψ) ⟹ Bc φ ⟹ Bc ψ) := by
  refine of_rca (rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun h => sat_imp.mpr fun g => ?_)
  exact (tru_Bc 𝔐 b).mpr (dt_mp ((tru_Bc 𝔐 (φ := φ ⟹ ψ) (ar_and.mpr ⟨a, b⟩)).mp h) ((tru_Bc 𝔐 a).mp g))
theorem Bc_D3 (φ : Sentence) : Prv TCo (Bc φ ⟹ Bc (Bc φ)) := of_rca <| Fnf.Pit.prv_impl fun 𝔐 _ h => by
  rw [tru_Bc 𝔐 (ar_Bc φ), sC_ar (ar_Bc φ)]
  obtain ⟨θ, b, e⟩ := Bc_shape φ
  rw [e] at h ⊢
  exact dt_dv (Gts.dv_emb (sig_comp_sent gen b h))
/-- A derivation of ⊥ gives a derivation of the empty sequent. -/
theorem dt_bot {𝔐 : Model.{0}} [RCA0 𝔐] (h : Dt {(sC bot : 𝔐.N)}) : ∃ d : 𝔐.N, SepF.Der d ∧ SepF.need d = 0 := by
  have e : (sC bot : 𝔐.N) = Gts.ng (Eq' (cst 0) (cst 0)) := rfl
  have q : Dt (∅ : Set 𝔐.N) := Dt.cut (C := Eq' (cst 0) (cst 0)) (dt_dv (Dv.refl tm_zero (.inl rfl))) (h.mono (by rw [e]; rintro X rfl; exact .inl rfl)) (w_Eq.mpr ⟨tm_zero, tm_zero⟩)
  exact q.empty
theorem Bc_con : Prv TCo (tcPi1 ⟹ ∼(Bc bot)) :=
  of_rca (rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun h b => (tru_tcPi1 𝔐).mp h (dt_bot ((tru_Bc 𝔐 rfl).mp b)))
theorem Bc_fix : ∃ G : Sentence, Ar G = true ∧ Prv TCo (G ⟺ ∼(Bc G)) := by
  have hc {𝔐 : Model.{0}} [RCA0 𝔐] : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  obtain ⟨G, a, h⟩ := diag (D := fun _ _ x => Gtz.ins (nm x) 0 x) dD Unprov.cN Unprov.oN (fun ψ _ _ _ => by
    rw [L_cN, cS, gc_at, cT_nT]
    conv_lhs => arg 3; rw [L_oN]
    exact (ins_go hc ψ _).1) prC.θ.ex (show Ar prC.θ = true from Fnf.Pit.ar_bdd prC.b rfl)
  exact ⟨G, a, of_rca h⟩
/-- **All the conditions, for `TCo`, the predicate `Bc` and the consistency sentence `tcPi1`.** -/
theorem condTC : Cond TCo Bc tcPi1 where
  ar φ _ := ar_Bc φ
  D1 _ a p := Bc_D1 a p
  D2 _ _ a b := Bc_D2 a b
  D3 φ _ := Bc_D3 φ
  fix := Bc_fix
  con := Bc_con
end
/-- **Gödel's second theorem for `TCo`**: it does not derive the consistency of S with the rule TI along the canonical codes. -/
theorem tco_con : ¬ Prv TCo tcPi1 := condTC.second tco_nat
/-- **`TCo` derives no sentence from which RCA₀ derives `tcPi1`.** -/
theorem tco_not {φ : Sentence} (h : Prv RCA (φ ⟹ tcPi1)) : ¬ Prv TCo φ := fun p => tco_con (tco_mp h p)

/-! ### The implications -/

/-- **What the reduction has to give**: in every model of RCA₀, if no sequence in M descends, then no derivation of the system has the empty end sequent. -/
def ConF : Prop := Prv RCA (Uni.moSent ⟹ tcPi1)
/-- **So ACA₀ with induction for all formulas derives none of these implications.** -/
theorem full_red (h : ConF) {φ ψ : Sentence} (hφ : φ = Uni.gfSent ∨ φ = Uni.ndSent ∨ φ = Uni.codSent)
    (hψ : ψ = Uni.moSent ∨ ψ = Uni.swSent ∨ ψ = Uni.foSent ∨ ψ = Uni.covcSent ∨ ψ = Uni.ntSent ∨ ψ = Uni.ktSent) : ¬ Prv SOx (φ ⟹ ψ) := fun p => by
  have a : Prv TCo φ := by rcases hφ with rfl | rfl | rfl; exacts [tco_gf.1, tco_nd, tco_gf.2]
  have b : Prv TCo ψ := prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((Unprov.Prv.mono sox_tco p).sound 𝔐 M) (a.sound 𝔐 M)
  have l {α β : Sentence} (i : Prv RCA (α ⟺ β)) : Prv RCA (α ⟹ β) := let ⟨Γ, m, d⟩ := i; ⟨Γ, m, d.andL⟩
  have fo (q : Prv TCo Uni.foSent) : Prv TCo Uni.moSent := tco_mp (l Uni.fo_mo_iff_prv) q
  have cv (q : Prv TCo Uni.covcSent) : Prv TCo Uni.moSent := fo (tco_mp Uni.covc_fo_prv q)
  refine tco_not h ?_
  rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [b, tco_mp (l Uni.sw_mo_iff_prv) b, fo b, cv b, cv (tco_mp Uni.nt_covc_prv b), cv (tco_mp Uni.kt_covc_prv b)]
end LogicUnity.CrossRepo.WeakBase.Gts.SepFG
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepFG.condTC
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepFG.full_red
