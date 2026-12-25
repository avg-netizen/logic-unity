import RoadWeakBaseSepMGThy
import RoadWeakBaseSepMGPi
import LogicUnity.CrossRepo.RoadWeakBaseUnprovPat

/-!
# Over the system M in place of the canonical codes. WEAK BASE, the separation: Gödel's second theorem for Peano arithmetic with transfinite induction along N₀

Made from `RoadWeakBaseSepGMain` by a change of names (lanes/main/agents-2026-12-23/separation-cover/scratch/portg.py); N, N₀ stand here for N(M), N₀(M).

* `Dt Γ`: some derivation of PAT with the rule TI along N₀ (`MSep.Der`) has its end sequent in Γ. `dt_dv`: what PAT derives, this system derives. `Dt.ti`: the rule.
* **`dt_ti`**: each axiom of transfinite induction of `TLx` has a derivation, on codes. **`dt_of_prv`**: so what `TLx` derives, this system derives on codes.
* `Bl φ`: "the code of φ has a derivation in this system", a sentence ∃z θ, θ bounded. **`condTL`**: all the conditions `Cond TLx Bl tlPi1`.
* **`tlx_con`**: so `TLx` does not derive `tlPi1`, "no derivation of the system has the empty end sequent". **`wo_not`**: ACA₀ with "N₀ is a well-order" derives no sentence from which RCA₀ derives `tlPi1`.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.MSepG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (Mem nil_iff mem_lt ng Or' An Al Eq' fv cst Oc Ar ar_sub L fm_Or tm_zero)
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (Dv Cd cd_fv)
open LogicUnity.CrossRepo.WeakBase.MSep (Der need lam hyp lc lc_eq hyp_eq der_or need_or der_all need_all der_cut need_cut der_ti need_ti dTi der_pat need_pat)
open LogicUnity.CrossRepo.WeakBase.MSep.Pit (nee der_nee pDer pnee tlPi1 tru_tlPi1 ar_tlPi1)
open LogicUnity.CrossRepo.WeakBase.Unprov (PAx SOx Cond bot ar_and cS L_cN L_oN gc go cT_nT ins_go gc_at gc_imp gc_all fo_gd fm_go cd_cons Bd bd_empty dv_of_drv Ng ng_cons pB tru_pB ar_pB pB_shape diag dD nm sig_comp_sent gen cF cF_sub bnd ng_ng_cF dv_clN_inst dv_of_prv gc_sub)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Inclusions between sets that are written out. -/
local macro "stt" : tactic => `(tactic| (intro X; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]; tauto))

noncomputable section

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- **A derivation of the system with TI whose end sequent lies in Γ.** -/
def Dt (Γ : Set 𝔐.N) : Prop := ∃ d, Der d ∧ ∀ X, Mem X (need d) → X ∈ Γ
/-- What PAT derives. -/
theorem dt_dv {Γ : Set 𝔐.N} (h : Dv Γ) : Dt Γ := by obtain ⟨d, h, m⟩ := h; exact ⟨d, der_pat d h, by rwa [need_pat d h]⟩
namespace Dt
variable {Γ Δ : Set 𝔐.N} {A B C t a : 𝔐.N}
theorem mono (h : Dt Γ) (k : Γ ⊆ Δ) : Dt Δ := by obtain ⟨d, h, m⟩ := h; exact ⟨d, h, fun X x => k (m X x)⟩
theorem orl (h : Dt (insert A Γ)) (f : Gtz.Fm 0 (Or' A B)) : Dt (insert (Or' A B) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨Gtz.dOr 0 A B d, der_or.mpr ⟨.inl rfl, f, h⟩, fun X x => ?_⟩
  rcases need_or.mp x with e | ⟨x, n⟩
  · exact .inl e
  · rw [if_pos rfl] at n; exact .inr ((m X x).resolve_left n)
theorem orr (h : Dt (insert B Γ)) (f : Gtz.Fm 0 (Or' A B)) : Dt (insert (Or' A B) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨Gtz.dOr 1 A B d, der_or.mpr ⟨.inr rfl, f, h⟩, fun X x => ?_⟩
  rcases need_or.mp x with e | ⟨x, n⟩
  · exact .inl e
  · rw [if_neg one_ne] at n; exact .inr ((m X x).resolve_left n)
theorem or (h : Dt (insert A (insert B Γ))) (f : Gtz.Fm 0 (Or' A B)) : Dt (insert (Or' A B) Γ) :=
  (((h.orl f).mono (Set.insert_comm _ _ _).subset).orr f).mono (by simp)
theorem all (h : Dt (insert (Gtz.ins (fv a) 0 A) Γ)) (f : Gtz.Fm 0 (Al A)) (oA : ¬ Oc a A) (o : ∀ X ∈ Γ, ¬ Oc a X) : Dt (insert (Al A) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨Gtz.dAl A a d, der_all.mpr ⟨f, h, oA, fun X x q => o X ((m X x).resolve_left q)⟩, fun X x => ?_⟩
  rcases need_all.mp x with e | ⟨x, q⟩
  exacts [.inl e, .inr ((m X x).resolve_left q)]
theorem cut (h : Dt (insert C Γ)) (k : Dt (insert (ng C) Γ)) (f : Gtz.Fm 0 C) : Dt Γ := by
  obtain ⟨d, h, m⟩ := h
  obtain ⟨e, k, n⟩ := k
  refine ⟨Gtz.dCut C d e, der_cut.mpr ⟨f, h, k⟩, fun X x => ?_⟩
  rcases need_cut.mp x with ⟨x, q⟩ | ⟨x, q⟩
  exacts [(m X x).resolve_left q, (n X x).resolve_left q]
/-- **Transfinite induction along N₀**: from ¬∀y(y before a → A(y)), A(a) to A(t), a new. -/
theorem ti (h : Dt (insert (ng (hyp A (fv a))) (insert (Gtz.ins (fv a) 0 A) Γ))) (f : Gtz.Fm 1 A) (ht : Gtz.Tm 0 t) (oA : ¬ Oc a A) (o : ∀ X ∈ Γ, ¬ Oc a X) : Dt (insert (Gtz.ins t 0 A) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dTi A a t d, der_ti.mpr ⟨f, ht, h, oA, fun X x q q' => o X (((m X x).resolve_left q).resolve_left q')⟩, fun X x => ?_⟩
  rcases need_ti.mp x with e | ⟨x, q, q'⟩
  exacts [.inl e, .inr (((m X x).resolve_left q).resolve_left q')]
theorem empty (h : Dt (∅ : Set 𝔐.N)) : ∃ d : 𝔐.N, Der d ∧ need d = 0 := by
  obtain ⟨d, h, m⟩ := h
  exact ⟨d, h, nil_iff.mpr fun X x => m X x⟩
end Dt

/-! ### Transfinite induction on codes -/

/-- The code of ∀y(y before x → φ(y)). -/
theorem gc_hyp {m : ℕ} (φ : Fml Tm (m+1) 0) {c : Fin m → 𝔐.N} (x : 𝔐.N) :
    gc (Fin.cons x c) (.all (lm (.var 0) (.var 1) ⟹ wk1 φ)) = hyp (go c φ) x := by
  have e : go (Fin.cons x c) (lm (.var 0) (.var 1) ⟹ wk1 φ) = Or' (ng (lc x)) (go c φ) := by
    have e2 : cF (Fin.cons (bnd 0) fun i _ => (Fin.cons x c : Fin (m+1) → 𝔐.N) i) 1 (lm (.var 0) (.var 1) : Fml Tm (m+2) 0) = go (cns x nil) lam := by
      refine (cF_sub lam _ _ _ _).trans (congrArg (cF · 1 lam) (funext fun i => funext fun j => ?_))
      exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i
    have e3 : cF (Fin.cons (bnd 0) fun i _ => (Fin.cons x c : Fin (m+1) → 𝔐.N) i) 1 (wk1 φ) = go c φ := by
      refine (cF_sub φ _ _ _ _).trans (congrArg (cF · 1 φ) (funext fun i => funext fun j => ?_))
      exact Fin.cases rfl (fun _ => rfl) i
    rw [lc_eq, ← e2, ← e3]
    change ng (An _ (ng _)) = _
    rw [Gtz.ng_An, ng_ng_cF]
  rw [gc_all, e, hyp_eq]
/-- **The axiom for φ on codes**, for closed codes in place of its variables. -/
theorem dt_tiF {m : ℕ} (φ : Fml Tm (m+1) 0) {c : Fin m → 𝔐.N} (hc : ∀ i, Cd (c i)) : Dt {gc c (tiF φ)} := by
  have F := (fo_gd hc (tiF φ)).f
  have FA := (fo_gd hc φ.all).f
  rw [tiF, gc_imp] at F ⊢
  refine (Dt.or (Γ := ∅) ?_ F).mono (by stt)
  obtain ⟨a, na⟩ := (((bd_empty (𝔐 := 𝔐)).ins (ng (gc c (prog φ)))).ins (go c φ)).new
  rw [gc_all] at FA ⊢
  have h' := cd_cons hc (cd_fv a)
  refine (Dt.all (Γ := {ng (gc c (prog φ))}) (a := a) ?_ FA (na _ (.inl rfl)) fun X m => na X (.inr (.inl m))).mono (by stt)
  refine Dt.ti (Γ := {ng (gc c (prog φ))}) (a := a) ?_ (fm_go hc φ).1 Gtz.tm_fv (na _ (.inl rfl)) fun X m => na X (.inr (.inl m))
  rw [← gc_hyp φ (fv a), (ins_go hc φ _).1]
  -- the rest is logic: from prog φ and ∀y(y before a → φ(y)) follows φ(a)
  have p : Prv PAx ((prog φ).upN ⟹ .all (lm (.var 0) (.var 1) ⟹ wk1 φ) ⟹ φ).clN := prv_iff.{0}.mpr fun 𝔑 _ => (sat_clN _).mpr fun v => by
    refine sat_imp.mpr fun h => sat_imp.mpr fun g => ?_
    have h : Sat (prog φ) (fun i => v i.succ) nil := by
      refine (sat_upN (prog φ) (v 0)).mp ?_
      convert h using 1
      exact Fin.cons_self_tail v
    have h := sat_imp.mp (sat_all.mp h (v 0))
    rw [show cns (v 0) (fun i => v i.succ) = v from Fin.cons_self_tail v] at h
    exact h g
  have q := dv_clN_inst _ (dv_of_prv (𝔐 := 𝔐) p) _ h'
  rw [gc_imp, gc_imp, Unprov.gc_upN] at q
  have F2 := fo_gd h' (.all (lm (.var 0) (.var 1) ⟹ wk1 φ) ⟹ φ)
  rw [gc_imp] at F2
  have q := Dv.impE (Γ := ∅) (q.mono (by stt)) (fo_gd hc (prog φ)) F2
  have q := Dv.impE (Γ := {ng (gc c (prog φ))}) (q.mono (by stt)) (fo_gd h' _) (fo_gd h' φ)
  exact dt_dv q
/-- The closure of a formula. -/
theorem dt_clN : ∀ {n : ℕ} (φ : Fml Tm n 0), (∀ c : Fin n → 𝔐.N, (∀ i, Cd (c i)) → Dt {gc c φ}) → ∀ c : Fin 0 → 𝔐.N, Dt {gc c φ.clN}
  | 0, φ, h, c => h c fun i => i.elim0
  | n+1, φ, h, c => dt_clN φ.all (fun c hc => by
      have f := (fo_gd hc φ.all).f
      rw [gc_all] at f ⊢
      obtain ⟨a, na⟩ := ((bd_empty (𝔐 := 𝔐)).ins (go c φ)).new
      refine (Dt.all (Γ := ∅) (a := a) ?_ f (na _ (.inl rfl)) fun X m => m.elim).mono (by stt)
      rw [(ins_go hc φ _).1]
      exact (h _ (cd_cons hc (cd_fv a))).mono (by stt)) c
/-- **Each axiom of transfinite induction, on codes.** -/
theorem dt_ti {m : ℕ} (φ : Fml Tm (m+1) 0) : Dt {(cS (tiF φ).clN : 𝔐.N)} := dt_clN _ (fun _ hc => dt_tiF φ hc) _
/-- **Modus ponens.** -/
theorem dt_mp {φ ψ : Sentence} (h : Dt {(cS (φ ⟹ ψ) : 𝔐.N)}) (k : Dt {(cS φ : 𝔐.N)}) : Dt {(cS ψ : 𝔐.N)} := by
  have hc : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  have d : Drv [φ ⟹ ψ, φ] ψ := by
    refine .raa (φ := ψ) (ψ := φ ⋏ ∼ψ) (.andI (.ax (by simp)) (.ax (by simp))) (.ax (by simp [Fml.imp]))
  have d := dt_dv (dv_of_drv (𝔐 := 𝔐) d hc)
  refine Dt.cut (C := cS φ) (k.mono (by stt)) (Dt.cut (C := cS (φ ⟹ ψ)) (h.mono (by stt)) (d.mono ?_) (fo_gd hc _).f) (fo_gd hc _).f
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
/-- **D1: what `TLx` derives, the system derives on codes**, in every model of RCA₀. -/
theorem dt_of_prv {𝔐 : Model.{0}} [RCA0 𝔐] {φ : Sentence} (p : Prv TLx φ) : Dt {(cS φ : 𝔐.N)} := by
  obtain ⟨l, m, d⟩ := p
  induction l generalizing φ with
  | nil => exact dt_dv (dv_of_prv ⟨[], by simp, d⟩)
  | cons ψ l ih =>
    refine dt_mp (ih (fun χ h => m χ (by simp [h])) (drv_imp d)) ?_
    rcases m ψ (by simp) with h | ⟨a, χ, -, rfl⟩
    · exact dt_dv (dv_of_prv ⟨[ψ], by simpa using h, .ax (by simp)⟩)
    · exact dt_ti χ

/-! ### The predicate -/

/-- "The system derives c." -/
def prL : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => Dt {(v 0 : 𝔐.N)} :=
  (Sg.ex (n := 1) (k := 0) (R := fun 𝔐 _ v d _ => Der d ∧ ∀ X, X < nee d → Mem X (nee d) → X = v 0)
    (Pf.and (.ap1 (P := fun _ _ x => Der x) pDer (.var 0))
      (Pf.ball (B := fun 𝔐 _ w _ => nee (w 0)) (R := fun 𝔐 _ w X _ => Mem X (nee (w 0)) → X = w 1) (pnee (.var 0))
        (Pf.imp (Pit.afMem (.var 0) (pnee (.var 1))) (.eqF (.var 0) (.var 2))))).pos).cast fun 𝔐 _ v _ =>
    exists_congr fun d => and_congr_right fun hd => by
      rw [← der_nee _ hd]
      exact ⟨fun h X m => h X (mem_lt m) m, fun h X _ m => h X m⟩
/-- **"The code of φ has a derivation in PAT with TI along N₀."** -/
def Bl (φ : Sentence) : Sentence := pB (P := fun _ _ x => Dt {x}) prL Unprov.cN φ
theorem tru_Bl (𝔐 : Model.{0}) [RCA0 𝔐] (φ : Sentence) : Syn.Tru 𝔐 (Bl φ) ↔ Dt {(cS φ : 𝔐.N)} := by
  rw [← L_cN]; exact tru_pB (P := fun _ _ x => Dt {x}) prL Unprov.cN 𝔐 φ
theorem ar_Bl (φ : Sentence) : Ar (Bl φ) = true := ar_pB (P := fun _ _ x => Dt {x}) prL Unprov.cN φ
theorem Bl_shape (φ : Sentence) : ∃ θ : Fml Tm 1 0, Bdd θ ∧ Bl φ = θ.ex := pB_shape (P := fun _ _ x => Dt {x}) prL Unprov.cN φ
/-- What RCA₀ derives without set variables. -/
theorem of_rca {φ : Sentence} (h : Prv RCA φ) (a : Ar φ = true) : Prv TLx φ := Unprov.Prv.mono pax_tlx (Unprov.cons_rca h a)
theorem Bl_D1 {φ : Sentence} (p : Prv TLx φ) : Prv TLx (Bl φ) := of_rca (rca_prv.{0} fun 𝔐 _ => (tru_Bl 𝔐 φ).mpr (dt_of_prv p)) (ar_Bl φ)
theorem Bl_D2 (φ ψ : Sentence) : Prv TLx (Bl (φ ⟹ ψ) ⟹ Bl φ ⟹ Bl ψ) := by
  refine of_rca (rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun h => sat_imp.mpr fun g => ?_) (ar_and.mpr ⟨ar_Bl _, ar_and.mpr ⟨ar_Bl _, ar_Bl _⟩⟩)
  exact (tru_Bl 𝔐 ψ).mpr (dt_mp ((tru_Bl 𝔐 _).mp h) ((tru_Bl 𝔐 _).mp g))
theorem Bl_D3 (φ : Sentence) : Prv TLx (Bl φ ⟹ Bl (Bl φ)) := by
  refine of_rca (rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun h => ?_) (ar_and.mpr ⟨ar_Bl _, ar_Bl _⟩)
  refine (tru_Bl 𝔐 (Bl φ)).mpr ?_
  have h := (id h : Syn.Tru 𝔐 (Bl φ))
  obtain ⟨θ, b, e⟩ := Bl_shape φ
  rw [e] at h ⊢
  exact dt_dv (sig_comp_sent gen b h)
/-- A derivation of ⊥ gives a derivation of the empty sequent. -/
theorem dt_bot {𝔐 : Model.{0}} [RCA0 𝔐] (h : Dt {(cS bot : 𝔐.N)}) : ∃ d : 𝔐.N, Der d ∧ need d = 0 := by
  have e : (cS bot : 𝔐.N) = ng (Eq' (cst 0) (cst 0)) := rfl
  have q : Dt (∅ : Set 𝔐.N) := Dt.cut (C := Eq' (cst 0) (cst 0)) (dt_dv (Dv.refl tm_zero (.inl rfl))) (h.mono (by rw [e]; rintro X rfl; exact .inl rfl)) (by simp)
  exact q.empty
theorem Bl_con : Prv TLx (tlPi1 ⟹ ∼(Bl bot)) :=
  of_rca (rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun h b => (tru_tlPi1 𝔐).mp h (dt_bot ((tru_Bl 𝔐 _).mp b))) (ar_and.mpr ⟨ar_tlPi1, ar_Bl _⟩)
theorem Bl_fix : ∃ G : Sentence, Ar G = true ∧ Prv TLx (G ⟺ ∼(Bl G)) := by
  have hc {𝔐 : Model.{0}} [RCA0 𝔐] : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  obtain ⟨G, a, h⟩ := diag (D := fun _ _ x => Gtz.ins (nm x) 0 x) dD Unprov.cN Unprov.oN (fun ψ _ _ _ => by
    rw [L_cN, cS, gc_at, cT_nT]
    conv_lhs => arg 3; rw [L_oN]
    exact (ins_go hc ψ _).1) prL.θ.ex (show Ar prL.θ = true from Pit.ar_bdd prL.b rfl)
  exact ⟨G, a, of_rca h (ar_and.mpr ⟨ar_and.mpr ⟨a, ar_Bl G⟩, ar_and.mpr ⟨ar_Bl G, a⟩⟩)⟩
/-- **All the conditions, for `TLx`, the predicate `Bl` and the consistency sentence `tlPi1`.** -/
theorem condTL : Cond TLx Bl tlPi1 where
  ar φ _ := ar_Bl φ
  D1 _ _ p := Bl_D1 p
  D2 φ ψ _ _ := Bl_D2 φ ψ
  D3 φ _ := Bl_D3 φ
  fix := Bl_fix
  con := Bl_con
end
/-- **Gödel's second theorem for `TLx`**: it does not derive the consistency of PAT with the rule TI along N₀. -/
theorem tlx_con : ¬ Prv TLx tlPi1 := condTL.second tlx_nat
/-- **ACA₀ with "N₀ is a well-order" derives no sentence from which RCA₀ derives `tlPi1`.** -/
theorem wo_not {φ : Sentence} (h : Prv RCA (φ ⟹ tlPi1)) : ¬ Prv (ACA ∪ {Uni.mnzerWOSent}) φ := fun p =>
  tlx_con (cons_tl (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp (h.sound 𝔐 (rca_iff.mpr (aca_iff.mp fun χ k => M χ (.inl k)).1)) (p.sound 𝔐 M)) ar_tlPi1)
/-- So it does not derive `mnextWOSent`, if RCA₀ derives `tlPi1` from it. -/
theorem sep_red (h : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NxE.Cvo.NFW (f.val n)) ∧ ∀ n, NxE.Cvo.nLt (f.val (n + 1)) (f.val n)) → ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0) :
    ¬ Prv (ACA ∪ {Uni.mnzerWOSent}) Uni.mnextWOSent :=
  wo_not (rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun w => (tru_tlPi1 𝔐).mpr (h 𝔐 (Uni.mnext_wo_iff.mpr ((Uni.tru_mnextWOSent 𝔐).mp w))))
end LogicUnity.CrossRepo.WeakBase.MSepG
#print axioms LogicUnity.CrossRepo.WeakBase.MSepG.condTL
#print axioms LogicUnity.CrossRepo.WeakBase.MSepG.sep_red
