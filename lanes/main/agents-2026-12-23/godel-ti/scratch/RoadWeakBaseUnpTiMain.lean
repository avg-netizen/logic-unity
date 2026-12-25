import LogicUnity.CrossRepo.RoadWeakBaseUnpTiOrd
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetMain
import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdSen
import LogicUnity.CrossRepo.RoadWeakBaseNextEpsSen
import LogicUnity.CrossRepo.RoadWeakBaseSocTree
import LogicUnity.CrossRepo.RoadWeakBaseKtcSen

/-!
# WEAK BASE: transfinite induction along each fixed notation below φ(1,0,0,0) does not give the well-order of all of them

`TIx` (`RoadWeakBaseUnpTiThy`) is ACA₀ with induction for all formulas and, for each fixed notation N below φ(1,0,0,0) and each formula, transfinite induction along the notations below N.

* **`dv_ti`**: each axiom of transfinite induction has a derivation in S + TI on codes: by the rule `DV.ti`, `lam_lt`, and "the numeral of N = the constant N" from `VK N`. **`dv_of_tix`**: so what `TIx` derives, S + TI derives on codes, from `VK K` for some K.
* **`Bt φ`**: "for some K the code of φ has a derivation in S + TI from `VK K`", a sentence ∃z θ with θ bounded. **`condTI`**: all the conditions `Cond TIx Bt tiPi1`. D3 comes from PAT through S, with the same number (`Gts.dv_emb`, `Ram.dv_emb`).
* **`tix_ti`**: so `TIx` does not derive `tiPi1`, nor `tiSent` ("S + TI has no derivation of the empty sequent"). **`tix_not`**: it derives no sentence from which RCA₀ derives `tiSent`.
* **`tix_nd`**: it does not derive `ndSent`, `phiSent`, `gfSent`: that no sequence of canonical codes descends, that no sequence of notations below φ(1,0,0,0) descends, Kruskal's theorem for the terms over c, g, f (`RoadWeakBaseGfSen`). `tix_more`: nor `moSent`, `ntSent`, `nzerSent`, `covcSent`.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
Not claimed: the same for `utSent` (the usual system on codes: RCA₀ derives `tiSent ⟹ utSent`, the converse is not proved), for the finite forms, or for other theories; that these facts are derivable in RCA₀.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ram.Unp
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (L_zero L_succ L_lt')
open LogicUnity.CrossRepo.WeakBase.Ram.Pit (sDer sfnee pVK tiPi1 tru_tiPi1 ti_pi1_prv)
open LogicUnity.CrossRepo.WeakBase.Unprov (cS cT cT_sub L_cN L_oN ar_and nm dnm dD pB tru_pB ar_pB pB_shape diag SOx sox_nat Cond bot gc_at cT_nT ins_go gen sig_comp_sent)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Inclusions between sets that are written out. -/
local macro "stt" : tactic => `(tactic| (intro X; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]; tauto))

noncomputable section

/-! ### Transfinite induction on codes -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {Γ : Set 𝔐.N} {K K' x y : 𝔐.N}
theorem dv_K (l : K ≤ K') (h : DV (VK K) Γ) : DV (VK K') Γ := h.wk fun G m => by
  rcases mem_VK.mp m with m | ⟨n, a, rfl⟩
  exacts [mem_VK.mpr (.inl m), mem_VK.mpr (.inr ⟨n, a.trans_le l, rfl⟩)]
/-- **The numeral of j is the constant j**, from `VK N`, j ≤ N. -/
theorem nu_cst {n N : ℕ} (c : Fin n → 𝔐.N) : ∀ j : ℕ, j ≤ N → Tm 0 (cT c (nu j)) ∧ ∀ Γ : Set 𝔐.N, DV (VK (L N)) (insert (Eq' (cT c (nu j)) (cst (L j))) Γ)
  | 0, _ => ⟨tm_cst, fun Γ => by rw [L_zero]; exact DV.refl (s := cst 0) tm_cst (.inl rfl)⟩
  | j+1, h => by
    obtain ⟨T, e⟩ := nu_cst (N := N) c j (by omega)
    have T1 : Tm 0 (Ad (cT c (nu j)) (Sc (cst 0))) := tm_Ad.mpr ⟨T, tm_Sc.mpr tm_cst⟩
    have T2 : Tm 0 (Sc (cT c (nu j))) := tm_Sc.mpr T
    have T3 : Tm 0 (Sc (cst (L j)) : 𝔐.N) := tm_Sc.mpr tm_cst
    refine ⟨T1, fun Γ => ?_⟩
    have s : DV (VK (L N)) (insert (Eq' (cst (L (j+1))) (Sc (cst (L j)))) Γ) :=
      DV.vx (G := nsq (L j)) (mem_VK.mpr (.inr ⟨L j, L_lt'.mpr (by omega), rfl⟩)) fun X m => by
        rw [nsq, mem_cons] at m
        rcases m with rfl | m
        · exact .inl (by rw [L_succ])
        · exact absurd m (by simp)
    exact DV.trans T1 T2 tm_cst (DV.one T) (DV.trans T2 T3 tm_cst (DV.sc T tm_cst (e Γ)) (s.symm tm_cst T3))
theorem gC_wk1 {m k : ℕ} {C : Fin k → 𝔐.N} {c : Fin m → 𝔐.N} (φ : Fml Syn.Tm (m+1) k) : gC C (Fin.cons y (Fin.cons x c)) (wk1 φ) = gC C (Fin.cons y c) φ := by
  refine (gC_sub _ _ φ).trans (congrArg (gC C · φ) (funext fun i => ?_)); exact Fin.cases rfl (fun _ => rfl) i
/-- **Transfinite induction along the notations below N, on codes.** -/
theorem dv_tiFm {N : ℕ} (hN : NFV (𝔐 := standard) N) {m k : ℕ} (φ : Fml Syn.Tm (m+1) k) {C : Fin k → 𝔐.N} {c : Fin m → 𝔐.N} (H : ∀ i, CdX (C i)) (hc : ∀ i, Cd (c i)) : DV (VK (L N)) {gC C c (tiFm N φ)} := by
  have w {s t : 𝔐.N} (hs : Tm 0 s) (ht : Tm 0 t) : Fm 0 0 (Lt' s t) := w_Eq.mpr ⟨tm_Ch.mpr ⟨hs, ht⟩, tm_Sc.mpr tm_cst⟩
  have F := fm_gC hc H (tiFm N φ)
  have P := fo_gd hc H (prog φ)
  have Q := fm_gn hc H φ
  rw [tiFm, gC_imp] at F ⊢
  have b0 : Bd ({ng (gC C c (prog φ))} : Set 𝔐.N) := by have := (bd_empty (𝔐 := 𝔐)).ins (ng (gC C c (prog φ))); simpa using this
  refine (DV.or (Γ := ∅) ?_ F).mono (by stt)
  refine (DV.gen (Γ := {ng (gC C c (prog φ))}) hc H b0 _ fun x hx => ?_).mono (by stt)
  have h' := cd_cons hc hx
  have F1 := fm_gC h' H (la (.var 0) (nu N) ⟹ φ)
  rw [gC_imp, gC_la] at F1 ⊢
  refine DV.or ?_ F1
  obtain ⟨T, e⟩ := nu_cst (N := N) (Fin.cons x c : Fin (m+1) → 𝔐.N) N le_rfl
  change DV _ (insert (ng (LX x (cT (Fin.cons x c) (nu N)))) _)
  -- the rule
  obtain ⟨a, na⟩ := (b0.ins (gn C c φ)).new
  have fa : Tm 0 (fv a : 𝔐.N) := tm_fv
  have ha := cd_cons hc (cd_fv a)
  have R := DV.ti (V := VK (L N)) (A := gn C c φ) (a := a) (t := x) (N := L N) (Γ := {ng (gC C c (prog φ))}) (by
    rw [(ins_gn hc H φ _).1]
    have d : DV (VK (L N)) (insert (gC C c (prog φ)) {ng (gC C c (prog φ))}) := P.idn
    have d := DV.inst hc H _ (cd_fv a) d
    rw [gC_imp] at d
    have FU := fm_gC ha H (.all (la (.var 0) (.var 1) ⟹ wk1 φ))
    have d := DV.impE d FU (fm_gC ha H φ)
    refine DV.cut (C := gC C (Fin.cons (fv a) c) (.all (la (.var 0) (.var 1) ⟹ wk1 φ))) ?_ (d.mono (by stt)) FU
    have FP : Fm 0 0 (Pb (gn C c φ) (fv a)) := by
      refine w_Al.mpr (w_Or.mpr ⟨w_Ne.mpr ⟨tm_Ch.mpr ⟨tm_bv.mpr (lt_succ_self _), tm_mono fa zero_le⟩, tm_Sc.mpr tm_cst⟩, ?_⟩)
      rwa [zero_add]
    have b1 : Bd ({ng (Pb (gn C c φ) (fv a))} : Set 𝔐.N) := by have := (bd_empty (𝔐 := 𝔐)).ins (ng (Pb (gn C c φ) (fv a))); simpa using this
    refine (DV.gen (Γ := {ng (Pb (gn C c φ) (fv a))}) ha H b1 _ fun y hy => ?_).mono (by stt)
    have h2 := cd_cons ha hy
    have F2 := fm_gC h2 H (la (.var 0) (.var 1) ⟹ wk1 φ)
    rw [gC_imp, gC_la, gC_wk1] at F2 ⊢
    refine DV.or ?_ F2
    change DV _ (insert (ng (LX y (fv a))) _)
    have p : DV (VK (L N)) (insert (Pb (gn C c φ) (fv a)) {ng (Pb (gn C c φ) (fv a))}) := (Fo.mk' FP).idn
    have p := p.instA FP hy.tm0
    have q : ins false y 0 (Or' (Nt' (bv 0) (fv a)) (gn C c φ)) = Or' (Nt' y (fv a)) (gC C (Fin.cons y c) φ) := by
      rw [ins_Or, (ins_gn hc H φ y).1, ins_Ne, ins_Ch, ins_bv, if_pos rfl, ins_fv, ins_Sc, ins_cst]
    rw [q] at p
    have p := p.orE (w_Or.mpr ⟨w_Ne.mpr ⟨tm_Ch.mpr ⟨hy.tm0, fa⟩, tm_Sc.mpr tm_cst⟩, fm_gC (cd_cons hc hy) H φ⟩)
    refine DV.cut (C := Lt' y (fv a)) ((lam_lt hy.tm0 fa).mono (by stt)) ?_ (w hy.tm0 fa)
    rw [ng_Eq]; exact p.mono (by stt)) Q hx.tm0 (vn_std hN) (na _ (.inl rfl)).1 fun X m => (na X (.inr m)).1
  rw [(ins_gn hc H φ x).1] at R
  refine DV.cut (C := Lt' x (cT (Fin.cons x c) (nu N))) ((lam_lt hx.tm0 T).mono (by stt)) ?_ (w hx.tm0 T)
  refine DV.cut (C := Lt' x (cst (L N))) ?_ ?_ (w hx.tm0 tm_cst)
  · rw [ng_Eq]; exact (cg_lt (Γ := ∅) hx.tm0 hx.tm0 T tm_cst (DV.refl hx.tm0 (.inl rfl)) (e _)).mono (by stt)
  · rw [ng_Eq]; exact R.mono (by stt)
/-- **Each axiom of transfinite induction, on codes.** -/
theorem dv_ti {N : ℕ} (hN : NFV (𝔐 := standard) N) {m k : ℕ} (φ : Fml Syn.Tm (m+1) k) : DV (VK (L N)) {(sC (tiAx N φ) : 𝔐.N)} := dv_cl _ fun _ _ H hc => dv_tiFm hN φ H hc

/-! ### The first condition -/

/-- "φ has a derivation from `VK K` for some K". -/
def DT (c : 𝔐.N) : Prop := ∃ K, DV (VK K) {c}
theorem dt_mp {φ ψ : Sentence} (h : DT (sC (φ ⟹ ψ) : 𝔐.N)) (k : DT (sC φ : 𝔐.N)) : DT (sC ψ : 𝔐.N) := by
  obtain ⟨K, h⟩ := h; obtain ⟨K', k⟩ := k
  exact ⟨K + K', dv_mp (fun i => i.elim0) (fun i => i.elim0) (dv_K le_self_add h) (dv_K le_add_self k)⟩
end
/-- From φ, Γ ⊢ ψ to Γ ⊢ φ → ψ. -/
theorem drv_imp {n k : ℕ} {Γ : List (Fml Syn.Tm n k)} {φ ψ : Fml Syn.Tm n k} (d : Drv (φ :: Γ) ψ) : Drv Γ (φ ⟹ ψ) := by
  have a : Drv ((φ ⋏ ∼ψ) :: Γ) φ := .andL (ψ := ∼ψ) (.ax (by simp))
  have b : Drv ((φ ⋏ ∼ψ) :: Γ) (∼φ) := .notI (d.weak (by intro X; simp; tauto)) (.andR (φ := φ) (.ax (by simp)))
  exact .notI (φ := φ ⋏ ∼ψ) a b
/-- **D1: what `TIx` derives, S + TI derives on codes**, in every model of RCA₀. -/
theorem dv_of_tix {𝔐 : Model.{0}} [RCA0 𝔐] {φ : Sentence} (p : Prv TIx φ) : DT (sC φ : 𝔐.N) := by
  obtain ⟨l, m, d⟩ := p
  induction l generalizing φ with
  | nil => exact ⟨0, dv_of_sox ⟨[], by simp, d⟩⟩
  | cons ψ l ih =>
    refine dt_mp (ih (fun χ h => m χ (by simp [h])) (drv_imp d)) ?_
    rcases m ψ (by simp) with h | ⟨N, hN, a, k, χ, rfl⟩
    · exact ⟨0, dv_of_sox ⟨[ψ], by simpa using h, .ax (by simp)⟩⟩
    · exact ⟨L N, dv_ti hN χ⟩

/-! ### The predicate -/

/-- "S + TI derives c." -/
def prT : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => DT (v 0 : 𝔐.N) :=
  (Sg.ex (n := 1) (k := 0) (R := fun 𝔐 _ v K _ => ∃ d, Der (VK K) d ∧ ∀ X, X < nee d → Mem X (nee d) → X = v 0)
    (Sg.ex (n := 2) (k := 0) (R := fun 𝔐 _ v d _ => Der (VK (v 0)) d ∧ ∀ X, X < nee d → Mem X (nee d) → X = v 1)
      (Fnf.Pf.and (.ap2 (P := fun _ _ V x => Der V x) sDer (pVK.app1 (.var 1)) (.var 0))
        (Fnf.Pf.ball (B := fun 𝔐 _ w _ => nee (w 0)) (R := fun 𝔐 _ w X _ => Mem X (nee (w 0)) → X = w 2) (sfnee (.var 0))
          (Fnf.Pf.imp (Fnf.Pit.afMem (.var 0) (sfnee (.var 1))) (.eqF (.var 0) (.var 3))))).pos)).cast fun 𝔐 _ v _ =>
    exists_congr fun K => exists_congr fun d => and_congr_right fun hd => by
      rw [der_nee hd]
      exact ⟨fun h X m => h X (mem_lt m) m, fun h X _ m => h X m⟩
/-- **"The code of φ has a derivation in S + TI."** -/
def Bt (φ : Sentence) : Sentence := pB (P := fun _ _ x => DT x) prT Unprov.cN φ
theorem sC_ar {𝔐 : Model.{0}} [RCA0 𝔐] {φ : Sentence} (a : Ar φ = true) : (sC φ : 𝔐.N) = cS φ := (sC_emb φ).trans (Gts.Unp.sC_ar a)
theorem tru_Bt (𝔐 : Model.{0}) [RCA0 𝔐] {φ : Sentence} (a : Ar φ = true) : Syn.Tru 𝔐 (Bt φ) ↔ DT (sC φ : 𝔐.N) := by
  rw [sC_ar a, ← L_cN]; exact tru_pB (P := fun _ _ x => DT x) prT Unprov.cN 𝔐 φ
theorem ar_Bt (φ : Sentence) : Ar (Bt φ) = true := ar_pB (P := fun _ _ x => DT x) prT Unprov.cN φ
theorem Bt_shape (φ : Sentence) : ∃ θ : Fml Syn.Tm 1 0, Bdd θ ∧ Bt φ = θ.ex := pB_shape (P := fun _ _ x => DT x) prT Unprov.cN φ
/-- `TIx` derives what RCA₀ derives. -/
theorem of_rca {φ : Sentence} (h : Prv RCA φ) : Prv TIx φ := Unprov.Prv.mono (fun _ h => .inl (.inl (.inl h))) h
theorem Bt_D1 {φ : Sentence} (a : Ar φ = true) (p : Prv TIx φ) : Prv TIx (Bt φ) := of_rca (rca_prv.{0} fun 𝔐 _ => (tru_Bt 𝔐 a).mpr (dv_of_tix p))
theorem Bt_D2 {φ ψ : Sentence} (a : Ar φ = true) (b : Ar ψ = true) : Prv TIx (Bt (φ ⟹ ψ) ⟹ Bt φ ⟹ Bt ψ) := by
  refine of_rca (rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun h => sat_imp.mpr fun g => ?_)
  exact (tru_Bt 𝔐 b).mpr (dt_mp ((tru_Bt 𝔐 (φ := φ ⟹ ψ) (ar_and.mpr ⟨a, b⟩)).mp h) ((tru_Bt 𝔐 a).mp g))
theorem Bt_D3 (φ : Sentence) : Prv TIx (Bt φ ⟹ Bt (Bt φ)) := of_rca <| Fnf.Pit.prv_impl fun 𝔐 _ h => by
  rw [tru_Bt 𝔐 (ar_Bt φ), sC_ar (ar_Bt φ)]
  obtain ⟨θ, b, e⟩ := Bt_shape φ
  rw [e] at h ⊢
  exact ⟨0, dv_emb (Gts.dv_emb (sig_comp_sent gen b h))⟩
/-- A derivation of ⊥ gives a derivation of the empty sequent. -/
theorem dt_bot {𝔐 : Model.{0}} [RCA0 𝔐] (h : DT (sC bot : 𝔐.N)) : ∃ K d : 𝔐.N, Der (VK K) d ∧ need d = 0 := by
  obtain ⟨K, h⟩ := h
  have e : (sC bot : 𝔐.N) = Ne' (cst 0) (cst 0) := ng_Eq _ _
  exact ⟨K, (DV.botE (Γ := ∅) (h.mono (by rw [e]; rintro X rfl; exact .inl rfl))).empty⟩
theorem Bt_con : Prv TIx (tiPi1 ⟹ ∼(Bt bot)) :=
  of_rca (rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun h b => (tru_tiPi1 𝔐).mp h (dt_bot ((tru_Bt 𝔐 rfl).mp b)))
theorem Bt_fix : ∃ G : Sentence, Ar G = true ∧ Prv TIx (G ⟺ ∼(Bt G)) := by
  have hc {𝔐 : Model.{0}} [RCA0 𝔐] : ∀ i, Gtz.Std.Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  obtain ⟨G, a, h⟩ := diag (D := fun _ _ x => Gtz.ins (nm x) 0 x) dD Unprov.cN Unprov.oN (fun ψ _ _ _ => by
    rw [L_cN, cS, gc_at, cT_nT]
    conv_lhs => arg 3; rw [L_oN]
    exact (ins_go hc ψ _).1) prT.θ.ex (show Ar prT.θ = true from Fnf.Pit.ar_bdd prT.b rfl)
  exact ⟨G, a, of_rca h⟩
/-- **All the conditions, for `TIx`, the predicate `Bt` and the consistency sentence `tiPi1`.** -/
theorem condTI : Cond TIx Bt tiPi1 where
  ar φ _ := ar_Bt φ
  D1 _ a p := Bt_D1 a p
  D2 _ _ a b := Bt_D2 a b
  D3 φ _ := Bt_D3 φ
  fix := Bt_fix
  con := Bt_con
end

/-- Modus ponens in `TIx`, with an implication that RCA₀ derives. -/
theorem tix_mp {φ ψ : Sentence} (i : Prv RCA (φ ⟹ ψ)) (p : Prv TIx φ) : Prv TIx ψ := prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((of_rca i).sound 𝔐 M) (p.sound 𝔐 M)
/-- **Gödel's second theorem for `TIx`**, with the consistency of the coded system S + TI: as a sentence ∀x θ, and as `tiSent`. -/
theorem tix_ti : ¬ Prv TIx tiPi1 ∧ ¬ Prv TIx tiSent :=
  have h := condTI.second tix_nat
  ⟨h, fun p => h (tix_mp (Fnf.Pit.prv_impl fun 𝔐 M a => (Syn.sat_iff.mp (ti_pi1_prv.sound 𝔐 (rca_iff.mpr M))).mp a) p)⟩
/-- **What implies `tiSent` over RCA₀ is not derivable from `TIx`.** -/
theorem tix_not {φ : Sentence} (h : Prv RCA (φ ⟹ tiSent)) : ¬ Prv TIx φ := fun p => tix_ti.2 (tix_mp h p)
/-- What implies `ndSent` over RCA₀ is not derivable from `TIx`. -/
theorem tix_not_nd {φ : Sentence} (h : Prv RCA (φ ⟹ Uni.ndSent)) : ¬ Prv TIx φ := fun p => tix_not nd_ti_prv (tix_mp h p)
/-- **Transfinite induction for all formulas along each fixed notation below φ(1,0,0,0), with ACA₀ and induction for all formulas, does not derive that no sequence of canonical codes descends**,
nor that no sequence of notations below φ(1,0,0,0) descends, nor Kruskal's theorem for the terms over c, g, f. -/
theorem tix_nd : ¬ Prv TIx Uni.ndSent ∧ ¬ Prv TIx Uni.phiSent ∧ ¬ Prv TIx Uni.gfSent := ⟨tix_not nd_ti_prv, tix_not phi_ti_prv, tix_not gf_ti_prv⟩
/-- The same for four sentences that imply `ndSent` over RCA₀: `moSent` (`RoadWeakBaseSwapOrdSen`), `ntSent` (`RoadWeakBaseKtcSen`), `nzerSent` (`RoadWeakBaseNextEpsSen`), `covcSent` (`RoadWeakBaseSocTree`). -/
theorem tix_more : ¬ Prv TIx Uni.moSent ∧ ¬ Prv TIx Uni.ntSent ∧ ¬ Prv TIx Uni.nzerSent ∧ ¬ Prv TIx Uni.covcSent :=
  ⟨tix_not_nd Uni.mo_nd_prv, tix_not_nd Uni.nt_nd_prv, tix_not_nd Uni.nzer_nd_prv, tix_not_nd Uni.cov_nd_prv⟩
end LogicUnity.CrossRepo.WeakBase.Ram.Unp
#print axioms LogicUnity.CrossRepo.WeakBase.Ram.Unp.condTI
#print axioms LogicUnity.CrossRepo.WeakBase.Ram.Unp.tix_nd
#print axioms LogicUnity.CrossRepo.WeakBase.Ram.Unp.tix_more
#print axioms LogicUnity.CrossRepo.WeakBase.Ram.Unp.tix_ti
