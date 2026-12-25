import LogicUnity.CrossRepo.RoadWeakBaseTibCRfn
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetMain
import LogicUnity.CrossRepo.RoadWeakBaseUnpTiMain

/-!
# WEAK BASE: ACA₀ with "no sequence of codes below c descends" for each fixed code c does not derive the finite statement

* `NDx`: ACA₀ with induction for all formulas (`SOx`) and, for each number c that is, on ℕ, a canonical code, the sentence `Nd c` at the numeral of c. **`ndx_nat`**: its axioms are true on ℕ with all sets.
* **`tp_of_ndx`**: what `NDx` derives, `TP` derives on codes, in every model of RCA₀. `BN φ`: the sentence "φ has a derivation for `TP`". **`condND`**: the conditions for Gödel's second theorem.
* **`ndx_finite`**: `NDx` derives neither `fndSent` nor `ftmSent`, nor its own consistency `∼(BN bot)`; RCA₀ derives that each of the first two implies this (`fnd_bn_prv`, `ftm_bn_prv`).
* `aca_nd_finite`: so neither does ACA₀ with the same new axioms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Exact
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Gts LogicUnity.CrossRepo.WeakBase.Gts.Unp RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (cst Eq' tm_zero Ar L Or')
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (Cd)
open LogicUnity.CrossRepo.WeakBase.Feq (fndSent fndSent_nat ftm_fnd_iff_prv)
open LogicUnity.CrossRepo.WeakBase.Ftm (ftmSent)
open LogicUnity.CrossRepo.WeakBase.Unprov (cS L_cN L_oN ar_and nm nT ev_nT dD pB tru_pB ar_pB pB_shape diag SOx sox_nat Cond bot gc_at cT_nT ins_go gen sig_comp_sent)

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
/-- **ACA₀ with induction for all formulas and `Nd c` for each canonical code c.** -/
def NDs : Set Sentence := {χ | ∃ N : ℕ, Cod (𝔐 := standard) N ∧ χ = ndF.at (nT N)}
def NDx : Set Sentence := SOx ∪ NDs
/-- What the new axioms say in a model of RCA₀. -/
theorem tru_ndA {𝔐 : Model.{0}} [RCA0 𝔐] (N : ℕ) : Syn.Tru 𝔐 (ndF.at (nT N)) ↔ Nd (L N : 𝔐.N) := by
  refine (sat_at _ _).trans ((sat_ndF 𝔐 _ _).trans (iff_of_eq (congrArg Nd (ev_nT _ N))))
theorem ndx_nat : Mod standard NDx := by
  rintro χ (h | ⟨N, -, rfl⟩)
  · exact sox_nat χ h
  · refine (tru_ndA N).mpr fun F f hf => ?_
    by_contra bad
    push Not at bad
    exact (Uni.tru_ndSent standard).mp Uni.lsrcSent_nat.2 ⟨F, f, fun n => (hf n).1, bad⟩

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- A canonical code on ℕ is one in every model. -/
theorem cod_std {N : ℕ} (h : Cod (𝔐 := standard) N) : Cod (L N : 𝔐.N) := by
  obtain ⟨x, hx⟩ := (Feq.Dec.pCod.pos.sat standard (cns N nil) nil).mp h
  refine (Feq.Dec.pCod.pos.sat 𝔐 (cns (L N) nil) nil).mpr ⟨L (show ℕ from x), ?_⟩
  have := (Ram.Unp.bdd_std (𝔐 := 𝔐) Feq.Dec.pCod.pos.b rfl (cns (show ℕ from x) (cns N nil)) nil nil).mpr hx
  convert this using 1
  funext i; refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i
theorem fm_sC (φ : Sentence) : Gts.Fm 0 0 (sC φ : 𝔐.N) := fm_gC (fun i => i.elim0) cdx0 φ
theorem tp_mp {φ ψ : Sentence} (h : TP (sC (φ ⟹ ψ) : 𝔐.N)) (k : TP (sC φ : 𝔐.N)) : TP (sC ψ : 𝔐.N) := by
  rw [sC, gC_imp] at h
  exact tp_ext.mp _ _ (fm_sC φ) (fm_sC ψ) h k
theorem sC_ndA (N : ℕ) : (sC (ndF.at (nT N)) : 𝔐.N) = at1 ndF (L N) := by
  rw [sC, gC_at, cT_nT, at1]
  congr 1
  funext i; rw [Fin.fin_one_eq_zero i]; rfl
/-- **What `NDx` derives, `TP` derives on codes.** -/
theorem tp_of_ndx {φ : Sentence} (p : Prv NDx φ) : TP (sC φ : 𝔐.N) := by
  obtain ⟨l, m, d⟩ := p
  induction l generalizing φ with
  | nil => exact tp_ext.s _ (dv_of_prv ⟨[], by simp, d⟩)
  | cons ψ l ih =>
    refine tp_mp (ih (fun χ h => m χ (by simp [h])) (Ram.Unp.drv_imp d)) ?_
    rcases m ψ (by simp) with h | ⟨N, hN, rfl⟩
    · exact tp_ext.s _ (dv_of_prv ⟨[ψ], by simpa using h, .ax (by simp)⟩)
    · rw [sC_ndA]; exact tp_ext.nd _ (cod_std hN)
end

/-- **"The code of φ is derivable from S and the `Nd c`."** -/
def BN (φ : Sentence) : Sentence := pB (P := fun _ _ x => TP x) tpS Unprov.cN φ
theorem tru_BN (𝔐 : Model.{0}) [RCA0 𝔐] {φ : Sentence} (a : Ar φ = true) : Syn.Tru 𝔐 (BN φ) ↔ TP (sC φ : 𝔐.N) := by
  rw [sC_ar a, ← L_cN]; exact tru_pB (P := fun _ _ x => TP x) tpS Unprov.cN 𝔐 φ
theorem ar_BN (φ : Sentence) : Ar (BN φ) = true := ar_pB (P := fun _ _ x => TP x) tpS Unprov.cN φ
theorem BN_shape (φ : Sentence) : ∃ θ : Fml Syn.Tm 1 0, Bdd θ ∧ BN φ = θ.ex := pB_shape (P := fun _ _ x => TP x) tpS Unprov.cN φ
/-- `NDx` derives what RCA₀ derives. -/
theorem ndx_rca {φ : Sentence} (h : Prv RCA φ) : Prv NDx φ := Unprov.Prv.mono (fun _ h => .inl (.inl (.inl h))) h
theorem BN_fix : ∃ G : Sentence, Ar G = true ∧ Prv NDx (G ⟺ ∼(BN G)) := by
  have hc {𝔐 : Model.{0}} [RCA0 𝔐] : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  obtain ⟨G, a, h⟩ := diag (D := fun _ _ x => Gtz.ins (nm x) 0 x) dD Unprov.cN Unprov.oN (fun ψ _ _ _ => by
    rw [L_cN, cS, gc_at, cT_nT]
    conv_lhs => arg 3; rw [L_oN]
    exact (ins_go hc ψ _).1) tpS.θ.ex (show Ar tpS.θ = true from Fnf.Pit.ar_bdd tpS.b rfl)
  exact ⟨G, a, ndx_rca h⟩
/-- **All the conditions, for `NDx`, the predicate `BN` and the consistency sentence `∼(BN bot)`.** -/
theorem condND : Cond NDx BN ∼(BN bot) where
  ar φ _ := ar_BN φ
  D1 φ a p := ndx_rca (rca_prv.{0} fun 𝔐 _ => (tru_BN 𝔐 a).mpr (tp_of_ndx p))
  D2 φ ψ a b := ndx_rca (rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun h => sat_imp.mpr fun g =>
    (tru_BN 𝔐 b).mpr (tp_mp ((tru_BN 𝔐 (φ := φ ⟹ ψ) (ar_and.mpr ⟨a, b⟩)).mp h) ((tru_BN 𝔐 a).mp g)))
  D3 φ _ := ndx_rca <| Fnf.Pit.prv_impl fun 𝔐 _ h => by
    rw [tru_BN 𝔐 (ar_BN φ), sC_ar (ar_BN φ)]
    obtain ⟨θ, b, e⟩ := BN_shape φ
    rw [e] at h ⊢
    exact tp_ext.s _ (dv_emb (sig_comp_sent gen b h))
  fix := BN_fix
  con := ndx_rca (rca_prv.{0} fun 𝔐 _ => sat_imp.mpr id)

/-- **The finite form of the tree theorem for terms gives: ⊥ is not derivable from S and the `Nd c`**, in every model of RCA₀. -/
theorem no_bot {𝔐 : Model.{0}} [RCA0 𝔐] (f : Ftm.Fin3 (𝔐 := 𝔐) Kcn.Tgf) : ¬ TP (sC bot : 𝔐.N) := by
  intro h
  have e : (sC bot : 𝔐.N) = Gts.ng (Eq' (cst 0) (cst 0)) := rfl
  let θ : Fml Tm 2 0 := .eq .zero .one
  have q : TP (at1 θ.ex (0 : 𝔐.N)) := by
    refine Dv.cut (C := Eq' (cst 0) (cst 0)) (Dv.refl tm_zero (.inl rfl)) (h.mono ?_) (w_Eq.mpr ⟨tm_zero, tm_zero⟩)
    rintro X (m | m)
    · exact .inl (m.trans e)
    · exact .inr (.inr m)
  obtain ⟨x, hx⟩ := sat_ex.mp (Rac.Tib.tp_true f (θ := θ) (.eq _ _) q)
  exact one_ne (show (0 : 𝔐.N) = 1 from hx).symm
theorem fnd_bn_prv : Prv RCA (fndSent ⟹ ∼(BN bot)) := Fnf.Pit.prv_impl fun 𝔐 _ h b => no_bot (Rac.Tib.ftm_fnd h) ((tru_BN 𝔐 rfl).mp b)
theorem ftm_bn_prv : Prv RCA (ftmSent ⟹ ∼(BN bot)) := Fnf.Pit.prv_impl fun 𝔐 _ h b => no_bot ((Ftm.tru_ftmSent 𝔐).mp h) ((tru_BN 𝔐 rfl).mp b)
/-- What implies the consistency sentence over RCA₀ is not derivable from `NDx`. -/
theorem ndx_not {φ : Sentence} (h : Prv RCA (φ ⟹ ∼(BN bot))) : ¬ Prv NDx φ := fun p =>
  condND.second ndx_nat (prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((ndx_rca h).sound 𝔐 M) (p.sound 𝔐 M))
/-- **ACA₀ with induction for all formulas and `Nd c` for each canonical code c derives neither finite statement, nor that ⊥ is not derivable in it.** -/
theorem ndx_finite : ¬ Prv NDx fndSent ∧ ¬ Prv NDx ftmSent ∧ ¬ Prv NDx ∼(BN bot) := ⟨ndx_not fnd_bn_prv, ndx_not ftm_bn_prv, condND.second ndx_nat⟩
/-- The same for ACA₀ with the same new axioms. -/
theorem aca_nd_finite : ¬ Prv (ACA ∪ NDs) fndSent ∧ ¬ Prv (ACA ∪ NDs) ftmSent :=
  have s : ACA ∪ NDs ⊆ NDx := Set.union_subset_union_left _ Set.subset_union_left
  ⟨fun p => ndx_finite.1 (Unprov.Prv.mono s p), fun p => ndx_finite.2.1 (Unprov.Prv.mono s p)⟩
end
end LogicUnity.CrossRepo.WeakBase.Exact
