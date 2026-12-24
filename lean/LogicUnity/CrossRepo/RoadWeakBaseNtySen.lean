import LogicUnity.CrossRepo.RoadWeakBaseNtyOm

/-!
# WEAK BASE: the form of the names, and the restriction table for closed sets, as sentences derivable in RCA₀

* `eqX`: for all sets D, L the names over (D, L) are the nonincreasing lists over (1 + X) × ω^ω, and their order is the lexicographic one. **`eq_prv`**.
* `omX`, `sqX`, `natX`: there is an isomorphism N(ω·m) ≅ ω^(ω^(ω+1)·m) for each m ≥ 1 (m a variable), N(ω²) ≅ ω^(ω^(ω+1)·ω), N(ω) ≅ ω^(ω^(ω+1)). **`om_prv`, `sq_prv`, `nat_prv`**.
* **`resC_prv`**: for each m ≥ 1 the restriction theorem for the closed sets and m points holds iff ω^(ω^(ω+1)·m) is a well-order. **`resC_all_prv`**: for all m ≥ 1 together iff ω^(ω^(ω+1)·ω) is one.

The derivations exist by the completeness theorem; they are not written down.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Nty
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Res Rea Ret
open LogicUnity.CrossRepo.WeakBase.Clr (PrD PrL Iso iso_mem fIso sat_iso fPrD fPrL is_prD is_prL)

set_option autoImplicit false

/-! ### Formulas -/

section
variable {n k : ℕ}
def fOD (D : Cl k) : Cl k := fun a => fODom D a
def fOL (L : Cl k) : Cl k := fRel fun s t => fOLt L s t
def fWD : Cl k := fPw fUniv fNLt
def fWL : Cl k := fLexL fNLt
def fTpL : Cl k := fRel fun s t => ∼(s ≐ 0) ⋏ (t ≐ 0 ⋎ s ≺ t)
def fΛD : Cl k := fPw fUniv fTpL
def fΛL : Cl k := fLexL fTpL
def fL2 : Cl k := fPrL fNLt fNLt
/-- ω^Y for Y = B × Λ, and its order. -/
def fMD (B : Cl k) : Cl k := fPw (fPrD B fΛD) (fPrL fNLt fΛL)
def fML : Cl k := fLexL (fPrL fNLt fΛL)
/-- "E is the set of the pairs (u, s) with u < m", "B is the set of the numbers below m". -/
def fEm (E : Fin k) (m : XTm n) : Fml XTm n k := .all (v0 ε E ⟺ (v0 ≐ xpair (.fst v0) (.snd v0) ⋏ .fst v0 ≺ up m))
def fBl (B : Fin k) (m : XTm n) : Fml XTm n k := .all (v0 ε B ⟺ v0 ≺ up m)
end

def eqX : Fml XTm 0 0 := .allS (.allS (.all ((fNmD (vCl X1) (vCl X0) v0 ⟺ fPw (fPrD (fOD (vCl X1)) fWD) (fPrL (fOL (vCl X0)) fWL) v0) ⋏ (fNmL (vCl X0) v0 ⟺ fLexL (fPrL (fOL (vCl X0)) fWL) v0))))
def omX : Fml XTm 0 0 := .all (0 ≺ v0 ⟹ .allS (.allS (fEm X1 v0 ⟹ fBl X0 v0 ⟹ .exS (fIso (fNmD (vCl X2) fL2) (fNmL fL2) (fMD (vCl X1)) fML X0))))
def sqX : Fml XTm 0 0 := .exS (fIso (fNmD (fPrD fUniv fUniv) fL2) (fNmL fL2) (fMD fUniv) fML X0)
def natX : Fml XTm 0 0 := .exS (fIso (fNmD fUniv fNLt) (fNmL fNLt) (fPw fΛD fΛL) (fLexL fΛL) X0)
/-- "ω^(ω^(ω+1)·v0) is a well-order." -/
def wotF : Fml XTm 1 0 := .allS (fBl X0 v0 ⟹ .allS (.allS (.all (v0 ε X1 ⟺ fMD (vCl X2) v0) ⟹ .all (v0 ε X0 ⟺ fML v0) ⟹ fWO X1 X0)))
/-- "ω^(ω^(ω+1)·ω) is a well-order." -/
def woaF : Fml XTm 0 0 := .allS (.allS (.all (v0 ε X1 ⟺ fMD fUniv v0) ⟹ .all (v0 ε X0 ⟺ fML v0) ⟹ fWO X1 X0))
def resX : Fml XTm 0 0 := .all (0 ≺ v0 ⟹ (resCF ⟺ wotF))
def allX : Fml XTm 0 0 := .all (0 ≺ v0 ⟹ resCF) ⟺ woaF

/-! ### What they say in a model -/

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets}
open RCA0
theorem is_od {D : Cl k} {A : Set 𝔐.N} (h : Is V D A) : Is V (fOD D) (OD A) := fun _ _ => sat_oDom h _ _
theorem is_ol {L : Cl k} {S : Set 𝔐.N} (h : Is V L S) : Is V (fOL L) (OL S) := is_rel (sat_oLt h)
theorem is_wd : Is V fWD (WD 𝔐) := is_pw is_univ is_nlt
theorem is_wl : Is V fWL (WL 𝔐) := is_lexL is_nlt
theorem is_tpl : Is V fTpL (TpL 𝔐) := is_rel fun s t v => by simp only [sat_and, sat_or, sat_not, sat_eq, sat_lt, ev_zero]
theorem is_ld : Is V fΛD (ΛD 𝔐) := is_pw is_univ is_tpl
theorem is_ll : Is V fΛL (ΛL 𝔐) := is_lexL is_tpl
theorem is_l2 : Is V fL2 (L2 𝔐) := is_prL is_nlt is_nlt
theorem is_md {B : Cl k} {S : Set 𝔐.N} (h : Is V B S) : Is V (fMD B) (Pw (PrD S (ΛD 𝔐)) (PrL (NLt 𝔐) (ΛL 𝔐))) := is_pw (is_prD h is_ld) (is_prL is_nlt is_ll)
theorem is_ml : Is V fML (LexL (PrL (NLt 𝔐) (ΛL 𝔐))) := is_lexL (is_prL is_nlt is_ll)
theorem sat_em (E : Fin k) (m : XTm n) (v : Fin n → 𝔐.N) : Sat (fEm E m) v V ↔ (V E).1 = EM 𝔐 (ev m v) := by
  simp only [fEm, sat_all, sat_iff, sat_and, sat_mem, sat_eq, sat_lt, ev_pair, ev_fst, ev_snd, ev_up, ev_v0]; exact Set.ext_iff.symm
theorem sat_bl (B : Fin k) (m : XTm n) (v : Fin n → 𝔐.N) : Sat (fBl B m) v V ↔ (V B).1 = Bl 𝔐 (ev m v) := by
  simp only [fBl, sat_all, sat_iff, sat_mem, sat_lt, ev_up, ev_v0]; exact Set.ext_iff.symm

theorem tru_eq : Sat eqX (nil (α := 𝔐.N)) nil ↔ ∀ D L : 𝔐.sets, ∀ x, (x ∈ NmD D.1 L.1 ↔ x ∈ Pw (PrD (OD D.1) (WD 𝔐)) (PrL (OL L.1) (WL 𝔐))) ∧ (x ∈ NmL L.1 ↔ x ∈ LexL (PrL (OL L.1) (WL 𝔐))) := by
  simp only [eqX, sat_allS, sat_all, sat_and, sat_iff, is_nmD (is_v _) (is_v _) _ _, is_nmL (is_v _) _ _, is_pw (is_prD (is_od (is_v _)) is_wd) (is_prL (is_ol (is_v _)) is_wl) _ _, is_lexL (is_prL (is_ol (is_v _)) is_wl) _ _, ev_v0, X0_val, X1_val]
theorem tru_om : Sat omX (nil (α := 𝔐.N)) nil ↔ ∀ m : 𝔐.N, 0 < m →
    ∃ F, Iso (NmD (EM 𝔐 m) (L2 𝔐)) (NmL (L2 𝔐)) (Pw (PrD (Bl 𝔐 m) (ΛD 𝔐)) (PrL (NLt 𝔐) (ΛL 𝔐))) (LexL (PrL (NLt 𝔐) (ΛL 𝔐))) F := by
  simp only [omX, sat_allS, sat_exS, sat_all, sat_imp, sat_lt, sat_em, sat_bl, sat_iso (is_nmD (is_v _) is_l2) (is_nmL is_l2) (is_md (is_v _)) is_ml, ev_zero, ev_v0, X0_val, X1_val, X2_val]
  refine forall_congr' fun m => imp_congr_right fun _ => ⟨fun H => ?_, fun ⟨F, h⟩ E B e e' => ⟨⟨F, iso_mem h⟩, by rw [e, e']; exact h⟩⟩
  obtain ⟨F, h⟩ := H ⟨EM 𝔐 m, em_mem m⟩ ⟨Bl 𝔐 m, (bl_lin m).dom⟩ rfl rfl
  exact ⟨F.1, h⟩
theorem tru_sq : Sat sqX (nil (α := 𝔐.N)) nil ↔ ∃ F, Iso (NmD (E2 𝔐) (L2 𝔐)) (NmL (L2 𝔐)) (Pw (PrD Set.univ (ΛD 𝔐)) (PrL (NLt 𝔐) (ΛL 𝔐))) (LexL (PrL (NLt 𝔐) (ΛL 𝔐))) F := by
  simp only [sqX, sat_exS, sat_iso (is_nmD (is_prD is_univ is_univ) is_l2) (is_nmL is_l2) (is_md is_univ) is_ml, X0_val]
  exact ⟨fun ⟨F, h⟩ => ⟨F.1, h⟩, fun ⟨F, h⟩ => ⟨⟨F, iso_mem h⟩, h⟩⟩
theorem tru_nat : Sat natX (nil (α := 𝔐.N)) nil ↔ ∃ F, Iso (NmD (Set.univ : Set 𝔐.N) (NLt 𝔐)) (NmL (NLt 𝔐)) (Pw (ΛD 𝔐) (ΛL 𝔐)) (LexL (ΛL 𝔐)) F := by
  simp only [natX, sat_exS, sat_iso (is_nmD is_univ is_nlt) (is_nmL is_nlt) (is_pw is_ld is_ll) (is_lexL is_ll), X0_val]
  exact ⟨fun ⟨F, h⟩ => ⟨F.1, h⟩, fun ⟨F, h⟩ => ⟨⟨F, iso_mem h⟩, h⟩⟩
theorem sat_wot (m : 𝔐.N) : Sat wotF (cns m (nil (α := 𝔐.N))) (nil (α := 𝔐.sets)) ↔ WOt (ΛD 𝔐) (ΛL 𝔐) m := by
  simp only [wotF, sat_allS, sat_all, sat_imp, sat_iff, sat_mem, sat_wo, sat_bl, is_md (is_v _) _ _, is_ml _ _, ev_v0, X0_val, X1_val, X2_val]
  constructor
  · intro H
    have l := pw_lin (prd_lin (bl_lin (𝔐 := 𝔐) m) lam_lin)
    exact H ⟨Bl 𝔐 m, (bl_lin m).dom⟩ rfl ⟨_, l.dom⟩ ⟨_, l.graph⟩ (fun _ => Iff.rfl) fun _ => Iff.rfl
  · intro w B e D L h1 h2
    rw [Set.ext h1, Set.ext h2, e]; exact w
theorem sat_woa : Sat woaF (nil (α := 𝔐.N)) (nil (α := 𝔐.sets)) ↔ WOa (ΛD 𝔐) (ΛL 𝔐) := by
  simp only [woaF, sat_allS, sat_all, sat_imp, sat_iff, sat_mem, sat_wo, is_md is_univ _ _, is_ml _ _, ev_v0, X0_val, X1_val]
  constructor
  · intro H
    have l := pw_lin (prd_lin (nlt_lin (𝔐 := 𝔐)) lam_lin)
    exact H ⟨_, l.dom⟩ ⟨_, l.graph⟩ (fun _ => Iff.rfl) fun _ => Iff.rfl
  · intro w D L h1 h2
    rw [Set.ext h1, Set.ext h2]; exact w
theorem tru_res : Sat resX (nil (α := 𝔐.N)) nil ↔ ∀ m : 𝔐.N, 0 < m → (ResC 𝔐 m ↔ WOt (ΛD 𝔐) (ΛL 𝔐) m) := by
  simp only [resX, sat_all, sat_imp, sat_iff, sat_lt, ev_zero, ev_v0, sat_resCF, sat_wot]
theorem tru_all : Sat allX (nil (α := 𝔐.N)) nil ↔ ((∀ m : 𝔐.N, 0 < m → ResC 𝔐 m) ↔ WOa (ΛD 𝔐) (ΛL 𝔐)) := by
  simp only [allX, sat_all, sat_imp, sat_iff, sat_lt, ev_zero, ev_v0, sat_resCF, sat_woa]
end

/-! ### Derivable -/

/-- **RCA₀ proves: the names over X are ω^(ω^ω·(1 + X)).** -/
theorem eq_prv : Prv RCA (tr eqX) := rca_prv_tr.{0} fun _ _ => tru_eq.mpr fun D L x => ⟨by rw [(nm_eq D.1 L.1).1], by rw [(nm_eq D.1 L.1).2]⟩
/-- **RCA₀ proves: for each m ≥ 1 there is an isomorphism of N(ω·m) onto ω^(ω^(ω+1)·m).** -/
theorem om_prv : Prv RCA (tr omX) := rca_prv_tr.{0} fun _ _ => tru_om.mpr fun _ => nm_om
theorem sq_prv : Prv RCA (tr sqX) := rca_prv_tr.{0} fun _ _ => tru_sq.mpr nm_sq
theorem nat_prv : Prv RCA (tr natX) := rca_prv_tr.{0} fun _ _ => tru_nat.mpr nm_nat
/-- **RCA₀ proves: for each m ≥ 1, the restriction theorem for closed sets and m points iff ω^(ω^(ω+1)·m) is a well-order.** -/
theorem resC_prv : Prv RCA (tr resX) := rca_prv_tr.{0} fun _ _ => tru_res.mpr fun _ => resC_iff
/-- **RCA₀ proves: the theorem for all m ≥ 1 together iff ω^(ω^(ω+1)·ω) is a well-order.** -/
theorem resC_all_prv : Prv RCA (tr allX) := rca_prv_tr.{0} fun _ _ => tru_all.mpr resC_all

end LogicUnity.CrossRepo.WeakBase.Nty
