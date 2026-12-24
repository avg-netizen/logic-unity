import LogicUnity.CrossRepo.RoadWeakBaseSenNam
import LogicUnity.CrossRepo.RoadWeakBaseOccUp

/-!
# WEAK BASE: occurrence and closed supersets for ξ ↦ β + ξ, as sentences derivable in RCA₀

* `fFct`, `fDat`, `fOcc`: "f is a true fact about y", "P is the datum of y", "P occurs", as formulas, each with a theorem `sat_…`.
* `occBSent`: "for all D, L with L a well-order on D and all names B there is a set F such that for all P: P ∈ F iff P occurs". **`occB_prv`**: RCA₀ proves that this is equivalent to `isigSent` (IΣ⁰₂); `occB_prv_is2`, `is2_prv_occB`: the same with the induction scheme.
* `supBSent`: "for each linear order, each name B and each finite list of names there is a least closed tuple that contains the list". **`supB_prv`**: RCA₀ proves it.

The derivations exist by the completeness theorem; they are not written down.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase

set_option autoImplicit false

section
variable {n k : ℕ}
/-- f is the code of a true fact about y. -/
def fFct (D L : Cl k) (B y f : XTm n) : Fml XTm n k :=
  .bex (.fst y) (up f ≐ xpair 0 v0 ⋏ .fst (xent (up y) v0) ≐ 0) ⋎
  .bex (.fst y) (.bex (.fst (up y)) (.bex (.fst (up2 y)) (.bex (.fst (up3 y)) ((fLe v3 v2 ⋏ fLe v1 v0) ⋏ up4 f ≐ xpair 1 (xpair (xpair v3 v2) (xpair v1 v0)) ⋏
    fEas D L (xent (up4 y) v3) (xent (up4 y) v2) (xent (up4 y) v1) (xent (up4 y) v0))))) ⋎
  .bex (.fst y) (.bex (.fst (up y)) (v1 ≺ v0 ⋏ up2 f ≐ xpair (1 + 1) (xpair v1 v0) ⋏ fTig D L (xent (up2 y) v1) (xent (up2 y) v0))) ⋎
  .bex (.fst y) (.bex (.fst (up y)) (up2 f ≐ xpair (1 + 1 + 1) (xpair v1 v0) ⋏ fAddR L (up2 B) (xent (up2 y) v1) (xent (up2 y) v0))) ⋎
  .bex (.fst y) (up f ≐ xpair (1 + 1 + 1 + 1) v0 ⋏ fVal D L (up B) (xent (up y) v0))
/-- P is the datum of y. -/
def fDat (D L : Cl k) (B P y : XTm n) : Fml XTm n k :=
  P ≐ xpair (.fst y) (.snd P) ⋏ fTup fUniv fNLt (.fst (.snd P)) (.snd P) ⋏ .all (.bex (.fst (.snd (up P))) (xent (.snd (up2 P)) v0 ≐ v1) ⟺ fFct D L (up B) (up y) v0)
/-- P occurs. -/
def fOcc (D L : Cl k) (B P : XTm n) : Fml XTm n k := .ex (fClosedB D L (up B) v0 ⋏ fDat D L (up B) (up P) v0)
end

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets} {D L : Cl k} {A S : Set 𝔐.N}

/-- **The formula says `FctB`.** -/
theorem sat_fct (hD : Is V D A) (h : Is V L S) (B y f : XTm n) (v : Fin n → 𝔐.N) : Sat (fFct D L B y f) v V ↔ FctB A S (ev B v) (ev y v) (ev f v) := by
  simp only [fFct, sat_or, sat_and, sat_bex, sat_eq, sat_lt, sat_le, sat_eas hD h, sat_tig hD h, sat_val hD h, sat_addR h, ev_pair, ev_add, ev_fst, ev_ent, ev_zero, ev_one, ev_up, ev_v0, v1_eq, v2_eq, v3_eq]
  rfl
/-- **The formula says `DatB`.** -/
theorem sat_dat (hD : Is V D A) (h : Is V L S) (B P y : XTm n) (v : Fin n → 𝔐.N) : Sat (fDat D L B P y) v V ↔ DatB A S (ev B v) (ev P v) (ev y v) := by
  simp only [fDat, sat_and, sat_all, sat_iff, sat_bex, sat_eq, sat_tup is_univ is_nlt, sat_fct hD h, ev_pair, ev_fst, ev_snd, ev_ent, ev_up, ev_v0, v1_eq]
  rfl
/-- **The formula says `OccB`.** -/
theorem sat_occ (hD : Is V D A) (h : Is V L S) (B P : XTm n) (v : Fin n → 𝔐.N) : Sat (fOcc D L B P) v V ↔ OccB A S (ev B v) (ev P v) := by
  simp only [fOcc, sat_ex, sat_and, sat_closedB hD h, sat_dat hD h, ev_up, ev_v0]; rfl
end

/-- "For all D, L with L a well-order on D and all names B over (D, L) there is a set F such that for all P: P ∈ F iff P occurs." -/
def occBX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .exS (.all (v0 ε X0 ⟺ fOcc (vCl X2) (vCl X1) v1 v0)))))
/-- "For all D, L with L a linear order on D, all names B and all s whose entries are names: there is a closed tuple y that contains the entries of s, and each closed tuple y' that contains them contains all entries of y." -/
def supBX : Fml XTm 0 0 := .allS (.allS (fLin X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .all (.ball (.fst v0) (fPw (vCl X1) (vCl X0) (xent v1 v0)) ⟹
  .ex ((fClosedB (vCl X1) (vCl X0) v2 v0 ⋏ .ball (.fst v1) (.bex (.fst v1) (xent v2 v0 ≐ xent v3 v1))) ⋏
    .all (fClosedB (vCl X1) (vCl X0) v3 v0 ⟹ .ball (.fst v2) (.bex (.fst v1) (xent v2 v0 ≐ xent v4 v1)) ⟹ .ball (.fst v1) (.bex (.fst v1) (xent v2 v0 ≐ xent v3 v1))))))))
def occBSent : Sentence := tr occBX
def supBSent : Sentence := tr supBX

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]
theorem tru_occB : Tru 𝔐 occBSent ↔ OccF 𝔐 := by
  refine (tru_tr _).trans ?_
  simp only [occBX, sat_allS, sat_exS, sat_all, sat_imp, sat_iff, sat_mem, sat_wo, is_pw (is_v _) (is_v _) _ _, sat_occ (is_v _) (is_v _), ev_v0, v1_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w B hB; obtain ⟨F, h⟩ := H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w B hB; exact ⟨F.1, F.2, h⟩
  · intro H D L w B hB; obtain ⟨F, hF, h⟩ := H _ _ w B hB; exact ⟨⟨F, hF⟩, h⟩
theorem tru_supB : Tru 𝔐 supBSent ↔ ∀ D L : Set 𝔐.N, Lin D L → ∀ B, B ∈ Pw D L → ∀ s, (∀ i, i < len s → ent s i ∈ Pw D L) → ∃ y, (ClosedB D L B y ∧ ∀ i, i < len s → ∃ p, p < len y ∧ ent y p = ent s i) ∧
    ∀ y', ClosedB D L B y' → (∀ i, i < len s → ∃ p, p < len y' ∧ ent y' p = ent s i) → ∀ p, p < len y → ∃ q, q < len y' ∧ ent y' q = ent y p := by
  refine (tru_tr _).trans ?_
  simp only [supBX, sat_allS, sat_all, sat_ex, sat_imp, sat_and, sat_eq, sat_ball, sat_bex, sat_lin, is_pw (is_v _) (is_v _) _ _, sat_closedB (is_v _) (is_v _), ev_fst, ev_ent, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, X0_val, X1_val]
  exact ⟨fun H D L w => H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w, fun H D L w => H _ _ w⟩
end

/-- **RCA₀ proves: IΣ⁰₂ iff, for ξ ↦ β + ξ with every β, over every well-order one set decides which data occur.** -/
theorem occB_prv : Prv RCA (isigSent ⟺ occBSent) := rca_prv.{0} fun _ _ => sat_iff.mpr (tru_isig.trans (occ_iff.symm.trans tru_occB.symm))
/-- **RCA₀ proves: for ξ ↦ β + ξ, over every linear order, every finite set of names has a least finite closed superset.** -/
theorem supB_prv : Prv RCA supBSent := rca_prv.{0} fun _ _ => tru_supB.mpr fun _ _ l _ hB _ hs => least_sup l hB hs
/-! The forms with the scheme. -/
theorem occB_prv_is2 : Prv IS2 occBSent := prv_iff.{0}.mpr fun _ m => by
  obtain ⟨_, h⟩ := is2_iff.mp m
  exact tru_occB.mpr (occ_iff.mpr h)
theorem is2_prv_occB : ∀ φ ∈ IS2, Prv (RCA ∪ {occBSent}) φ := fun φ hφ => prv_iff.{0}.mpr fun 𝔐 h => by
  obtain ⟨r, w⟩ := mod_union.mp h
  have := rca_iff.mp r
  exact is2_iff.mpr ⟨this, occ_iff.mp (tru_occB.mp (mod_one.mp w))⟩ φ hφ

end LogicUnity.CrossRepo.WeakBase.Syn
