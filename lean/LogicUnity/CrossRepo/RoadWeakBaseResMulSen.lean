import LogicUnity.CrossRepo.RoadWeakBaseResMulUp
import LogicUnity.CrossRepo.RoadWeakBaseResSen

/-!
# WEAK BASE: the restriction theorem for the level with ω·ξ, as sentences derivable in RCA₀

* `resMSent m`: as `resSent m`, for the level with ω·ξ in the worlds ω^(ω + Y), Y any well-order. `tru_resM`.
* **`resM_prv`**: for each m ≠ 0, RCA₀ proves `owoSent ↔ resMSent m`, where `owoSent` is WO(ω^ω). `resM_resB_prv`: so RCA₀ proves that `resMSent m` and `resSent m'` are equivalent, for m, m′ ≠ 0.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase Res

set_option autoImplicit false

section
variable {n k : ℕ}
def fFD (D : Cl k) : Cl k := fun e => e ≐ xpair 0 (.snd e) ⋎ (e ≐ xpair 1 (.snd e) ⋏ D (.snd e))
def fFL (L : Cl k) : Cl k := fRel fun e f => (.fst e ≐ 0 ⋏ .fst f ≐ 1) ⋎ (.fst e ≐ 0 ⋏ .fst f ≐ 0 ⋏ .snd e ≺ .snd f) ⋎ (.fst e ≐ 1 ⋏ .fst f ≐ 1 ⋏ fLess L (.snd e) (.snd f))
/-- x = ω·z. -/
def fSh (z x : XTm n) : Fml XTm n k := fSeq z ⋏ fSeq x ⋏ .fst z ≐ .fst x ⋏ .ball (.fst z)
  ((xent (up z) v0 ≐ xpair 0 (.snd (xent (up z) v0)) ⋏ xent (up x) v0 ≐ xpair 0 (.snd (xent (up z) v0) + 1)) ⋎ (xent (up z) v0 ≐ xpair 1 (.snd (xent (up z) v0)) ⋏ xent (up x) v0 ≐ xent (up z) v0))
def fClosedM (D L : Cl k) (y : XTm n) : Fml XTm n k :=
  fClosedB (fFD D) (fFL L) 0 y ⋏ .all (fPw (fFD D) (fFL L) v0 ⟹ .ball (.fst (up y)) (fSh v1 (xent (up2 y) v0) ⟹ .bex (.fst (up2 y)) (xent (up3 y) v0 ≐ v2)))
def fFctS (D L : Cl k) (y f : XTm n) : Fml XTm n k :=
  .bex (.fst y) (.bex (.fst (up y)) (up2 f ≐ xpair 0 (xpair v1 v0) ⋏ fSh (xent (up2 y) v1) (xent (up2 y) v0))) ⋎
  .bex (.fst y) (up f ≐ xpair 1 v0 ⋏ .ex (fPw (fFD D) (fFL L) v0 ⋏ fSh v0 (xent (up2 y) v1)))
def fDatM (D L : Cl k) (P y : XTm n) : Fml XTm n k :=
  P ≐ xpair (.fst P) (.snd P) ⋏ fDat (fFD D) (fFL L) 0 (.fst P) y ⋏ fTup fUniv fNLt (.fst (.snd P)) (.snd P) ⋏ .all (.bex (.fst (.snd (up P))) (xent (.snd (up2 P)) v0 ≐ v1) ⟺ fFctS D L (up y) v0)
def fHullM (D L : Cl k) (s y : XTm n) : Fml XTm n k :=
  (fClosedM D L y ⋏ fHas y s) ⋏ .all (fClosedM D L v0 ⟹ fHas v0 (up s) ⟹ .ball (.fst (up y)) (.bex (.fst v1) (xent v2 v0 ≐ xent (up3 y) v1)))
def fTypM (D L : Cl k) (s t : XTm n) : Fml XTm n k := .ex (fHullM D L (up s) v0 ⋏ (up t ≐ xpair (.fst (up t)) (.snd (up t)) ⋏ fDatM D L (.fst (up t)) v0 ⋏ fPlc v0 (up s) (.snd (up t))))
def fTypInM (D L Θ : Cl k) (s : XTm n) : Fml XTm n k := .ex (Θ v0 ⋏ fTypM D L (up s) v0)
def fMinPM (D L : Cl k) (m : XTm n) (Θ : Cl k) (ρ : XTm n) : Fml XTm n k :=
  (fPts (fFD D) (fFL L) m ρ ⋏ fTypInM D L Θ ρ) ⋏ .all (fPts (fFD D) (fFL L) (up m) v0 ⟹ fTypInM D L Θ v0 ⟹ fAbv (fFL L) (up m) v0 (up ρ) ⟹ v0 ≐ up ρ)
def fLeaM (D L : Cl k) (m t ρ : XTm n) : Fml XTm n k :=
  (fPts (fFD D) (fFL L) m ρ ⋏ fTypM D L ρ t) ⋏ .all (fPts (fFD D) (fFL L) (up m) v0 ⟹ fTypM D L v0 (up t) ⟹ fAbv (fFL L) (up m) (up ρ) v0)
end

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets} {D L Θ : Cl k} {A S Q : Set 𝔐.N}
theorem is_fd (hD : Is V D A) : Is V (fFD D) (FD A) := fun e v => by
  simp only [fFD, sat_or, sat_and, sat_eq, hD _ _, ev_pair, ev_snd, ev_zero, ev_one]; rfl
theorem is_fl (h : Is V L S) : Is V (fFL L) (FL S) := is_rel fun e f v => by
  simp only [sat_or, sat_and, sat_eq, sat_lt, is_less h, ev_fst, ev_snd, ev_zero, ev_one]
theorem sat_sh (z x : XTm n) (v : Fin n → 𝔐.N) : Sat (fSh z x : Fml XTm n k) v V ↔ ShR (ev z v) (ev x v) := by
  simp only [fSh, sat_or, sat_and, sat_seq, sat_eq, sat_ball, ev_pair, ev_fst, ev_snd, ev_ent, ev_add, ev_zero, ev_one, ev_up, ev_v0]; rfl
theorem sat_closedM (hD : Is V D A) (h : Is V L S) (y : XTm n) (v : Fin n → 𝔐.N) : Sat (fClosedM D L y) v V ↔ ClosedM A S (ev y v) := by
  simp only [fClosedM, sat_and, sat_all, sat_imp, sat_eq, sat_ball, sat_bex, sat_closedB (is_fd hD) (is_fl h), is_pw (is_fd hD) (is_fl h) _ _, sat_sh, ev_zero, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq]; rfl
theorem sat_fctS (hD : Is V D A) (h : Is V L S) (y f : XTm n) (v : Fin n → 𝔐.N) : Sat (fFctS D L y f) v V ↔ FctS A S (ev y v) (ev f v) := by
  simp only [fFctS, sat_or, sat_and, sat_ex, sat_eq, sat_bex, is_pw (is_fd hD) (is_fl h) _ _, sat_sh, ev_pair, ev_zero, ev_one, ev_fst, ev_ent, ev_up, ev_v0, v1_eq]; rfl
theorem sat_datM (hD : Is V D A) (h : Is V L S) (P y : XTm n) (v : Fin n → 𝔐.N) : Sat (fDatM D L P y) v V ↔ DatM A S (ev P v) (ev y v) := by
  simp only [fDatM, sat_and, sat_all, sat_iff, sat_bex, sat_eq, sat_dat (is_fd hD) (is_fl h), sat_tup is_univ is_nlt, sat_fctS hD h, ev_zero, ev_pair, ev_fst, ev_snd, ev_ent, ev_up, ev_v0, v1_eq]; rfl
theorem sat_hullM (hD : Is V D A) (h : Is V L S) (s y : XTm n) (v : Fin n → 𝔐.N) : Sat (fHullM D L s y) v V ↔ HullM A S (ev s v) (ev y v) := by
  simp only [fHullM, sat_and, sat_all, sat_imp, sat_eq, sat_ball, sat_bex, sat_has, sat_closedM hD h, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq]; rfl
/-- **The formula says `TypM`.** -/
theorem sat_typM (hD : Is V D A) (h : Is V L S) (s t : XTm n) (v : Fin n → 𝔐.N) : Sat (fTypM D L s t) v V ↔ TypM A S (ev s v) (ev t v) := by
  simp only [fTypM, sat_ex, sat_and, sat_eq, sat_hullM hD h, sat_datM hD h, sat_plc, ev_pair, ev_fst, ev_snd, ev_up, ev_v0]; rfl
theorem sat_typInM (hD : Is V D A) (h : Is V L S) (hΘ : Is V Θ Q) (s : XTm n) (v : Fin n → 𝔐.N) : Sat (fTypInM D L Θ s) v V ↔ TypInM A S Q (ev s v) := by
  simp only [fTypInM, sat_ex, sat_and, sat_typM hD h, hΘ _ _, ev_up, ev_v0]; rfl
/-- **The formula says `MinPM`.** -/
theorem sat_minPM (hD : Is V D A) (h : Is V L S) (hΘ : Is V Θ Q) (m ρ : XTm n) (v : Fin n → 𝔐.N) : Sat (fMinPM D L m Θ ρ) v V ↔ MinPM A S (ev m v) Q (ev ρ v) := by
  simp only [fMinPM, sat_and, sat_all, sat_imp, sat_eq, sat_pts (is_fd hD) (is_fl h), sat_typInM hD h hΘ, sat_abv (is_fl h), ev_up, ev_v0]; rfl
/-- **The formula says `LeaM`.** -/
theorem sat_leaM (hD : Is V D A) (h : Is V L S) (m t ρ : XTm n) (v : Fin n → 𝔐.N) : Sat (fLeaM D L m t ρ) v V ↔ LeaM A S (ev m v) (ev t v) (ev ρ v) := by
  simp only [fLeaM, sat_and, sat_all, sat_imp, sat_pts (is_fd hD) (is_fl h), sat_typM hD h, sat_abv (is_fl h), ev_up, ev_v0]; rfl
end

/-- **The restriction theorem for m points, for the level with ω·ξ.** -/
def resMX (m : ℕ) : Fml XTm 0 0 := .allS (.ex (.ball (.fst v0) (xent v1 v0 ε X0) ⋏ .allS (.allS (fWO X1 X0 ⟹
  .all (fMinPM (vCl X1) (vCl X0) (numT m) (vCl X2) v0 ⟺ .bex (.fst v1) (fLeaM (vCl X1) (vCl X0) (numT m) (xent v2 v0) v1)) ⋏
  .all (fPts (fFD (vCl X1)) (fFL (vCl X0)) (numT m) v0 ⟹ fTypInM (vCl X1) (vCl X0) (vCl X2) v0 ⟹
    .bex (.fst v1) (.ex (fLeaM (vCl X1) (vCl X0) (numT m) (xent v3 v1) v0 ⋏ fAbv (fFL (vCl X0)) (numT m) v0 v2)))))))
def resMSent (m : ℕ) : Sentence := tr (resMX m)

theorem tru_resM {𝔐 : Model.{u}} [RCA0 𝔐] (m : ℕ) : Tru 𝔐 (resMSent m) ↔ ResM 𝔐 (m : 𝔐.N) := by
  refine (tru_tr _).trans ?_
  simp only [resMX, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_ball, sat_bex, sat_mem, sat_wo, sat_minPM (is_v _) (is_v _) (is_v _), sat_leaM (is_v _) (is_v _), sat_pts (is_fd (is_v _)) (is_fl (is_v _)), sat_typInM (is_v _) (is_v _) (is_v _),
    sat_abv (is_fl (is_v _)), ev_num, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H Θ hΘ
    obtain ⟨T, h1, h2⟩ := H ⟨Θ, hΘ⟩
    exact ⟨T, h1, fun D L w => h2 ⟨D, w.dom⟩ ⟨L, w.graph⟩ w⟩
  · intro H Θ
    obtain ⟨T, h1, h2⟩ := H Θ.1 Θ.2
    exact ⟨T, h1, fun D L w => h2 _ _ w⟩

/-- **RCA₀ proves, for each m ≠ 0: WO(ω^ω) iff the restriction theorem for m points for the level with ω·ξ.** -/
theorem resM_prv {m : ℕ} (hm : m ≠ 0) : Prv RCA (owoSent ⟺ resMSent m) := rca_prv.{0} fun _ _ => sat_iff.mpr (tru_owo.trans ((resM_iff hm).symm.trans (tru_resM m).symm))
theorem resM_resB_prv {m m' : ℕ} (hm : m ≠ 0) (hm' : m' ≠ 0) : Prv RCA (resMSent m ⟺ resSent m') := rca_prv.{0} fun _ _ => sat_iff.mpr ((tru_resM m).trans ((resM_resB hm hm').trans (tru_res m').symm))

end LogicUnity.CrossRepo.WeakBase.Syn
