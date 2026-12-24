import LogicUnity.CrossRepo.RoadWeakBaseRetSen
import LogicUnity.CrossRepo.RoadWeakBaseRetClo
import LogicUnity.CrossRepo.RoadWeakBaseSenClo

/-!
# WEAK BASE: the restriction theorem for the closed sets of names with sums and marks, as sentences derivable in RCA₀

* `resCF`: "the restriction theorem for m points at the level of the closed sets of names". `wocF`: "the names over the pairs (u, s) with u < m are a well-order". `sat_resCF`, `sat_woc`: in a model of RCA₀ they say `ResC` and `WOc`.
* **`retC_prv`**: RCA₀ proves: for every m ≥ 1 the first holds iff the second does; m is a variable of the sentence.

The derivation exists by the completeness theorem; it is not written down.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase Res Rea Ret
open LogicUnity.CrossRepo.WeakBase.Clr (fPrD fPrL is_prD is_prL)

set_option autoImplicit false

section
variable {n k : ℕ}
def fPat (D L : Cl k) (y : XTm n) : Fml XTm n k := fTup (fNmD D L) (fNmL L) (.fst y) y ⋏ fClosed (.fst y) y
/-- y is the least closed set with the points of s. -/
def fHl (D L : Cl k) (s y : XTm n) : Fml XTm n k := (fPat D L y ⋏ fHas y s) ⋏ .all (fPat D L v0 ⟹ fHas v0 (up s) ⟹ .ball (.fst (up y)) (.bex (.fst v1) (xent v2 v0 ≐ xent (up (up (up y))) v1)))
/-- t is the type of s. -/
def fTyc (D L : Cl k) (s t : XTm n) : Fml XTm n k := .ex (fHl D L (up s) v0 ⋏ (up t ≐ xpair (.fst (up t)) (.snd (up t)) ⋏ (fAxD (.fst (up t)) ⋏ fCopD D L (.fst (up t)) v0) ⋏ fPlc v0 (up s) (.snd (up t))))
def fTycIn (D L Θ : Cl k) (s : XTm n) : Fml XTm n k := .ex (Θ v0 ⋏ fTyc D L (up s) v0)
def fMinT (D L : Cl k) (m : XTm n) (Θ : Cl k) (ρ : XTm n) : Fml XTm n k :=
  (fPts (fTD D) (fTL L) m ρ ⋏ fTycIn D L Θ ρ) ⋏ .all (fPts (fTD D) (fTL L) (up m) v0 ⟹ fTycIn D L Θ v0 ⟹ fAbv (fTL L) (up m) v0 (up ρ) ⟹ v0 ≐ up ρ)
def fLeT (D L : Cl k) (m t ρ : XTm n) : Fml XTm n k := (fPts (fTD D) (fTL L) m ρ ⋏ fTyc D L ρ t) ⋏ .all (fPts (fTD D) (fTL L) (up m) v0 ⟹ fTyc D L v0 (up t) ⟹ fAbv (fTL L) (up m) (up ρ) v0)
end

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n k : ℕ} {V : Fin k → 𝔐.sets} {D L Θ : Cl k} {A S Q : Set 𝔐.N}
theorem sat_pat (hD : Is V D A) (h : Is V L S) (y : XTm n) (v : Fin n → 𝔐.N) : Sat (fPat D L y) v V ↔ Pat A S (ev y v) := by
  simp only [fPat, sat_and, sat_tup (is_nmD hD h) (is_nmL h), sat_closed, ev_fst]; rfl
theorem sat_hl (hD : Is V D A) (h : Is V L S) (s y : XTm n) (v : Fin n → 𝔐.N) : Sat (fHl D L s y) v V ↔ Hl A S (ev s v) (ev y v) := by
  simp only [fHl, sat_and, sat_all, sat_imp, sat_eq, sat_ball, sat_bex, sat_has, sat_pat hD h, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq]; rfl
/-- **The formula says `Tyc`.** -/
theorem sat_tyc (hD : Is V D A) (h : Is V L S) (s t : XTm n) (v : Fin n → 𝔐.N) : Sat (fTyc D L s t) v V ↔ Tyc A S (ev s v) (ev t v) := by
  simp only [fTyc, sat_ex, sat_and, sat_eq, sat_hl hD h, sat_axD, sat_copD hD h, sat_plc, ev_pair, ev_fst, ev_snd, ev_up, ev_v0]; rfl
theorem sat_tycIn (hD : Is V D A) (h : Is V L S) (hΘ : Is V Θ Q) (s : XTm n) (v : Fin n → 𝔐.N) : Sat (fTycIn D L Θ s) v V ↔ TycIn A S Q (ev s v) := by
  simp only [fTycIn, sat_ex, sat_and, sat_tyc hD h, hΘ _ _, ev_up, ev_v0]; rfl
/-- **The formula says `MinT`.** -/
theorem sat_minT (hD : Is V D A) (h : Is V L S) (hΘ : Is V Θ Q) (m ρ : XTm n) (v : Fin n → 𝔐.N) : Sat (fMinT D L m Θ ρ) v V ↔ MinT A S (ev m v) Q (ev ρ v) := by
  simp only [fMinT, sat_and, sat_all, sat_imp, sat_eq, sat_pts (is_td hD) (is_tl h), sat_tycIn hD h hΘ, sat_abv (is_tl h), ev_up, ev_v0]; rfl
/-- **The formula says `LeaT`.** -/
theorem sat_leT (hD : Is V D A) (h : Is V L S) (m t ρ : XTm n) (v : Fin n → 𝔐.N) : Sat (fLeT D L m t ρ) v V ↔ LeaT A S (ev m v) (ev t v) (ev ρ v) := by
  simp only [fLeT, sat_and, sat_all, sat_imp, sat_pts (is_td hD) (is_tl h), sat_tyc hD h, sat_abv (is_tl h), ev_up, ev_v0]; rfl
end

/-- "The names with sums and marks over the pairs with first place below v0 are a well-order." -/
def wocF : Fml XTm 1 0 := .allS (.all (v0 ε X0 ⟺ (v0 ≐ xpair (.fst v0) (.snd v0) ⋏ .bex v1 (.fst v1 ≐ v0))) ⟹
  .allS (.allS (.all (v0 ε X1 ⟺ fNmD (vCl X2) (fPrL fNLt fNLt) v0) ⟹ .all (v0 ε X0 ⟺ fNmL (fPrL fNLt fNLt) v0) ⟹ fWO X1 X0)))
/-- The restriction theorem for v0 points at the level of the closed sets of names. -/
def resCF : Fml XTm 1 0 := .allS (.ex (.ball (.fst v0) (xent v1 v0 ε X0) ⋏ .allS (.allS (fWO X1 X0 ⟹
  .all (fMinT (vCl X1) (vCl X0) v2 (vCl X2) v0 ⟺ .bex (.fst v1) (fLeT (vCl X1) (vCl X0) v3 (xent v2 v0) v1)) ⋏
  .all (fPts (fTD (vCl X1)) (fTL (vCl X0)) v2 v0 ⟹ fTycIn (vCl X1) (vCl X0) (vCl X2) v0 ⟹ .bex (.fst v1) (.ex (fLeT (vCl X1) (vCl X0) v4 (xent v3 v1) v0 ⋏ fAbv (fTL (vCl X0)) v4 v0 v2)))))))
/-- For every m ≥ 1: the theorem for m points iff WO(N(ω·m)). -/
def retCSent : Sentence := tr (.all (∼(v0 ≐ 0) ⟹ (resCF ⟺ wocF)))

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]
theorem sat_woc (m : 𝔐.N) : Sat wocF (cns m (nil (α := 𝔐.N))) (nil (α := 𝔐.sets)) ↔ WOc 𝔐 m := by
  simp only [wocF, sat_allS, sat_all, sat_imp, sat_iff, sat_and, sat_bex, sat_mem, sat_eq, sat_wo,
    is_nmD (is_v _) (is_prL is_nlt is_nlt) _ _, is_nmL (is_prL is_nlt is_nlt) _ _, ev_pair, ev_snd, ev_fst, ev_up, ev_v0, v1_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H
    have l := names_lin (em_lin (𝔐 := 𝔐) m)
    exact H ⟨EM 𝔐 m, em_mem m⟩ (fun x => and_congr_right fun _ => ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => by rw [show fst x = _ from e]; exact h⟩) ⟨_, l.dom⟩ ⟨_, l.graph⟩ (fun _ => Iff.rfl) fun _ => Iff.rfl
  · intro w E h0 D L h1 h2
    have e : E.1 = EM 𝔐 m := Set.ext fun x => (h0 x).trans (and_congr_right fun _ => ⟨fun ⟨_, h, e⟩ => by rw [show fst x = _ from e]; exact h, fun h => ⟨_, h, rfl⟩⟩)
    rw [Set.ext h1, Set.ext h2, e]; exact w
theorem sat_resCF (m : 𝔐.N) : Sat resCF (cns m (nil (α := 𝔐.N))) (nil (α := 𝔐.sets)) ↔ ResC 𝔐 m := by
  simp only [resCF, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_ball, sat_bex, sat_mem, sat_wo, sat_minT (is_v _) (is_v _) (is_v _), sat_leT (is_v _) (is_v _), sat_pts (is_td (is_v _)) (is_tl (is_v _)), sat_tycIn (is_v _) (is_v _) (is_v _),
    sat_abv (is_tl (is_v _)), ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H Θ hΘ
    obtain ⟨T, h1, h2⟩ := H ⟨Θ, hΘ⟩
    exact ⟨T, h1, fun D L w => h2 ⟨D, w.dom⟩ ⟨L, w.graph⟩ w⟩
  · intro H Θ
    obtain ⟨T, h1, h2⟩ := H Θ.1 Θ.2
    exact ⟨T, h1, fun D L w => h2 _ _ w⟩
theorem tru_retC : Tru 𝔐 retCSent ↔ ∀ m : 𝔐.N, 0 < m → (ResC 𝔐 m ↔ WOc 𝔐 m) := (tru_tr _).trans (forall_congr' fun m => by
  simp only [sat_imp, sat_not, sat_eq, ev_v0, ev_zero]
  exact imp_congr pos_iff_ne_zero.symm (sat_iff.trans (iff_congr (sat_resCF m) (sat_woc m))))
end

/-- **RCA₀ proves: for every m ≥ 1, the restriction theorem for m points at the level of the closed sets of names holds iff N(ω·m) is a well-order.** -/
theorem retC_prv : Prv RCA retCSent := rca_prv.{0} fun _ _ => tru_retC.mpr fun _ => retC_iff

end LogicUnity.CrossRepo.WeakBase.Syn
