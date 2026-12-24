import LogicUnity.CrossRepo.RoadWeakBaseRetMul
import LogicUnity.CrossRepo.RoadWeakBaseRetFix
import LogicUnity.CrossRepo.RoadWeakBaseReaSen
import LogicUnity.CrossRepo.RoadWeakBaseRefSen

/-!
# WEAK BASE: the restriction theorem for one number m of points, as sentences derivable in RCA₀

Each sentence has the form "for every m: the restriction theorem for m points holds iff ω^(ω·m) is a well-order"; m is a variable of the sentence.

* `womF`: "the names over the pairs (u, s) with u < m are a well-order". `sat_wom`.
* **`ret_prv`**: for the level ω^X without a map. **`retM_prv`**: for the level with ω·ξ. **`retF_prv`**: for ξ ↦ β + ξ and the β with at most n terms, n a numeral; there the list T comes after the well-order and β, and may depend on both.

The derivations exist by the completeness theorem; they are not written down.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase Res Rea Reb Ref Ret
open LogicUnity.CrossRepo.WeakBase.Clr (fPrD fPrL is_prD is_prL)

set_option autoImplicit false

/-- "The names over the pairs with first place below v0 are a well-order." -/
def womF : Fml XTm 1 0 := .allS (.all (v0 ε X0 ⟺ (v0 ≐ xpair (.fst v0) (.snd v0) ⋏ .bex v1 (.fst v1 ≐ v0))) ⟹
  .allS (.allS (.all (v0 ε X1 ⟺ fPw (vCl X2) (fPrL fNLt fNLt) v0) ⟹ .all (v0 ε X0 ⟺ fLexL (fPrL fNLt fNLt) v0) ⟹ fWO X1 X0)))
/-- The restriction theorem without named maps for v0 points. -/
def resF : Fml XTm 1 0 := .allS (.ex (.ball (.fst v0) (xent v1 v0 ε X0) ⋏ .allS (.allS (fWO X1 X0 ⟹
  .all (fMinP (vCl X1) (vCl X0) v2 (vCl X2) v0 ⟺ .bex (.fst v1) (fLea (vCl X1) (vCl X0) v3 (xent v2 v0) v1)) ⋏
  .all (fPts (vCl X1) (vCl X0) v2 v0 ⟹ fTypIn (vCl X1) (vCl X0) (vCl X2) v0 ⟹ .bex (.fst v1) (.ex (fLea (vCl X1) (vCl X0) v4 (xent v3 v1) v0 ⋏ fAbv (vCl X0) v4 v0 v2)))))))
/-- The same for the level with ω·ξ. -/
def resMF : Fml XTm 1 0 := .allS (.ex (.ball (.fst v0) (xent v1 v0 ε X0) ⋏ .allS (.allS (fWO X1 X0 ⟹
  .all (fMinPM (vCl X1) (vCl X0) v2 (vCl X2) v0 ⟺ .bex (.fst v1) (fLeaM (vCl X1) (vCl X0) v3 (xent v2 v0) v1)) ⋏
  .all (fPts (fFD (vCl X1)) (fFL (vCl X0)) v2 v0 ⟹ fTypInM (vCl X1) (vCl X0) (vCl X2) v0 ⟹
    .bex (.fst v1) (.ex (fLeaM (vCl X1) (vCl X0) v4 (xent v3 v1) v0 ⋏ fAbv (fFL (vCl X0)) v4 v0 v2)))))))
/-- The theorem for ξ ↦ β + ξ, v0 points and the β with at most n terms. -/
def rebFF (n : ℕ) : Fml XTm 1 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .bex (numT (n + 1)) (.fst v1 ≐ v0) ⟹ .allS (.ex (.ball (.fst v0) (xent v1 v0 ε X0) ⋏
  .all (fMinRb (vCl X2) (vCl X1) v2 v3 (vCl X0) v0 ⟺ .bex (.fst v1) (fLeaRb (vCl X2) (vCl X1) v3 v4 (xent v2 v0) v1)) ⋏
  .all (fPts (vCl X2) (vCl X1) v3 v0 ⟹ fTypInRb (vCl X2) (vCl X1) v2 (vCl X0) v0 ⟹ .bex (.fst v1) (.ex (fLeaRb (vCl X2) (vCl X1) v4 (up v4) (xent v3 v1) v0 ⋏ fAbv (vCl X1) (up v4) v0 v2))))))))
/-- For every m: the theorem for m points iff WO(ω^(ω·m)). -/
def retSent : Sentence := tr (.all (resF ⟺ womF))
def retMSent : Sentence := tr (.all (resMF ⟺ womF))
def retFSent (n : ℕ) : Sentence := tr (.all (rebFF n ⟺ womF))

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]
theorem sat_wom (m : 𝔐.N) : Sat womF (cns m (nil (α := 𝔐.N))) (nil (α := 𝔐.sets)) ↔ WOm 𝔐 m := by
  simp only [womF, sat_allS, sat_all, sat_imp, sat_iff, sat_and, sat_bex, sat_mem, sat_eq, sat_wo,
    is_pw (is_v _) (is_prL is_nlt is_nlt) _ _, is_lexL (is_prL is_nlt is_nlt) _ _, ev_pair, ev_snd, ev_fst, ev_up, ev_v0, v1_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H
    have l := pw_lin (em_lin (𝔐 := 𝔐) m)
    exact H ⟨EM 𝔐 m, em_mem m⟩ (fun x => and_congr_right fun _ => ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => by rw [show fst x = _ from e]; exact h⟩) ⟨_, l.dom⟩ ⟨_, l.graph⟩ (fun _ => Iff.rfl) fun _ => Iff.rfl
  · intro w E h0 D L h1 h2
    have e : E.1 = EM 𝔐 m := Set.ext fun x => (h0 x).trans (and_congr_right fun _ => ⟨fun ⟨_, h, e⟩ => by rw [show fst x = _ from e]; exact h, fun h => ⟨_, h, rfl⟩⟩)
    rw [Set.ext h1, Set.ext h2, e]; exact w
theorem sat_resF (m : 𝔐.N) : Sat resF (cns m (nil (α := 𝔐.N))) (nil (α := 𝔐.sets)) ↔ ResB 𝔐 m := by
  simp only [resF, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_ball, sat_bex, sat_mem, sat_wo, sat_minP (is_v _) (is_v _) (is_v _), sat_lea (is_v _) (is_v _), sat_pts (is_v _) (is_v _), sat_typIn (is_v _) (is_v _) (is_v _), sat_abv (is_v _),
    ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H Θ hΘ
    obtain ⟨T, h1, h2⟩ := H ⟨Θ, hΘ⟩
    exact ⟨T, h1, fun D L w => h2 ⟨D, w.dom⟩ ⟨L, w.graph⟩ w⟩
  · intro H Θ
    obtain ⟨T, h1, h2⟩ := H Θ.1 Θ.2
    exact ⟨T, h1, fun D L w => h2 _ _ w⟩
theorem sat_resMF (m : 𝔐.N) : Sat resMF (cns m (nil (α := 𝔐.N))) (nil (α := 𝔐.sets)) ↔ ResM 𝔐 m := by
  simp only [resMF, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_ball, sat_bex, sat_mem, sat_wo, sat_minPM (is_v _) (is_v _) (is_v _), sat_leaM (is_v _) (is_v _), sat_pts (is_fd (is_v _)) (is_fl (is_v _)), sat_typInM (is_v _) (is_v _) (is_v _),
    sat_abv (is_fl (is_v _)), ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H Θ hΘ
    obtain ⟨T, h1, h2⟩ := H ⟨Θ, hΘ⟩
    exact ⟨T, h1, fun D L w => h2 ⟨D, w.dom⟩ ⟨L, w.graph⟩ w⟩
  · intro H Θ
    obtain ⟨T, h1, h2⟩ := H Θ.1 Θ.2
    exact ⟨T, h1, fun D L w => h2 _ _ w⟩
theorem sat_rebFF (n : ℕ) (m : 𝔐.N) : Sat (rebFF n) (cns m (nil (α := 𝔐.N))) (nil (α := 𝔐.sets)) ↔ RebF 𝔐 m (n : 𝔐.N) := by
  simp only [rebFF, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_ball, sat_bex, sat_mem, sat_eq, sat_wo, is_pw (is_v _) (is_v _) _ _, sat_minRb (is_v _) (is_v _) (is_v _), sat_leaRb (is_v _) (is_v _), sat_pts (is_v _) (is_v _), sat_typInRb (is_v _) (is_v _) (is_v _), sat_abv (is_v _),
    ev_num, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w B hB hn Θ hΘ
    exact H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w B hB ⟨len B, by rw [Nat.cast_succ]; exact (RCA0.lt_succ_le _ _).mpr hn, rfl⟩ ⟨Θ, hΘ⟩
  · rintro H D L w B hB ⟨x, h1, h2⟩ Θ
    refine H _ _ w B hB ?_ Θ.1 Θ.2
    rw [Nat.cast_succ] at h1
    exact (show len B = x from h2) ▸ (RCA0.lt_succ_le _ _).mp h1
theorem tru_ret : Tru 𝔐 retSent ↔ ∀ m : 𝔐.N, ResB 𝔐 m ↔ WOm 𝔐 m := (tru_tr _).trans (forall_congr' fun m => sat_iff.trans (iff_congr (sat_resF m) (sat_wom m)))
theorem tru_retM : Tru 𝔐 retMSent ↔ ∀ m : 𝔐.N, ResM 𝔐 m ↔ WOm 𝔐 m := (tru_tr _).trans (forall_congr' fun m => sat_iff.trans (iff_congr (sat_resMF m) (sat_wom m)))
theorem tru_retF (n : ℕ) : Tru 𝔐 (retFSent n) ↔ ∀ m : 𝔐.N, RebF 𝔐 m (n : 𝔐.N) ↔ WOm 𝔐 m := (tru_tr _).trans (forall_congr' fun m => sat_iff.trans (iff_congr (sat_rebFF n m) (sat_wom m)))
end

/-- **RCA₀ proves: for every m, the restriction theorem without named maps for m points holds iff ω^(ω·m) is a well-order.** -/
theorem ret_prv : Prv RCA retSent := rca_prv.{0} fun _ _ => tru_ret.mpr fun _ => ret_iff
/-- **The same for the level with ω·ξ.** -/
theorem retM_prv : Prv RCA retMSent := rca_prv.{0} fun _ _ => tru_retM.mpr fun _ => retM_iff
/-- **The same for ξ ↦ β + ξ and the β with at most n terms**, for each numeral n. -/
theorem retF_prv (n : ℕ) : Prv RCA (retFSent n) := rca_prv.{0} fun _ _ => (tru_retF n).mpr fun _ => retF_iff n

end LogicUnity.CrossRepo.WeakBase.Syn
