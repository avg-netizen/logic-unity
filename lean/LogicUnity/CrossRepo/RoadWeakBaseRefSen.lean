import LogicUnity.CrossRepo.RoadWeakBaseRefFix
import LogicUnity.CrossRepo.RoadWeakBaseRebSen

/-!
# WEAK BASE: the restriction theorem for ξ ↦ β + ξ and a fixed number of points, as sentences

In all sentences the finite list T comes after the well-order X, the name B of β and the set Θ of types: **T may depend on X and on β** (`RefDep.no_common`: in general it must).

* `rfSent m`: the restriction theorem for ξ ↦ β + ξ, every well-order, every β, and m points, m a numeral. `rfSentF m n`: the same for the β with at most n terms. `rtSent`: for all numbers m > 1 of points at once.
* **`rf_one_prv`**: RCA₀ proves that `rfSent 1` is equivalent to WO(ω^ω) (`owoSent`).
* **`rf_prv`**: for each m ≥ 2, RCA₀ proves that `rfSent m` is equivalent to the conjunction of BΣ⁰₂ (`collSent`) and WO(ω^(ω²)) (`owqSent`). `rt_prv`: the same for `rtSent`. `rf_reb_prv`: so two points are as strong as all numbers of points.
* **`rfF_prv`**: for each m ≥ 1 and n, RCA₀ proves that `rfSentF m n` is equivalent to WO(ω^ω).

The derivations exist by the completeness theorem; they are not written down.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase Res Rea Reb Ref

set_option autoImplicit false

/-- The theorem for m points, m a numeral, and the names B = v0 with the property P. -/
def rfX (m : ℕ) (P : Fml XTm 1 2) : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ P ⟹ .allS (.ex (.ball (.fst v0) (xent v1 v0 ε X0) ⋏
  .all (fMinRb (vCl X2) (vCl X1) v2 (numT m) (vCl X0) v0 ⟺ .bex (.fst v1) (fLeaRb (vCl X2) (vCl X1) v3 (numT m) (xent v2 v0) v1)) ⋏
  .all (fPts (vCl X2) (vCl X1) (numT m) v0 ⟹ fTypInRb (vCl X2) (vCl X1) v2 (vCl X0) v0 ⟹ .bex (.fst v1) (.ex (fLeaRb (vCl X2) (vCl X1) v4 (numT m) (xent v3 v1) v0 ⋏ fAbv (vCl X1) (numT m) v0 v2))))))))
def rfSent (m : ℕ) : Sentence := tr (rfX m (v0 ≐ v0))
/-- Only the β with at most n terms. -/
def rfSentF (m n : ℕ) : Sentence := tr (rfX m (.bex (numT (n + 1)) (.fst v1 ≐ v0)))
/-- **All numbers m > 1 of points.** -/
def rtX : Fml XTm 0 0 := .allS (.allS (fWO X1 X0 ⟹ .all (fPw (vCl X1) (vCl X0) v0 ⟹ .all (.bex v0 (v0 ≐ 1) ⟹ .allS (.ex (.ball (.fst v0) (xent v1 v0 ε X0) ⋏
  .all (fMinRb (vCl X2) (vCl X1) v3 v2 (vCl X0) v0 ⟺ .bex (.fst v1) (fLeaRb (vCl X2) (vCl X1) v4 v3 (xent v2 v0) v1)) ⋏
  .all (fPts (vCl X2) (vCl X1) v2 v0 ⟹ fTypInRb (vCl X2) (vCl X1) v3 (vCl X0) v0 ⟹ .bex (.fst v1) (.ex (fLeaRb (vCl X2) (vCl X1) (up v4) v4 (xent v3 v1) v0 ⋏ fAbv (vCl X1) v4 v0 v2)))))))))
def rtSent : Sentence := tr rtX

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]
theorem tru_rf (m : ℕ) : Tru 𝔐 (rfSent m) ↔ RebM 𝔐 (m : 𝔐.N) := by
  refine (tru_tr _).trans ?_
  simp only [rfX, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_ball, sat_bex, sat_mem, sat_eq, sat_wo, is_pw (is_v _) (is_v _) _ _, sat_minRb (is_v _) (is_v _) (is_v _), sat_leaRb (is_v _) (is_v _), sat_pts (is_v _) (is_v _), sat_typInRb (is_v _) (is_v _) (is_v _), sat_abv (is_v _),
    ev_num, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w B hB Θ hΘ
    exact H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w B hB trivial ⟨Θ, hΘ⟩
  · intro H D L w B hB _ Θ
    exact H _ _ w B hB Θ.1 Θ.2
theorem tru_rfF (m n : ℕ) : Tru 𝔐 (rfSentF m n) ↔ RebF 𝔐 (m : 𝔐.N) (n : 𝔐.N) := by
  refine (tru_tr _).trans ?_
  simp only [rfX, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_ball, sat_bex, sat_mem, sat_eq, sat_wo, is_pw (is_v _) (is_v _) _ _, sat_minRb (is_v _) (is_v _) (is_v _), sat_leaRb (is_v _) (is_v _), sat_pts (is_v _) (is_v _), sat_typInRb (is_v _) (is_v _) (is_v _), sat_abv (is_v _),
    ev_num, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H D L w B hB hn Θ hΘ
    exact H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w B hB ⟨len B, by rw [Nat.cast_succ]; exact (RCA0.lt_succ_le _ _).mpr hn, rfl⟩ ⟨Θ, hΘ⟩
  · rintro H D L w B hB ⟨x, h1, h2⟩ Θ
    refine H _ _ w B hB ?_ Θ.1 Θ.2
    rw [Nat.cast_succ] at h1
    exact (show len B = x from h2) ▸ (RCA0.lt_succ_le _ _).mp h1
theorem tru_rt : Tru 𝔐 rtSent ↔ ∀ m : 𝔐.N, 1 < m → RebM 𝔐 m := by
  refine (tru_tr _).trans ?_
  simp only [rtX, sat_allS, sat_all, sat_ex, sat_imp, sat_iff, sat_and, sat_ball, sat_bex, sat_mem, sat_eq, sat_wo, is_pw (is_v _) (is_v _) _ _, sat_minRb (is_v _) (is_v _) (is_v _), sat_leaRb (is_v _) (is_v _), sat_pts (is_v _) (is_v _), sat_typInRb (is_v _) (is_v _) (is_v _), sat_abv (is_v _),
    ev_one, ev_fst, ev_ent, ev_up, ev_v0, v1_eq, v2_eq, v3_eq, v4_eq, X0_val, X1_val, X2_val]
  constructor
  · intro H m hm D L w B hB Θ hΘ
    exact H ⟨D, w.dom⟩ ⟨L, w.graph⟩ w B hB m ⟨1, hm, rfl⟩ ⟨Θ, hΘ⟩
  · rintro H D L w B hB m ⟨x, h1, rfl⟩ Θ
    exact H m h1 _ _ w B hB Θ.1 Θ.2
theorem two_le {m : ℕ} (hm : 2 ≤ m) : (1 : 𝔐.N) < (m : 𝔐.N) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2 + k = k + 1 + 1 by omega, Nat.cast_succ, Nat.cast_succ]
  exact (RCA0.lt_succ_le _ _).mpr le_add_self
end

/-- **One point, all β**: RCA₀ proves the equivalence with WO(ω^ω). -/
theorem rf_one_prv : Prv RCA (rfSent 1 ⟺ owoSent) := rca_prv.{0} fun 𝔐 _ => sat_iff.mpr ((tru_rf 1).trans ((by rw [Nat.cast_one]; exact rebM_one : RebM 𝔐 ((1 : ℕ) : 𝔐.N) ↔ WOo 𝔐).trans tru_owo.symm))
/-- **m ≥ 2 points, all β**: RCA₀ proves the equivalence with BΣ⁰₂ and WO(ω^(ω²)). -/
theorem rf_prv {m : ℕ} (hm : 2 ≤ m) : Prv RCA (rfSent m ⟺ (collSent ⋏ owqSent)) := rca_prv.{0} fun _ _ => sat_iff.mpr ((tru_rf m).trans ((rebM_iff (two_le hm)).trans (sat_and.trans (and_congr tru_collS tru_owq)).symm))
theorem rt_prv : Prv RCA (rtSent ⟺ (collSent ⋏ owqSent)) := rca_prv.{0} fun 𝔐 _ => sat_iff.mpr (tru_rt.trans (Iff.trans ⟨fun H => (rebM_iff (lt_succ_self (1 : 𝔐.N))).mp (H _ (lt_succ_self _)), fun h _ hm => (rebM_iff hm).mpr h⟩ (sat_and.trans (and_congr tru_collS tru_owq)).symm))
/-- Each m ≥ 2 is as strong as all numbers of points. -/
theorem rf_reb_prv {m : ℕ} (hm : 2 ≤ m) : Prv RCA (rfSent m ⟺ rebSent) := rca_prv.{0} fun _ _ => sat_iff.mpr ((tru_rf m).trans ((rebM_iff (two_le hm)).trans (reb_iff.symm.trans tru_reb.symm)))
/-- **m ≥ 1 points and the β with at most n terms**, m and n numerals: RCA₀ proves the equivalence with WO(ω^ω). -/
theorem rfF_prv {m : ℕ} (hm : m ≠ 0) (n : ℕ) : Prv RCA (rfSentF m n ⟺ owoSent) := rca_prv.{0} fun _ _ => sat_iff.mpr ((tru_rfF m n).trans ((rebF_iff hm n).trans tru_owo.symm))

end LogicUnity.CrossRepo.WeakBase.Syn
