import LogicUnity.CrossRepo.RoadWeakBaseCovUpBoxOk
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndNm
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndVal

/-!
# WEAK BASE, the well-order for the covering, upper side: the values of the good names are in M_ℓ

After `cover-order/PROOF.md`, section 4 ("So q ≤ ℓ and V(W) ∈ M_ℓ"). In every model of RCA₀.
* `qv_ml`: in kind 2, the number q is in M_ℓ and at most ℓ.
* **`ml_V`**: V(W) is in M_ℓ for each good name W.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a s W : 𝔐.N}
open RCA0 Ktc Kcn Ksw
open Wob (Mb at')
open Cml (Ml Mls)

set_option autoImplicit false

theorem I00 : (Cup.I 0 0 : 𝔐.N) = cons (at' 0) 0 := by unfold Cup.I; exact Wob.ins_nil _
theorem mls_seed : Mls (cons (at' 0) 0 : 𝔐.N) := by rw [← I00]; exact mls_I Cml.ml_seed Cml.mls_nil
theorem ell_le : cE (Cml.ell : 𝔐.N) Cml.ell ≠ .gt := by rw [cE_refl]; simp
theorem qv_ml (S : LS 𝔐) (h : He S W) (o : O2 W) : Ml (qv W) ∧ cE (qv W) Cml.ell ≠ .gt := by
  classical
  obtain ⟨-, -, ⟨-, m⟩, g⟩ := o
  have ok : S.ok (pd (kL W)) := by have := (mb_he S h m).2.2.2 (lb_kb _ _ _); rwa [kb, t2_node] at this
  have g' (b : Mb bg W) : pd (kL W) ≠ 0 := by
    rcases g with g | g
    · exact absurd b ((cnt_one fn_ng ng_ne fg_bg fg_bg W).1 g)
    · exact g.2.2
  have e1 (l : 𝔐.N) : gE (cons (at' l) 0) = Cue.qm l := by rw [Cue.qm]; unfold Cup.I; rw [Wob.ins_nil]
  have e2 (l : 𝔐.N) : gE (Wob.ins (at' l) (cons (at' 0) 0)) = Cue.qp l := by rw [Cue.qp, I00]; rfl
  rw [qv]; split_ifs with k b L0
  · exact ⟨Cml.ml_seed, by rw [cE_seed (by rw [ell_F]; exact F_ne _ _)]; simp⟩
  · rw [e2]; exact ⟨Cue.ml_qp (ml_v _), by rw [Cue.qp_ell (S.val_ell _ ok (g' b))]; simp⟩
  · exact ⟨Cml.ml_ell, ell_le⟩
  · rw [e1]; exact ⟨Cue.ml_qm (ml_v _), by rw [Cue.qm_ell (S.val_ell _ ok L0)]; simp⟩
theorem ml_all (S : LS 𝔐) (W : 𝔐.N) : He S W → (Mls (A 0 W) ∧ Mls (A 1 W) ∧ Mls (A 2 W) ∧ Mls (A 3 W)) ∧ (Iv W → Ml (V W)) := by
  have s (i : ℕ) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Mls (A i (v 0)) := Cml.sig_mls.ap1 (fn_A i)
  refine strong1 (R := fun W => He S W → (Mls (A 0 W) ∧ Mls (A 1 W) ∧ Mls (A 2 W) ∧ Mls (A 3 W)) ∧ (Iv W → Ml (V W)))
    ((sig_he S).imp (.and (.and (s 0) (.and (s 1) (.and (s 2) (s 3)))) (sig_iv.imp (Cml.sig_ml.ap1 fn_V)))) (fun W ih h => ?_) W
  have sums : Mls (A 0 W) ∧ Mls (A 1 W) ∧ Mls (A 2 W) ∧ Mls (A 3 W) := by
    by_cases W0 : W = 0
    · obtain ⟨a0, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐)
      rw [W0, a0, a1, a2, a3]; exact ⟨mls_seed, Cml.mls_nil, Cml.mls_nil, Cml.mls_nil⟩
    obtain ⟨⟨p1, p2, p3, -⟩, k⟩ := (he_ne S W0).mp h
    obtain ⟨⟨i0, i1, i2, i3⟩, -⟩ := ih _ (tl_lt W0) k
    have P {a s : 𝔐.N} (l : a ≤ hd W) (p : Pn S a) (m : Mls s) : Mls (Wob.ad V a s) := by
      unfold Wob.ad; split_ifs with a0
      · exact m
      · obtain ⟨q1, q2⟩ := p a0
        exact mls_I ((ih _ (((pd_le a).trans l).trans_lt (hd_lt W0)) q1).2 q2) m
    have B : Ml (mB V (hd W)) := by
      refine Cue.ml_gE ?_
      unfold mS; split_ifs with j
      · exact P (Wob.t1_le _) p1 (mls_I (ml_v _) (mls_I (ml_nu _) Cml.mls_nil))
      · exact P (Wob.t1_le _) p1 (P (Wob.t2_le _) (p2 j) (P (Wob.t3_le _) (p3 j) Cml.mls_nil))
    have C {i : ℕ} (l : i < 4) (m : Mls (A i (tl W))) : Mls (A i W) := by
      rw [A_ne W0 l]; split_ifs
      · exact mls_I B m
      · exact m
    exact ⟨C (by omega) i0, C (by omega) i1, C (by omega) i2, C (by omega) i3⟩
  refine ⟨sums, fun iv => ?_⟩
  obtain ⟨m0, m1, m2, -⟩ := sums
  by_cases h3 : A 3 W = 0
  · rw [VF0 h3]; exact Cue.ml_V0 m2 m1 m0
  by_cases h2 : A 2 W = 0
  · rw [VF1 h3 h2]; exact Cue.ml_V1 m1 m0
  · obtain ⟨q1, q2⟩ := qv_ml S h ((iv h3).2 h2)
    rw [VF2 h3 h2]; exact Cue.ml_V2 q1 q2 m0
/-- **The values of the good names are in M_ℓ.** -/
theorem ml_V (S : LS 𝔐) (h : Nm S W) : Ml (V W) := (ml_all S W h.1).2 h.2

end LogicUnity.CrossRepo.WeakBase.Cup.Box
