import LogicUnity.CrossRepo.RoadWeakBaseGamUpBoxKeep
import LogicUnity.CrossRepo.RoadWeakBaseGamUpNm

/-!
# WEAK BASE, the well-order for the covering of all recognized tapes, upper side: the values of the good names are in M_Γ

After `nt-order/PROOF.md`, section 4. In every model of RCA₀. Made from `RoadWeakBaseCovUpBoxMl`.
* `ok_he`, `ok_nm`: the sets of labels in a good name are allowed.
* `qv_mg`: in kind 2, the number q is in M_Γ and at most Γ.
* **`mg_V`**: V(W) is in M_Γ for each good name W.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] [LS 𝔐] {a b d l q r s W : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Wob (Mb at' bd_ins bd_nil cT_lt)
open Ntg (gam Mg Mgs mg_mv mg_seed mgs_nil mg_gam gam_ne)
open Swo (raise_le)

set_option autoImplicit false

/-- The sets of labels in a name with good places are allowed. -/
theorem ok_he (h : He W) : Ok W := by
  refine strong1 (R := fun W => He W → Ok W) (sig_he.imp sig_Ok) (fun W ih h => ?_) W h
  by_cases W0 : W = 0
  · rw [W0]; exact ok_nil
  obtain ⟨⟨p1, p2, p3, okL⟩, k⟩ := (he_ne W0).mp h
  have P {a : 𝔐.N} (l : a ≤ hd W) (p : Pn a) : a = 0 ∨ Ok (pd a) := by
    by_cases a0 : a = 0
    · exact .inl a0
    · exact .inr (ih _ (((pd_le a).trans l).trans_lt (hd_lt W0)) (p a0).1)
  refine ok_def.mpr (.inr ⟨ih _ (tl_lt W0) k, P (Wob.t1_le _) p1, ?_⟩)
  by_cases j : lb (hd W) = 1
  · exact .inl ⟨j, okL j⟩
  · exact .inr ⟨j, P (Wob.t2_le _) (p2 j), P (Wob.t3_le _) (p3 j)⟩
theorem ok_nm (h : Nm W) : Ok W := ok_he h.1
theorem mgs_seed : Mgs (cons (at' 0) 0 : 𝔐.N) := by
  have := mgs_I (𝔐 := 𝔐) mg_seed mgs_nil
  unfold Cup.I at this; rwa [Wob.ins_nil] at this
/-- A number G(s) is below Γ if the members of s are. -/
theorem gE_gam (h : Wob.Bd s gam) : cE (gE s) (gam : 𝔐.N) = .lt :=
  (Cue.mem_lt ⟨gam_ne, .inr ⟨Ntg.hd_gam, by rw [Ntg.t1_gam]; exact mv_ne _ _ _ _⟩⟩).mpr h
theorem qv_mg (h : He W) (o : O2 W) : Mg (qv W) ∧ cE (qv W) gam ≠ .gt := by
  classical
  obtain ⟨-, -, ⟨-, m⟩, g⟩ := o
  have ok : LS.ok (pd (kL W)) := by have := (mb_he h m).2.2.2 (lb_kb _ _); rwa [kb, t2_node] at this
  have g' (b : Mb bg W) : pd (kL W) ≠ 0 := by
    rcases g with g | g
    · exact absurd b ((cnt_one fn_ng ng_ne fg_bg fg_bg W).1 g)
    · exact g.2.2
  have s0 : cE (0 : 𝔐.N) gam = .lt := cE_seed gam_ne
  have mv' := LS.mg_v _ ok
  rw [qv]; split_ifs with k b L0
  · exact ⟨mg_seed, by rw [s0]; simp⟩
  · refine ⟨mg_gE (mgs_I mv' mgs_seed), ?_⟩
    rw [gE_gam (bd_ins.mpr ⟨cT_lt.mpr (LS.val_gam _ ok (g' b)), by rw [← Wob.ins_nil]; exact bd_ins.mpr ⟨cT_lt.mpr s0, bd_nil _⟩⟩)]; simp
  · exact ⟨mg_gam, by rw [cE_refl]; simp⟩
  · rw [← Wob.ins_nil]
    refine ⟨mg_gE (mgs_I mv' mgs_nil), ?_⟩
    rw [gE_gam (bd_ins.mpr ⟨cT_lt.mpr (LS.val_gam _ ok L0), bd_nil _⟩)]; simp
theorem mg_all (W : 𝔐.N) : He W → (Mgs (A 0 W) ∧ Mgs (A 1 W) ∧ Mgs (A 2 W) ∧ Mgs (A 3 W)) ∧ (Iv W → Mg (V W)) := by
  have s (i : ℕ) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Mgs (A i (v 0)) := Ntg.sig_mgs.ap1 (fn_A i)
  refine strong1 (R := fun W => He W → (Mgs (A 0 W) ∧ Mgs (A 1 W) ∧ Mgs (A 2 W) ∧ Mgs (A 3 W)) ∧ (Iv W → Mg (V W)))
    (sig_he.imp (.and (.and (s 0) (.and (s 1) (.and (s 2) (s 3)))) (sig_iv.imp (Ntg.sig_mg.ap1 fn_V)))) (fun W ih h => ?_) W
  have sums : Mgs (A 0 W) ∧ Mgs (A 1 W) ∧ Mgs (A 2 W) ∧ Mgs (A 3 W) := by
    by_cases W0 : W = 0
    · obtain ⟨a0, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐)
      rw [W0, a0, a1, a2, a3]; exact ⟨mgs_seed, Ntg.mgs_nil, Ntg.mgs_nil, Ntg.mgs_nil⟩
    obtain ⟨⟨p1, p2, p3, okL⟩, k⟩ := (he_ne W0).mp h
    obtain ⟨⟨i0, i1, i2, i3⟩, -⟩ := ih _ (tl_lt W0) k
    have P {a s : 𝔐.N} (l : a ≤ hd W) (p : Pn a) (m : Mgs s) : Mgs (Wob.ad V a s) := by
      unfold Wob.ad; split_ifs with a0
      · exact m
      · obtain ⟨q1, q2⟩ := p a0
        exact mgs_I ((ih _ (((pd_le a).trans l).trans_lt (hd_lt W0)) q1).2 q2) m
    have B : Mg (mB V (hd W)) := by
      refine mg_gE ?_
      unfold mS; split_ifs with j
      · exact P (Wob.t1_le _) p1 (mgs_I (LS.mg_v _ (okL j)) Ntg.mgs_nil)
      · exact P (Wob.t1_le _) p1 (P (Wob.t2_le _) (p2 j) (P (Wob.t3_le _) (p3 j) Ntg.mgs_nil))
    have C {i : ℕ} (l : i < 4) (m : Mgs (A i (tl W))) : Mgs (A i W) := by
      rw [A_ne W0 l]; split_ifs
      · exact mgs_I B m
      · exact m
    exact ⟨C (by omega) i0, C (by omega) i1, C (by omega) i2, C (by omega) i3⟩
  refine ⟨sums, fun iv => ?_⟩
  obtain ⟨m0, m1, m2, -⟩ := sums
  by_cases h3 : A 3 W = 0
  · rw [VF0 h3]; exact mg_V0 m2 m1 m0
  by_cases h2 : A 2 W = 0
  · rw [VF1 h3 h2]; exact mg_V1 m1 m0
  · obtain ⟨q1, q2⟩ := qv_mg h ((iv h3).2 h2)
    rw [VF2 h3 h2]; exact mg_V2 q1 q2 m0
/-- **The values of the good names are in M_Γ.** -/
theorem mg_V (h : Nm W) : Mg (V W) := (mg_all W h.1).2 h.2

end LogicUnity.CrossRepo.WeakBase.Gup.Box
