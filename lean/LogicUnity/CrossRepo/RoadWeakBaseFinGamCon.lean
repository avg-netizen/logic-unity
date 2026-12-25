import LogicUnity.CrossRepo.RoadWeakBaseFinGamMain
import LogicUnity.CrossRepo.RoadWeakBaseFinGamWide
import LogicUnity.CrossRepo.RoadWeakBaseFinGamRows
import LogicUnity.CrossRepo.RoadWeakBaseGamUpEnd

/-!
# WEAK BASE: from the finite form for descents in M_Γ to the finite form of covering for recognized tapes, with a hypothesis on names

`Gup.UpSys` is the system of names W/t with values in M_Γ that the proof of `mgSent ⟹ ntSent` needs.
* **`SzSys S`**: a bound for the sizes in the system S: a function lg with qs (val W) ≤ 2^(lg W) and lg (W/t) ≤ C·(lg W + 1)·(|t| + 1)², |t| the number of nodes of t.
* **`flm_of_sys`**: with such a system `Smg` implies `Fnl.Flm`, in every model of RCA₀. The sequence of the tapes gives names W₀/t₀/…/tᵢ whose values have at most 2^(k'^((i+1)²)) symbols, and `wide`.
* `smg_flm_of_sys`: if each model of RCA₀ has such a system, then RCA₀ derives `flmArSent ⟺ smgSent`.

**The existence of such a system is not proved here**; the theorems have it as a hypothesis.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_add pw_mul pw_le lt_pw)
open LogicUnity.CrossRepo.WeakBase.Ktc (cc Nt D fn_D D_nt D_ne D_refl M_sh)
open LogicUnity.CrossRepo.WeakBase.Feq (le_wit)
open LogicUnity.CrossRepo.WeakBase.Ftp.Tib (qs)
open LogicUnity.CrossRepo.WeakBase.Ftg.Tib (Smg ww wide)
open LogicUnity.CrossRepo.WeakBase.Fnl (flmArSent)

set_option autoImplicit false
set_option linter.unusedVariables false

/-- **A bound for the sizes of the names and their values.** -/
structure SzSys {𝔐 : Model.{0}} [RCA0 𝔐] (S : Gup.UpSys 𝔐) where
  lg : 𝔐.N → 𝔐.N
  fn_lg : Fn fun v : Fin 1 → 𝔐.N => lg (v 0)
  C : 𝔐.N
  start : lg S.W0 ≤ C
  step : ∀ t W, Nt t → W = S.W0 ∨ S.Nm W → S.In t W → lg (S.quo t W) ≤ C * (lg W + 1) * ((wt t + 1) * (wt t + 1))
  size : ∀ W, S.Nm W → qs (S.val W) ≤ E2 (lg W)

/-- **With a system of names with this bound: the finite form for descents in M_Γ implies the finite form of covering for recognized tapes**, in every model of RCA₀. -/
theorem flm_of_sys {𝔐 : Model.{0}} [RCA0 𝔐] (S : Gup.UpSys 𝔐) (Z : SzSys S) (w : Smg 𝔐) : Fnl.Flm 𝔐 := fun k => by
  classical
  obtain ⟨n, hn⟩ := wide w (E2 (2 * Z.C + 8 * k + 8))
  refine ⟨n, fun s hs => ?_⟩
  by_contra bad
  push Not at bad
  let T (i : 𝔐.N) : 𝔐.N := D (sh (srcT (ent s i)))
  have hT : Fn fun v : Fin 1 → 𝔐.N => T (v 0) := by simp only [T]; rdd [fn_D.app1, fn_sh.app1, fn_srcT.app1]
  have m i := (M_sh (𝔐 := 𝔐) (srcT_leg (ent s i))).1
  have nt i : Nt (T i) := D_nt (m i)
  have nc i : T i ≠ cc := fun e => D_ne (m i) (by change Emb (T i) cc; rw [e]; exact emb_atom.mpr rfl)
  have ne {i j : 𝔐.N} (l : i < j) (l' : j < n) : ¬ Emb (T i) (T j) := fun h => bad i j l l' ⟨(hs i (l.trans l')).2.1, (hs j l').2.1, D_refl (m i) (m j) h⟩
  have tw i (l : i < n) : wt (T i) ≤ E2 (4 * (k + i)) := (wt_rcg (hs i l).1 (hs i l).2.1).trans (e2_le (mul_le _ _ _ _ le_rfl (hs i l).2.2))
  -- the names
  obtain ⟨H, hH, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then S.quo (T 0) S.W0 else S.quo (T x) (ent s (pd x))) (by tdd [S.fn_quo.app2, hT.app1])
  have H0 : H 0 = S.quo (T 0) S.W0 := by obtain ⟨s, h, -⟩ := e 0; rw [h, if_pos rfl]
  have HS (i : 𝔐.N) : H (i + 1) = S.quo (T (i + 1)) (H i) := by obtain ⟨s, h, val⟩ := e (i + 1); rw [h, if_neg (succ_ne_zero _), pd_succ, val _ (lt_succ_self i)]
  have key : ∀ i j : 𝔐.N, i < n → S.Nm (H i) ∧ (i < j → j < n → S.In (T j) (H i)) := by
    refine strong2 (R := fun i j => i < n → S.Nm (H i) ∧ (i < j → j < n → S.In (T j) (H i))) (by rdd [S.sig_nm.ap1, S.sig_in.ap2, hH.app1, hT.app1]) fun i ih j hi => ?_
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · rw [H0]; exact ⟨S.first _ (nt _) (nc _), fun l l' => S.mem_quo _ _ _ (.inl rfl) (nt _) (nt _) (S.in_W0 _ (nt _)) (S.in_W0 _ (nt _)) (ne l l')⟩
    · have i' := (lt_succ_self i).trans hi
      have a := fun j => ih i (lt_succ_self i) j i'
      have q := (a (i + 1)).2 (lt_succ_self i) hi
      rw [HS]
      exact ⟨(S.down _ _ (nt _) (nc _) (a 0).1 q).1, fun l l' => S.mem_quo _ _ _ (.inr (a 0).1) (nt _) (nt _) ((a j).2 ((lt_succ_self i).trans l) l') q (ne l l')⟩
  -- the sizes
  have stp (i W : 𝔐.N) (hi : i < n) (hW : W = S.W0 ∨ S.Nm W) (hin : S.In (T i) W) : Z.lg (S.quo (T i) W) + 1 ≤ (Z.lg W + 1) * E2 (Z.C + 8 * (k + i) + 2) := by
    have c := lt_pw (le_refl (1 + 1 : 𝔐.N)) Z.C
    have o := e2_pos (4 * (k + i))
    have b : wt (T i) + 1 ≤ E2 (4 * (k + i) + 1) := (add_le_add (tw i hi) o).trans (le_of_eq (by rw [E2, E2, pw_add _ (4 * (k + i)), Fnf.pw_one]; ring))
    have x : 1 ≤ (Z.lg W + 1) * ((wt (T i) + 1) * (wt (T i) + 1)) := le_wit (Z.lg W + (Z.lg W + 1) * (wt (T i) * wt (T i) + 2 * wt (T i))) (by ring)
    calc _ ≤ Z.C * (Z.lg W + 1) * ((wt (T i) + 1) * (wt (T i) + 1)) + (Z.lg W + 1) * ((wt (T i) + 1) * (wt (T i) + 1)) := add_le_add (Z.step _ _ (nt i) hW hin) x
      _ = (Z.lg W + 1) * ((Z.C + 1) * ((wt (T i) + 1) * (wt (T i) + 1))) := by ring
      _ ≤ (Z.lg W + 1) * (E2 Z.C * (E2 (4 * (k + i) + 1) * E2 (4 * (k + i) + 1))) := mul_le _ _ _ _ le_rfl (mul_le _ _ _ _ c (mul_le _ _ _ _ b b))
      _ = _ := by rw [E2, E2, E2, ← pw_add, ← pw_add]; congr 2; ring
  have lgb : ∀ i : 𝔐.N, i < n → Z.lg (H i) + 1 ≤ E2 ((2 * Z.C + 8 * k + 8) * ((i + 1) * (i + 1))) := by
    refine strong1 (R := fun i => i < n → Z.lg (H i) + 1 ≤ E2 ((2 * Z.C + 8 * k + 8) * ((i + 1) * (i + 1)))) (by rdd [Z.fn_lg.app1, hH.app1, fn_pw.app2]) fun i ih hi => ?_
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · rw [H0]
      refine (stp 0 _ hi (.inl rfl) (S.in_W0 _ (nt _))).trans ((mul_le _ _ _ _ ((add_le_add_left Z.start 1).trans (lt_pw le_rfl Z.C)) le_rfl).trans ?_)
      rw [← pw_add]; exact e2_le (le_wit 6 (by ring))
    · rw [HS]
      have i' := (lt_succ_self i).trans hi
      refine (stp _ _ hi (.inr (key i 0 i').1) ((key i (i + 1) i').2 (lt_succ_self i) hi)).trans ((mul_le _ _ _ _ (ih i (lt_succ_self i) i') le_rfl).trans ?_)
      rw [E2, E2, ← pw_add]; exact e2_le (le_wit (4 * Z.C * i + 5 * Z.C + 16 * k * i + 16 * k + 8 * i + 14) (by ring))
  refine hn (fun i => S.val (H i)) (by rdd [S.fn_val.app1, hH.app1]) (fun i hi => ⟨S.val_mg _ (key i 0 hi).1, ?_⟩) fun i hi => ?_
  · refine (Z.size _ (key i 0 hi).1).trans ?_
    unfold ww; rw [pw_mul]; exact e2_le (le_self_add.trans (lgb i hi))
  · have i' := (lt_succ_self i).trans hi
    rw [HS]
    exact (S.down _ _ (nt _) (nc _) (key i 0 i').1 ((key i (i + 1) i').2 (lt_succ_self i) hi)).2
/-- **If each model of RCA₀ has such a system, then RCA₀ derives `flmArSent ⟺ smgSent`**: the finite form of covering for recognized tapes is the finite form for descents in M_Γ. -/
theorem smg_flm_of_sys (S : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], ∃ S : Gup.UpSys 𝔐, Nonempty (SzSys S)) : Prv RCA (flmArSent ⟺ smgSent) :=
  (Fnl.aFlm.df.iff aSmg.df).prv fun 𝔐 _ => ⟨smg_of_flm, fun h => by obtain ⟨T, ⟨Z⟩⟩ := S 𝔐; exact flm_of_sys T Z h⟩
end LogicUnity.CrossRepo.WeakBase.FinTap
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.smg_flm_of_sys
