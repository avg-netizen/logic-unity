import LogicUnity.CrossRepo.RoadWeakBaseCovUpTmEnd
import LogicUnity.CrossRepo.RoadWeakBaseCovUpLab
import LogicUnity.CrossRepo.RoadWeakBaseCovUpBoxOk
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEnd
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndNm

/-!
# WEAK BASE, the well-order for the covering, upper side: the system of names, but for Lemma 6

In every model of RCA₀.
* `ok_he`: the sets of labels in a good name are in `S.ok`.
* **`upSys`**: a system of names as `UpSys` asks, from four facts: `QK` (the quotient of a set of labels loses no label that is not above), and, for the good names `Nm`, that the values are in M_ℓ (`hml`), the first step (`first`) and Lemma 6 (`down`).

**The four facts are hypotheses here.**
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] {W : 𝔐.N}
open RCA0 Ktc Kcn Ksw
open NxE.Clo.Cut (Cp tmU fn_tmU cp_tmU cov_tmU)

set_option autoImplicit false

theorem ok_he (S : LS 𝔐) (h : He S W) : Ok S W := by
  refine strong1 (R := fun W => He S W → Ok S W) (by rdd [(sig_he S).ap1, (sig_Ok S).ap1]) (fun W ih h => ?_) W h
  by_cases W0 : W = 0
  · rw [W0]; exact ok_nil S
  obtain ⟨⟨p1, p2, p3, p4⟩, k⟩ := (he_ne S W0).mp h
  have l {a : 𝔐.N} (h : a ≤ hd W) : pd a < W := ((pd_le a).trans h).trans_lt (hd_lt W0)
  have P {a : 𝔐.N} (h : a ≤ hd W) (p : Pn S a) : a = 0 ∨ Ok S (pd a) := by
    by_cases a0 : a = 0
    · exact .inl a0
    · exact .inr (ih _ (l h) (p a0).1)
  refine (ok_def S).mpr (.inr ⟨ih _ (tl_lt W0) k, P (Wob.t1_le _) p1, ?_⟩)
  by_cases j : lb (hd W) = 1
  · exact .inl ⟨j, p4 j⟩
  · exact .inr ⟨j, P (Wob.t2_le _) (p2 j), P (Wob.t3_le _) (p3 j)⟩
/-- **The system of names**, from the four facts that are left. -/
noncomputable def upSys (K : QK 𝔐) (hml : ∀ W, Nm (theLS K) W → Cml.Ml (V W)) (first : ∀ t, Cp t → t ≠ cc → Nm (theLS K) (qq (theLS K) t top))
    (down : ∀ t W, Cp t → t ≠ cc → Nm (theLS K) W → Q (theLS K) t W ≠ 0 → Nm (theLS K) (qq (theLS K) t W) ∧ cE (V (qq (theLS K) t W)) (V W) = .lt) : Cue.UpSys 𝔐 where
  T := Cp
  le := Emb
  tm := tmU
  fn_tm := fn_tmU
  tm_T U _ := cp_tmU U
  tm_cov _ _ h k e := cov_tmU h k e
  c := cc
  c_le _ h := cc_emb h
  Nm := Nm (theLS K)
  sig_nm := sig_nm _
  In t W := Q (theLS K) t W ≠ 0
  sig_in := by have := fn_Q (theLS K); simp only [ne_eq]; rdd [this.app2]
  quo := qq (theLS K)
  fn_quo := fn_qq _
  val := V
  fn_val := fn_V
  val_ml := hml
  W0 := top
  in_W0 _ h := mem_top _ (.inr h)
  mem_quo _ _ W o hs ht m n e := keep5 _ (cq_cs (.inr ht)) (.inr hs) (o.elim (fun h => h ▸ ok_top _) fun h => ok_he _ h.1) n m e
  first := first
  down := down

end LogicUnity.CrossRepo.WeakBase.Cup.Box
