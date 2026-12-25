-- DRAFT, NOT CHECKED (2026-12-24, 21:22): no Lean run after the last changes. See ../NOTE.md, section 4.
import LogicUnity.CrossRepo.RoadWeakBaseCovUpTmEnd
import LogicUnity.CrossRepo.RoadWeakBaseCovUpLab
import LogicUnity.CrossRepo.RoadWeakBaseCovUpBoxOk
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEnd
import LogicUnity.CrossRepo.RoadWeakBaseCovUpBoxMl
import LogicUnity.CrossRepo.RoadWeakBaseCovUpBoxTop
import LogicUnity.CrossRepo.RoadWeakBaseCovUpKeep

/-!
# WEAK BASE, the well-order for the covering, upper side: the system of names, but for Lemma 6

In every model of RCA₀.
* `ok_he`: the sets of labels in a good name are in `S.ok`.
* `qK`: the law `QK` of the quotient of a set of labels, from `quo_keep`. `LL`: the sets of labels of the ranking, as `LS` asks.
* **`upSys`**: a system of names as `UpSys` asks, from one fact, `Dw`: Lemma 6 for the good names.
* `Uni.ml_covc_of_down`: so RCA₀ derives mlSent ⟹ covcSent, if `Dw` holds in every model of RCA₀.

**`Dw` is a hypothesis here.**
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
/-- The quotient T/t of a set of labels loses no x with not t ≤ x. -/
theorem qK : QK 𝔐 := fun _ _ _ g _ _ mt mx n => quo_keep g mt mx n
/-- The sets of labels of the ranking. -/
noncomputable def LL (𝔐 : Model.{0}) [RCA0 𝔐] : LS 𝔐 := theLS qK
/-- **Lemma 6 for the good names.** -/
def Dw (𝔐 : Model.{0}) [RCA0 𝔐] : Prop := ∀ t W : 𝔐.N, Cp t → t ≠ cc → Nm (LL 𝔐) W → Q (LL 𝔐) t W ≠ 0 → Nm (LL 𝔐) (qq (LL 𝔐) t W) ∧ cE (V (qq (LL 𝔐) t W)) (V W) = .lt
/-- **The system of names**, from Lemma 6. -/
noncomputable def upSys (down : Dw 𝔐) : Cue.UpSys 𝔐 where
  T := Cp
  le := Emb
  tm := tmU
  fn_tm := fn_tmU
  tm_T U _ := cp_tmU U
  tm_cov _ _ h k e := cov_tmU h k e
  c := cc
  c_le _ h := cc_emb h
  Nm := Nm (LL 𝔐)
  sig_nm := sig_nm _
  In t W := Q (LL 𝔐) t W ≠ 0
  sig_in := by have := fn_Q (LL 𝔐); simp only [ne_eq]; rdd [this.app2]
  quo := qq (LL 𝔐)
  fn_quo := fn_qq _
  val := V
  fn_val := fn_V
  val_ml _ h := ml_V _ h
  W0 := top
  in_W0 _ h := mem_top _ (.inr h)
  mem_quo _ _ W o hs ht m n e := keep5 _ (cq_cs (.inr ht)) (.inr hs) (o.elim (fun h => h ▸ ok_top _) fun h => ok_he _ h.1) n m e
  first _ h _ := nm_first _ (cq_cs (.inr h))
  down := down

end LogicUnity.CrossRepo.WeakBase.Cup.Box

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn
set_option autoImplicit false
/-- **If Lemma 6 holds in every model of RCA₀, then RCA₀ derives mlSent ⟹ covcSent.** -/
theorem ml_covc_of_down (h : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Cup.Box.Dw 𝔐) : Prv RCA (mlSent ⟹ covcSent) := ml_covc_of_sys fun 𝔐 _ => ⟨Cup.Box.upSys (h 𝔐)⟩
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.ml_covc_of_down
