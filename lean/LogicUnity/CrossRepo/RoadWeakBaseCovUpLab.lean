import LogicUnity.CrossRepo.RoadWeakBaseCovUpBoxTerm
import LogicUnity.CrossRepo.RoadWeakBaseCovUpGood

/-!
# WEAK BASE, the well-order for the covering, upper side: the labels as the trees of the ranking

In every model of RCA₀. A label of a term (`NxE.Clo.Lb`, a tree over Σ) and a label of the ranking (`Cup.Kp`, a binary tree) are two codes of the same tree.
* `kt b`: the binary tree of the label b; `rd_kt`: the depth is the same; `mem_kt`: it is in the set E.
* **`emb_of_lt`**: if kt b ≤ kt a in the order of the ranking, then b is embedded in a.
* **`theLS`**: the sets of labels of the ranking are as `LS` asks, from the one law `QK`: the quotient T/t loses no x with not t ≤ x.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c x y t T P Q : 𝔐.N}
open RCA0 Ktc Kcn Ksw
open NxE.Clo (Kl fn_Kl lP fn_lP L0 lab_rec L0_lab lt_Kl lP_Kl t2_Kl fp lb_cases sig_lb lb_L0 lb_Kl)

set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem kt_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ (∀ P b, F (Kl P b) = Kp (F P) (F b)) ∧ ∀ t, t ≠ Kl (lP t) (t2 t) → F t = 0 :=
  lab_rec (H := fun p b => Kp p b) fn_Kp 0
/-- **The binary tree of a label.** -/
noncomputable def kt (b : 𝔐.N) : 𝔐.N := kt_ex.choose b
theorem fn_kt : Fn fun v : Fin 1 → 𝔐.N => kt (v 0) := kt_ex.choose_spec.1
@[simp] theorem kt_Kl (P b : 𝔐.N) : kt (Kl P b) = Kp (kt P) (kt b) := kt_ex.choose_spec.2.1 P b
@[simp] theorem kt_L0 : kt (L0 : 𝔐.N) = 0 := kt_ex.choose_spec.2.2 _ L0_lab
theorem rd_kt (h : NxE.Clo.Lb b) : rd (kt b) = dp b := by
  refine strong1 (R := fun b => NxE.Clo.Lb b → rd (kt b) = dp b) (by rdd [sig_lb.ap1, fn_rd.app1, fn_kt.app1, fn_dp.app1]) (fun b ih h => ?_) b h
  rcases lb_cases h with rfl | ⟨P, b, rfl, -, h⟩
  · rw [kt_L0, rd_zero, dp_L0]
  · rw [kt_Kl, rd_K, dp_Kl, ih _ (lt_Kl _ _).2 h]
theorem mem_kt (h : NxE.Clo.Lb b) : Mem (kt b) 0 := by
  refine strong1 (R := fun b => NxE.Clo.Lb b → Mem (kt b) 0) (by rdd [sig_lb.ap1, sig_mem.ap2, fn_kt.app1]) (fun b ih h => ?_) b h
  rcases lb_cases h with rfl | ⟨P, b, rfl, k, h⟩
  · rw [kt_L0]; exact lab_zero
  · rw [kt_Kl, lab_K]; exact ⟨ih _ (lt_Kl _ _).1 k, ih _ (lt_Kl _ _).2 h⟩
theorem L0_emb (h : NxE.Clo.Lb b) : Emb L0 b := by
  refine strong1 (R := fun b => NxE.Clo.Lb b → Emb L0 b) (by unfold L0; tdd [sig_lb.ap1, sig_emb.ap2]) (fun b ih h => ?_) b h
  rcases lb_cases h with rfl | ⟨P, b, rfl, k, h⟩
  · exact emb_atom.mpr rfl
  · exact Kl_part (ih _ (lt_Kl _ _).1 k) _
/-- **The order of the ranking is contained in the embedding.** -/
theorem emb_of (a b : 𝔐.N) (h : NxE.Clo.Lb a) (k : NxE.Clo.Lb b) : (Lt (kt b) (kt a) → Emb b a) ∧ (b ≠ L0 → In (kt b) (kt a) → Emb (t1 b) a) := by
  refine strong2 (R := fun a b => NxE.Clo.Lb a → NxE.Clo.Lb b → (Lt (kt b) (kt a) → Emb b a) ∧ (b ≠ L0 → In (kt b) (kt a) → Emb (t1 b) a))
    (by unfold L0; tdd [sig_lb.ap1, sig_emb.ap2, sig_lt.ap2, sig_in.ap2, fn_kt.app1]) (fun a ih b h k => ?_) a b h k
  rcases lb_cases k with rfl | ⟨P, b, rfl, k1, k2⟩
  · exact ⟨fun _ => L0_emb h, fun h => absurd rfl h⟩
  rcases lb_cases h with rfl | ⟨P', b', rfl, h1, h2⟩
  · rw [kt_L0, kt_Kl]; exact ⟨fun h => absurd h (not_lt_nil _ _), fun _ h => absurd h (not_in_nil _)⟩
  obtain ⟨l1, l2⟩ := lt_Kl P' b'
  have n : Kl P b ≠ L0 := NxE.Clo.Kl_ne
  have e : t1 (Kl P b) = fp P b := by rw [Kl, t1_node]
  have A := ih _ l1 _ h1 k; have B := ih _ l2 _ h2 k
  have C := (ih _ l2 b h2 k2).1; have D := (ih _ l1 P h1 k1).1
  rw [e] at A B ⊢
  have E (r : rd (kt b) ≤ rd (kt b')) (p : Lt (kt P) (kt P')) : Emb (fp P b) (fp P' b') := emb_fp k2 h2 (by rwa [rd_kt k2, rd_kt h2] at r) (D p)
  rw [kt_Kl P' b']
  constructor
  · intro m
    rw [kt_Kl, lt_iff, ← kt_Kl] at m
    rcases m with m | m | ⟨m, ⟨r, p⟩ | q⟩
    · exact Kl_part (A.1 m) _
    · exact emb_in (.inr (.inl (B.1 m)))
    · exact emb_Kl' (C m) (E r p)
    · exact emb_Kl' (C m) (fp_part (A.2 n q) _)
  · intro _ m
    rw [kt_Kl, in_iff, ← kt_Kl] at m
    rcases m with ⟨r, p⟩ | m | m
    · exact emb_in (.inl (E r p))
    · exact Kl_part (A.2 n m) _
    · exact emb_in (.inr (.inl (B.2 n m)))
theorem emb_of_lt (h : NxE.Clo.Lb a) (k : NxE.Clo.Lb b) (l : Lt (kt b) (kt a)) : Emb b a := (emb_of a b h k).1 l

/-- The law of the quotient: T/t loses no x with not t ≤ x. -/
def QK (𝔐 : Model.{0}) [RCA0 𝔐] : Prop := ∀ x t T : 𝔐.N, Gd 0 T → Mem x 0 → Mem t 0 → Mem t T → Mem x T → ¬ Lt t x → Mem x (quo t T)
/-- **The sets of labels of the ranking.** -/
noncomputable def theLS (K : QK 𝔐) : LS 𝔐 where
  mem b L := Mem (kt b) L
  quo b L := quo (kt b) L
  ok L := Gd 0 L ∧ TN L ∧ (L = 0 ∨ cE (v L) Cml.ell = .lt)
  sig_mem := by rdd [sig_mem.ap2, fn_kt.app1]
  fn_quo := fn_quo.app2 (fn_kt.app1 (.var 0)) (.var 1)
  sig_ok := by
    have a : Sig0 𝔐 fun w : Fin 1 → 𝔐.N => TN (w 0) := by unfold TN Kd; simp only [ne_eq]; tdd
    have b : Sig0 𝔐 fun w : Fin 1 → 𝔐.N => cE (v (w 0)) Cml.ell = .lt := (ofn_cE.app2 fn_v (.const _)).sig .lt
    exact ((sig_gd 0).ap1 (.var 0)).and (a.and (Sig0.or (by tdd) b))
  ok_zero := ⟨gd_E, .inl rfl, .inl rfl⟩
  mem_zero _ h := mem_kt h
  ok_quo b L h o m := ⟨gd_quo o.1 m, tn_quo m, .inr (quo_ell m (by rcases o.2.2 with rfl | h; exacts [by rw [v_E, cE_refl]; simp, by rw [h]; simp]))⟩
  quo_mem b a L hb ha o m n e := K _ _ _ o.1 (mem_kt ha) (mem_kt hb) m n fun l => e (emb_of_lt ha hb l)
  val_lt b L _ _ m := quo_lt m
  v_low L o := v_low o.2.1
  val_ell L o n := o.2.2.resolve_left n

end LogicUnity.CrossRepo.WeakBase.Cup.Box
