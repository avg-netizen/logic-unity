import LogicUnity.CrossRepo.RoadWeakBaseKtUpVal

/-!
# WEAK BASE, the upper side for Kruskal's theorem over Σ, part 3: the sentences, and the derivation in RCA₀

`ktSent`: Kruskal's theorem for the trees over Σ: each sequence of them has t_i embedded in t_j for some i < j. `kpSent`: no sequence in the system K⁺ (`Ktp.Kp`: K with the three members w₀, w₁, w₂ of stage 4) descends.
* **`Uni.kp_kt_prv`: RCA₀ derives `kpSent ⟹ ktSent`.** **`Uni.kt_iff_kp`: RCA₀ derives `ktSent ⟺ kpSent`**, with `Uni.kt_kp_prv`.
* `Uni.kt_model`: the same in every model of RCA₀. `kt_of_kp`: the direction from K⁺ to the trees.

Nothing is stated about order types, or about the short system K (`kkSent`).
-/

namespace LogicUnity.CrossRepo.WeakBase.Wob.Ktu
variable {𝔐 : Model.{0}} [RCA0 𝔐]
open RCA0 Ktc Kcn Ksw
open Ktp (Kp)

set_option autoImplicit false

/-- **From K⁺ to trees**: if no sequence in K⁺ descends, then each sequence of trees over Σ has a good pair for the embedding. -/
theorem kt_of_kp (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Kp (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt) : KT 𝔐 sig4 sig4 := by
  intro G g dom
  change ∀ n, Tr sig4 sig4 (g.val n) at dom
  by_contra bad
  have bad' {i j : 𝔐.N} (l : i < j) : ¬ Emb (g.val i) (g.val j) := fun h => bad ⟨i, j, l, h⟩
  -- the names W₁, W₂, …
  obtain ⟨H, h, h0, hs⟩ := rec_ex (𝔐 := 𝔐) (R := fun n y y' => y' = qq (g.val (n + 1)) y)
    (Fn.eqF (.var 2) (fn_qq.app2 ((fn_val g).app1 (.add (.var 0) (.const 1))) (.var 1))) (P := fun _ => (0 : 𝔐.N) = 0) (Fn.eqF (.const _) (.const _)) (a := qq (g.val 0) topT) rfl fun n y _ => ⟨_, rfl, rfl⟩
  have hs (n : 𝔐.N) : h.val (n + 1) = qq (g.val (n + 1)) (h.val n) := (hs n).2
  -- the later terms stay in the sets
  have key : ∀ n m : 𝔐.N, Nm (h.val n) ∧ (n < m → Q (g.val m) (h.val n) ≠ 0) := by
    refine strong2 (R := fun n m => Nm (h.val n) ∧ (n < m → Q (g.val m) (h.val n) ≠ 0))
      (.and (sig_nm.ap1 ((fn_val h).app1 (.var 0))) (.imp (Fn.ltF (.var 0) (.var 1)) (Fn.eqF (fn_Q.app2 ((fn_val g).app1 (.var 1)) ((fn_val h).app1 (.var 0))) (.const _)).not)) fun n ih m => ?_
    rcases zero_or_succ n with rfl | ⟨k, rfl⟩
    · rw [h0]; exact ⟨nm_topT (dom _), fun l => (quo_memT (dom _) (dom _) (mem_topT (dom _)) (mem_topT (dom _)) (bad' l))⟩
    · have i := ih k (lt_succ_self k)
      have q := (i (k + 1)).2 (lt_succ_self k)
      rw [hs]
      exact ⟨(V_quoT (dom _) q (i 0).1).2, fun l => quo_memT (dom _) (dom _) q ((i m).2 ((lt_succ_self k).trans l)) (bad' l)⟩
  -- their values descend
  obtain ⟨K, k, e⟩ := Uni.comp_fun h fn_V
  refine w ⟨K, k, fun n => by rw [e]; exact (kp_V _).2, fun n => ?_⟩
  rw [e, e, hs]
  exact (V_quoT (dom _) ((key n (n + 1)).2 (lt_succ_self n)) (key n 0).1).1

end LogicUnity.CrossRepo.WeakBase.Wob.Ktu

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc

/-- **In every model of RCA₀**: Kruskal's theorem for the trees over Σ holds iff no sequence in K⁺ descends. -/
theorem kt_model (𝔐 : Model.{0}) [RCA0 𝔐] : KT 𝔐 sig4 sig4 ↔
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Ktp.Kp (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := ⟨Ktp.kp_of_kt, Wob.Ktu.kt_of_kp⟩
/-- **RCA₀ derives: if no sequence in K⁺ descends, then Kruskal's theorem holds for the trees over Σ.** -/
theorem kp_kt_prv : Prv RCA (kpSent ⟹ ktSent) := prv_imp dKpN dKt fun 𝔐 _ => (kt_model 𝔐).2
/-- **RCA₀ derives `ktSent ⟺ kpSent`.** -/
theorem kt_iff_kp : Prv RCA (ktSent ⟺ kpSent) := (dKt.iff dKpN).prv fun 𝔐 _ => kt_model 𝔐

end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.kp_kt_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.kt_iff_kp
