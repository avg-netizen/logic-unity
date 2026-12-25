import LogicUnity.CrossRepo.RoadWeakBaseFuUpVal

/-!
# WEAK BASE, the upper side for all terms over c, g, h, k, f, part 3: the sentences, and the derivation in RCA₀

`fuSent`: Kruskal's theorem for all terms over c, g (one place), h, k (two places), f (three places): each sequence of them has t_i embedded in t_j for some i < j. `ftSent`: no sequence in the system F (`Fto.Ft`) descends.
* **`Uni.ft_fu`: RCA₀ derives `ftSent ⟹ fuSent`.** **`Uni.fu_iff_ft`: RCA₀ derives `fuSent ⟺ ftSent`**, with `Uni.fu_ft_prv`.
* `Uni.fu_model`: the same in every model of RCA₀. `fu_of_ft`: the direction from F to the terms.

Nothing is stated about order types, or about the systems M_Γ and K.
-/

namespace LogicUnity.CrossRepo.WeakBase.Wob.Ff
variable {𝔐 : Model.{0}} [RCA0 𝔐]
open RCA0 Ktc Kcn Ksw
open Fto (Ft)

set_option autoImplicit false

/-- **From F to terms**: if no sequence in F descends, then each sequence of terms over c, g, h, k, f has a good pair for the usual embedding. -/
theorem fu_of_ft (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Ft (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt) : GoodPairs {t : 𝔐.N | Fu t} Emb := by
  intro G g dom
  change ∀ n, Fu (g.val n) at dom
  by_contra bad
  have bad' {i j : 𝔐.N} (l : i < j) : ¬ Emb (g.val i) (g.val j) := fun h => bad ⟨i, j, l, h⟩
  -- the names W₁, W₂, …
  obtain ⟨H, h, h0, hs⟩ := rec_ex (𝔐 := 𝔐) (R := fun n y y' => y' = qq (g.val (n + 1)) y)
    (Fn.eqF (.var 2) (fn_qq.app2 ((fn_val g).app1 (.add (.var 0) (.const 1))) (.var 1))) (P := fun _ => (0 : 𝔐.N) = 0) (Fn.eqF (.const _) (.const _)) (a := qq (g.val 0) top5) rfl fun n y _ => ⟨_, rfl, rfl⟩
  have hs (n : 𝔐.N) : h.val (n + 1) = qq (g.val (n + 1)) (h.val n) := (hs n).2
  have gc (n : 𝔐.N) : g.val n ≠ cc := fun e => bad' (lt_succ_self n) (by rw [e]; exact c_emb sig_all sig_all (dom _))
  -- the later terms stay in the sets
  have key : ∀ n m : 𝔐.N, Nm (h.val n) ∧ (n < m → Q (g.val m) (h.val n) ≠ 0) := by
    refine strong2 (R := fun n m => Nm (h.val n) ∧ (n < m → Q (g.val m) (h.val n) ≠ 0))
      (.and (sig_nm.ap1 ((fn_val h).app1 (.var 0))) (.imp (Fn.ltF (.var 0) (.var 1)) (Fn.eqF (fn_Q.app2 ((fn_val g).app1 (.var 1)) ((fn_val h).app1 (.var 0))) (.const _)).not)) fun n ih m => ?_
    rcases zero_or_succ n with rfl | ⟨k, rfl⟩
    · rw [h0]; exact ⟨nm_top5 (dom _) (gc _), fun l => (quo_mem5 (dom _) (dom _) (mem_top5 (dom _)) (mem_top5 (dom _)) (bad' l)).2⟩
    · have i := ih k (lt_succ_self k)
      have q := (i (k + 1)).2 (lt_succ_self k)
      rw [hs]
      exact ⟨(V_quo5 (dom _) (gc _) q (i 0).1).2, fun l => (quo_mem5 (dom _) (dom _) q ((i m).2 ((lt_succ_self k).trans l)) (bad' l)).2⟩
  -- their values descend
  obtain ⟨K, k, e⟩ := Uni.comp_fun h fn_V
  refine w ⟨K, k, fun n => by rw [e]; exact (ft_V _).2, fun n => ?_⟩
  rw [e, e, hs]
  exact (V_quo5 (dom _) (gc _) ((key n (n + 1)).2 (lt_succ_self n)) (key n 0).1).1

end LogicUnity.CrossRepo.WeakBase.Wob.Ff

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc

/-- **In every model of RCA₀**: Kruskal's theorem for all terms over c, g, h, k, f holds iff no sequence in F descends. -/
theorem fu_model (𝔐 : Model.{0}) [RCA0 𝔐] : GoodPairs {t : 𝔐.N | Fu t} Emb ↔
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Fto.Ft (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := ⟨Fto.ft_of_fu, Wob.Ff.fu_of_ft⟩
/-- **RCA₀ derives: if no sequence in F descends, then Kruskal's theorem holds for all terms over c, g, h, k, f.** -/
theorem ft_fu : Prv RCA (ftSent ⟹ fuSent) := prv_imp dFtN dGfu fun 𝔐 _ => (fu_model 𝔐).2
/-- **RCA₀ derives `fuSent ⟺ ftSent`.** -/
theorem fu_iff_ft : Prv RCA (fuSent ⟺ ftSent) := (dGfu.iff dFtN).prv fun 𝔐 _ => fu_model 𝔐

end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.ft_fu
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.fu_iff_ft
