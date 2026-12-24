import LogicUnity.CrossRepo.RoadWeakBaseWoBackVal
import LogicUnity.CrossRepo.RoadWeakBaseKcnSen

/-!
# WEAK BASE, from the canonical codes back to Kruskal's theorem, part 4: the derivation in RCA₀

* `cdV W`: the canonical code of the value of a name; the order is kept (`cdV_lt`).
* **`nd_good_tgf`**: in every model of RCA₀, if no sequence of canonical codes descends, then each sequence of terms over c, g, f has i < j with t_i embedded in t_j.
* **`nd_gf_prv`: RCA₀ derives `ndSent ⟹ gfSent`**, and `nd_cf_prv` the same for the terms over c and f.

Nothing is stated about the converse, about other symbols, or about covering of codes.
-/

namespace LogicUnity.CrossRepo.WeakBase.Wob
open RCA0 Ktc Kcn

set_option autoImplicit false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {t : 𝔐.N}

theorem fn_val {F : Set 𝔐.N} (f : IsFun F) : Fn fun v : Fin 1 → 𝔐.N => f.val (v 0) :=
  ⟨(Fn.memF f.mem (.pair (.var 1) (.var 0))).of_iff fun _ => ⟨fun h => h ▸ f.pair_val _, fun h => (f.val_eq.mpr h).symm⟩⟩

/-- **The canonical code of the value of a name.** -/
noncomputable def cdV (W : 𝔐.N) : 𝔐.N := prt (rea 0 (V W))
theorem fn_cdV : Fn fun v : Fin 1 → 𝔐.N => cdV (v 0) := by unfold cdV; rdd [fn_prt.app1, fn_rea.app2, fn_V.app1]
theorem leg_V (W : 𝔐.N) : Leg (rea 0 (V W)) := (Urd.leg_rea_real _ _).1 (hp_V W).2
theorem cod_cdV (W : 𝔐.N) : Cod (cdV W) := Urd.cod_print (leg_V W)
theorem cdV_lt (W W' : 𝔐.N) : cLt (cdV W) (cdV W') ↔ cE (V W) (V W') = .lt := by
  rw [cdV, cdV, Urd.cLt_print (leg_V W) (leg_V W'), sLt, rea_eq (hp_V W).2, rea_eq (hp_V W').2]

/-- **If no sequence of canonical codes descends, then Kruskal's theorem holds for the terms over c, g, f**, in every model of RCA₀. -/
theorem nd_good_tgf (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n)) : GoodPairs {t : 𝔐.N | Tgf t} Emb := by
  intro G g dom
  change ∀ n, Tgf (g.val n) at dom
  by_contra bad
  have bad' {i j : 𝔐.N} (l : i < j) : ¬ Emb (g.val i) (g.val j) := fun h => bad ⟨i, j, l, h⟩
  -- the names W₁, W₂, …
  obtain ⟨H, h, h0, hs⟩ := rec_ex (𝔐 := 𝔐) (R := fun n y y' => y' = qq (g.val (n + 1)) y)
    (Fn.eqF (.var 2) (fn_qq.app2 ((fn_val g).app1 (.add (.var 0) (.const 1))) (.var 1))) (P := fun _ => (0 : 𝔐.N) = 0) (Fn.eqF (.const _) (.const _)) (a := qq (g.val 0) top) rfl fun n y _ => ⟨_, rfl, rfl⟩
  have hs (n : 𝔐.N) : h.val (n + 1) = qq (g.val (n + 1)) (h.val n) := (hs n).2
  have gc (n : 𝔐.N) : g.val n ≠ cc := fun e => bad' (lt_succ_self n) (by rw [e]; exact c_emb sig_gf sig_all (dom _))
  -- the later terms stay in the sets
  have key : ∀ n m : 𝔐.N, Nm (h.val n) ∧ (n < m → Q (g.val m) (h.val n) ≠ 0) := by
    refine strong2 (R := fun n m => Nm (h.val n) ∧ (n < m → Q (g.val m) (h.val n) ≠ 0))
      (.and (sig_nm.ap1 ((fn_val h).app1 (.var 0))) (.imp (Fn.ltF (.var 0) (.var 1)) (Fn.eqF (fn_Q.app2 ((fn_val g).app1 (.var 1)) ((fn_val h).app1 (.var 0))) (.const _)).not)) fun n ih m => ?_
    rcases zero_or_succ n with rfl | ⟨k, rfl⟩
    · rw [h0]; exact ⟨nm_top (dom _) (gc _), fun l => (quo_mem (dom _) (dom _) (mem_top (dom _)) (mem_top (dom _)) (bad' l)).2⟩
    · have i := ih k (lt_succ_self k)
      have q := (i (k + 1)).2 (lt_succ_self k)
      rw [hs]
      exact ⟨(V_quo (dom _) (gc _) q (i 0).1).2, fun l => (quo_mem (dom _) (dom _) q ((i m).2 ((lt_succ_self k).trans l)) (bad' l)).2⟩
  -- their values descend
  obtain ⟨K, k, e⟩ := Uni.comp_fun h fn_cdV
  refine w ⟨K, k, fun n => by rw [e]; exact cod_cdV _, fun n => ?_⟩
  rw [e, e, cdV_lt, hs]
  exact (V_quo (dom _) (gc _) ((key n (n + 1)).2 (lt_succ_self n)) (key n 0).1).1
end

end LogicUnity.CrossRepo.WeakBase.Wob

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn

/-- **RCA₀ derives: if no sequence of canonical codes descends, then Kruskal's theorem holds for the terms over one constant, one symbol with one place and one with three places.** -/
theorem nd_gf_prv : Prv RCA (ndSent ⟹ gfSent) := prv_imp dNd dGgf fun _ _ => Wob.nd_good_tgf
/-- The same for the terms over one constant and one symbol with three places. -/
theorem nd_cf_prv : Prv RCA (ndSent ⟹ cfSent) := prv_imp dNd dGcf fun _ _ w => good_sub (Wob.nd_good_tgf w) fun _ => cf_gf

end LogicUnity.CrossRepo.WeakBase.Uni
