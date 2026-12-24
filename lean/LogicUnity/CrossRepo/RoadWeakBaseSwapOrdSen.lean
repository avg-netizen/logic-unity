import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdVal
import LogicUnity.CrossRepo.RoadWeakBaseKswSen
import LogicUnity.CrossRepo.RoadWeakBaseWoBackSen
import LogicUnity.CrossRepo.RoadWeakBaseWoKruskalSen

/-!
# WEAK BASE, the well-order that belongs to Kruskal's theorem for c, g, h, f, part 4: the sentences, and derivations in RCA₀

Terms over one constant c, g (one place), h (two places), f (three places). `foSent`: each sequence of them has t_i embedded in t_j for some i < j. `swSent`: the same, where the embedding may exchange the two places of h. **`moSent`**: no sequence in the system M (`Mo`) descends; M consists of the expressions of the canonical codes with stages 0, 1, 2 without the condition that stages do not go down (`RoadWeakBaseSwapOrdNot`), and the order is their comparator.
* **`fo_mo_iff_prv`, `sw_mo_iff_prv`, `fo_sw_iff_prv`: RCA₀ derives `foSent ⟺ moSent`, `swSent ⟺ moSent`, `foSent ⟺ swSent`.** So the exchange in h changes nothing.
* `mo_model`: the three statements in every model of RCA₀. `mo_nd_prv`: `moSent ⟹ ndSent`. `moSent_nat`: true in ℕ.

Nothing is stated about `covcSent` and `ntSent`, about order types, or about implications that cannot be derived.
-/

namespace LogicUnity.CrossRepo.WeakBase.Wob.Fo
open RCA0 Ktc Kcn Ksw Swo
open Uni (Fou fo_iff sig_noK)

set_option autoImplicit false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]

/-- **From terms to M**: if each sequence of terms over c, g, h, f has a good pair for the embedding with exchange, then no sequence in M descends. -/
theorem mo_of_sw (w : GoodPairs {t : 𝔐.N | Fou t} Exm) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Mo (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := by
  rintro ⟨F, f, dom, d⟩
  obtain ⟨G, h, e⟩ := Uni.comp_fun f fn_QM
  obtain ⟨i, j, l, k⟩ := w G h fun n => by rw [e]; exact fou_QM _
  rw [e, e] at k
  -- the sequence goes down from i to j
  have down (m : 𝔐.N) : cE (f.val (i + m + 1)) (f.val i) = .lt := by
    refine strong1 (R := fun m => cE (f.val (i + m + 1)) (f.val i) = .lt) ((ofn_cE.app2 ((fn_val f).app1 (.add (.add (.const _) (.var 0)) (.const 1))) (.const _)).sig .lt) (fun m ih => ?_) m
    rcases zero_or_succ m with rfl | ⟨m, rfl⟩
    · rw [RCA0.add_zero]; exact d i
    · have := ih m (lt_succ_self m)
      rw [← _root_.add_assoc]
      exact cE_lt_trans (d _) this
  obtain ⟨m, rfl⟩ : ∃ m, j = i + m + 1 := by
    obtain ⟨m, hm⟩ := (le_iff_exists_add).mp l.le
    rcases zero_or_succ m with rfl | ⟨m, rfl⟩
    · rw [hm, RCA0.add_zero] at l; exact absurd l (lt_irrefl _)
    · exact ⟨m, by rw [hm, _root_.add_assoc]⟩
  refine QM_refl (dom _) (dom _) k ?_
  rw [cE_swap, down m]; rfl

/-- **From M to terms**: if no sequence in M descends, then each sequence of terms over c, g, h, f has a good pair for the usual embedding. -/
theorem fo_of_mo (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Mo (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt) : GoodPairs {t : 𝔐.N | Fou t} Emb := by
  intro G g dom
  change ∀ n, Fou (g.val n) at dom
  by_contra bad
  have bad' {i j : 𝔐.N} (l : i < j) : ¬ Emb (g.val i) (g.val j) := fun h => bad ⟨i, j, l, h⟩
  -- the names W₁, W₂, …
  obtain ⟨H, h, h0, hs⟩ := rec_ex (𝔐 := 𝔐) (R := fun n y y' => y' = qq (g.val (n + 1)) y)
    (Fn.eqF (.var 2) (fn_qq.app2 ((fn_val g).app1 (.add (.var 0) (.const 1))) (.var 1))) (P := fun _ => (0 : 𝔐.N) = 0) (Fn.eqF (.const _) (.const _)) (a := qq (g.val 0) top4) rfl fun n y _ => ⟨_, rfl, rfl⟩
  have hs (n : 𝔐.N) : h.val (n + 1) = qq (g.val (n + 1)) (h.val n) := (hs n).2
  have gc (n : 𝔐.N) : g.val n ≠ cc := fun e => bad' (lt_succ_self n) (by rw [e]; exact c_emb sig_noK sig_all (dom _))
  -- the later terms stay in the sets
  have key : ∀ n m : 𝔐.N, Nm (h.val n) ∧ (n < m → Q (g.val m) (h.val n) ≠ 0) := by
    refine strong2 (R := fun n m => Nm (h.val n) ∧ (n < m → Q (g.val m) (h.val n) ≠ 0))
      (.and (sig_nm.ap1 ((fn_val h).app1 (.var 0))) (.imp (Fn.ltF (.var 0) (.var 1)) (Fn.eqF (fn_Q.app2 ((fn_val g).app1 (.var 1)) ((fn_val h).app1 (.var 0))) (.const _)).not)) fun n ih m => ?_
    rcases zero_or_succ n with rfl | ⟨k, rfl⟩
    · rw [h0]; exact ⟨nm_top4 (dom _) (gc _), fun l => (quo_mem4 (dom _) (dom _) (mem_top4 (dom _)) (mem_top4 (dom _)) (bad' l)).2⟩
    · have i := ih k (lt_succ_self k)
      have q := (i (k + 1)).2 (lt_succ_self k)
      rw [hs]
      exact ⟨(V_quo4 (dom _) (gc _) q (i 0).1).2, fun l => (quo_mem4 (dom _) (dom _) q ((i m).2 ((lt_succ_self k).trans l)) (bad' l)).2⟩
  -- their values descend
  obtain ⟨K, k, e⟩ := Uni.comp_fun h fn_V
  refine w ⟨K, k, fun n => by rw [e]; exact (mo_V _).2, fun n => ?_⟩
  rw [e, e, hs]
  exact (V_quo4 (dom _) (gc _) ((key n (n + 1)).2 (lt_succ_self n)) (key n 0).1).1

/-! ### M as one class with a mark for expressions and sums -/

/-- 0 for expressions, 1 for sums. -/
def Kx (k x : 𝔐.N) : Prop := (k = 0 ∧ Mo x) ∨ (k = 1 ∧ Ms x)
theorem sig_kx : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Kx (v 0) (v 1) := by unfold Kx; rdd [sig_mo.ap1, sig_ms.ap1]
/-- One step of the recursion. -/
def KStep (R : 𝔐.N → 𝔐.N → Prop) (k x : 𝔐.N) : Prop :=
  (k = 0 ∧ (x = 0 ∨ x = mv (hd x) (t1 x) (t2 x) (t3 x) ∧ (hd x = 0 ∨ (hd x = 1 ∧ t1 x = 0) ∨ (hd x = 1 + 1 ∧ t1 x = 0 ∧ t2 x = 0)) ∧ R 0 (t1 x) ∧ R 0 (t2 x) ∧ R 1 (t3 x))) ∨
  (k = 1 ∧ (x = 0 ∨ ¬ op x = 0 ∧ x = tm (op x) 0 (tl x) ∧ (tl x = 0 ∨ ¬ ST cE (tl x) x = .gt) ∧ R 0 (ato x) ∧ R 1 (tl x)))
theorem kx_iff {k x : 𝔐.N} : Kx k x ↔ KStep Kx k x := by
  have a (y : 𝔐.N) : Kx 0 y ↔ Mo y := by simp [Kx, one_ne.symm]
  have b (y : 𝔐.N) : Kx 1 y ↔ Ms y := by simp [Kx, one_ne]
  rw [KStep, a, a, a, b, b, show (hd x = 0 ∨ (hd x = 1 ∧ t1 x = 0) ∨ (hd x = 1 + 1 ∧ t1 x = 0 ∧ t2 x = 0)) = Swo.Shp x from rfl]
  exact or_congr (and_congr_right fun _ => mo_iff) (and_congr_right fun _ => ms_iff)
end
end LogicUnity.CrossRepo.WeakBase.Wob.Fo

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn Ksw Swo Wob.Fo

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

open Classical in
def dKx : Df (n := 2) (k := 0) fun 𝔐 _ v _ => Kx (v 0 : 𝔐.N) (v 1) :=
  .rec2 (fun 𝔐 _ R k x => KStep R k x) (by unfold KStep; dfr [DfF.mv, DfF.tm, DfF.op, DfF.ato, DfO.app2 dST]) (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => sig_kx) (fun _ _ _ _ => kx_iff) fun 𝔐 _ R R' k x h => by
    by_cases e : x = 0
    · simp [KStep, e]
    · rw [KStep, KStep, h _ _ (t1_lt e), h _ _ (t2_lt e), h _ _ (t3_lt e), h _ _ (ato_lt e), h _ _ (tl_lt e)]
def dMo : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Mo (v 0 : 𝔐.N) :=
  (Df.ap2 (P := fun 𝔐 _ k x => Kx k x) dKx .zero (.var 0)).cast fun 𝔐 _ v _ => by simp [Kx, one_ne.symm]
def dMoLt : Df (n := 2) (k := 0) fun 𝔐 _ v _ => cE (v 0 : 𝔐.N) (v 1) = .lt := by dfr [DfO.app2 dcE]
/-- No sequence in M descends. -/
def dMoN : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Mo (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt :=
  .noDesc (P := fun _ _ u => Mo u) (E := fun _ _ u v => cE u v = .lt) dMo dMoLt
/-- **No sequence in the system M descends**, as a sentence. -/
def moSent : Sentence := dMoN.φ
/-- **What `moSent` says in a model of RCA₀.** -/
theorem tru_moSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 moSent ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Mo (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := dMoN.tru_iff 𝔐

/-- **In every model of RCA₀** the three statements are equivalent: Kruskal's theorem for the terms over c, g, h, f; the same with exchange in h; no sequence in M descends. -/
theorem mo_model (𝔐 : Model.{0}) [RCA0 𝔐] : (GoodPairs {t : 𝔐.N | Fou t} Emb ↔ GoodPairs {t : 𝔐.N | Fou t} Exm) ∧
    (GoodPairs {t : 𝔐.N | Fou t} Exm ↔ ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Mo (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt) :=
  ⟨⟨fo_sw, fun w => fo_of_mo (mo_of_sw w)⟩, mo_of_sw, fun w => fo_sw (fo_of_mo w)⟩
/-- **RCA₀ derives: Kruskal's theorem for the terms over c, g, h, f holds iff no sequence in M descends.** -/
theorem fo_mo_iff_prv : Prv RCA (foSent ⟺ moSent) := (dGfo.iff dMoN).prv fun 𝔐 _ => (mo_model 𝔐).1.trans (mo_model 𝔐).2
/-- **RCA₀ derives: the same with exchange of the two places of h holds iff no sequence in M descends.** -/
theorem sw_mo_iff_prv : Prv RCA (swSent ⟺ moSent) := (dGsw.iff dMoN).prv fun 𝔐 _ => (mo_model 𝔐).2
/-- **RCA₀ derives `foSent ⟺ swSent`**: with or without exchange in h, the statement is the same. -/
theorem fo_sw_iff_prv : Prv RCA (foSent ⟺ swSent) := (dGfo.iff dGsw).prv fun 𝔐 _ => (mo_model 𝔐).1
/-- RCA₀ derives: the covering of canonical codes implies Kruskal's theorem for the terms over c, g, h, f. -/
theorem covc_fo_prv : Prv RCA (covcSent ⟹ foSent) := prv_imp dCovc dGfo fun 𝔐 _ w => (mo_model 𝔐).1.mpr (covc_good_exm w)
/-- RCA₀ derives: if no sequence in M descends, then no sequence of canonical codes does. -/
theorem mo_nd_prv : Prv RCA (moSent ⟹ ndSent) := prv_imp dMoN dNd fun 𝔐 _ w => nd_of_gf (sw_gf ((mo_model 𝔐).2.mpr w))
/-- `moSent` is true in ℕ. -/
theorem moSent_nat : Tru standard moSent := (tru_moSent _).mpr (mo_of_sw ((tru_swSent _).mp swSent_nat))

end
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.fo_mo_iff_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.sw_mo_iff_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.fo_sw_iff_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.moSent_nat
