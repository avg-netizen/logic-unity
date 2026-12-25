import LogicUnity.CrossRepo.RoadWeakBaseCovLowMap

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side: the end, from an abstract system of names

After `cover-order/PROOF.md`, section 4, "End", and section 7. In every model of RCA₀.
* **`UpSys 𝔐`**: what the hand proof has to supply. Terms `T` with a relation `le` that implies covering of the codes; a least term c; names, "t is in the set W" (`In t W`), the start W₀, the quotient W/t (`quo t W`), the good names `Nm` with values `val W` in M_ℓ; Lemma 5 (`mem_quo`) and Lemma 6 (`first`, `down`). All of them Δ⁰₁ in the model. W₀ itself need not be good: only the quotients W₀/t are.
* **`covc_of_sys`**: if there is such a system and no sequence in M_ℓ descends, then each sequence of canonical codes has a good pair under covering.
* **`ml_covc_of_sys`, `ml_covc_iff_of_sys`**: if each model of RCA₀ has such a system, then RCA₀ derives `mlSent ⟹ covcSent`, and so `covcSent ⟺ mlSent`.

**The existence of a system is not proved here**; the theorems have it as a hypothesis. In the hand proof the field `down` (Lemma 6), for names with members of level 3 and of level 2, uses that the value of each set of labels is **strictly** above G([]).
-/

namespace LogicUnity.CrossRepo.WeakBase.Cue
open RCA0 Ktc Kcn Ksw WoK
open Cml (Ml)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **A system of names for the terms behind canonical codes, with values in M_ℓ.** -/
structure UpSys (𝔐 : Model.{0}) [RCA0 𝔐] where
  /-- the terms behind whole canonical codes -/
  T : 𝔐.N → Prop
  /-- the relation ⊑ -/
  le : 𝔐.N → 𝔐.N → Prop
  /-- the term of a code -/
  tm : 𝔐.N → 𝔐.N
  fn_tm : Fn fun v : Fin 1 → 𝔐.N => tm (v 0)
  tm_T : ∀ U, Cod U → T (tm U)
  tm_cov : ∀ U V, Cod U → Cod V → le (tm U) (tm V) → Cov U V
  c : 𝔐.N
  c_le : ∀ t, T t → le c t
  /-- the good names -/
  Nm : 𝔐.N → Prop
  sig_nm : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Nm (v 0)
  /-- t is in the set with the name W -/
  In : 𝔐.N → 𝔐.N → Prop
  sig_in : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => In (v 0) (v 1)
  /-- W/t -/
  quo : 𝔐.N → 𝔐.N → 𝔐.N
  fn_quo : Fn fun v : Fin 2 → 𝔐.N => quo (v 0) (v 1)
  val : 𝔐.N → 𝔐.N
  fn_val : Fn fun v : Fin 1 → 𝔐.N => val (v 0)
  val_ml : ∀ W, Nm W → Ml (val W)
  /-- the start -/
  W0 : 𝔐.N
  in_W0 : ∀ t, T t → In t W0
  /-- Lemma 5 -/
  mem_quo : ∀ s t W, W = W0 ∨ Nm W → T s → T t → In s W → In t W → ¬ le t s → In s (quo t W)
  /-- Lemma 6 at the start -/
  first : ∀ t, T t → t ≠ c → Nm (quo t W0)
  /-- Lemma 6 -/
  down : ∀ t W, T t → t ≠ c → Nm W → In t W → Nm (quo t W) ∧ cE (val (quo t W)) (val W) = .lt

variable {𝔐 : Model.{0}} [RCA0 𝔐]

/-- **The end of the proof**, for a sequence of terms: a sequence without a good pair gives a descending sequence in M_ℓ. -/
theorem good_of_sys (S : UpSys 𝔐) (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Ml (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt) :
    GoodPairs {t : 𝔐.N | S.T t} S.le := by
  intro G g dom
  change ∀ n, S.T (g.val n) at dom
  by_contra bad
  have bad' {i j : 𝔐.N} (l : i < j) : ¬ S.le (g.val i) (g.val j) := fun h => bad ⟨i, j, l, h⟩
  obtain ⟨H, h, h0, hs⟩ := rec_ex (𝔐 := 𝔐) (R := fun n y y' => y' = S.quo (g.val (n + 1)) y)
    (Fn.eqF (.var 2) (S.fn_quo.app2 ((Wob.fn_val g).app1 (.add (.var 0) (.const 1))) (.var 1))) (P := fun _ => (0 : 𝔐.N) = 0) (Fn.eqF (.const _) (.const _)) (a := S.quo (g.val 0) S.W0) rfl fun n y _ => ⟨_, rfl, rfl⟩
  have hs (n : 𝔐.N) : h.val (n + 1) = S.quo (g.val (n + 1)) (h.val n) := (hs n).2
  have gc (n : 𝔐.N) : g.val n ≠ S.c := fun e => bad' (lt_succ_self n) (by rw [e]; exact S.c_le _ (dom _))
  have key : ∀ n m : 𝔐.N, S.Nm (h.val n) ∧ (n < m → S.In (g.val m) (h.val n)) := by
    refine strong2 (R := fun n m => S.Nm (h.val n) ∧ (n < m → S.In (g.val m) (h.val n)))
      (.and (S.sig_nm.ap1 ((Wob.fn_val h).app1 (.var 0))) (.imp (Fn.ltF (.var 0) (.var 1)) (S.sig_in.ap2 ((Wob.fn_val g).app1 (.var 1)) ((Wob.fn_val h).app1 (.var 0))))) fun n ih m => ?_
    rcases zero_or_succ n with rfl | ⟨k, rfl⟩
    · rw [h0]; exact ⟨S.first _ (dom _) (gc _), fun l => S.mem_quo _ _ _ (.inl rfl) (dom _) (dom _) (S.in_W0 _ (dom _)) (S.in_W0 _ (dom _)) (bad' l)⟩
    · have i := ih k (lt_succ_self k)
      have q := (i (k + 1)).2 (lt_succ_self k)
      rw [hs]
      exact ⟨(S.down _ _ (dom _) (gc _) (i 0).1 q).1, fun l => S.mem_quo _ _ _ (.inr (i 0).1) (dom _) (dom _) ((i m).2 ((lt_succ_self k).trans l)) q (bad' l)⟩
  obtain ⟨K, k, e⟩ := Uni.comp_fun h S.fn_val
  refine w ⟨K, k, fun n => by rw [e]; exact S.val_ml _ (key n 0).1, fun n => ?_⟩
  rw [e, e, hs]
  exact (S.down _ _ (dom _) (gc _) (key n 0).1 ((key n (n + 1)).2 (lt_succ_self n))).2

/-- **With a system of names: if no sequence in M_ℓ descends, then each sequence of canonical codes has a good pair under covering.** -/
theorem covc_of_sys (S : UpSys 𝔐) (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Ml (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt) :
    GoodPairs {U : 𝔐.N | Cod U} Cov := by
  intro F f dom
  obtain ⟨G, g, e⟩ := Uni.comp_fun f S.fn_tm
  obtain ⟨i, j, l, h⟩ := good_of_sys S w G g fun n => by rw [e]; exact S.tm_T _ (dom n)
  rw [e, e] at h
  exact ⟨i, j, l, S.tm_cov _ _ (dom i) (dom j) h⟩

end LogicUnity.CrossRepo.WeakBase.Cue

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn
set_option autoImplicit false
/-- **If each model of RCA₀ has a system of names, then RCA₀ derives: if no sequence in M_ℓ descends, then each sequence of canonical codes has a good pair under covering.** -/
theorem ml_covc_of_sys (S : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Nonempty (Cue.UpSys 𝔐)) : Prv RCA (mlSent ⟹ covcSent) := prv_iff.{0}.mpr fun 𝔐 M => by
  haveI := rca_iff.mp M
  obtain ⟨s⟩ := S 𝔐
  exact sat_imp.mpr fun c => (tru_covcSent 𝔐).mpr (Cue.covc_of_sys s ((tru_mlSent 𝔐).mp c))
/-- With `covc_ml`: both directions, in every model of RCA₀. -/
theorem ml_covc_iff_of_sys (S : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Nonempty (Cue.UpSys 𝔐)) (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 covcSent ↔ Tru 𝔐 mlSent :=
  ⟨fun c => (tru_mlSent 𝔐).mpr (NxE.Clo.ml_of_covc ((tru_covcSent 𝔐).mp c)), fun c => (S 𝔐).elim fun s => (tru_covcSent 𝔐).mpr (Cue.covc_of_sys s ((tru_mlSent 𝔐).mp c))⟩
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.ml_covc_of_sys
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.ml_covc_iff_of_sys
