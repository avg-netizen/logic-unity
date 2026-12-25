import LogicUnity.CrossRepo.RoadWeakBaseNtOrdMap

/-!
# WEAK BASE, the well-order for the terms of `ntSent`, upper side: the end, from an abstract system of names

After `nt-order/PROOF.md`, section 4, "End", and section 5. In every model of RCA₀. Made from `RoadWeakBaseCovUpEnd`.
* **`UpSys 𝔐`**: what the hand proof has to supply. Names, "t is in the set W" (`In t W`), the start W₀, the quotient W/t (`quo t W`), the good names `Nm` with values `val W` in M_Γ; that nothing is lost (`mem_quo`), and Lemma 5 (`first`, `down`). W₀ itself need not be good: only the quotients W₀/t are.
* **`good_of_sys`**: if there is such a system and no sequence in M_Γ descends, then each sequence of terms of `ntSent` has a good pair.
* **`mg_nt_of_sys`, `nt_iff_mg_of_sys`**: if each model of RCA₀ has such a system, then RCA₀ derives `mgSent ⟹ ntSent`, and so `ntSent ⟺ mgSent`.

**The existence of a system is not proved here**; the theorems have it as a hypothesis.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gup
open RCA0 Ktc Kcn Ksw WoK
open Ntg (Mg)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **A system of names for the terms of `ntSent`, with values in M_Γ.** -/
structure UpSys (𝔐 : Model.{0}) [RCA0 𝔐] where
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
  val_mg : ∀ W, Nm W → Mg (val W)
  /-- the start -/
  W0 : 𝔐.N
  in_W0 : ∀ t, Nt t → In t W0
  /-- nothing is lost in a quotient -/
  mem_quo : ∀ s t W, W = W0 ∨ Nm W → Nt s → Nt t → In s W → In t W → ¬ Emb t s → In s (quo t W)
  /-- Lemma 5 at the start -/
  first : ∀ t, Nt t → t ≠ cc → Nm (quo t W0)
  /-- Lemma 5 -/
  down : ∀ t W, Nt t → t ≠ cc → Nm W → In t W → Nm (quo t W) ∧ cE (val (quo t W)) (val W) = .lt

variable {𝔐 : Model.{0}} [RCA0 𝔐]

/-- **The end of the proof**, for a sequence of terms: a sequence without a good pair gives a descending sequence in M_Γ. -/
theorem good_of_sys (S : UpSys 𝔐) (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Mg (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt) :
    GoodPairs {t : 𝔐.N | Nt t} Emb := by
  intro G g dom
  change ∀ n, Nt (g.val n) at dom
  by_contra bad
  have bad' {i j : 𝔐.N} (l : i < j) : ¬ Emb (g.val i) (g.val j) := fun h => bad ⟨i, j, l, h⟩
  obtain ⟨H, h, h0, hs⟩ := rec_ex (𝔐 := 𝔐) (R := fun n y y' => y' = S.quo (g.val (n + 1)) y)
    (Fn.eqF (.var 2) (S.fn_quo.app2 ((Wob.fn_val g).app1 (.add (.var 0) (.const 1))) (.var 1))) (P := fun _ => (0 : 𝔐.N) = 0) (Fn.eqF (.const _) (.const _)) (a := S.quo (g.val 0) S.W0) rfl fun n y _ => ⟨_, rfl, rfl⟩
  have hs (n : 𝔐.N) : h.val (n + 1) = S.quo (g.val (n + 1)) (h.val n) := (hs n).2
  have gc (n : 𝔐.N) : g.val n ≠ cc := fun e => bad' (lt_succ_self n) (by rw [e]; exact c_emb sig_all sig_lab (dom _))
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
  refine w ⟨K, k, fun n => by rw [e]; exact S.val_mg _ (key n 0).1, fun n => ?_⟩
  rw [e, e, hs]
  exact (S.down _ _ (dom _) (gc _) (key n 0).1 ((key n (n + 1)).2 (lt_succ_self n))).2

end LogicUnity.CrossRepo.WeakBase.Gup

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc RCA0
set_option autoImplicit false
/-- **If each model of RCA₀ has a system of names, then RCA₀ derives: if no sequence in M_Γ descends, then Kruskal's theorem holds for the terms of `ntSent`.** -/
theorem mg_nt_of_sys (S : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Nonempty (Gup.UpSys 𝔐)) : Prv RCA (mgSent ⟹ ntSent) := prv_iff.{0}.mpr fun 𝔐 M => by
  haveI := rca_iff.mp M
  obtain ⟨s⟩ := S 𝔐
  exact sat_imp.mpr fun c => (tru_ntSent 𝔐).mpr (Gup.good_of_sys s ((tru_mgSent 𝔐).mp c))
/-- With `nt_mg`: both directions. -/
theorem nt_iff_mg_of_sys (S : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Nonempty (Gup.UpSys 𝔐)) : Prv RCA (ntSent ⟺ mgSent) := prv_iff.{0}.mpr fun 𝔐 M =>
  sat_iff.mpr ⟨sat_imp.mp (prv_iff.{0}.mp nt_mg 𝔐 M), sat_imp.mp (prv_iff.{0}.mp (mg_nt_of_sys S) 𝔐 M)⟩
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nt_iff_mg_of_sys
