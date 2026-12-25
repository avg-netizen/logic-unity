import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysSen

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, part 3: the end of the proof, for any map that reflects

* **`ml_of_good`**: in a model of RCA₀, let I be a function of the model from M_ℓ to a set D of terms, and E a relation on D such that E (I u) (I v) implies u ≤ v. If each sequence in D has i < j with E at (i, j), then no sequence in M_ℓ descends. The proof is that of `Wob.Fo.mo_of_sw`.
* `covc_ml_of`: for the sentences: if covering of canonical codes gives such D, E, I in every model of RCA₀, then RCA₀ derives `covcSent ⟹ mlSent`. **The map is a hypothesis here** (Lemma 10 of `cover-order/PROOF.md`); it is not constructed in this module.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cml
open RCA0 Ktc Kcn Ksw Swo
open Wob (fn_val)

set_option autoImplicit false

/-- **A map of M_ℓ that reflects the order**, into a set of terms without bad sequences, excludes a descending sequence. -/
theorem ml_of_good {𝔐 : Model.{0}} [RCA0 𝔐] {D : Set 𝔐.N} {E : 𝔐.N → 𝔐.N → Prop} {I : 𝔐.N → 𝔐.N} (hI : Fn fun v : Fin 1 → 𝔐.N => I (v 0)) (dom : ∀ u, Ml u → I u ∈ D)
    (refl : ∀ u v, Ml u → Ml v → E (I u) (I v) → cE u v ≠ .gt) (w : GoodPairs D E) :
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Ml (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := by
  rintro ⟨F, f, m, d⟩
  obtain ⟨G, h, e⟩ := Uni.comp_fun f hI
  obtain ⟨i, j, l, k⟩ := w G h fun n => by rw [e]; exact dom _ (m _)
  rw [e, e] at k
  have down (m : 𝔐.N) : cE (f.val (i + m + 1)) (f.val i) = .lt := by
    refine strong1 (R := fun m => cE (f.val (i + m + 1)) (f.val i) = .lt) ((ofn_cE.app2 ((fn_val f).app1 (.add (.add (.const _) (.var 0)) (.const 1))) (.const _)).sig .lt) (fun m ih => ?_) m
    rcases zero_or_succ m with rfl | ⟨m, rfl⟩
    · rw [RCA0.add_zero]; exact d i
    · have := ih m (lt_succ_self m)
      rw [← _root_.add_assoc]
      exact cE_lt_trans (d _) this
  obtain ⟨p, rfl⟩ : ∃ m, j = i + m + 1 := by
    obtain ⟨m, hm⟩ := (le_iff_exists_add).mp l.le
    rcases zero_or_succ m with rfl | ⟨m, rfl⟩
    · rw [hm, RCA0.add_zero] at l; exact absurd l (lt_irrefl _)
    · exact ⟨m, by rw [hm, _root_.add_assoc]⟩
  refine refl _ _ (m _) (m _) k ?_
  rw [cE_swap, down p]; rfl
end LogicUnity.CrossRepo.WeakBase.Cml

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc Kcn Ksw Cml
set_option autoImplicit false
/-- The sentence, from such a map in every model. -/
theorem covc_ml_of (H : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Tru 𝔐 covcSent → ∃ (D : Set 𝔐.N) (E : 𝔐.N → 𝔐.N → Prop) (I : 𝔐.N → 𝔐.N), Fn (fun v : Fin 1 → 𝔐.N => I (v 0)) ∧ (∀ u, Ml u → I u ∈ D) ∧
    (∀ u v, Ml u → Ml v → E (I u) (I v) → cE u v ≠ .gt) ∧ GoodPairs D E) : Prv RCA (covcSent ⟹ mlSent) := prv_iff.{0}.mpr fun 𝔐 M => by
  haveI := rca_iff.mp M
  refine sat_imp.mpr fun c => ?_
  obtain ⟨D, E, I, hI, dom, refl, w⟩ := H 𝔐 c
  exact (tru_mlSent 𝔐).mpr (ml_of_good hI dom refl w)
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.covc_ml_of
