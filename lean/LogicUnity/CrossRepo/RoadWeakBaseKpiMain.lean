import LogicUnity.CrossRepo.RoadWeakBaseKpiMin
import LogicUnity.CrossRepo.RoadWeakBaseLinCod

/-!
# WEAK BASE: Π¹₁-CA₀ derives KT(Σ), the well-order of the canonical codes and the covering of recognized tapes

* `emb_trans`: the embedding of trees is transitive, in every model of RCA₀.
* **`kt_pi`**: in every model of RCA₀ with comprehension for ∀X θ (θ without set quantifiers), KT holds for any numbers P of constants and Q of labels with three branches, nonstandard ones included.
* **`pi1_kt : Prv PI1 ktSent`**, **`pi1_cod : Prv PI1 codSent`**, **`pi1_cov : Prv PI1 covSent`**; `pi1_allKT`: the case of all P, Q, as a statement about models.

`PI1` is only a system in which these sentences are derivable. Nothing is said on whether less is enough.
This module imports, through `RoadWeakBaseFinTree`, modules whose names begin with `Gemini`; none of their declarations is used (see `kruskal-above/NOTE.md`).
-/

namespace LogicUnity.CrossRepo.WeakBase.Kpi
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0

set_option autoImplicit false

universe u

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]

/-- **The embedding is transitive**, on all numbers. -/
theorem emb_trans : ∀ r s t : 𝔐.N, Emb s t → Emb t r → Emb s r := by
  refine strong3 (R := fun r s t => Emb s t → Emb t r → Emb s r) (by tdd [sig_emb.ap2]) fun r ih s t h k => ?_
  rcases emb_iff.mp k with ⟨a, e⟩ | ⟨a, k'⟩
  · rwa [e] at h
  have r0 : r ≠ 0 := by rw [a]; exact node_ne _ _ _ _
  rw [a, emb_node]
  rcases k' with k' | k' | k' | ⟨b, k1, k2, k3⟩
  · exact .inl (ih _ (t1_lt r0) _ _ h k')
  · exact .inr (.inl (ih _ (t2_lt r0) _ _ h k'))
  · exact .inr (.inr (.inl (ih _ (t3_lt r0) _ _ h k')))
  · rw [b, emb_node] at h
    rcases h with h | h | h | ⟨x, y, z, e, h1, h2, h3⟩
    · exact .inl (ih _ (t1_lt r0) _ _ h k1)
    · exact .inr (.inl (ih _ (t2_lt r0) _ _ h k2))
    · exact .inr (.inr (.inl (ih _ (t3_lt r0) _ _ h k3)))
    · exact .inr (.inr (.inr ⟨x, y, z, e, ih _ (t1_lt r0) _ _ h1 k1, ih _ (t2_lt r0) _ _ h2 k2, ih _ (t3_lt r0) _ _ h3 k3⟩))

open Classical in
/-- **KT in every model of Π¹₁-CA₀.** -/
theorem kt_pi (A : PiCA 𝔐) (P Q : 𝔐.N) : KT 𝔐 P Q := by
  let Nd (t : 𝔐.N) : Prop := t = node (lb t) (t1 t) (t2 t) (t3 t)
  have hN : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Nd (v 0) := by simp only [Nd]; tdd
  let c (t : 𝔐.N) : 𝔐.N := if Nd t then P + lb t else tl t
  have cn (j x y z : 𝔐.N) : Nd (node j x y z) ∧ c (node j x y z) = P + j := by
    have : Nd (node j x y z) := by simp only [Nd, lb_node, t1_node, t2_node, t3_node]
    exact ⟨this, by simp only [c]; rw [if_pos this, lb_node]⟩
  have ca (i : 𝔐.N) : ¬ Nd (atom i) ∧ c (atom i) = i := by
    have : ¬ Nd (atom i) := atom_ne_node _ _ _ _ _
    exact ⟨this, by simp only [c]; rw [if_neg this, tl_atom]⟩
  refine good_of A (T := {t | Tr P Q t}) (set0 sig_tr) sig_emb (fun s t r _ _ _ => emb_trans r s t) (c := c) (k₁ := t1) (k₂ := t2) (k₃ := t3) (B := P + Q) (Nd := Nd)
    (Fn.ite (hN.ap1 (.var 0)) (.add (.const _) (.lb (.var 0))) (.tl (.var 0))) (.t1 (.var 0)) (.t2 (.var 0)) (.t3 (.var 0)) ?_ ?_ ?_ ?_
  · intro t h
    rcases tr_cases h with ⟨i, l, rfl⟩ | ⟨j, x, y, z, l, -, -, -, rfl⟩
    · rw [(ca i).2]; exact l.trans_le le_self_add
    · rw [(cn j x y z).2]; exact add_lt_add_right l P
  · intro s t hs ht e n
    rcases tr_cases ht with ⟨i, l, rfl⟩ | ⟨j, x, y, z, l, -, -, -, rfl⟩
    · rw [(ca i).2] at e
      rcases tr_cases hs with ⟨i', l', rfl⟩ | ⟨j, x, y, z, l', -, -, -, rfl⟩
      · rw [(ca i').2] at e; rw [e]; exact emb_atom.mpr rfl
      · rw [(cn j x y z).2] at e; exact absurd l (by rw [← e]; exact not_lt.mpr le_self_add)
    · exact absurd (cn j x y z).1 n
  · intro t ht n
    rcases tr_cases ht with ⟨i, l, rfl⟩ | ⟨j, x, y, z, l, hx, hy, hz, rfl⟩
    · exact absurd n (ca i).1
    have n0 := node_ne j x y z
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨?_, t1_lt n0, fun s _ h => ?_⟩, ⟨?_, t2_lt n0, fun s _ h => ?_⟩, ⟨?_, t3_lt n0, fun s _ h => ?_⟩⟩
    · rw [t1_node]; exact hx
    · rw [t1_node] at h; exact emb_node.mpr (.inl h)
    · rw [t2_node]; exact hy
    · rw [t2_node] at h; exact emb_node.mpr (.inr (.inl h))
    · rw [t3_node]; exact hz
    · rw [t3_node] at h; exact emb_node.mpr (.inr (.inr (.inl h)))
  · intro s t hs ht e ns nt h1 h2 h3
    rcases tr_cases hs with ⟨i, l, rfl⟩ | ⟨j, x, y, z, l, -, -, -, rfl⟩
    · exact absurd ns (ca i).1
    rcases tr_cases ht with ⟨i, l, rfl⟩ | ⟨j', x', y', z', l, -, -, -, rfl⟩
    · exact absurd nt (ca i).1
    rw [(cn _ _ _ _).2, (cn _ _ _ _).2] at e
    obtain rfl := cancel _ _ _ e
    simp only [t1_node, t2_node, t3_node] at h1 h2 h3
    exact emb_node.mpr (.inr (.inr (.inr ⟨x, y, z, rfl, h1, h2, h3⟩)))
end

/-- KT for all numbers of constants and labels holds in each model of `PI1`. -/
theorem pi1_allKT {𝔐 : Model.{u}} (h : Mod 𝔐 PI1) : ∃ _ : RCA0 𝔐, ∀ P Q : 𝔐.N, KT 𝔐 P Q := by
  obtain ⟨R, A⟩ := pi1_iff.mp h
  exact ⟨R, kt_pi A⟩

/-- **Π¹₁-CA₀ derives KT(Σ).** -/
theorem pi1_kt : Prv PI1 Uni.ktSent := pi1_prv.{0} fun 𝔐 _ A => (Uni.tru_ktSent 𝔐).mpr (kt_pi A _ _)
/-- **Π¹₁-CA₀ derives: the canonical codes are a well-order.** -/
theorem pi1_cod : Prv PI1 Uni.codSent := pi1_mp Uni.kt_cod_prv pi1_kt
/-- **Π¹₁-CA₀ derives: in each sequence of recognized tapes an earlier one is covered by a later one.** -/
theorem pi1_cov : Prv PI1 Uni.covSent := pi1_mp Uni.kt_cov_prv pi1_kt

#print axioms pi1_kt
#print axioms pi1_cod
#print axioms pi1_cov
end LogicUnity.CrossRepo.WeakBase.Kpi
