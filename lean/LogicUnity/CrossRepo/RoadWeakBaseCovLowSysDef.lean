import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdNot

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, part 1: the system M_ℓ, in every model of RCA₀

After `cover-order/PROOF.md`, section 1. Expressions ⟨n;p,q;s⟩ with the comparator `cE`, all exponents 0, as for the system M (`Swo.Mo`), with a wider stage 2.
* `ell`: ℓ = ⟨0;0,Ω;[]⟩ with Ω = G([G([])]), G(s) = ⟨0;0,0;s⟩.
* **`Ml u`**: u is in M_ℓ: the seed, or ⟨0;p,q;s⟩, ⟨1;0,q;s⟩, **⟨2;0,q;s⟩ with q ≤ ℓ**, with p, q in M_ℓ and s a sorted sum of atoms in M_ℓ, all exponents 0 (`Mls`).
* `ml_iff`, `mls_iff`, `ml_mv`: the clauses. `mls_go`: a sum in `Mls` is sorted.

The proofs are those of `RoadWeakBaseSwapOrdNot`, made by script with the other condition on stage 2.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cml
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j k n p q r s t u v w x y z a b c : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The bound ℓ -/

/-- Ω = G([G([])]), with G(s) = ⟨0;0,0;s⟩. -/
noncomputable def Om : 𝔐.N := mv 0 0 0 (tm (mv 0 0 0 0 + 1) 0 0)
/-- **ℓ = ⟨0; 0, Ω; []⟩.** -/
noncomputable def ell : 𝔐.N := mv 0 0 (mv 0 0 0 (tm (mv 0 0 0 0 + 1) 0 0)) 0
theorem ell_eq : (ell : 𝔐.N) = mv 0 0 Om 0 := rfl

/-! ### The system M_ℓ -/

/-- The stages 0, 1, 2; at 1 and 2 the first part is the seed, at 2 the second is at most ℓ. -/
def Shl (u : 𝔐.N) : Prop := hd u = 0 ∨ (hd u = 1 ∧ t1 u = 0) ∨ (hd u = 1 + 1 ∧ t1 u = 0 ∧ cE (t2 u) ell ≠ .gt)
theorem sig_shl : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Shl (v 0) := by unfold Shl; odd [ofn_cE.app2]

open Classical in
theorem ml_ex : ∃ P Q : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => Q (v 0)) ∧
    (∀ u, P u ↔ u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shl u ∧ P (t1 u) ∧ P (t2 u) ∧ Q (t3 u)) ∧
    ∀ s, Q s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ ST cE (tl s) s ≠ .gt) ∧ P (ato s) ∧ Q (tl s) := by
  let p (s u : 𝔐.N) : Prop := fst (ent s u) = 1
  let q (s u : 𝔐.N) : Prop := snd (ent s u) = 1
  let A (u s : 𝔐.N) : Prop := u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shl u ∧ p s (t1 u) ∧ p s (t2 u) ∧ q s (t3 u)
  let B (u s : 𝔐.N) : Prop := u = 0 ∨ ¬ op u = 0 ∧ u = tm (op u) 0 (tl u) ∧ (tl u = 0 ∨ ¬ ST cE (tl u) u = .gt) ∧ p s (ato u) ∧ q s (tl u)
  have sA : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => A (v 0) (v 1) := by simp only [A, p, q]; tdd [Fn.mv, sig_shl.ap1]
  have sB : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => B (v 0) (v 1) := by simp only [B, p, q, tm]; odd [Fn.op, Fn.ato, Fn.xp, OFn.sig, ofn_ST.app2, ofn_cN.app2, ofn_cE.app2]
  obtain ⟨F, hF, eq⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair (if A u s then 1 else 0) (if B u s then 1 else 0)) (.pair (.ite sA (.const _) (.const _)) (.ite sB (.const _) (.const _)))
  have key {P : Prop} [Decidable P] : (if P then (1 : 𝔐.N) else 0) = 1 ↔ P := by split_ifs with h <;> simp [h, one_ne.symm]
  refine ⟨fun u => fst (F u) = 1, fun u => snd (F u) = 1, by rdd [hF.app1], by rdd [hF.app1], fun u => ?_, fun u => ?_⟩
  · obtain ⟨s, h, val⟩ := eq u
    beta_reduce
    rw [h, fst_pair, key]
    refine or_congr_ne fun u0 => ?_
    simp only [p, q, val _ (t1_lt u0), val _ (t2_lt u0), val _ (t3_lt u0)]
  · obtain ⟨s, h, val⟩ := eq u
    beta_reduce
    rw [h, snd_pair, key]
    refine or_congr_ne fun u0 => ?_
    simp only [p, q, val _ (ato_lt u0), val _ (tl_lt u0), ne_eq]
/-- **u is in M_ℓ.** -/
def Ml (u : 𝔐.N) : Prop := ml_ex.choose u
/-- s is a sorted sum of atoms in M_ℓ, with all exponents 0. -/
def Mls (s : 𝔐.N) : Prop := ml_ex.choose_spec.choose s
theorem sig_ml : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ml (v 0) := ml_ex.choose_spec.choose_spec.1
theorem sig_mls : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Mls (v 0) := ml_ex.choose_spec.choose_spec.2.1
theorem ml_iff : Ml u ↔ u = 0 ∨ u = mv (hd u) (t1 u) (t2 u) (t3 u) ∧ Shl u ∧ Ml (t1 u) ∧ Ml (t2 u) ∧ Mls (t3 u) := ml_ex.choose_spec.choose_spec.2.2.1 u
theorem mls_iff : Mls s ↔ s = 0 ∨ op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ ST cE (tl s) s ≠ .gt) ∧ Ml (ato s) ∧ Mls (tl s) := ml_ex.choose_spec.choose_spec.2.2.2 s
@[simp] theorem ml_seed : Ml (0 : 𝔐.N) := ml_iff.mpr (.inl rfl)
@[simp] theorem mls_nil : Mls (0 : 𝔐.N) := mls_iff.mpr (.inl rfl)
theorem ml_mv : Ml (mv n p q s) ↔ (n = 0 ∨ (n = 1 ∧ p = 0) ∨ (n = 1 + 1 ∧ p = 0 ∧ cE q ell ≠ .gt)) ∧ Ml p ∧ Ml q ∧ Mls s := by
  rw [ml_iff, Shl, hd_mv, t1_mv, t2_mv, t3_mv]; simp
theorem mls_go (h : Mls s) : Go s := by
  refine strong1 (R := fun s => Mls s → Go s) (by rdd [sig_mls.ap1, sig_go.ap1]) (fun s ih h => ?_) s h
  by_cases s0 : s = 0
  · rw [s0]; exact go_nil
  obtain ⟨-, e, a, -, b⟩ := (mls_iff.mp h).resolve_left s0
  have x : xp s = 0 := by rw [e, xp_tm]
  exact go_iff.mpr (.inr ⟨by rw [x]; exact e, by rw [x]; exact nf_iff.mpr (.inl rfl), a, ih _ (tl_lt s0) b⟩)

end LogicUnity.CrossRepo.WeakBase.Cml
#print axioms LogicUnity.CrossRepo.WeakBase.Cml.ml_mv
