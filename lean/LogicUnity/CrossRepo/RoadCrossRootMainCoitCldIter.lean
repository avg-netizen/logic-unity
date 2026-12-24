import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldImg

/-!
# Well-founded iterates are levels, for ω·δ = δ

`iterate_level`: **if the iterate of (L_δ[V], ∈, V) along I is well-founded, it is isomorphic to (L_δ'[V'], ∈, V')**, δ' ≥ δ, ω·δ' = δ' and V' is normal on some κ' < δ' for the sets and
functions in L_δ'[V']. The proofs are those of `CoitDirIter`, with `los` and `image_normal` for ω·δ = δ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open Set Ordinal FirstOrder Cardinal
open Rel Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

variable (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I]

variable {I} in
/-- Each element of the iterate is an element of the image of an element of L_δ[V]. -/
theorem cst_cofinal (p : DIter hE.lims H I) : ∃ B, mem hE.lims H I p (cst hE H I B) := by
  obtain ⟨⟨F, n, f, a, hf, rfl⟩, rfl⟩ := exists_cl p
  obtain ⟨d, hd, bd⟩ := sfun_bounded hE.lims hf
  obtain ⟨B, hB, kB⟩ := lev_set V d
  exact ⟨⟨B, lev_mono ((hE.lims.limit (pos_type c)).succ_lt hd).le hB⟩, ae_of_forall _ fun s => (kB _).mpr (bd _)⟩

/-- κ as an element of L_δ[V]. -/
noncomputable def kp (V : Set ZFSet.{u}) (c : A) : Lev V (typeLT A) := od V (typein_lt_type _ c)

/-- **The form of a well-founded iterate**, with the map. -/
theorem iterate_map (wf : WellFounded (mem hE.lims H I)) : ∃ (δ' κ' : Ordinal.{u}) (V' : Set ZFSet.{u}) (e : DIter hE.lims H I ≃ Lev V' δ'), Omc δ' ∧ typeLT A ≤ δ' ∧ κ' < δ' ∧
    V' ⊆ Lev V' δ' ∧ NormalAt V' κ' δ' ∧ (∀ p q, mem hE.lims H I p q ↔ (e p).1 ∈ (e q).1) ∧ (∀ p, big hE.lims H I p ↔ (e p).1 ∈ V') ∧
      (e (cst hE H I (kp V c))).1 = κ'.toZFSet := by
  haveI : Small.{u} (dS hE.lims H I).M := small_iter hE.lims H I
  have wf' : WellFounded (dS hE.lims H I).E := wf
  have ext : ∀ p q : (dS hE.lims H I).M, (∀ z, (dS hE.lims H I).E z p ↔ (dS hE.lims H I).E z q) → p = q := fun p q h => ext_iter hE H h
  let T := range (coll (dS hE.lims H I) wf')
  let j : Lev V (typeLT A) → T := fun x => ⟨coll (dS hE.lims H I) wf' (cst hE H I x), _, rfl⟩
  have hj : Bdd V (cP wf') j := fun n φ x => (cst_sat hE H φ x).symm.trans (coll_sat wf' ext φ _)
  have cof : ∀ y : T, ∃ x, y.1 ∈ (j x).1 := by
    rintro ⟨_, p, rfl⟩
    obtain ⟨B, hB⟩ := cst_cofinal hE H p
    exact ⟨B, (coll_mem wf' ext).mpr hB⟩
  have hT : cP wf' ⊆ T := fun x ⟨p, _, e⟩ => ⟨p, e⟩
  obtain ⟨δ', κ', h1, h2, h3, h4, h5⟩ := image_normal hE hj (typein_lt_type _ c) (range_trans wf') hT cof H
  let e₀ : DIter hE.lims H I ≃ T := Equiv.ofInjective (coll (dS hE.lims H I) wf') (coll_inj wf' ext)
  refine ⟨δ', κ', cP wf', e₀.trans (Equiv.setCongr h2), h1, ?_, h3, h2 ▸ hT, h5, fun p q => (coll_mem wf' ext).symm, fun p => (coll_big wf' ext).symm, h4⟩
  -- the length
  refine le_of_forall_lt fun x hx => ?_
  have key : ∀ x (hx : x < typeLT A), x ≤ (j (od V hx)).1.rank := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hx
      refine le_of_forall_lt fun y hy => (ih y hy (hy.trans hx)).trans_lt (ZFSet.rank_lt_of_mem ?_)
      exact hj.mem.mp (zmem.mpr hy : (od V (hy.trans hx)).1 ∈ (od V hx).1)
  exact (key x hx).trans_lt (rank_lt (V := cP wf') (by rw [← h2]; exact (j (od V hx)).2))

/-- **Theorem.** ω·δ = δ, V is normal on κ for the sets and functions in L_δ[V], and the iterate along I is
well-founded. Then it is isomorphic to (L_δ'[V'], ∈, V') for a δ' ≥ δ with ω·δ' = δ' and a V' that is normal on some κ' < δ' for the
sets and functions in L_δ'[V']. -/
theorem iterate_level (wf : WellFounded (mem hE.lims H I)) : ∃ (δ' κ' : Ordinal.{u}) (V' : Set ZFSet.{u}), Omc δ' ∧ typeLT A ≤ δ' ∧ κ' < δ' ∧
    NormalAt V' κ' δ' ∧ Nonempty (Str.Iso (dS hE.lims H I) (levZ V' δ')) := by
  obtain ⟨δ', κ', V', e, h1, h2, h3, -, h4, h5, h6, -⟩ := iterate_map hE H I wf
  exact ⟨δ', κ', V', h1, h2, h3, h4, ⟨⟨e, h5, h6⟩⟩⟩


end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
