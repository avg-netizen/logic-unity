import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleLos

/-!
# Well-founded iterates are levels, for each limit δ

`iterate_level`: **if the iterate of (L_δ[V], ∈, V) along I is well-founded, it is isomorphic to (L_δ'[V'], ∈, V')**, δ' ≥ δ, δ' is a limit and V' is normal on some κ' < δ' for the sets and
functions in L_δ'[V']. `iterate_map` gives also the map on ordinals: it is cofinal in δ' and keeps finite steps, and so δ = κ + ω gives δ' = κ' + ω (`length_add`).
The proofs are those of `CoitDirIter`, with `los` and `image_normal` for each limit δ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open Set Ordinal FirstOrder Cardinal
open Rel Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I]

variable {I} in
/-- Each element of the iterate is an element of the image of an element of L_δ[V]. -/
theorem cst_cofinal (p : DIter hE H I) : ∃ B, mem hE H I p (cst hE H I B) := by
  obtain ⟨⟨F, n, f, a, hf, rfl⟩, rfl⟩ := exists_cl p
  obtain ⟨d, hd, bd⟩ := sfun_bounded hE hf
  obtain ⟨B, hB, kB⟩ := lev_set V d
  exact ⟨⟨B, lev_mono (hE.succ_lt hd).le hB⟩, ae_of_forall _ fun s => (kB _).mpr (bd _)⟩

theorem small_iter (hL : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I] : Small.{u} (DIter hL H I) := by
  haveI := small_lev V (typeLT A)
  let X := Σ n : ℕ, {f : (Fin n → Iio c) → Lev V (typeLT A) // SFun V fun s => (f s).1} × (Fin n → I)
  let g : X → DIter hL H I := fun x => cl hL H ⟨fun s => (x.2.1.1 (s ∘ x.2.2)).1, x.1, _, x.2.2, x.2.1.2, rfl⟩
  refine small_of_surjective (f := g) fun p => ?_
  obtain ⟨⟨F, n, f, a, hf, rfl⟩, rfl⟩ := exists_cl p
  exact ⟨⟨n, ⟨fun s => ⟨f s, hf.into s⟩, hf⟩, a⟩, rfl⟩

/-- κ as an element of L_δ[V]. -/
noncomputable def kp (V : Set ZFSet.{u}) (c : A) : Lev V (typeLT A) := od V (typein_lt_type _ c)

/-- **The form of a well-founded iterate**, with the map. -/
theorem iterate_map (wf : WellFounded (mem hE H I)) : ∃ (δ' κ' : Ordinal.{u}) (V' : Set ZFSet.{u}) (e : DIter hE H I ≃ Lev V' δ'), Order.IsSuccLimit δ' ∧ typeLT A ≤ δ' ∧ κ' < δ' ∧
    V' ⊆ Lev V' δ' ∧ NormalAt V' κ' δ' ∧ (∀ p q, mem hE H I p q ↔ (e p).1 ∈ (e q).1) ∧ (∀ p, big hE H I p ↔ (e p).1 ∈ V') ∧
      (e (cst hE H I (kp V c))).1 = κ'.toZFSet ∧
      ∃ f : Ordinal.{u} → Ordinal.{u}, f (place c) = κ' ∧ (∀ x, ∀ hx : x < typeLT A, f x < δ' ∧ (e (cst hE H I (od V hx))).1 = (f x).toZFSet ∧ ∀ n : ℕ, f (x + n) = f x + n) ∧ ∀ x < δ', ∃ y < typeLT A, x < f y := by
  haveI : Small.{u} (dS hE H I).M := small_iter hE H I
  have wf' : WellFounded (dS hE H I).E := wf
  have ext : ∀ p q : (dS hE H I).M, (∀ z, (dS hE H I).E z p ↔ (dS hE H I).E z q) → p = q := fun p q h => ext_iter hE H h
  let T := range (coll (dS hE H I) wf')
  let j : Lev V (typeLT A) → T := fun x => ⟨coll (dS hE H I) wf' (cst hE H I x), _, rfl⟩
  have hj : Bdd V (cP wf') j := fun n φ x => (cst_sat hE H φ x).symm.trans (coll_sat wf' ext φ _)
  have cof : ∀ y : T, ∃ x, y.1 ∈ (j x).1 := by
    rintro ⟨_, p, rfl⟩
    obtain ⟨B, hB⟩ := cst_cofinal hE H p
    exact ⟨B, (coll_mem wf' ext).mpr hB⟩
  have hT : cP wf' ⊆ T := fun x ⟨p, _, e⟩ => ⟨p, e⟩
  have hω : ω < typeLT A := (omega_lt hE H).trans (typein_lt_type _ c)
  obtain ⟨δ', κ', h1, h2, h3, h4, h5, f, h6, h7⟩ := image_normal hE hω hj (typein_lt_type _ c) (range_trans wf') hT cof H
  let e₀ : DIter hE H I ≃ T := Equiv.ofInjective (coll (dS hE H I) wf') (coll_inj wf' ext)
  refine ⟨δ', κ', cP wf', e₀.trans (Equiv.setCongr h2), h1, ?_, h3, h2 ▸ hT, h5, fun p q => (coll_mem wf' ext).symm, fun p => (coll_big wf' ext).symm, h4, f, ?_, fun x hx => ⟨(h6 x hx).1, (h6 x hx).2.1, fun n => ?_⟩, h7⟩
  rotate_left
  · exact Ordinal.toZFSet_injective ((h6 _ (typein_lt_type _ c)).2.1.symm.trans h4)
  · obtain ⟨l, k⟩ := image_add hE hj hx (h6 x hx).2.1 n
    exact Ordinal.toZFSet_injective ((h6 _ l).2.1.symm.trans k)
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

/-- **Theorem.** δ a limit, V is normal on κ for the sets and functions in L_δ[V], and the iterate along I is
well-founded. Then it is isomorphic to (L_δ'[V'], ∈, V') for a δ' ≥ δ for a limit δ' and a V' that is normal on some κ' < δ' for the
sets and functions in L_δ'[V']. -/
theorem iterate_level (wf : WellFounded (mem hE H I)) : ∃ (δ' κ' : Ordinal.{u}) (V' : Set ZFSet.{u}), Order.IsSuccLimit δ' ∧ typeLT A ≤ δ' ∧ κ' < δ' ∧
    NormalAt V' κ' δ' ∧ Nonempty (Str.Iso (dS hE H I) (levZ V' δ')) := by
  obtain ⟨δ', κ', V', e, h1, h2, h3, -, h4, h5, h6, -, -⟩ := iterate_map hE H I wf
  exact ⟨δ', κ', V', h1, h2, h3, h4, ⟨⟨e, h5, h6⟩⟩⟩

/-- **The length κ + ω is kept**: if δ = κ + ω, then δ' = κ' + ω for each structure as in `iterate_map`. -/
theorem length_add {δ δ' κ κ' : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}} (e : δ = κ + ω) (h0 : f κ = κ') (h1 : ∀ x < δ, f x < δ' ∧ ∀ n : ℕ, f (x + n) = f x + n) (h2 : ∀ x < δ', ∃ y < δ, x < f y)
    (mono : ∀ x y, x < y → y < δ → f x < f y) : δ' = κ' + ω := by
  subst e
  have κδ : κ < κ + ω := lt_add_of_pos_right _ omega0_pos
  have L : Order.IsSuccLimit (κ' + ω) := isSuccLimit_add _ isSuccLimit_omega0
  refine le_antisymm (le_of_forall_lt fun x hx => ?_) (le_of_forall_lt fun x hx => ?_)
  · obtain ⟨y, hy, l⟩ := h2 x hx
    obtain ⟨n, hn⟩ : ∃ n : ℕ, y < κ + n := by
      rcases lt_or_ge y κ with q | q
      · exact ⟨0, by simpa using q⟩
      · obtain ⟨z, rfl⟩ := exists_add_of_le q
        obtain ⟨n, rfl⟩ := lt_omega0.mp ((add_lt_add_iff_left κ).mp hy)
        exact ⟨n+1, (add_lt_add_iff_left κ).mpr (by exact_mod_cast Nat.lt_succ_self n)⟩
    have := mono y _ hn ((add_lt_add_iff_left κ).mpr (natCast_lt_omega0 n))
    rw [(h1 κ κδ).2 n, h0] at this
    exact (l.trans this).trans ((add_lt_add_iff_left κ').mpr (natCast_lt_omega0 n))
  · rcases lt_or_ge x κ' with q | q
    · exact q.trans (h0 ▸ (h1 κ κδ).1)
    · obtain ⟨z, rfl⟩ := exists_add_of_le q
      obtain ⟨n, rfl⟩ := lt_omega0.mp ((add_lt_add_iff_left κ').mp hx)
      rw [← h0, ← (h1 κ κδ).2 n]; exact (h1 _ ((add_lt_add_iff_left κ).mpr (natCast_lt_omega0 n))).1

end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
