import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapInner

/-!
# The iterates of L_δ[V] are well-founded for a measure that is normal only inside

`wf_inner`: **δ is a regular cardinal (in the universe), κ < δ, and V is a normal measure on κ for the sets and functions in L_δ[V]. Then all iterates of (L_δ[V], ∈, V) along well-orders
are well-founded.** Nothing is assumed of subsets of κ outside of L_δ[V].

Proof. If an iterate along a countable order J is not well-founded, there is a descending sequence of names, each with a tree in L_δ[V]. All of them are in one level, since δ is regular and
uncountable. So the relation on the names with trees in this level, an element of L_δ[V], is not well-founded, and by `inner_chain` it has a descending sequence in L_δ[V]. This contradicts
`no_inner_chain`.

`inner_unique`, `inner_two_kappas`, `inner_one_measure`: the theorems on two structures, without a hypothesis on the iterates.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

section Well
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {μ : Cardinal.{u}} (r : μ.IsRegular) (tA : typeLT A = μ.ord)

theorem left_mem {X : Set ZFSet.{u}} (t : Trans' X) {a b : ZFSet.{u}} (h : ZFSet.pair a b ∈ X) : a ∈ X := by
  have m1 : ({a} : ZFSet.{u}) ∈ X := t _ h _ (by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inl rfl)
  exact t _ m1 _ (ZFSet.mem_singleton.mpr rfl)

include r tA in
/-- **Well-foundedness from normality inside L_δ[V].** -/
theorem wf_inner (I : Type u) [LinearOrder I] [WellFoundedLT I] : WellFounded (SIter.mem hE H I) := by
  classical
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  let M := inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2
  have inf := kap_inf hE H
  have hμ : ℵ₀ < μ := by
    have h1 : ω < μ.ord := ((omega_lt_kap hE H).trans (typein_lt_type _ c)).trans_eq tA
    rw [← ord_aleph0] at h1; exact ord_lt_ord.mp h1
  refine siter_wf_of_countable hE H I fun J hJc => ?_
  have hJ : typeLT J < typeLT A := by
    rw [tA, lt_ord, card_type]
    exact hJc.le_aleph0.trans_lt hμ
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨g, hg⟩ => ?_⟩
  choose F hF using fun i => Quotient.exists_rep (g i)
  have step (i : ℕ) : Lg hE H J {s | (F (i+1)).1 s ∈ (F i).1 s} := by
    have : SIter.mem hE H J (g (i+1)) (g i) := hg i
    rw [← hF, ← hF] at this; exact this
  choose n f b hf ef using fun i => (F i).2
  -- finite supports, in increasing order
  let E (k : ℕ) : Finset J := (Finset.range (k+2)).biUnion fun i => Finset.univ.image (b i)
  let a (k : ℕ) : Fin (E k).card → J := (E k).orderEmbOfFin rfl
  have am (k) : StrictMono (a k) := ((E k).orderEmbOfFin rfl).strictMono
  have ar (k) (j : J) (hj : j ∈ E k) : ∃ i, a k i = j := by
    have : j ∈ range ((E k).orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hj
    exact this
  have ae' (k) (i) : a k i ∈ E k := Finset.orderEmbOfFin_mem _ _ _
  have bE (k i) (h : i < k+2) (l) : b i l ∈ E k := Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr h, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩
  have EE (k) (j) (hj : j ∈ E k) : j ∈ E (k+1) := by
    obtain ⟨i, h1, h2⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp h1).trans (Nat.lt_succ_self _)), h2⟩
  choose ρ₀ h₀ using fun k l => ar k _ (bE k k (by omega) l)
  choose ρ₁ h₁ using fun k l => ar k _ (bE k (k+1) (by omega) l)
  let f₀ (k) (t : Fin (E k).card → Iio c) : ZFSet.{u} := f k (t ∘ ρ₀ k)
  let f₁ (k) (t : Fin (E k).card → Iio c) : ZFSet.{u} := f (k+1) (t ∘ ρ₁ k)
  have hf₀ (k) : SFun V (f₀ k) := (hf k).reindex hV hE m _
  have hf₁ (k) : SFun V (f₁ k) := (hf (k+1)).reindex hV hE m _
  have v₀ (k) (s : J → Iio c) : f₀ k (s ∘ a k) = (F k).1 s := by
    rw [ef]; exact congrArg (f k) (funext fun l => congrArg s (h₀ k l))
  have v₁ (k) (s : J → Iio c) : f₁ k (s ∘ a k) = (F (k+1)).1 s := by
    rw [ef]; exact congrArg (f (k+1)) (funext fun l => congrArg s (h₁ k l))
  let R (k) : Set (Fin (E k).card → Iio c) := {t | f₁ k t ∈ f₀ k t}
  have hR (k) : NumR c (low (place c) V) (R k) := sfun_rel hV hE (F := ![f₁ k, f₀ k]) (Fin.forall_fin_two.mpr ⟨hf₁ k, hf₀ k⟩) (Q := fun v => v 0 ∈ v 1) fun b => Dl.mem 0 1
  have aeR (k) : M.ae {s : J → Iio c | s ∘ a k ∈ R k} := AE.mono (step k) fun s hs => by
    change f₁ k (s ∘ a k) ∈ f₀ k (s ∘ a k); rw [v₀, v₁]; exact hs
  choose Z hZ d z1 z2 z3 z4 using fun k => exists_tree hE H hJ r tA (hR k) (am k) (aeR k)
  choose x hx kx using fun k => img hE (sfun_pair hE H (pm_sfun hE H hJ (a k)) (hf₁ k)) (hR k) hV
  obtain ⟨x₀⟩ : Nonempty (Iio c) := by
    have := (aleph0_pos.trans_le inf).ne'
    exact Cardinal.mk_ne_zero_iff.mp this
  have hdm (k) := dm_lev hE H hJ (a k) x₀
  have ls : Order.IsSuccLimit (typeLT A) := tA ▸ isSuccLimit_ord r.aleph0_le
  let w (k) : ZFSet.{u} := tri (x k) (dm (a k)) (Z k)
  have hw (k) : w k ∈ Lev V (typeLT A) := pair_lim ls (pair_lim ls (hx k) (hdm k)) (hZ k)
  -- one level
  have sm : #(ULift.{u} ℕ) < μ := by rw [mk_uLift, mk_nat, lift_aleph0]; exact hμ
  obtain ⟨d₁, hd₁⟩ := small_lev r tA sm (fun k => w k.down) fun k => hw k.down
  obtain ⟨d₂, hd₂⟩ := small_lev (V := V) r tA sm (fun k => (place (d k.down)).toZFSet) fun k => (ord_mem _ _).mpr (typein_lt_type _ _)
  obtain ⟨d₃, B, hB, l₁, l₂, kB⟩ := lev_set (V := V) hE ![(place d₂).toZFSet] (Fin.forall_fin_one.mpr ((ord_mem _ _).mpr (typein_lt_type _ _))) d₁
  have l₂ : place d₂ < place d₃ := (ord_mem _ _).mp (l₂ 0)
  have tB : ∀ y ∈ B, ∀ z ∈ y, z ∈ B := fun y hy z hz => (kB z).mpr (lev_transitive _ _ ((kB y).mp hy) _ hz)
  have wB (k) : w k ∈ B := (kB _).mpr (lev_mono (l₁.le.trans (Order.le_succ _)) (hd₁ ⟨k⟩))
  have comp (x e Z : ZFSet.{u}) (h : tri x e Z ∈ B) : x ∈ B ∧ e ∈ B ∧ Z ∈ B ∧ ZFSet.pair x e ∈ B := by
    have tB' : Trans' {y | y ∈ B} := tB
    have h1 : ZFSet.pair x e ∈ B := left_mem tB' h
    exact ⟨left_mem tB' h1, right_mem tB' h1, right_mem tB' h, h1⟩
  have stw (k) : St V B (typeLT J).toZFSet (x k) (dm (a k)) (Z k) := by
    refine ⟨fun i hi => ?_, dm_fnt _, z1 k, fun q hq j hj dq => ?_, fun q hq fu => ?_⟩
    · obtain ⟨l, rfl⟩ := mem_dm.mp hi
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ _)
    · obtain ⟨X, hX, pX, k'⟩ := z3 k q hq j hj dq
      refine ⟨X, (kB X).mpr (lev_mono ?_ hX), pX, k'⟩
      exact ((((ord_mem _ _).mp (hd₂ ⟨k⟩)).trans l₂).le).trans (Order.le_succ _)
    · obtain ⟨t, ht, rfl⟩ := z4 k q hq fu
      exact ⟨f₁ k t, (kx k _).mpr ⟨t, ht, rfl⟩⟩
  have dsw (k) : Des (x (k+1)) (x k) := by
    intro q v q' v' h1 h2 ag
    obtain ⟨t, -, e⟩ := (kx k _).mp h1
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e
    obtain ⟨t', ht', e⟩ := (kx (k+1) _).mp h2
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e
    -- a common extension
    let s : J → Iio c := fun j => if h : j ∈ E (k+1) then t' (ar (k+1) j h).choose else x₀
    have st' : s ∘ a (k+1) = t' := by
      funext i
      change (if h : a (k+1) i ∈ E (k+1) then t' (ar (k+1) _ h).choose else x₀) = t' i
      rw [dif_pos (ae' _ i)]
      exact congrArg t' ((am (k+1)).injective (ar (k+1) _ (ae' _ i)).choose_spec)
    have st : s ∘ a k = t := by
      funext i
      obtain ⟨i', hi'⟩ := ar (k+1) (a k i) (EE k _ (ae' k i))
      have h1 := ag (place (a k i)).toZFSet (place (t i).1).toZFSet (place (t' i').1).toZFSet (pair_pm.mpr ⟨i, rfl, rfl⟩) (pair_pm.mpr ⟨i', by rw [hi'], rfl⟩)
      have h2 : t i = t' i' := Subtype.ext (place_inj (Ordinal.toZFSet_injective h1))
      rw [h2, ← st']; exact congrArg s hi'.symm
    have h3 : f₁ (k+1) t' ∈ f₀ (k+1) t' := ht'
    rw [← st, ← st', v₁, v₁]
    rwa [← st', v₁, v₀] at h3
  -- the relation
  obtain ⟨D, hD, kD⟩ := lev_sq (c := c) hE hB hB
  obtain ⟨Er, hEr, kE⟩ := sep_lev (c := c) hE ![B, (typeLT J).toZFSet] (Fin.forall_fin_two.mpr ⟨hB, (ord_mem _ _).mpr hJ⟩) hD bd_e
  have kE (p : ZFSet.{u}) : p ∈ Er ↔ p ∈ D ∧ ∃ x' e' Z' x e Z, p = ZFSet.pair (tri x' e' Z') (tri x e Z) ∧ (tri x' e' Z' ∈ B ∧ St V B (typeLT J).toZFSet x' e' Z') ∧
      (tri x e Z ∈ B ∧ St V B (typeLT J).toZFSet x e Z) ∧ Des x' x := (kE p).trans (and_congr_right fun _ => erel_iff comp)
  have nw : ¬ WellFounded fun y z : ZFSet.{u} => ZFSet.pair y z ∈ Er := fun wf =>
    (wellFounded_iff_isEmpty_descending_chain.mp wf).elim ⟨w, fun k => (kE _).mpr ⟨kD _ (wB _) _ (wB _), _, _, _, _, _, _, rfl, ⟨wB _, stw _⟩, ⟨wB _, stw _⟩, dsw k⟩⟩
  obtain ⟨W, hW, y, hy, kW⟩ := inner_chain hE hV r tA hμ hEr nw
  have dec (k) : ∃ x e Z, y k = tri x e Z ∧ tri x e Z ∈ B ∧ St V B (typeLT J).toZFSet x e Z := by
    obtain ⟨-, x', e', Z', x, e, Z, h1, -, h2, -⟩ := (kE _).mp (hy k)
    exact ⟨x, e, Z, (ZFSet.pair_inj.mp h1).2, h2⟩
  choose x' e' Z' h1 h2 h3 using dec
  refine no_inner_chain hE H r tA hJ hB hW x' e' Z' (fun z => (kW z).trans (exists_congr fun k => by rw [h1])) (fun k => comp _ _ _ (h2 k)) h3 fun k => ?_
  obtain ⟨-, x1, e1, Z1, x2, e2, Z2, h4, -, -, h5⟩ := (kE _).mp (hy k)
  obtain ⟨h6, h7⟩ := ZFSet.pair_inj.mp h4
  rw [h1] at h6 h7
  obtain ⟨rfl, -, -⟩ := tri_inj h6
  obtain ⟨rfl, -, -⟩ := tri_inj h7
  exact h5

include r tA in
theorem wf_inner_ord (I : Type u) [LinearOrder I] [WellFoundedLT I] : WellFoundedLT (OI hE H I) := wf_ord hE H I (wf_inner hE H r tA I)

/-! ### Two structures -/

variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))
variable {μ' : Cardinal.{u}} (r' : μ'.IsRegular) (tB : typeLT B = μ'.ord)

include r tA hE' H' r' tB in
/-- **Two measures, κ ≤ κ', that are normal only for the sets in L_δ[V] and L_δ'[V'].** δ and δ' are regular cardinals above 2^θ, θ = (2^κ')⁺. -/
theorem inner_two_kappas {θ : Cardinal.{u}} (eθ : θ = Order.succ (2 ^ #(Iio c'))) (le : place c ≤ place c') (h1 : 2 ^ θ < μ) (h2 : 2 ^ θ < μ') :
    ∃ (_ : ∀ a : Stage θ, WellFoundedLT (OI hE H (Iio a))) (a : Stage θ), kp hE H a = place c' ∧ Same (place c') (vv hE H a) V' (dl hE H a) (typeLT B) := by
  have w1 := fun a : Stage θ => wf_inner_ord hE H r tA (Iio a)
  have w2 := fun a : Stage θ => wf_inner_ord hE' H' r' tB (Iio a)
  exact ⟨w1, two_kappas_explicit hE H hE' H' eθ le (by rw [tA]; exact ord_le_ord.mpr (Order.succ_le_of_lt h1)) (by rw [tB]; exact ord_le_ord.mpr (Order.succ_le_of_lt h2))⟩

include hE H r tA hE' H' r' tB in
/-- **Uniqueness for one κ.** -/
theorem inner_unique (ec : place c = place c') (h1 : (2 : Cardinal.{u}) ^ Order.succ ((2 : Cardinal.{u}) ^ #(Iio c)) < μ) (h2 : (2 : Cardinal.{u}) ^ Order.succ ((2 : Cardinal.{u}) ^ #(Iio c)) < μ') : Same (place c) V V' (typeLT A) (typeLT B) := by
  have w1 := fun a : Stage (Order.succ (2 ^ #(Iio c))) => wf_inner_ord hE H r tA (Iio a)
  have w2 := fun a : Stage (Order.succ (2 ^ #(Iio c))) => wf_inner_ord hE' H' r' tB (Iio a)
  exact measure_unique_explicit hE H hE' H' ec rfl (by rw [tA]; exact ord_le_ord.mpr (Order.succ_le_of_lt h1)) (by rw [tB]; exact ord_le_ord.mpr (Order.succ_le_of_lt h2))

end Well

/-- **Uniqueness for all levels.** κ is an ordinal, and V, V' are normal measures on κ for the sets and functions in all levels L_δ[V], L_δ'[V']. Then L_d[V] = L_d[V'] for every ordinal d, and
V and V' have the same elements in it. (Jech, Set Theory, Theorem 19.14(ii), for levels.) -/
theorem inner_one_measure {κ : Ordinal.{u}} {V V' : Set ZFSet.{u}} (H : ∀ δ, NormalAt V κ δ) (H' : ∀ δ, NormalAt V' κ δ) (d : Ordinal.{u}) :
    Lev V d = Lev V' d ∧ ∀ y ∈ Lev V d, y ∈ V ↔ y ∈ V' := by
  let μ : Cardinal.{u} := Order.succ (max (max d.card ℵ₀) (max κ.card ((2 : Cardinal.{u}) ^ Order.succ ((2 : Cardinal.{u}) ^ κ.card))))
  have i0 : ℵ₀ ≤ max (max d.card ℵ₀) (max κ.card ((2 : Cardinal.{u}) ^ Order.succ ((2 : Cardinal.{u}) ^ κ.card))) := (le_max_right _ _).trans (le_max_left _ _)
  have r : μ.IsRegular := isRegular_succ i0
  let A := μ.ord.ToType
  have tA : typeLT A = μ.ord := type_toType _
  have hE : Ample (typeLT A) := by rw [tA]; exact ample_card (i0.trans_lt (Order.lt_succ _))
  have dA : d ≤ typeLT A := by rw [tA]; exact (lt_ord.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _))).le
  obtain ⟨c, hc⟩ := place_onto (A := A) (o := κ) (by rw [tA, lt_ord]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ _))
  have big : (2 : Cardinal.{u}) ^ Order.succ ((2 : Cardinal.{u}) ^ #(Iio c)) < μ := by rw [card_place, hc]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ _)
  have s := inner_unique (c := c) (c' := c) hE (hc ▸ H _) r tA hE (hc ▸ H' _) r tA rfl big big
  exact ⟨s.2.2 d dA dA, fun y hy => s.2.1 y (lev_mono dA hy)⟩

end Stg
end LogicUnity.CrossRepo.MainCoitPart
