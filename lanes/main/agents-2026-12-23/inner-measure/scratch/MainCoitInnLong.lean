import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnNormal

/-!
# Long structures

The statements of `Short` need only that θ is larger than the number of functions on Ω in the structure; δ may be larger than θ.
`inner_long`: the iterate is at least as long as δ. So `inner_level`: for an ample δ the sets of the iterate, up to δ, are those of
L_δ over the club filter on θ. `normal_long`: with a normal measure on all subsets this occurs with δ above θ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel (Lev cls os)
open MainCoit (Stage clubs)
open SubtleOmega (NormalMeasure)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-- An ample ordinal is a closed limit of closed ordinals. -/
theorem Ample.limC {E : Ordinal.{u}} (hE : Ample E) (h0 : 0 < E) : LimC E :=
  ⟨hE.closed h0, fun x hx => by obtain ⟨c, h1, h2, h3⟩ := hE.lt_closed hx; exact ⟨c, h1, h2, h3⟩⟩

section
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})}
variable (hδ : LimC (typeLT A)) (m : IsMeasure c U)

theorem pos_type (c : A) : 0 < typeLT A := lt_of_le_of_lt zero_le (typein_lt_type (α := A) (· < ·) c)

include hδ in
theorem numF_const (a : A) : NumF c U fun _ : Fin 0 → Iio c => a := by
  obtain ⟨d, d', hd, hd', h, hbd, hdd, l⟩ := two_closed (c := c) hδ ![place a] (Fin.forall_fin_one.mpr (typein_lt_type _ a))
  obtain ⟨b, h1, h2⟩ := fn_num (U := U) (f := fun _ : Fin 0 → Iio c => a) hd h hd' hdd (.const (hbd 0)) fun _ => rfl
  exact ⟨b, h1.trans l, h2⟩

/-- **The iterate is at least as long as δ.** -/
theorem inner_long (I : Type u) [LinearOrder I] [WellFoundedLT I] [WellFoundedLT ((innerShort hδ m).Iter I)] :
    typeLT A ≤ typeLT ((innerShort hδ m).Iter I) := by
  let L := innerShort hδ m
  have nm (a : A) : (fun _ : I → Iio c => a) ∈ L.names I := ⟨0, fun _ => a, Fin.elim0, numF_const hδ a, rfl⟩
  have st : StrictMono fun a : A => L.el _ (nm a) := fun a b l => L.el_lt.mpr (ae_of_forall _ fun _ => l)
  exact Ordinal.type_le_iff'.mpr ⟨(OrderEmbedding.ofStrictMono _ st).ltEmbedding⟩

/-- **The iterate of L_δ[U] along θ has the sets of L_δ[C_θ]**, up to δ. δ is ample, θ is regular, uncountable and larger than the
number of functions on Ω in the structure, and the iterate is well-ordered. δ may be larger than θ. -/
theorem inner_level (hA : Ample (typeLT A)) {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    (small : (inner (hA.limC (pos_type c)) m).size < θ) [WellFoundedLT ((innerShort (hA.limC (pos_type c)) m).Iter (Stage θ))] (X : Set Ordinal.{u}) :
    (∃ q : (innerShort (hA.limC (pos_type c)) m).Iter (Stage θ), place q < typeLT A ∧ place '' {p | (innerShort (hA.limC (pos_type c)) m).C' p q} = X) ↔
      ∃ b < typeLT A, X ⊆ Iio b ∧ os b X ∈ Lev (cls (clubs θ)) (typeLT A) :=
  (innerShort (hA.limC (pos_type c)) m).iterate_sets r h small (innerShort_obeys (hA.limC (pos_type c)) m) hA (inner_long (hA.limC (pos_type c)) m _) X

/-- `inner_initial` with the weaker condition on θ. -/
theorem inner_initial_of_size {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {U' : Set (Set Ordinal.{u})}
    (hδ' : LimC (typeLT B)) (m' : IsMeasure c' U')
    {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : (inner hδ m).size < θ) (hB : (inner hδ' m').size < θ)
    [WellFoundedLT ((innerShort hδ m).Iter (Stage θ))] [WellFoundedLT ((innerShort hδ' m').Iter (Stage θ))] :
    (∃ e : InitialSeg ((· < ·) : (innerShort hδ m).Iter (Stage θ) → (innerShort hδ m).Iter (Stage θ) → Prop)
        ((· < ·) : (innerShort hδ' m').Iter (Stage θ) → (innerShort hδ' m').Iter (Stage θ) → Prop),
      (∀ p q, (innerShort hδ m).C' p q ↔ (innerShort hδ' m').C' (e p) (e q)) ∧
        ∀ q, (innerShort hδ m).P' q ↔ (innerShort hδ' m').P' (e q)) ∨
    ∃ e : InitialSeg ((· < ·) : (innerShort hδ' m').Iter (Stage θ) → (innerShort hδ' m').Iter (Stage θ) → Prop)
        ((· < ·) : (innerShort hδ m).Iter (Stage θ) → (innerShort hδ m).Iter (Stage θ) → Prop),
      (∀ p q, (innerShort hδ' m').C' p q ↔ (innerShort hδ m).C' (e p) (e q)) ∧
        ∀ q, (innerShort hδ' m').P' q ↔ (innerShort hδ m).P' (e q) :=
  (innerShort hδ m).initial_or (innerShort hδ' m') r h hA hB (innerShort_obeys hδ m) (innerShort_obeys hδ' m')

/-- The structure has at most as many functions as there are on Ω. -/
theorem inner_size_le : (inner hδ m).size ≤ #(Σ n : ℕ, (Fin n → Iio c) → Iio c) :=
  Cardinal.mk_le_of_injective (f := fun x : Σ n, (inner hδ m).fn n => (⟨x.1, x.2.1⟩ : Σ n : ℕ, (Fin n → Iio c) → Iio c)) (by
    rintro ⟨n, f, hf⟩ ⟨n', f', hf'⟩ e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.mp e
    obtain rfl := eq_of_heq e
    rfl)
end

/-- A normal measure along an isomorphism of orders. -/
def _root_.LogicUnity.CrossRepo.SubtleOmega.NormalMeasure.along {Ω Λ : Type u} [LinearOrder Ω] [LinearOrder Λ]
    (W : NormalMeasure Ω) (e : Ω ≃o Λ) : NormalMeasure Λ where
  U := W.U.map e
  tail a := by
    refine Ultrafilter.mem_map.mpr (Filter.mem_of_superset (W.tail (e.symm a)) fun x hx => ?_)
    exact e.symm_apply_lt.mp hx
  countable H h := Ultrafilter.mem_map.mpr (by
    rw [preimage_iInter]; exact W.countable _ fun n => Ultrafilter.mem_map.mp (h n))
  diag H h := Ultrafilter.mem_map.mpr (by
    refine Filter.mem_of_superset (W.diag (fun a => e ⁻¹' H (e a)) fun a => Ultrafilter.mem_map.mp (h _)) fun x hx a ha => ?_
    have := hx (e.symm a) (e.symm_apply_lt.mpr ha)
    rwa [mem_preimage, e.apply_symm_apply] at this)

/-- **The hypotheses of `inner_level` can be met with an ample δ above θ**, if some well-order Ω has a normal measure on all its
subsets. (The iterates are well-ordered by `ofNormal_wellFounded`.) -/
theorem normal_long {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (W : NormalMeasure Ω) :
    ∃ (θ : Cardinal.{u}) (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (W' : NormalMeasure (Iio c))
      (hA : LimC (typeLT A)), Nonempty (Ω ≃o Iio c) ∧ θ.IsRegular ∧ ℵ₀ < θ ∧ θ.ord < typeLT A ∧ Ample (typeLT A) ∧
        (inner hA (ofNormal W')).size < θ := by
  let S := max (max #(Σ n : ℕ, (Fin n → Ω) → Ω) #Ω) ℵ₀
  let θ := Order.succ S
  let E := (Order.succ θ).ord
  have hS : S < θ := Order.lt_succ _
  have h : ℵ₀ < θ := (le_max_right _ _).trans_lt hS
  have aE : Ample E := ample_card (h.trans (Order.lt_succ _))
  have tE : typeLT E.ToType = E := Ordinal.type_toType E
  have lt : typeLT Ω < typeLT E.ToType := by
    rw [tE, lt_ord, card_type]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (hS.trans (Order.lt_succ _))
  obtain ⟨c, hc⟩ := place_onto lt
  obtain ⟨r⟩ := Ordinal.type_eq.mp (show typeLT Ω = typeLT (Iio c) from hc.symm)
  let e : Ω ≃o Iio c := OrderIso.ofRelIsoLT r
  have aA : Ample (typeLT E.ToType) := tE.symm ▸ aE
  refine ⟨θ, E.ToType, inferInstance, inferInstance, c, W.along e, aA.limC (pos_type c), ⟨e⟩,
    isRegular_succ (le_max_right _ _), h, ?_, aA, ?_⟩
  · rw [tE]; exact ord_lt_ord.mpr (Order.lt_succ _)
  · refine (inner_size_le _ _).trans_lt (lt_of_le_of_lt ?_ hS)
    refine le_trans (le_of_eq ?_) ((le_max_left _ _).trans (le_max_left _ _))
    exact Cardinal.mk_congr (Equiv.sigmaCongrRight fun n =>
      Equiv.arrowCongr (Equiv.arrowCongr (Equiv.refl _) e.symm.toEquiv) e.symm.toEquiv)

end LogicUnity.CrossRepo.MainCoitPart
