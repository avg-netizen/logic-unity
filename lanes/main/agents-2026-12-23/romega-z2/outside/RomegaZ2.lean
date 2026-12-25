import SigmaPath
import LogicUnity.CrossRepo.RoadRomegaPlainProof

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14 (see
`zfc-total-f/outside/OutsideBridge.lean` and `zfc-theorem-one/outside/OrdinalZ2.lean`).

**The ordinal of Z₂ and the cores of the patterns of resemblance.** `Z2BM4.z2Ordinal` is defined in the outside project z2_eq_bm4, commit fd800ecc:
the supremum of the order types of the arithmetical, decidable linear orders on ℕ whose minimum principle has a derivation from Z₂. The theorem of
that project is that it is the order type of the generated Bashicu matrices. In our library: these matrices embed into the cores
(`RoadRomegaPlainProof`), with the cores as defined in `RoadOrderThreePlain` and `RoadRomegaPlain`.

* `z2_le_orders`: |Z₂| is at most each upper bound of the order types of the cores of Rₙ⁺, n ∈ ℕ;
* `z2_lt_romega`: |Z₂| is smaller than the order type of the core of R_ω, with and without addition;
* `z2_le_coreFin`: |Z₂| is at most that of the core of R_ω when each finite set is compared for finitely many relations;
* `z2_le_values`: |Z₂| is at most the supremum of the order types of the values of the pure patterns of order N;
* `no_proof`: if all cores of Rₙ⁺ can be mapped, keeping the order, into the relation of one arithmetical formula, then Z₂ with all true Σ¹₁ sentences
  does not derive that this relation is well-founded. -/
namespace QiOutside

open LogicUnity LogicUnity.CrossRepo LogicUnity.CrossRepo.PatMat Ordinal
open LogicUnity.OrderThree (Ord)
open LogicUnity.Strength (HasType hasType_unique)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (FormulaR sentence)

/-- The order type of all standard matrices, as defined in `RoadStrengthPlain`, is the ordinal of Z₂. -/
theorem z2_matrices : HasType Romega.MatAllLt Z2BM4.z2Ordinal := z2_hunter ▸ Romega.matAll_type

/-- **|Z₂| and the cores of Rₙ⁺.** -/
theorem z2_le_orders {Λ : Ord} (h : ∀ n κ, HasType (fun x y : OrderThree.Core n true => x < y) κ → κ ≤ Λ) : Z2BM4.z2Ordinal ≤ Λ := by
  obtain ⟨σ, hσ, H⟩ := Romega.allOrders
  exact hasType_unique z2_matrices hσ ▸ H Λ h

/-- The same with the types of the library: |Z₂| ≤ sup over n. -/
theorem z2_le_sup_core : Z2BM4.z2Ordinal ≤ ⨆ n, Proofs.N61.canonicalCoreType n true := z2_hunter ▸ Romega.type_le_sup_core

/-- **|Z₂| is smaller than the order type of the core of R_ω, with and without addition.** -/
theorem z2_lt_romega (plus : Bool) : ∃ κ, HasType (fun x y : Romega.Core plus => x < y) κ ∧ Z2BM4.z2Ordinal < κ := by
  obtain ⟨σ, κ, hσ, hκ, l⟩ := Romega.allRows plus
  exact ⟨κ, hκ, hasType_unique z2_matrices hσ ▸ l⟩

/-- When each finite set is compared for finitely many relations only. -/
theorem z2_le_coreFin (plus : Bool) : ∃ κ, HasType (fun x y : Romega.CoreFin plus => x < y) κ ∧ Z2BM4.z2Ordinal ≤ κ := by
  obtain ⟨σ, κ, hσ, hκ, l⟩ := Romega.finRows plus
  exact ⟨κ, hκ, hasType_unique z2_matrices hσ ▸ l⟩

/-- **|Z₂| and the pure patterns of order N**: κ_N is the order type of the values of the patterns of order N in R_ω. -/
theorem z2_le_values : Z2BM4.z2Ordinal ≤ ⨆ N, Proofs.N61.canonicalAnswer N := z2_hunter ▸ type_all_le

/-- **No proof in Z₂.** A formula φ, arithmetical, such that each core of Rₙ⁺ has a map into the numbers that takes < to the relation of φ. -/
theorem no_proof {φ : FormulaR} (ar : Arithmetic φ)
    (h : ∀ n, ∃ f : OrderThree.Core n true → ℕ, ∀ x y, x < y → Rel fullModel φ (f x) (f y)) :
    ¬ Nonempty (HilbertDerivation (Plus fun s => Sigma11 s ∧ s.TrueIn fullModel) [] (sentence φ)) := by
  rintro ⟨D⟩
  obtain ⟨o, ho, bd⟩ := bounded_of_true_sigma ar D
  have lim : o + 1 < Z2BM4.z2Ordinal := by
    rw [z2_hunter, type_all] at ho ⊢
    obtain ⟨N, hN⟩ := Ordinal.lt_iSup_iff.1 ho
    exact ((Order.add_one_le_of_lt hN).trans_lt (type_mono (Nat.lt_succ_self N))).trans_le (Ordinal.le_iSup (fun N => type (StdLt N)) _)
  refine lim.not_ge (z2_le_orders fun n κ ⟨e⟩ => ?_)
  obtain ⟨f, hf⟩ := h n
  have low : ∀ i : Ord, ∀ hi : i < κ, i ≤ (bd (f (e.symm ⟨i, hi⟩))).choose.rank := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi
      refine le_of_forall_lt fun j hj => ?_
      have hj' : j < κ := hj.trans hi
      exact (ih j hj hj').trans_lt (Acc.rank_lt_of_rel (bd (f (e.symm ⟨i, hi⟩))).choose (hf _ _ (e.symm.map_rel_iff.2 hj)))
  exact le_of_forall_lt fun i hi => ((low i hi).trans (bd _).choose_spec).trans_lt (lt_add_one o)

end QiOutside

#print axioms QiOutside.z2_le_orders
#print axioms QiOutside.z2_lt_romega
#print axioms QiOutside.z2_le_coreFin
#print axioms QiOutside.z2_le_values
#print axioms QiOutside.no_proof
