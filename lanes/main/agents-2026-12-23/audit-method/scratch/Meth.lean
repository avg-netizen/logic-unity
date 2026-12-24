import LogicUnity.CrossRepo.RoadWeakBaseLinTree
import LogicUnity.CrossRepo.RoadWeakBaseFinLinStd
import LogicUnity.CrossRepo.RoadWeakBaseLinKt
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Uni LogicUnity.CrossRepo.WeakBase.Syn
/-! audit-method: tests of `Df`. -/
section
variable {K K' : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Prop}
/-- The meaning determines the sentence up to provable equivalence: it does not matter how the formula was found. -/
theorem df_unique (κ : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => K 𝔐) (κ' : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => K 𝔐) : Prv RCA (κ.φ ⟺ κ'.φ) := (κ.iff κ').prv fun _ _ => Iff.rfl
/-- Derivable iff true in all models of the lowest universe. -/
theorem df_prv_iff (κ : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => K 𝔐) : Prv RCA κ.φ ↔ ∀ (𝔐 : Model.{0}) [RCA0 𝔐], K 𝔐 :=
  ⟨fun h 𝔐 r => (κ.tru_iff 𝔐).mp (h.sound 𝔐 (rca_iff.mpr r)), κ.prv⟩
/-- With the hypothesis as an additional axiom. -/
theorem df_ded (κ : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => K 𝔐) (δ : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => K' 𝔐) (h : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], K 𝔐 → K' 𝔐) : Prv (RCA ∪ {κ.φ}) δ.φ :=
  prv_iff.{0}.mpr fun 𝔐 m => by
    haveI := rca_iff.mp fun φ p => m φ (.inl p); exact (δ.tru_iff 𝔐).mpr (h 𝔐 ((κ.tru_iff 𝔐).mp (m _ (.inr rfl))))
end
/-- WARNING: a family that does not speak about the model has a formula too, 0 = 0 or its negation. So the family must be read, `Df` alone does not say that a sentence is about the numbers of the model. -/
noncomputable example (p : Prop) : Df (n := 0) (k := 0) fun _ _ _ _ => p := by classical exact .prop p
/-- `Df` is a real restriction: a family with a formula has the same truth value in models that satisfy the same sentences. -/
theorem df_elem {K : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Prop} (κ : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => K 𝔐) (𝔐 𝔑 : Model.{0}) [RCA0 𝔐] [RCA0 𝔑] (e : ∀ φ : Sentence, Tru 𝔐 φ ↔ Tru 𝔑 φ) : K 𝔐 ↔ K 𝔑 :=
  (κ.tru_iff 𝔐).symm.trans ((e _).trans (κ.tru_iff 𝔑))
/-- What dKT says, with no auxiliary notion for sequences. -/
theorem dKT_says (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 dKT.φ ↔ ∀ G : Set 𝔐.N, ∀ g : IsFun G, (∀ n, Tr (sig4 : 𝔐.N) sig4 (g.val n)) → ∃ i j, i < j ∧ Emb (g.val i) (g.val j) := dKT.tru_iff 𝔐
/-- The hypothesis is not false in ℕ, and the domain is not empty in any model: with a relation that never holds the statement fails. -/
theorem dKT_std : Tru standard dKT.φ := (dKT.tru_iff standard).mpr (Std.kt_std.mpr LogicUnity.CrossRepo.PointerCover.Stack.Four.wqo)
theorem dom_ne (𝔐 : Model.{0}) [RCA0 𝔐] : ¬ GoodPairs {t : 𝔐.N | Tr (sig4 : 𝔐.N) sig4 t} (fun _ _ => False) := fun h => by
  have f : IsFun (relSet fun _ y : 𝔐.N => y = atom 0) := ⟨relSet_mem (by rdd), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  obtain ⟨_, _, _, h⟩ := h _ f fun n => by
    have : f.val n = atom 0 := mem_relSet (R := fun _ y : 𝔐.N => y = atom 0).mp (f.pair_val n)
    rw [this]; exact tr_atom.mpr lt_sig4.1
  exact h
/-- The two sentences for KT(Σ) are provably equivalent. -/
theorem kt_two : Prv RCA (dKT.φ ⟺ ktSent) := df_unique dKT dKt
#print axioms kt_two
#print axioms df_unique
#print axioms df_prv_iff
#print axioms df_ded
#print axioms dKT_says
#print axioms dKT_std
#print axioms dom_ne
