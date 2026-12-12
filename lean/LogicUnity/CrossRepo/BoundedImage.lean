import LogicUnity.CrossRepo.WitnessHeight

/-! Signed minimal realizations through the first proper second-row target. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true

/-- The interval below the first source can be lowered below the first
incoming limit, preserving the two endpoint anchors and ordinary epsilon-source tests. -/
def BoundedEpsilonMoves (a b : O) : Prop :=
  ∀ F : Finset O, ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
    StrictMono g ∧ (∀ i, (ω : O)^g i = g i) ∧ (∀ i, g i ≤ i.val.val) ∧
      (∀ i, i.val.val < a → g i < firstIncomingLimit) ∧
      (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
      moveByEpsilon E g a = a ∧ moveByEpsilon E g b = b ∧
      (∀ x ∈ F, ∀ y ∈ F, (ω : O)^x = x →
        (Q 1 x y ↔ Q 1 (moveByEpsilon E g x) (moveByEpsilon E g y)))

private theorem eq_atoms_of_eq_val {ι : Type*} [DecidableEq ι] {f g : ι → O}
    {t : EpsTerm ι} (tf : t.Valid f) (tg : t.Valid g) (eq : t.val f = t.val g) :
    ∀ i ∈ t.support, f i = g i := by
  induction t with
  | zero => simp [EpsTerm.support]
  | eps i =>
    intro j hj
    have ji : j = i := Finset.mem_singleton.mp hj
    exact ji ▸ eq
  | node e n r he hr =>
    have parts := (eq_omega_terms tf.2.2.1 tg.2.2.1 tf.2.2.2.1 tg.2.2.2.1).mp eq
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact he tf.1 tg.1 parts.1 i hi
    · exact hr tf.2.1 tg.2.1 parts.2.2 i hi

private theorem atom_fixed_of_move_fixed {E : Finset EpsilonAtom}
    {g : {i : EpsilonAtom // i ∈ E} → O} (gm : StrictMono g) (ge : ∀ i, (ω : O)^g i = g i)
    {x : O} (xs : (EpsTerm.code x).support ⊆ E) (fixed : moveByEpsilon E g x = x)
    {i : EpsilonAtom} (hi : i ∈ (EpsTerm.code x).support) : g ⟨i, xs hi⟩ = i.val := by
  let t := EpsTerm.code x
  let total := totalEpsilonMove E g
  have agree (j : {i : EpsilonAtom // i ∈ E}) : total j.val = g j := by
    simp [total, totalEpsilonMove, j.property]
  have tv : t.Valid total := by
    apply (EpsTerm.valid_restrict total t E xs).mp
    rw [show (fun j : {i : EpsilonAtom // i ∈ E} => total j.val) = g from funext agree]
    exact EpsTerm.transfer_valid (f := fun j => j.val.val) (fun _ _ h => h) gm
      (fun j => j.val.property) ge _ ((EpsTerm.valid_restrict Subtype.val t E xs).mpr (EpsTerm.code_valid x))
  have eq : t.val total = t.val Subtype.val :=
    (moveByEpsilon_eval_total g xs).symm.trans (fixed.trans (EpsTerm.val_code x).symm)
  exact (agree ⟨i, xs hi⟩).symm.trans (eq_atoms_of_eq_val tv (EpsTerm.code_valid x) eq i hi)

variable {R : Rows} {a b : O}

/-- A signed minimal realization through b uses no epsilon atom in [λ,a),
even in coordinates at or above a. -/
theorem witnessedBelow_support_avoids_gap (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b)
    (hrow : ∀ x y : O, x < y → y ≤ b → (R 2 x y ↔ x = a ∧ y = b))
    (hmove : BoundedEpsilonMoves a b) {x : O} (hx : x ∈ witnessedBelow R b)
    {i : EpsilonAtom} (hi : i ∈ (EpsTerm.code x).support) (ia : i.val < a) :
    i.val < firstIncomingLimit := by
  obtain ⟨m, d, f, hf, bound, j, rfl⟩ := hx
  let F := Finset.univ.image f
  let G := insert a (insert b (F ∪ F.image nonEpsilonCap))
  obtain ⟨E, g, gm, ge, down, low, supports, fixa, fixb, epsRow⟩ := hmove G
  have fG (k : Fin m) : f k ∈ G := by
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  have capG (k : Fin m) : nonEpsilonCap (f k) ∈ G := by
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))))
  let q := moveByEpsilon E g ∘ f
  have sameOrder {x y : O} (hx : x ∈ G) (hy : y ∈ G) :
      x ≤ y ↔ moveByEpsilon E g x ≤ moveByEpsilon E g y :=
    moveByEpsilon_le_iff_of_support g gm ge (supports _ hx) (supports _ hy)
  have sameLT {x y : O} (hx : x ∈ G) (hy : y ∈ G) :
      x < y ↔ moveByEpsilon E g x < moveByEpsilon E g y :=
    moveByEpsilon_lt_iff_of_support g gm ge (supports _ hx) (supports _ hy)
  have sameEq {x y : O} (hx : x ∈ G) (hy : y ∈ G) :
      x = y ↔ moveByEpsilon E g x = moveByEpsilon E g y := by
    simp only [le_antisymm_iff, sameOrder hx hy, sameOrder hy hx]
  have qbound (k : Fin m) : q k ≤ b :=
    (moveByEpsilon_le_self_of_down down (supports _ (fG k))).trans (bound k)
  have rowTwo {x y : O} (hy : y ≤ b) :
      R 2 x y ↔ x = y ∨ (x < y ∧ x = a ∧ y = b) := by
    constructor
    · intro edge
      rcases (presented_row_le hR le_rfl edge).eq_or_lt with eq | lt
      · exact Or.inl eq
      · exact Or.inr ⟨lt, (hrow x y lt hy).mp edge⟩
    · rintro (rfl | ⟨lt, eq⟩)
      · exact row_reflexive hR (by decide : 0 < 2) le_rfl _
      · exact (hrow x y lt hy).mpr eq
  have two (k l : Fin m) : R 2 (f k) (f l) ↔ R 2 (q k) (q l) := by
    rw [rowTwo (bound l), rowTwo (qbound l)]
    have aG : a ∈ G := Finset.mem_insert_self _ _
    have bG : b ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have qa : f k = a ↔ q k = a := by simpa only [fixa, q, Function.comp_apply] using sameEq (fG k) aG
    have qb : f l = b ↔ q l = b := by simpa only [fixb, q, Function.comp_apply] using sameEq (fG l) bG
    exact or_congr (sameEq (fG k) (fG l)) (and_congr (sameLT (fG k) (fG l)) (and_congr qa qb))
  obtain ⟨realizes, qle⟩ := signed_realizes_of_epsilon_move hf.1
    (presents_canon (· ≤ 1) true) fG capG gm ge down supports epsRow
    (fun k l => additive_agreement_to_target hR P _ (bound l) (f k))
    (fun k l => additive_agreement_to_target hR P _ (qbound l) (q k)) (by
      intro k hk u v
      have hv : (k : ℕ) = 0 ∨ (k : ℕ) = 2 := by omega
      rcases hv with h | h
      · rw [h, hR.1, hR.1]
        exact sameOrder (fG u) (fG v)
      · rw [h]
        exact two u v)
  have fixed : q j = f j := congrFun (hf.2 q realizes qle) j
  have fixedAtom := atom_fixed_of_move_fixed gm ge (supports _ (fG j)) fixed hi
  exact fixedAtom ▸ low ⟨i, supports _ (fG j) hi⟩ ia

/-- The first incoming limit is the exact cutoff for bounded witnesses
strictly below the first proper second-row source. -/
theorem witnessedBelow_inter_Iio (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b)
    (hrow : ∀ x y : O, x < y → y ≤ b → (R 2 x y ↔ x = a ∧ y = b))
    (hmove : BoundedEpsilonMoves a b) :
    witnessedBelow R b ∩ Set.Iio a = Set.Iio firstIncomingLimit := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx, xa⟩
    have small := EpsTerm.val_lt_epsilon_of_support firstIncomingLimit_least.1.1
      (EpsTerm.code x) (EpsTerm.code_valid x) (fun i hi =>
        witnessedBelow_support_avoids_gap hR P hrow hmove hx hi
          ((EpsTerm.atom_le_val _ (EpsTerm.code_valid x) hi).trans_lt
            ((EpsTerm.val_code x).symm ▸ xa)))
    change x < firstIncomingLimit
    simpa only [EpsTerm.val_code] using small
  · intro x hx
    exact ⟨witnessed_initial hR P hx, hx.trans_le (first_additive_target_bounds hR P).1⟩

end LogicUnity.CrossRepo
