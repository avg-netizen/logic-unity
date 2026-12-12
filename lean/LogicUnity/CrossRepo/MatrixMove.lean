import LogicUnity.CrossRepo.GlobalImage
import LogicUnity.CrossRepo.IV6EpsTermCapComparisons
import Proofs.Dec8.IV6PolynomialTermMoves

/-! Epsilon reassignments and agreement in the signed additive one-row language. -/
namespace LogicUnity.CrossRepo
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}

/-- One epsilon reassignment transports every signed matrix on a finite sample.
It fixes points whose support is fixed by the placement relation, and its
assignment can also be evaluated on any term supported by the chosen atoms. -/
theorem agreeMatrices_of_sample_move {R : Rows} (F : Finset O) (L : O → O → Prop)
    (hR : presents (· ≤ 1) true R)
    (move : ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
      StrictMono g ∧ (∀ i, (ω : O)^g i = g i) ∧ (∀ i, L i.val.val (g i)) ∧
      (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
      (∀ x ∈ F, ∀ y ∈ F, (ω : O)^x = x →
        (R 1 x y ↔ R 1 (moveByEpsilon E g x) (moveByEpsilon E g y)))) :
    ∃ h : O → O,
      (∀ x ∈ F, (∀ i ∈ (EpsTerm.code x).support, ∀ y, L i.val y → y = i.val) → h x = x) ∧
      (∀ x ∈ F, (ω : O)^x = x → L x (h x)) ∧
      (∀ (n : ℕ) (v : ℕ → O), (∀ i < n, v i ∈ F) → AgreeMatrices R 1 true n v (h ∘ v)) ∧
      (∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
        StrictMono g ∧ (∀ i, (ω : O)^g i = g i) ∧ (∀ i, L i.val.val (g i)) ∧
        (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧ h = moveByEpsilon E g) := by
  obtain ⟨E, g, gm, ge, placement, support, epsRow⟩ := move
  let h := moveByEpsilon E g
  refine ⟨h, ?_, ?_, ?_, E, g, gm, ge, placement, support, rfl⟩
  · intro x hx fixed
    have xs := support x hx
    change moveByEpsilon E g x = x
    rw [moveByEpsilon_eval_total g xs]
    refine (EpsTerm.val_congr_support _ ?_).trans (EpsTerm.val_code x)
    intro i hi
    exact (dif_pos (xs hi)).trans (fixed i hi _ (placement ⟨i, xs hi⟩))
  · intro x hx eps
    let i : EpsilonAtom := ⟨x, eps⟩
    have iE : i ∈ E := by
      apply support x hx
      rw [show x = i.val from rfl, EpsTerm.code_eps]
      exact Finset.mem_singleton_self _
    have eq : h x = g ⟨i, iE⟩ := moveByEpsilon_atom ⟨i, iE⟩
    rw [eq]
    exact placement ⟨i, iE⟩
  · let src : {i : EpsilonAtom // i ∈ E} → O := fun a => a.val.val
    have sm : StrictMono src := fun _ _ lt => lt
    have se (a : {i : EpsilonAtom // i ∈ E}) : (ω : O)^src a = src a := a.val.property
    let term (x : O) (hx : x ∈ F) := (EpsTerm.code x).restrict E (support x hx)
    have orig (x : O) (hx : x ∈ F) : (term x hx).val src = x :=
      (EpsTerm.val_restrict Subtype.val _ _ _).trans (EpsTerm.val_code x)
    have moved (x : O) (hx : x ∈ F) : (term x hx).val g = h x :=
      (moveByEpsilon_apply (support x hx)).symm
    have valid (x : O) (hx : x ∈ F) : (term x hx).Valid src :=
      (EpsTerm.valid_restrict Subtype.val _ _ _).mpr (EpsTerm.code_valid x)
    have validMoved (x : O) (hx : x ∈ F) : (term x hx).Valid g :=
      EpsTerm.transfer_valid sm gm se ge _ (valid x hx)
    have order (x : O) (hx : x ∈ F) (y : O) (hy : y ∈ F) : x ≤ y ↔ h x ≤ h y :=
      moveByEpsilon_le_iff_of_support g gm ge (support x hx) (support y hy)
    have addition (x : O) (hx : x ∈ F) (y : O) (hy : y ∈ F) (z : O) (hz : z ∈ F) :
        x + y = z ↔ h x + h y = h z := by
      simpa only [orig, moved] using EpsTerm.sum_eq_transport sm gm se ge _ _ _
        (valid x hx) (valid y hy) (valid z hz) (validMoved x hx) (validMoved y hy) (validMoved z hz)
    have rowOne (x : O) (hx : x ∈ F) (y : O) (hy : y ∈ F) :
        R 1 x y ↔ R 1 (h x) (h y) := by
      by_cases eps : (ω : O)^x = x
      · exact epsRow x hx y hy eps
      have non : ¬ (term x hx).IsAtom := fun atom =>
        eps (by simpa only [orig] using (EpsTerm.isAtom_iff_epsilon se _ (valid x hx)).mp atom)
      have nonMoved : (ω : O)^(h x) ≠ h x := fun epsMoved => non
        ((EpsTerm.isAtom_iff_epsilon ge _ (validMoved x hx)).mpr
          (by simpa only [moved] using epsMoved))
      rw [rowOne_iff_nonEpsilonCap hR eps,rowOne_iff_nonEpsilonCap hR nonMoved]
      refine and_congr (order _ hx _ hy) ?_
      simpa only [orig,moved] using epsTerm_non_epsilon_cap_compares sm gm se ge _ _
        (valid x hx) (valid y hy) (validMoved x hx) (validMoved y hy) non
    intro n v inside p scope
    have mem (i : ℕ) (hi : i < n) : v i ∈ F := inside i hi
    induction p with
    | eqn i j =>
      have ij := order _ (mem i scope.1) _ (mem j scope.2)
      have ji := order _ (mem j scope.2) _ (mem i scope.1)
      exact ⟨fun eq => congrArg h eq,
        fun eq => le_antisymm (ij.mpr eq.le) (ji.mpr eq.ge)⟩
    | le i j => exact order _ (mem i scope.1) _ (mem j scope.2)
    | row k i j =>
      change (k ≤ 1 ∧ R k (v i) (v j)) ↔ (k ≤ 1 ∧ R k (h (v i)) (h (v j)))
      apply and_congr_right
      intro hk
      interval_cases k
      · rw [hR.1, hR.1]
        exact order _ (mem i scope.1) _ (mem j scope.2)
      · exact rowOne _ (inside i scope.1) _ (inside j scope.2)
    | add i j l =>
      exact and_congr Iff.rfl (addition _ (mem i scope.1) _ (mem j scope.2.1) _ (mem l scope.2.2))
    | neg p ih => exact not_congr (ih scope)
    | conj p q ihp ihq => exact and_congr (ihp scope.1) (ihq scope.2)

theorem agreeMatrices_of_epsilon_move {R : Rows} (F : Finset O) (L : O → O → Prop)
    (hR : presents (· ≤ 1) true R)
    (move : ∀ G : Finset O, ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
      StrictMono g ∧ (∀ i, (ω : O)^g i = g i) ∧ (∀ i, L i.val.val (g i)) ∧
      (∀ x ∈ G, (EpsTerm.code x).support ⊆ E) ∧
      (∀ x ∈ G, ∀ y ∈ G, (ω : O)^x = x →
        (R 1 x y ↔ R 1 (moveByEpsilon E g x) (moveByEpsilon E g y)))) :
    ∃ h : O → O,
      (∀ x ∈ F, (∀ i ∈ (EpsTerm.code x).support, ∀ y, L i.val y → y = i.val) → h x = x) ∧
      (∀ x ∈ F, (ω : O)^x = x → L x (h x)) ∧
      (∀ (n : ℕ) (v : ℕ → O), (∀ i < n, v i ∈ F) → AgreeMatrices R 1 true n v (h ∘ v)) ∧
      (∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
        StrictMono g ∧ (∀ i, (ω : O)^g i = g i) ∧ (∀ i, L i.val.val (g i)) ∧
        (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧ h = moveByEpsilon E g) := by
  exact agreeMatrices_of_sample_move F L hR (move F)

end LogicUnity.CrossRepo
