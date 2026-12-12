import LogicUnity.CrossRepo.GlobalImage
import Proofs.Dec8.IV6PolynomialTermMoves

/-! Epsilon reassignments and agreement in the signed additive one-row language. -/
namespace LogicUnity.CrossRepo
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}

/-- One epsilon reassignment transports every signed matrix on a finite sample.
It fixes points whose support is fixed by the placement relation, and its
assignment can also be evaluated on any term supported by the chosen atoms. -/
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
  let G := F ∪ F.image nonEpsilonCap
  have inG : F ⊆ G := Finset.subset_union_left
  have capG (x : O) (hx : x ∈ F) : nonEpsilonCap x ∈ G :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  obtain ⟨E, g, gm, ge, placement, support, epsRow⟩ := move G
  let h := moveByEpsilon E g
  refine ⟨h, ?_, ?_, ?_, E, g, gm, ge, placement, fun x hx => support x (inG hx), rfl⟩
  · intro x hx fixed
    have xs := support x (inG hx)
    change moveByEpsilon E g x = x
    rw [moveByEpsilon_eval_total g xs]
    refine (EpsTerm.val_congr_support _ ?_).trans (EpsTerm.val_code x)
    intro i hi
    exact (dif_pos (xs hi)).trans (fixed i hi _ (placement ⟨i, xs hi⟩))
  · intro x hx eps
    let i : EpsilonAtom := ⟨x, eps⟩
    have iE : i ∈ E := by
      apply support x (inG hx)
      rw [show x = i.val from rfl, EpsTerm.code_eps]
      exact Finset.mem_singleton_self _
    have eq : h x = g ⟨i, iE⟩ := moveByEpsilon_atom ⟨i, iE⟩
    rw [eq]
    exact placement ⟨i, iE⟩
  · let src : {i : EpsilonAtom // i ∈ E} → O := fun a => a.val.val
    have sm : StrictMono src := fun _ _ lt => lt
    have se (a : {i : EpsilonAtom // i ∈ E}) : (ω : O)^src a = src a := a.val.property
    let term (x : O) (hx : x ∈ G) := (EpsTerm.code x).restrict E (support x hx)
    have orig (x : O) (hx : x ∈ G) : (term x hx).val src = x :=
      (EpsTerm.val_restrict Subtype.val _ _ _).trans (EpsTerm.val_code x)
    have moved (x : O) (hx : x ∈ G) : (term x hx).val g = h x :=
      (moveByEpsilon_apply (support x hx)).symm
    have valid (x : O) (hx : x ∈ G) : (term x hx).Valid src :=
      (EpsTerm.valid_restrict Subtype.val _ _ _).mpr (EpsTerm.code_valid x)
    have validMoved (x : O) (hx : x ∈ G) : (term x hx).Valid g :=
      EpsTerm.transfer_valid sm gm se ge _ (valid x hx)
    have order (x : O) (hx : x ∈ G) (y : O) (hy : y ∈ G) : x ≤ y ↔ h x ≤ h y :=
      moveByEpsilon_le_iff_of_support g gm ge (support x hx) (support y hy)
    have addition (x : O) (hx : x ∈ G) (y : O) (hy : y ∈ G) (z : O) (hz : z ∈ G) :
        x + y = z ↔ h x + h y = h z := by
      simpa only [orig, moved] using EpsTerm.sum_eq_transport sm gm se ge _ _ _
        (valid x hx) (valid y hy) (valid z hz) (validMoved x hx) (validMoved y hy) (validMoved z hz)
    have rowOne (x : O) (hx : x ∈ F) (y : O) (hy : y ∈ F) :
        R 1 x y ↔ R 1 (h x) (h y) := by
      by_cases eps : (ω : O)^x = x
      · exact epsRow x (inG hx) y (inG hy) eps
      have non : ¬ (term x (inG hx)).IsAtom := fun atom =>
        eps (by simpa only [orig] using (EpsTerm.isAtom_iff_epsilon se _ (valid x (inG hx))).mp atom)
      have nonMoved : (ω : O)^(h x) ≠ h x := fun epsMoved => non
        ((EpsTerm.isAtom_iff_epsilon ge _ (validMoved x (inG hx))).mpr
          (by simpa only [moved] using epsMoved))
      have cap := EpsTerm.cap_eq_transport sm gm se ge _ _
        (valid x (inG hx)) (valid _ (capG x hx))
        (validMoved x (inG hx)) (validMoved _ (capG x hx)) non
      have capMoved : h (nonEpsilonCap x) = nonEpsilonCap (h x) := by
        simpa only [moved] using (cap.mp (by simp only [orig])).symm
      exact tail_rowOne_of_cap_map hR (inG hx) (inG hy) (capG x hx) eps nonMoved order capMoved
    intro n v inside p scope
    have mem (i : ℕ) (hi : i < n) : v i ∈ G := inG (inside i hi)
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

end LogicUnity.CrossRepo
