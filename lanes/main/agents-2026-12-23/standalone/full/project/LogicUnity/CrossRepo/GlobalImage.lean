-- Origin: logic-unity, module LogicUnity.CrossRepo.GlobalImage; 140 of 155 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-11.
import Mathlib.Tactic
import Proofs.Dec8.IV6AdmissibleFiniteMatching
import Proofs.Dec9.IV6EpsilonGrowthPlan
import Proofs.N61.CoreExtraction

/-! # GlobalImage

5 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo:
`sourceCore_one_subset_of_global_epsilon_move`.
-/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8

open scoped Ordinal Classical

private abbrev O := Ordinal.{0}

universe u

private theorem principal_term_image {ι : Type u} {f g : ι → O}
    (fe : ∀ i, (ω : O)^f i = f i) (ge : ∀ i, (ω : O)^g i = g i)
    {t : EpsTerm ι} (tf : t.Valid f) (tg : t.Valid g)
    (hp : IsPrincipal (· + ·) (t.val f)) : IsPrincipal (· + ·) (t.val g) := by
  by_cases h : t = .zero
  · subst t
    exact fun _ _ hz _ => (hz.not_ge zero_le).elim
  have vf := EpsTerm.view fe tf h
  have vg := EpsTerm.view ge tg h
  obtain zero | ⟨e, power⟩ := isPrincipal_add_iff_zero_or_omega0_opow.mp hp
  · exact ((EpsTerm.val_pos_of_ne_zero fe tf h).ne' zero).elim
  have eq : (ω : O)^t.head.val f * t.coeff + t.tail.val f = ω^e * (1 : ℕ) + 0 := by
    simpa only [Nat.cast_one, mul_one, add_zero] using vf.shape.symm.trans power.symm
  obtain ⟨_, one, tz⟩ := (eq_omega_terms vf.coeff_pos Nat.one_pos vf.tail_lt
    (opow_pos e omega0_pos)).mp eq
  have gz : t.tail.val g = 0 := (EpsTerm.val_zero_iff ge vg.tail_ok).mpr
    ((EpsTerm.val_zero_iff fe vf.tail_ok).mp tz)
  simpa only [vg.shape, one, Nat.cast_one, mul_one, gz, add_zero] using
    (isPrincipal_add_omega0_opow (t.head.val g))

theorem moveByEpsilon_le_self_of_down {E : Finset EpsilonAtom}
    {g : {i : EpsilonAtom // i ∈ E} → O} (down : ∀ i, g i ≤ i.val.val)
    {x : O} (xs : (EpsTerm.code x).support ⊆ E) : moveByEpsilon E g x ≤ x := by
  rw [moveByEpsilon_apply xs]
  have h := ((EpsTerm.code x).restrict E xs).val_mono_atoms down
  exact h.trans_eq ((EpsTerm.val_restrict Subtype.val _ _ _).trans (EpsTerm.val_code x))

/-- Transport a signed additive diagram by a downward epsilon reassignment.
The ordinary first row is transported from its epsilon-source tests and arithmetic caps.
The caller supplies agreement with that first row and preservation of the other rows. -/
theorem signed_realizes_of_epsilon_move {R S : Rows} {n m : ℕ}
    {d : SignedDiagram n m} {f : Fin m → O} (hf : RealizesSigned R n true d f)
    (hS : presents (· ≤ 1) true S)
    {G : Finset O} (fG : ∀ j, f j ∈ G) (capG : ∀ j, nonEpsilonCap (f j) ∈ G)
    {E : Finset EpsilonAtom} {g : {i : EpsilonAtom // i ∈ E} → O}
    (gm : StrictMono g) (ge : ∀ i, (ω : O)^g i = g i)
    (down : ∀ i, g i ≤ i.val.val) (supports : ∀ x ∈ G, (EpsTerm.code x).support ⊆ E)
    (epsRow : ∀ x ∈ G, ∀ y ∈ G, (ω : O)^x = x →
      (S 1 x y ↔ S 1 (moveByEpsilon E g x) (moveByEpsilon E g y)))
    (one : ∀ j k, R 1 (f j) (f k) ↔ S 1 (f j) (f k))
    (oneImage : ∀ j k, R 1 (moveByEpsilon E g (f j)) (moveByEpsilon E g (f k)) ↔
      S 1 (moveByEpsilon E g (f j)) (moveByEpsilon E g (f k)))
    (rows : ∀ (k : Fin (n + 1)), (k : ℕ) ≠ 1 → ∀ j l,
      R k (f j) (f l) ↔ R k (moveByEpsilon E g (f j)) (moveByEpsilon E g (f l))) :
    RealizesSigned R n true d (moveByEpsilon E g ∘ f) ∧ moveByEpsilon E g ∘ f ≤ f := by
  let src : {i : EpsilonAtom // i ∈ E} → O := fun a => a.val.val
  have sm : StrictMono src := fun _ _ h => h
  have se (a : {i : EpsilonAtom // i ∈ E}) : (ω : O)^src a = src a := a.val.property
  let T (x : O) (hx : x ∈ G) := (EpsTerm.code x).restrict E (supports x hx)
  have vf (x : O) (hx : x ∈ G) : (T x hx).val src = x :=
    (EpsTerm.val_restrict Subtype.val _ _ _).trans (EpsTerm.val_code x)
  have tf (x : O) (hx : x ∈ G) : (T x hx).Valid src :=
    (EpsTerm.valid_restrict Subtype.val _ _ _).mpr (EpsTerm.code_valid x)
  have tg (x : O) (hx : x ∈ G) : (T x hx).Valid g :=
    EpsTerm.transfer_valid sm gm se ge _ (tf x hx)
  let q := moveByEpsilon E g ∘ f
  have qval (j : Fin m) : (T (f j) (fG j)).val g = q j :=
    (moveByEpsilon_apply (supports _ (fG j))).symm
  have qm : StrictMono q := fun j k h =>
    (moveByEpsilon_lt_iff_of_support g gm ge (supports _ (fG j)) (supports _ (fG k))).mp (hf.1 h)
  have qadd (j k l : Fin m) : f j + f k = f l ↔ q j + q k = q l := by
    simpa only [vf, qval] using EpsTerm.sum_eq_transport sm gm se ge _ _ _
      (tf _ (fG j)) (tf _ (fG k)) (tf _ (fG l)) (tg _ (fG j)) (tg _ (fG k)) (tg _ (fG l))
  have qzero (j : Fin m) : f j = 0 ↔ q j = 0 := by
    rw [← vf _ (fG j), ← qval j, EpsTerm.val_zero_iff se (tf _ (fG j)),
      EpsTerm.val_zero_iff ge (tg _ (fG j))]
  have ord (x : O) (hx : x ∈ G) (y : O) (hy : y ∈ G) :
      x ≤ y ↔ moveByEpsilon E g x ≤ moveByEpsilon E g y :=
    moveByEpsilon_le_iff_of_support g gm ge (supports x hx) (supports y hy)
  have qrow (j k : Fin m) : S 1 (f j) (f k) ↔ S 1 (q j) (q k) := by
    by_cases eps : (ω : O)^(f j) = f j
    · exact epsRow _ (fG j) _ (fG k) eps
    have non : ¬ (T (f j) (fG j)).IsAtom := fun a =>
      eps (by simpa only [vf] using (EpsTerm.isAtom_iff_epsilon se _ (tf _ (fG j))).mp a)
    have nonq : (ω : O)^(q j) ≠ q j := fun a => non
      ((EpsTerm.isAtom_iff_epsilon ge _ (tg _ (fG j))).mpr (by simpa only [qval] using a))
    have cap := (EpsTerm.cap_eq_transport sm gm se ge _ _ (tf _ (fG j)) (tf _ (capG j))
      (tg _ (fG j)) (tg _ (capG j)) non).mp (by simp only [vf])
    have capq : moveByEpsilon E g (nonEpsilonCap (f j)) = nonEpsilonCap (q j) := by
      rw [moveByEpsilon_apply (supports _ (capG j))]
      simpa only [qval] using cap.symm
    exact tail_rowOne_of_cap_map hS (fG j) (fG k) (capG j) eps nonq ord capq
  have realizes : RealizesSigned R n true d q := by
    refine ⟨qm, ?_, (signedDiagram_exact.mpr ⟨?_, fun _ => ⟨fun j => (qzero j).symm,
      fun j k l => (qadd j k l).symm⟩⟩).trans hf.2.2⟩
    · rintro _ _ ⟨j, rfl⟩ hd
      have prep : IsPrincipal (· + ·) (f j) → IsPrincipal (· + ·) (q j) := by
        simpa only [vf, qval] using principal_term_image se ge (tf _ (fG j)) (tg _ (fG j))
      have notPrincipal : ¬ IsPrincipal (· + ·) (f j) := by
        intro hp
        obtain ⟨a, b, aj, bj, sum⟩ := hd
        exact (prep hp aj bj).ne sum
      obtain ⟨a, aj, b, bj, sum⟩ := exists_lt_add_of_not_isPrincipal_add notPrincipal
      have reflected : ∃ a b, a < f j ∧ b < f j ∧ a + b = f j := ⟨a, b, aj, bj, sum⟩
      obtain ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, hk, hl, sum⟩ := hf.2.1 rfl _ ⟨j, rfl⟩ reflected
      exact ⟨q k, ⟨k, rfl⟩, q l, ⟨l, rfl⟩, qm (hf.1.lt_iff_lt.mp hk),
        qm (hf.1.lt_iff_lt.mp hl), (qadd k l j).mp sum⟩
    · intro k j l
      by_cases hk : (k : ℕ) = 1
      · rw [hk]
        exact ((one j l).trans ((qrow j l).trans (oneImage j l).symm)).symm
      · exact (rows k hk j l).symm
  exact ⟨realizes, fun j => moveByEpsilon_le_self_of_down down (supports _ (fG j))⟩

/-- A global downward epsilon reassignment that preserves all epsilon
source tests confines every signed minimal realization below the first
point in all IV-6 levels. -/
theorem sourceCore_one_subset_of_global_epsilon_move {R : Rows}
    (hR : presents (· ≤ 1) true R)
    (hmove : ∀ F : Finset O, ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
      StrictMono g ∧ (∀ i, (ω : O)^g i = g i) ∧ (∀ i, g i < epsilonIntersectionMin) ∧
      (∀ i, g i ≤ i.val.val) ∧ (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
      (∀ x ∈ F, ∀ y ∈ F, (ω : O)^x = x →
        (R 1 x y ↔ R 1 (moveByEpsilon E g x) (moveByEpsilon E g y)))) :
    sourceCore 1 true R ⊆ Set.Iio epsilonIntersectionMin := by
  rintro _ ⟨m, d, f, hf, i, rfl⟩
  let F := Finset.univ.image f
  let G := F ∪ F.image nonEpsilonCap
  obtain ⟨E, g, gm, ge, small, down, supports, epsRow⟩ := hmove G
  have fG (j : Fin m) : f j ∈ G :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have capG (j : Fin m) : nonEpsilonCap (f j) ∈ G :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  let q := moveByEpsilon E g ∘ f
  obtain ⟨realizes, qle⟩ := signed_realizes_of_epsilon_move hf.1 hR fG capG gm ge down
    supports epsRow (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (by
      intro k hk j l
      have zero : (k : ℕ) = 0 := by omega
      rw [zero, hR.1, hR.1]
      exact moveByEpsilon_le_iff_of_support g gm ge (supports _ (fG j)) (supports _ (fG l)))
  let src : {i : EpsilonAtom // i ∈ E} → O := fun a => a.val.val
  let T := (EpsTerm.code (f i)).restrict E (supports _ (fG i))
  have tg : T.Valid g := EpsTerm.transfer_valid (f := src) (fun _ _ h => h) gm
    (fun a => a.val.property) ge T
    ((EpsTerm.valid_restrict Subtype.val _ _ _).mpr (EpsTerm.code_valid (f i)))
  have muE : (ω : O)^epsilonIntersectionMin = epsilonIntersectionMin :=
    level_epsilon _ ((iv6_intersection_min (presents_canon (· ≤ 1) true) le_rfl).choose_spec.1 0)
  have qi : q i < epsilonIntersectionMin := by
    change moveByEpsilon E g (f i) < _
    rw [moveByEpsilon_apply (supports _ (fG i))]
    exact EpsTerm.val_lt_epsilon_of_support muE T tg (fun a _ => small a)
  exact (congrFun (hf.2 q realizes qle) i) ▸ qi

end LogicUnity.CrossRepo
