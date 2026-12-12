import LogicUnity.CrossRepo.LevelCore

/-! Finite epsilon reassignments give downward signed realizations of
order-one additive diagrams. -/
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
    (moveByEpsilon_lt_iff_of_support g gm ge (supports _ (fG j)) (supports _ (fG k))).mp (hf.1.1 h)
  have qadd (j k l : Fin m) : f j + f k = f l ↔ q j + q k = q l := by
    simpa only [vf, qval] using EpsTerm.sum_eq_transport sm gm se ge _ _ _
      (tf _ (fG j)) (tf _ (fG k)) (tf _ (fG l)) (tg _ (fG j)) (tg _ (fG k)) (tg _ (fG l))
  have qzero (j : Fin m) : f j = 0 ↔ q j = 0 := by
    rw [← vf _ (fG j), ← qval j, EpsTerm.val_zero_iff se (tf _ (fG j)),
      EpsTerm.val_zero_iff ge (tg _ (fG j))]
  have ord (x : O) (hx : x ∈ G) (y : O) (hy : y ∈ G) :
      x ≤ y ↔ moveByEpsilon E g x ≤ moveByEpsilon E g y :=
    moveByEpsilon_le_iff_of_support g gm ge (supports x hx) (supports y hy)
  have qrow (j k : Fin m) : R 1 (f j) (f k) ↔ R 1 (q j) (q k) := by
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
    exact tail_rowOne_of_cap_map hR (fG j) (fG k) (capG j) eps nonq ord capq
  have realizes : RealizesSigned R 1 true d q := by
    refine ⟨qm, ?_, (signedDiagram_exact.mpr ⟨?_, fun _ => ⟨fun j => (qzero j).symm,
      fun j k l => (qadd j k l).symm⟩⟩).trans hf.1.2.2⟩
    · rintro _ _ ⟨j, rfl⟩ hd
      have prep : IsPrincipal (· + ·) (f j) → IsPrincipal (· + ·) (q j) := by
        simpa only [vf, qval] using principal_term_image se ge (tf _ (fG j)) (tg _ (fG j))
      have notPrincipal : ¬ IsPrincipal (· + ·) (f j) := by
        intro hp
        obtain ⟨a, b, aj, bj, sum⟩ := hd
        exact (prep hp aj bj).ne sum
      obtain ⟨a, aj, b, bj, sum⟩ := exists_lt_add_of_not_isPrincipal_add notPrincipal
      have reflected : ∃ a b, a < f j ∧ b < f j ∧ a + b = f j := ⟨a, b, aj, bj, sum⟩
      obtain ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, hk, hl, sum⟩ := hf.1.2.1 rfl _ ⟨j, rfl⟩ reflected
      exact ⟨q k, ⟨k, rfl⟩, q l, ⟨l, rfl⟩, qm (hf.1.1.lt_iff_lt.mp hk),
        qm (hf.1.1.lt_iff_lt.mp hl), (qadd k l j).mp sum⟩
    · intro k j l
      have hk : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by omega
      rcases hk with hk | hk
      · rw [hk, hR.1, hR.1]
        exact (ord _ (fG j) _ (fG l)).symm
      · rw [hk]
        exact (qrow j l).symm
  have qle (j : Fin m) : q j ≤ f j := by
    exact (qval j).symm.le.trans (((T (f j) (fG j)).val_mono_atoms down).trans_eq (vf _ (fG j)))
  have muE : (ω : O)^epsilonIntersectionMin = epsilonIntersectionMin :=
    level_epsilon _ ((iv6_intersection_min (presents_canon (· ≤ 1) true) le_rfl).choose_spec.1 0)
  have qi : q i < epsilonIntersectionMin := by
    rw [← qval i]
    exact EpsTerm.val_lt_epsilon_of_support muE _ (tg _ (fG i)) (fun a _ => small a)
  exact (congrFun (hf.2 q realizes qle) i) ▸ qi

end LogicUnity.CrossRepo
