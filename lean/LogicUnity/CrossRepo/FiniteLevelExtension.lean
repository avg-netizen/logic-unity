import LogicUnity.CrossRepo.ZetaExtension

/-! The exact target of the ordinary test is the supremum of the
finite level successors. A failure has a first finite successor step. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {R : Rows} {x y a b : O}

/-- Expose the supremum used inside Lineages' all_levels_reach_next.
Here the lower endpoint is arbitrary, even outside the intersection. -/
theorem next_intersection_iSup (hR : presents (· ≤ 1) true R) (x : O) :
    IsLeast (allEpsLevels R ∩ Set.Ioi x) (⨆ k, nextEpsLevel hR x k) := by
  let m := nextEpsLevel hR x
  have rise := nextEpsLevel_strictMono hR x
  have below (n : ℕ) : m n < ⨆ k, m k :=
    (rise (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup m (n+1))
  have lt := (nextEpsLevel_isLeast hR x 0).1.2.trans (below 0)
  refine ⟨⟨fun n => ?_,lt⟩,fun z hz => Ordinal.iSup_le fun n =>
    (nextEpsLevel_isLeast hR x n).2 ⟨hz.1 n,hz.2⟩⟩
  apply iv6_level_limit_closed hR n _ (zero_le.trans_lt lt)
  intro d hd
  obtain ⟨k,hk⟩ := Ordinal.lt_iSup_iff.mp hd
  exact ⟨_,below (max k n),hk.trans_le (rise.monotone (le_max_left _ _)),
    level_antitone R (le_max_right _ _) (nextEpsLevel_isLeast hR x _).1.1⟩

theorem first_target_iSup :
    enumOrd (allEpsLevels (canon (· ≤ 1) true)) (succ ω) =
      ⨆ k, nextEpsLevel (presents_canon (· ≤ 1) true) firstIncomingLimit k := by
  have ub : ¬ BddAbove (allEpsLevels Q) := by
    rintro ⟨p,hp⟩
    obtain ⟨t,pt,T⟩ := iv6_intersection_unbounded hQ le_rfl p
    exact pt.not_ge (hp T)
  refine IsLeast.unique ?_ (next_intersection_iSup hQ firstIncomingLimit)
  rw [firstIncomingLimit_eq_enumOrd]
  exact ⟨⟨enumOrd_mem ub _,enumOrd_strictMono ub (lt_succ _)⟩,
    fun _ h => enumOrd_succ_le ub h.1 h.2⟩

theorem finite_tuple_level (x : O) {m : ℕ} (w : Fin m → O)
    (hw : ∀ j, w j < ⨆ k, nextEpsLevel (presents_canon (· ≤ 1) true) x k) :
    ∃ k, ∀ j, w j < nextEpsLevel (presents_canon (· ≤ 1) true) x k := by
  choose k bound using fun j => Ordinal.lt_iSup_iff.mp (hw j)
  exact ⟨Finset.univ.sup k,fun j => (bound j).trans_le
    ((nextEpsLevel_strictMono hQ x).monotone (Finset.le_sup (f:=k) (Finset.mem_univ j)))⟩

theorem extension_iSup_iff (x : O) :
    let m := nextEpsLevel (presents_canon (· ≤ 1) true) x
    (GlobalExtensionTest x (⨆ k, m k) ↔ ∀ k, GlobalExtensionTest x (m k)) ∧
    (UniformExtensionTest x (⨆ k, m k) ↔ ∀ k, UniformExtensionTest x (m k)) := by
  intro m
  refine ⟨⟨fun H k n d l v w hv hw => H n d l v w hv
    (fun j => (hw j).trans_le (Ordinal.le_iSup m k)),?_⟩,
    ⟨fun H k n d v w hv hw => H n d v w hv (fun j => (hw j).trans_le
      (Ordinal.le_iSup m k)),?_⟩⟩
  · intro H n d l v w hv hw
    obtain ⟨k,hk⟩ := finite_tuple_level x w hw
    exact H k n d l v w hv hk
  · intro H n d v w hv hw
    obtain ⟨k,hk⟩ := finite_tuple_level x w hw
    exact H k n d v w hv hk

theorem first_source_iff_finite_levels (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) :
    a = firstIncomingLimit ↔ ∀ k, GlobalExtensionTest firstIncomingLimit
      (nextEpsLevel (presents_canon (· ≤ 1) true) firstIncomingLimit k) := by
  rw [first_source_eq_limit_iff hR P,first_target_iSup]
  exact (extension_iSup_iff _).1

/-- A negative answer is equivalent to an actual failed successor step.
The previous test here has the original quantifier order. -/
theorem first_source_gt_iff_failed_step (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) :
    let m := nextEpsLevel (presents_canon (· ≤ 1) true) firstIncomingLimit
    firstIncomingLimit < a ↔ ∃ k, GlobalExtensionTest firstIncomingLimit (m k) ∧
      ¬ZetaExtensionTest firstIncomingLimit (m (k+1)) := by
  intro m
  have X := firstIncomingLimit_least.1
  constructor
  · intro lt
    by_contra neg
    apply lt.ne'
    apply (first_source_iff_finite_levels hR P).mpr
    intro k
    induction k with
    | zero => exact (uniform_extension_next_epsilon X).globalTest
    | succ k ih => exact (zeta_extension_iff X).mpr (by_contra (fun h => neg ⟨k,ih,h⟩))
  rintro ⟨k,_,fail⟩
  exact lt_of_le_of_ne (first_additive_target_bounds hR P).1
    (fun e => fail ((zeta_extension_iff X).mp
      ((first_source_iff_finite_levels hR P).mp e.symm (k+1))))

/-- At every positive level the present prefix construction already
misses an atom below the ceiling. This does not refute extension. -/
theorem prefix_gap_at_positive_level (x : O) (k : ℕ) :
    zetaLimit x < nextEpsLevel (presents_canon (· ≤ 1) true) x (k+1) ∧
    ¬ ∃ p<x, ∃ r H, MovingPrefix p x r H ∧
      ∃ i : EpsilonAtom, i.val ≤ r ∧ H i.val = zetaLimit x := by
  have L := zetaLimit_least x
  refine ⟨?_,?_⟩
  · obtain ⟨Y,xy⟩ := (nextEpsLevel_isLeast hQ x (k+1)).1
    obtain ⟨_,c,C,reach⟩ := level_antitone Q (show 1 ≤ k+1 by omega) Y
    let y := nextEpsLevel hQ x (k+1)
    have yc : y<c := C.1.2
    have ep := level_epsilon 0 C.1.1
    have cp : IsPrincipal (·+·) c := ep ▸ isPrincipal_add_omega0_opow _
    have one : 1<c := one_lt_omega0.trans (omega_lt_of_epsilon ep)
    have cut := (epsilon_is_limit ep).isSuccPrelimit.succ_lt (cp (cp (cp yc yc) yc) one)
    have hit := rowOne_between hQ le_rfl
      (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_succ _)))) cut.le reach
    have ypos : 1<y := one_lt_omega0.trans (omega_lt_of_epsilon (level_epsilon _ Y))
    obtain ⟨d,dy,xd,dp,H⟩ := rowOne_scale_shortening hQ le_rfl
      (.sum (.sum .base .base) .base) ypos hit x xy
    change Q 1 d (d+d+d+1) at H
    have dc : d ≤ d+d+d := le_self_add.trans le_self_add
    have fix := epsilon_triple_necessary hQ le_rfl (zero_le.trans_lt xd)
      (rowOne_between hQ le_rfl dc (lt_add_one _).le H)
    have limit : ¬IsolatedZeta d := by
      intro iso
      exact (lt_add_one _).not_ge (((iso.exact hQ).2 _ (dc.trans (lt_add_one _).le)).mp H)
    exact (L.2 ⟨xd,fix,limit⟩).trans_lt dy
  rintro ⟨p,px,r,H,D,i,ir,eq⟩
  exact D.avoids px i ir (eq.symm ▸ ExposesZetaLimit.fixed L.1.1 L.1.2.1 L.1.2.2)

/-- A common induction step suffices without any uniform choice of
the first replacement across different first tuples. -/
theorem first_pair_of_uniform_step (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b)
    (step : ∀ k, UniformExtensionTest firstIncomingLimit
        (nextEpsLevel (presents_canon (· ≤ 1) true) firstIncomingLimit k) →
      UniformExtensionTest firstIncomingLimit
        (nextEpsLevel (presents_canon (· ≤ 1) true) firstIncomingLimit (k+1))) :
    a = firstIncomingLimit ∧
    b = enumOrd (allEpsLevels (canon (· ≤ 1) true)) (succ ω) := by
  have U (k : ℕ) : UniformExtensionTest firstIncomingLimit
      (nextEpsLevel hQ firstIncomingLimit k) := by
    induction k with
    | zero => exact uniform_extension_next_epsilon firstIncomingLimit_least.1
    | succ k ih => exact step k ih
  have eq := (first_source_iff_finite_levels hR P).mpr (fun k => (U k).globalTest)
  obtain ⟨i,ai,bi⟩ := first_additive_pair_enumOrd hR P
  have ub : ¬ BddAbove (allEpsLevels Q) := by
    rintro ⟨p,hp⟩
    obtain ⟨t,pt,T⟩ := iv6_intersection_unbounded hQ le_rfl p
    exact pt.not_ge (hp T)
  have idx := (enumOrd_strictMono ub).injective (ai.trans (eq.trans firstIncomingLimit_eq_enumOrd))
  exact ⟨eq,by rw [←idx,bi]⟩

end LogicUnity.CrossRepo
