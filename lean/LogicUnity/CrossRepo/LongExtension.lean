import LogicUnity.CrossRepo.PrincipalExtension

/-! The ordinary two-block test can be restricted to principal tuples
containing an epsilon atom with reach at least x past its double. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {x y : O}

def LongExtensionTest (x y : O) : Prop :=
  ∀ (n m l : ℕ) (v : ℕ → O) (w : Fin m → O), (∀ i<n,v i<x) →
    (∀ j,w j<y ∧ IsPrincipal (·+·) (w j)) →
    (∃ j, ∃ i ∈ (EpsTerm.code (w j)).support, x < i.val ∧ Q 1 i.val (i.val+i.val+x)) →
    ∃ f : Fin m → O, (∀ j,f j<x) ∧
      ∀ u : Fin l → O, ∃ g : Fin l → O,
        AgreeMatrices Q 1 true (l+(m+n)) (push l u (push m f v)) (push l g (push m w v))

theorem long_extension_iff (X : x ∈ incomingLimits) :
    GlobalExtensionTest x y ↔ LongExtensionTest x y := by
  have xp : IsPrincipal (·+·) x := X.1 ▸ isPrincipal_add_omega0_opow _
  rw [global_extension_iff_principal xp]
  refine ⟨fun H n m l v w hv hw _ => H n m l v w hv hw,?_⟩
  intro H n m l v w hv hw
  by_cases B : ∃ j, ∃ i ∈ (EpsTerm.code (w j)).support, x < i.val ∧ Q 1 i.val (i.val+i.val+x)
  · exact H n m l v w hv hw B
  have short (i : EpsilonAtom) (hi : i ∈ tupleSupport w) (xi : x < i.val) :
      ¬ Q 1 i.val (i.val+i.val+x) := by
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    exact fun H => B ⟨j,i,hj,xi,H⟩
  obtain ⟨f,hf,W⟩ := uniform_extension_short X n m v w hv short
  exact ⟨f,hf,W l⟩

theorem first_source_iff_long {R : Rows} {a b : O} (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) :
    a = firstIncomingLimit ↔ LongExtensionTest firstIncomingLimit
      (enumOrd (allEpsLevels (canon (· ≤ 1) true)) (succ ω)) :=
  (first_source_eq_limit_iff hR P).trans (long_extension_iff firstIncomingLimit_least.1)

theorem double_index_band_iff (X : x ∈ allEpsLevels (canon (· ≤ 1) true)) (xy : x<y)
    (upper : y ≤ ε_ (x+x)) :
    (GlobalExtensionTest x y ↔ x ∈ incomingLimits) ∧
    (UniformExtensionTest x y ↔ x ∈ incomingLimits) := by
  have fwd (H : GlobalExtensionTest x y) : x ∈ incomingLimits := by
    have next := (nextEpsLevel_isLeast hQ x 0).1.2
    exact (extension_band_iff X (lt_min xy next) (min_le_right _ _)).1.mp
      (fun n m l v w hv hw => H n m l v w hv (fun j => (hw j).trans_le (min_le_left _ _)))
  have rev (H : x ∈ incomingLimits) : UniformExtensionTest x y :=
    fun n m v w hv hw => uniform_extension_double_index H n m v w hv
      (fun j => (hw j).trans_le upper)
  exact ⟨⟨fwd,fun H => (rev H).globalTest⟩,⟨fun H => fwd H.globalTest,rev⟩⟩

/-- Both inequalities are strict. The upper endpoint can be any later
intersection point, even the very next one. -/
theorem double_index_location (X : x ∈ allEpsLevels (canon (· ≤ 1) true))
    (Y : y ∈ allEpsLevels (canon (· ≤ 1) true)) (xy : x<y) :
    nextEpsLevel (presents_canon (· ≤ 1) true) x 0 < ε_ (x+x) ∧ ε_ (x+x) < y := by
  have xe := level_one_fixed_index hQ (X 1)
  have ye := level_one_fixed_index hQ (Y 1)
  have m := (isNormal_veblen (1:O)).strictMono
  have one : 1<x := one_lt_omega0.trans (omega_lt_of_epsilon (X 0))
  have P : IsPrincipal (·+·) y := (level_epsilon 0 (Y 0)) ▸ isPrincipal_add_omega0_opow _
  exact ⟨((nextEpsLevel_isLeast hQ x 0).2 ⟨omega0_opow_epsilon (x+1),
    xe.symm.trans_lt (m (lt_add_one _))⟩).trans_lt (m (add_lt_add_right one x)),
    (m (P xy xy)).trans_eq ye⟩

/-- The lower bound concerns the maximum of a failing block.
A long atom can occur in any coordinate of that block. -/
theorem first_long_obstruction (X : x ∈ incomingLimits)
    (Y : IsLeast (allEpsLevels (canon (· ≤ 1) true) ∩ Set.Ioi x) y)
    (bad : ¬GlobalExtensionTest x y) :
    ∃ z < y, GlobalExtensionTest x z ∧ ¬GlobalExtensionTest x (succ z) ∧
      IsPrincipal (·+·) z ∧ ε_ (x+x) ≤ z ∧ ¬LongExtensionTest x (succ z) := by
  obtain ⟨z,zy,good,fail,pr,_⟩ := first_extension_obstruction X Y bad
  refine ⟨z,zy,good,fail,pr,?_,(long_extension_iff X).not.mp fail⟩
  by_contra! lt
  exact fail (fun n m l v w hv hw => (uniform_extension_double_index X).globalTest
    n m l v w hv (fun j => (lt_succ_iff.mp (hw j)).trans_lt lt))

end LogicUnity.CrossRepo
