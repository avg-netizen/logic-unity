import LogicUnity.CrossRepo.LongExtension
import LogicUnity.CrossRepo.PrefixCriterion

/-! Uniform extension up to the first accumulation of epsilon fixed
points, and a hereditary restriction on the full first-source test. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {x y : O}

/-- No bound on the size of the tuple, or on the later challenge. -/
theorem uniform_extension_of_no_exposure (X : x ∈ incomingLimits)
    (n m : ℕ) (v : ℕ → O) (w : Fin m → O) (hv : ∀ i<n,v i<x)
    (ok : ∀ i ∈ tupleSupport w, ¬ExposesZetaLimit x i.val) :
    ∃ f : Fin m → O, (∀ j,f j<x) ∧
      ∀ (l : ℕ) (u : Fin l → O), ∃ g : Fin l → O,
        AgreeMatrices Q 1 true (l+(m+n)) (push l u (push m f v)) (push l g (push m w v)) := by
  have co := incomingLimits_iff.mp X
  have J := all_levels_limit_closed (iv6_level_limit_closed hQ) x co.1 co.2
  obtain ⟨z,zx,place⟩ := prefix_cover_of_no_exposure J _ ok
  have bound : max z ((Finset.range n).sup v) < x := max_lt zx
    ((Finset.sup_lt_iff co.1).mpr (fun _ h => hv _ (Finset.mem_range.mp h)))
  obtain ⟨p,px,zp,P⟩ := co.2 _ bound
  obtain ⟨r,H,D,rx,_,cover⟩ := place p (level_one_fixed_index hQ (P 1))
    ((le_max_left _ _).trans_lt zp) px
  have up : p ∈ unboundedRowOne Q := iv6_all_levels_eq_unbounded hQ ▸ P
  have ux : x ∈ unboundedRowOne Q := iv6_all_levels_eq_unbounded hQ ▸ J
  apply uniform_extension_of_prefix (J 0) D.le rx D.low _
    (raise_moving_prefix hQ up ux D) n m v w _ cover
  · intro i hi j hj ij
    exact D.mono (a:=⟨i,hi.1⟩) (b:=⟨j,hj.1⟩) ij
  · intro i hi
    exact (Finset.le_sup (f:=v) (Finset.mem_range.mpr hi)).trans_lt
      ((le_max_right _ _).trans_lt zp)

theorem uniform_extension_zeta_limit (X : x ∈ incomingLimits) :
    UniformExtensionTest x (zetaLimit x) := by
  intro n m v w hv hw
  apply uniform_extension_of_no_exposure X n m v w hv
  intro i hi e
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
  have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hj
  rw [EpsTerm.val_code] at le
  exact (le.trans_lt (hw j)).not_ge e.bound

theorem zeta_limit_band_iff (X : x ∈ allEpsLevels (canon (· ≤ 1) true)) (xy : x<y)
    (upper : y ≤ zetaLimit x) :
    (GlobalExtensionTest x y ↔ x ∈ incomingLimits) ∧
    (UniformExtensionTest x y ↔ x ∈ incomingLimits) := by
  have fwd (H : GlobalExtensionTest x y) : x ∈ incomingLimits := by
    have next := (nextEpsLevel_isLeast hQ x 0).1.2
    exact (extension_band_iff X (lt_min xy next) (min_le_right _ _)).1.mp
      (fun n m l v w hv hw => H n m l v w hv (fun j => (hw j).trans_le (min_le_left _ _)))
  have rev (H : x ∈ incomingLimits) : UniformExtensionTest x y :=
    fun n m v w hv hw => uniform_extension_zeta_limit H n m v w hv
      (fun j => (hw j).trans_le upper)
  exact ⟨⟨fwd,fun H => (rev H).globalTest⟩,⟨fun H => fwd H.globalTest,rev⟩⟩

def ZetaExtensionTest (x y : O) : Prop :=
  ∀ (n m l : ℕ) (v : ℕ → O) (w : Fin m → O), (∀ i<n,v i<x) →
    (∀ j,w j<y ∧ IsPrincipal (·+·) (w j)) →
    (∃ i ∈ tupleSupport w, ExposesZetaLimit x i.val) →
    ∃ f : Fin m → O, (∀ j,f j<x) ∧
      ∀ u : Fin l → O, ∃ g : Fin l → O,
        AgreeMatrices Q 1 true (l+(m+n)) (push l u (push m f v)) (push l g (push m w v))

theorem zeta_extension_iff (X : x ∈ incomingLimits) :
    GlobalExtensionTest x y ↔ ZetaExtensionTest x y := by
  have xp : IsPrincipal (·+·) x := X.1 ▸ isPrincipal_add_omega0_opow _
  rw [global_extension_iff_principal xp]
  refine ⟨fun H n m l v w hv hw _ => H n m l v w hv hw,?_⟩
  intro H n m l v w hv hw
  by_cases B : ∃ i ∈ tupleSupport w, ExposesZetaLimit x i.val
  · exact H n m l v w hv hw B
  obtain ⟨f,hf,F⟩ := uniform_extension_of_no_exposure X n m v w hv
    (fun i hi e => B ⟨i,hi,e⟩)
  exact ⟨f,hf,F l⟩

theorem first_source_iff_zeta {R : Rows} {a b : O} (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) :
    a = firstIncomingLimit ↔ ZetaExtensionTest firstIncomingLimit
      (enumOrd (allEpsLevels (canon (· ≤ 1) true)) (succ ω)) :=
  (first_source_eq_limit_iff hR P).trans (zeta_extension_iff firstIncomingLimit_least.1)

theorem first_zeta_obstruction (X : x ∈ incomingLimits)
    (Y : IsLeast (allEpsLevels (canon (· ≤ 1) true) ∩ Set.Ioi x) y)
    (bad : ¬GlobalExtensionTest x y) :
    ∃ z < y, GlobalExtensionTest x z ∧ ¬GlobalExtensionTest x (succ z) ∧
      IsPrincipal (·+·) z ∧ zetaLimit x ≤ z ∧ ¬ZetaExtensionTest x (succ z) := by
  obtain ⟨z,zy,good,fail,pr,_⟩ := first_long_obstruction X Y bad
  refine ⟨z,zy,good,fail,pr,?_,(zeta_extension_iff X).not.mp fail⟩
  by_contra! lt
  exact fail (fun n m l v w hv hw => (uniform_extension_zeta_limit X).globalTest
    n m l v w hv (fun j => (lt_succ_iff.mp (hw j)).trans_lt lt))

end LogicUnity.CrossRepo
