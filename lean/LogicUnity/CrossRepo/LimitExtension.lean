import LogicUnity.CrossRepo.AtomSubstitution
import LogicUnity.CrossRepo.MatrixMove
import LogicUnity.CrossRepo.RaiseAnchor
import LogicUnity.CrossRepo.IV6LocalSelectedBrackets

/-! A sharp test on the entire interval up to the next epsilon.
The replacement works for every length of the second tuple at once. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {x y : O}

/-- Requiring the first replacement to work simultaneously at every arity. -/
def UniformExtensionTest (x y : O) : Prop :=
  ∀ (n m : ℕ) (v : ℕ → O) (w : Fin m → O), (∀ i<n,v i<x) → (∀ j,w j<y) →
    ∃ f : Fin m → O, (∀ j,f j<x) ∧
      ∀ (l : ℕ) (u : Fin l → O), ∃ g : Fin l → O,
        AgreeMatrices Q 1 true (l+(m+n)) (push l u (push m f v)) (push l g (push m w v))

theorem UniformExtensionTest.globalTest (H : UniformExtensionTest x y) :
    GlobalExtensionTest x y := by
  intro n m l v w hv hw
  obtain ⟨f,hf,F⟩ := H n m v w hv hw
  exact ⟨f,hf,F l⟩

private theorem extension_forces_limit (X : x ∈ allEpsLevels Q) (xy : x<y)
    (H : GlobalExtensionTest x y) : x ∈ incomingLimits := by
  have ux : x ∈ unboundedRowOne Q := iv6_all_levels_eq_unbounded hQ ▸ X
  apply incomingLimits_iff.mpr
  refine ⟨epsilon_pos (X 0),?_⟩
  intro p px
  let v : ℕ → O := fun _=>p
  let w : Fin 1 → O := fun _=>x
  obtain ⟨f,hf,F⟩ := H 1 1 1 v w (fun _ _=>px) (fun _=>xy)
  refine ⟨f 0,hf 0,?_,?_⟩
  · obtain ⟨g,G⟩ := F (fun _=>0)
    have L := G (.le 1 2) ⟨by decide,by decide⟩
    change (f 0≤p ↔ x≤p) at L
    exact lt_of_not_ge (L.not.mpr px.not_ge)
  rw [iv6_all_levels_eq_unbounded hQ]
  intro z fz
  obtain ⟨g,G⟩ := F (fun _=>z)
  have L := G (.le 1 0) ⟨by decide,by decide⟩
  have hit := ux (g 0) (L.mp fz)
  exact ((G (.row 1 1 0) ⟨by decide,by decide⟩).mpr ⟨by decide,hit⟩).2

/-- Invert a prescribed prefix on a finite sample before receiving any
challenge. The signed extension of that prefix may depend on the challenge. -/
theorem uniform_extension_of_prefix {p r : O} {H : O → O}
    (xe : (ω:O)^x=x) (pr : p ≤ r) (rx : r<x)
    (low : ∀ i, i<p → H i=i)
    (monoH : StrictMonoOn H {i | (ω:O)^i=i ∧ i ≤ r})
    (place : ∀ F : Finset O,
      ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
        StrictMono g ∧ (∀ i, (ω:O)^g i = g i) ∧
        (∀ i, i.val.val ≤ r → g i = H i.val.val) ∧
        (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
        (∀ x ∈ F, ∀ y ∈ F, (ω : O)^x=x →
          (Q 1 x y ↔ Q 1 (moveByEpsilon E g x) (moveByEpsilon E g y))))
    (n m : ℕ) (v : ℕ → O) (w : Fin m → O) (vp : ∀ i<n,v i<p)
    (cover : ∀ i ∈ tupleSupport w, ∃ j : EpsilonAtom, j.val ≤ r ∧ H j.val=i.val) :
    ∃ f : Fin m → O, (∀ j,f j<x) ∧
      ∀ (l : ℕ) (u : Fin l → O), ∃ g : Fin l → O,
        AgreeMatrices Q 1 true (l+(m+n)) (push l u (push m f v)) (push l g (push m w v)) := by
  let a (i : EpsilonAtom) := if h : i ∈ tupleSupport w then (cover i h).choose else i
  have spec (i : EpsilonAtom) (h : i ∈ tupleSupport w) :
      (a i).val ≤ r ∧ H (a i).val = i.val := by
    simp only [a,dif_pos h]
    exact (cover i h).choose_spec
  have mono : StrictMonoOn a ↑(tupleSupport w) := by
    intro i hi j hj ij
    change (a i).val < (a j).val
    by_contra! le
    have e := monoH.monotoneOn ⟨(a j).property,(spec j hj).1⟩ ⟨(a i).property,(spec i hi).1⟩ le
    rw [(spec i hi).2,(spec j hj).2] at e
    exact ij.not_ge e
  let L : O → O → Prop := fun i y => i ≤ r → y = H i
  obtain ⟨f,hf,inv⟩ := tuple_substitution xe w L a mono
    (fun i hi => (spec i hi).1.trans_lt rx)
    (fun i hi _ h => (h (spec i hi).1).trans (spec i hi).2)
  refine ⟨f,hf,?_⟩
  intro l u
  let t := push l u (push m f v)
  let N := l+(m+n)
  let S := (Finset.range N).image t
  have mem (i : ℕ) (hi : i<N) : t i ∈ S :=
    Finset.mem_image_of_mem t (Finset.mem_range.mpr hi)
  obtain ⟨h,fix,_,agr,E,g,_,_,K,B,eq⟩ := agreeMatrices_of_epsilon_move S
    L hQ place
  have left (j : Fin m) : h (f j)=w j := by
    have fj : f j ∈ S := by
      have M := mem (l+j.val) (by unfold N; omega)
      simpa [t,push,j.isLt] using M
    rw [eq]
    exact inv j E g K (B _ fj)
  refine ⟨h ∘ u,fun r hr=>(agr N t mem r hr).trans (matrix_eval_agrees _ _ _ r hr ?_)⟩
  intro i hi
  change h (t i) = push l (h ∘ u) (push m w v) i
  by_cases il : i<l
  · simp [t,push,il]
  by_cases im : i-l<m
  · simp [t,push,il,im,left]
  have M := mem i hi
  have e : t i = v (i-l-m) := by simp [t,push,il,im]
  rw [e] at M
  simp only [e,push,dif_neg il,dif_neg im]
  apply fix _ M
  intro j hj y K
  have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hj
  rw [EpsTerm.val_code] at le
  have jp := le.trans_lt (vp _ (by omega))
  exact (K (jp.le.trans pr)).trans (low _ jp)

/-- One and the same replacement works at all arities. The tuple can be
arbitrarily large in ordinal value. Only its hereditary atoms above x
must stop strictly before x past their double. -/
theorem uniform_extension_short (X : x ∈ incomingLimits)
    (n m : ℕ) (v : ℕ → O) (w : Fin m → O) (hv : ∀ i<n,v i<x)
    (hw : ∀ i ∈ tupleSupport w, x < i.val → ¬ Q 1 i.val (i.val+i.val+x)) :
    ∃ f : Fin m → O, (∀ j,f j<x) ∧
      ∀ (l : ℕ) (u : Fin l → O), ∃ g : Fin l → O,
        AgreeMatrices Q 1 true (l+(m+n)) (push l u (push m f v)) (push l g (push m w v)) := by
  have co := incomingLimits_iff.mp X
  have J := all_levels_limit_closed (iv6_level_limit_closed hQ) x co.1 co.2
  have ux : x ∈ unboundedRowOne Q := iv6_all_levels_eq_unbounded hQ ▸ J
  let A := (tupleSupport w).filter
    (fun i => i.val<x)
  have xe := level_one_fixed_index hQ (J 1)
  have tails (i : EpsilonAtom) : ∃ l<x, i ∈ tupleSupport w → x < i.val → ShortAtom l i.val := by
    by_cases h : i ∈ tupleSupport w ∧ x < i.val
    · obtain ⟨l,lx,a⟩ := (short_atom_iff hQ xe i.property h.2).mpr (hw i h.1 h.2)
      exact ⟨l,lx,fun _ _ => a⟩
    exact ⟨0,co.1,fun hi xi => (h ⟨hi,xi⟩).elim⟩
  choose t tx specT using tails
  let z := max (max ((Finset.range n).sup v) (A.sup Subtype.val)) ((tupleSupport w).sup t)
  have zx : z < x := max_lt (max_lt
    ((Finset.sup_lt_iff co.1).mpr (fun i hi=>hv i (Finset.mem_range.mp hi)))
    ((Finset.sup_lt_iff co.1).mpr (fun _ hi=>(Finset.mem_filter.mp hi).2)))
    ((Finset.sup_lt_iff co.1).mpr (fun i _=>tx i))
  obtain ⟨p,px,zp,P⟩ := co.2 z zx
  have up : p ∈ unboundedRowOne Q := iv6_all_levels_eq_unbounded hQ ▸ P
  have vp (i : ℕ) (hi : i<n) : v i<p :=
    ((Finset.le_sup (f:=v) (Finset.mem_range.mpr hi)).trans (le_max_left _ _)).trans_lt ((le_max_left _ _).trans_lt zp)

  have gap (i : EpsilonAtom) (hi : i ∈ tupleSupport w) : i.val<p ∨ x ≤ i.val := by
    rcases lt_or_ge i.val x with l|h
    · have ia : i ∈ A := Finset.mem_filter.mpr ⟨hi,l⟩
      exact Or.inl (((Finset.le_sup (f:=Subtype.val) ia).trans (le_max_right _ _)).trans_lt ((le_max_left _ _).trans_lt zp))
    exact Or.inr h
  have short (i : EpsilonAtom) (hi : i ∈ tupleSupport w) (xi : x < i.val) :
      ∃ l<p, ShortAtom l i.val :=
    ⟨t i,(Finset.le_sup (f:=t) hi).trans_lt ((le_max_right _ _).trans_lt zp),specT i hi xi⟩
  obtain ⟨r,H,D,rx,cover⟩ := exists_short_shift (P 0) xe px (tupleSupport w) short gap
  exact uniform_extension_of_prefix (J 0) D.le rx D.low D.mono
    (raise_short_prefix hQ up ux px.le D) n m v w vp cover

/-- All tuples strictly below the first atom with post-double reach x. -/
theorem uniform_extension_double_index (X : x ∈ incomingLimits) :
    UniformExtensionTest x (ε_ (x+x)) := by
  have co := incomingLimits_iff.mp X
  have J := all_levels_limit_closed (iv6_level_limit_closed hQ) x co.1 co.2
  have first := first_long_atom hQ (level_one_fixed_index hQ (J 1))
  intro n m v w hv hw
  apply uniform_extension_short X n m v w hv
  intro i hi xi hit
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
  have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hj
  rw [EpsTerm.val_code] at le
  exact (le.trans_lt (hw j)).not_ge (first.2 ⟨xi,i.property,hit⟩)

/-- No additional epsilon atoms are needed to describe the first block.
There is no support restriction at all on the second block. -/
theorem uniform_extension_next_epsilon (X : x ∈ incomingLimits) :
    UniformExtensionTest x (nextEpsLevel (presents_canon (· ≤ 1) true) x 0) := by
  intro n m v w hv hw
  apply uniform_extension_short X n m v w hv
  intro i hi xi
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
  exact (xi.not_ge ((epsilon_support_le_iff_below_next hQ).mpr (hw j) i hj)).elim

/-- At any intersection point, even the shortest nontrivial test detects
accumulation. In that case the whole band has uniform replacements. -/
theorem extension_band_iff (X : x ∈ allEpsLevels (canon (· ≤ 1) true)) (xy : x<y)
    (upper : y ≤ nextEpsLevel (presents_canon (· ≤ 1) true) x 0) :
    (GlobalExtensionTest x y ↔ x ∈ incomingLimits) ∧
    (UniformExtensionTest x y ↔ x ∈ incomingLimits) := by
  have fwd := extension_forces_limit X xy
  have rev (H : x ∈ incomingLimits) : UniformExtensionTest x y :=
    fun n m v w hv hw=>uniform_extension_next_epsilon H n m v w hv
      (fun j=>(hw j).trans_le upper)
  exact ⟨⟨fwd,fun H=>(rev H).globalTest⟩,⟨fun H=>fwd H.globalTest,rev⟩⟩

theorem first_uniform_extension_least :
    IsLeast {x : O | x ∈ allEpsLevels (canon (· ≤ 1) true) ∧
      UniformExtensionTest x (nextEpsLevel (presents_canon (· ≤ 1) true) x 0)}
      firstIncomingLimit := by
  refine ⟨⟨firstIncomingLimit_mem,uniform_extension_next_epsilon firstIncomingLimit_least.1⟩,?_⟩
  rintro x ⟨X,H⟩
  exact firstIncomingLimit_least.2 (extension_forces_limit X
    (nextEpsLevel_isLeast hQ x 0).1.2 H.globalTest)

end LogicUnity.CrossRepo
