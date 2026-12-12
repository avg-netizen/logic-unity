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

/-- No additional epsilon atoms are needed to describe the first block.
There is no support restriction at all on the second block. -/
theorem uniform_extension_next_epsilon (X : x ∈ incomingLimits) :
    UniformExtensionTest x (nextEpsLevel (presents_canon (· ≤ 1) true) x 0) := by
  have co := incomingLimits_iff.mp X
  have J := all_levels_limit_closed (iv6_level_limit_closed hQ) x co.1 co.2
  have ux : x ∈ unboundedRowOne Q := iv6_all_levels_eq_unbounded hQ ▸ J
  intro n m v w hv hw
  let A := (Finset.univ.biUnion fun j : Fin m => (EpsTerm.code (w j)).support).filter
    (fun i => i.val<x)
  let z := max ((Finset.range n).sup v) (A.sup Subtype.val)
  have zx : z < x := max_lt
    ((Finset.sup_lt_iff co.1).mpr (fun i hi=>hv i (Finset.mem_range.mp hi)))
    ((Finset.sup_lt_iff co.1).mpr (fun _ hi=>(Finset.mem_filter.mp hi).2))
  obtain ⟨p,px,zp,P⟩ := co.2 z zx
  have up : p ∈ unboundedRowOne Q := iv6_all_levels_eq_unbounded hQ ▸ P
  have vp (i : ℕ) (hi : i<n) : v i<p :=
    ((Finset.le_sup (f:=v) (Finset.mem_range.mpr hi)).trans (le_max_left _ _)).trans_lt zp
  have split (j : Fin m) (i : EpsilonAtom) (hi : i ∈ (EpsTerm.code (w j)).support) :
      i.val<p ∨ i.val=x := by
    rcases ((epsilon_support_le_iff_below_next hQ).mpr (hw j) i hi).eq_or_lt with e|l
    · exact Or.inr e
    have ia : i∈A := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩,l⟩
    exact Or.inl (((Finset.le_sup (f:=Subtype.val) ia).trans (le_max_right _ _)).trans_lt zp)
  choose f hf inv using fun j=>single_substitution (P 0) (J 0) px (split j)
  refine ⟨f,hf,?_⟩
  intro l u
  let t := push l u (push m f v)
  let N := l+(m+n)
  let S := (Finset.range N).image t
  have mem (i : ℕ) (hi : i<N) : t i ∈ S :=
    Finset.mem_image_of_mem t (Finset.mem_range.mpr hi)
  obtain ⟨h,fix,_,agr,E,g,_,_,K,B,eq⟩ := agreeMatrices_of_epsilon_move S
    (RaisesAt p x) hQ (raise_unbounded_anchor hQ up ux px.le)
  have left (j : Fin m) : h (f j)=w j := by
    have fj : f j ∈ S := by
      have M := mem (l+j.val) (by unfold N; omega)
      simpa [t,push,j.isLt] using M
    rw [eq]
    exact inv j E g (fun i=>(K i).1) (fun i=>(K i).2) (B _ fj)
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
  exact K.1 (le.trans_lt (vp _ (by omega)))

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
