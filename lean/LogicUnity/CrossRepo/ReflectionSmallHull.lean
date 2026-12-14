import Mathlib.SetTheory.Cardinal.Regular

/-! Small hulls for countably many finitary finite-valued operations.
A downward-closure step seats the intersection with a regular cut. -/
namespace LogicUnity.CrossRepo.ReflectionSmallHull

open Set Cardinal Ordinal

universe u

private theorem union_lt {α ι : Type u} {f : ι → Set α} {c : Cardinal.{u}}
    (hr : c.IsRegular) (hi : #ι < c) (hf : ∀ i, #(f i) < c) :
    #(⋃ i, f i) < c :=
  mk_iUnion_le_sum_mk.trans_lt (Cardinal.sum_lt_of_isRegular hr hi hf)

variable {α ι : Type u} [LinearOrder α]

private def outputs (f : ι → List α → Finset α) (A : Set α) : Set α :=
  ⋃ p : ι × List A, (f p.1 (p.2.map Subtype.val) : Set α)

private def down (b : α) (A : Set α) : Set α :=
  ⋃ x : ↥(A ∩ Iio b), Iio x.val

private def step (f : ι → List α → Finset α) (b : α) (A : Set α) : Set α :=
  A ∪ outputs f A ∪ down b A

private theorem step_lt (f : ι → List α → Finset α) {b : α} {A : Set α}
    {c : Cardinal.{u}} (reg : c.IsRegular) (unc : ℵ₀ < c) (isc : #ι ≤ ℵ₀)
    (loc : ∀ x < b, #(Iio x) < c) (small : #A < c) : #(step f b A) < c := by
  have out : #(outputs f A) < c := by
    apply union_lt reg
    · rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact mul_lt_of_lt unc.le (isc.trans_lt unc)
        ((mk_list_le_max A).trans_lt (max_lt unc small))
    · intro p
      change #(↥(f p.1 (p.2.map Subtype.val))) < c
      rw [mk_coe_finset]
      exact natCast_lt_aleph0.trans unc
  have dn : #(down b A) < c :=
    union_lt reg ((mk_le_mk_of_subset inter_subset_left).trans_lt small)
      (fun x => loc _ x.prop.2)
  exact (mk_union_le _ _).trans_lt
    (add_lt_of_lt unc.le ((mk_union_le _ _).trans_lt (add_lt_of_lt unc.le small out)) dn)

private theorem finite_stage {M : ℕ → Set α} (mon : Monotone M)
    (F : Finset α) (inU : ∀ x ∈ F, x ∈ ⋃ n, M n) :
    ∃ n, ∀ x ∈ F, x ∈ M n := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a F _ ih =>
    obtain ⟨n,fn⟩ := ih (fun x hx => inU x (Finset.mem_insert_of_mem hx))
    obtain ⟨m,am⟩ := mem_iUnion.mp (inU a (by simp))
    refine ⟨max n m,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mon (le_max_right _ _) am
    · exact mon (le_max_left _ _) (fn x hx)

/-- The resulting suborder contains its seed, is closed under the given operations,
and contains the entire initial interval below each of its points below b. -/
theorem exists_small_hull (f : ι → List α → Finset α)
    {b : α} {B : Set α} {c : Cardinal.{u}} (reg : c.IsRegular) (unc : ℵ₀ < c)
    (isc : #ι ≤ ℵ₀) (loc : ∀ x < b, #(Iio x) < c) (seed : #B < c) :
    ∃ A : Set α, B ⊆ A ∧ #A < c ∧
      (∀ i L, (∀ x ∈ L, x ∈ A) → ∀ y ∈ f i L, y ∈ A) ∧
      (∀ x ∈ A, x < b → ∀ y < x, y ∈ A) := by
  classical
  let M : ℕ → Set α := Nat.rec B (fun _ A => step f b A)
  have up : ∀ n, M n ⊆ M (n+1) := fun _ _ h => Or.inl (Or.inl h)
  have mon : Monotone M := monotone_nat_of_le_succ up
  have small (n : ℕ) : #(↥(M n)) < c := by
    induction n with
    | zero => exact seed
    | succ n ih => exact step_lt f reg unc isc loc ih
  refine ⟨⋃ n : ULift.{u} ℕ, M n.down,fun x h => mem_iUnion.mpr ⟨⟨0⟩,h⟩,
    union_lt reg (by simpa using unc) (fun n => small n.down),?_ ,?_⟩
  · intro i L inp y out
    have inU (x : α) (hx : x ∈ L.toFinset) : x ∈ ⋃ n, M n := by
      obtain ⟨k,hk⟩ := mem_iUnion.mp (inp x (List.mem_toFinset.mp hx))
      exact mem_iUnion.mpr ⟨k.down,hk⟩
    obtain ⟨n, inN⟩ := finite_stage mon L.toFinset inU
    let L' : List (↥(M n)) := L.attach.map (fun x => ⟨x.val, inN x.val (List.mem_toFinset.mpr x.prop)⟩)
    have eq : L'.map Subtype.val = L := by
      simp only [L', List.map_map]
      change L.attach.map Subtype.val = L
      exact List.attach_map_subtype_val _
    apply mem_iUnion.mpr
    refine ⟨⟨n+1⟩, Or.inl (Or.inr (mem_iUnion.mpr ⟨(i,L'),?_⟩))⟩
    change y ∈ f i (L'.map Subtype.val)
    simpa [eq] using out
  · intro x xA xb y yx
    obtain ⟨n,xn⟩ := mem_iUnion.mp xA
    exact mem_iUnion.mpr ⟨⟨n.down+1⟩,Or.inr (mem_iUnion.mpr ⟨⟨x,xn,xb⟩,yx⟩)⟩

end LogicUnity.CrossRepo.ReflectionSmallHull

#print axioms LogicUnity.CrossRepo.ReflectionSmallHull.exists_small_hull
