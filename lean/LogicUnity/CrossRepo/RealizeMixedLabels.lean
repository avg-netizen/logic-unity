import LogicUnity.CrossRepo.RealizeMixedBlocks

/-!
# Separating the labels of finitely many normal measures

Two increasing samples from these sets can be merged in sorted order.
An overlap then receives the same measure from both inputs.
-/

namespace LogicUnity.CrossRepo.MixedIter

open SubtleOmega
open Function (update)

universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

theorem same_measure {U V : NormalMeasure Ω} (e : U.U = V.U) : U = V := by
  cases U
  cases V
  exact NormalMeasure.mk.injEq .. |>.mpr e

theorem different_measure {U V : NormalMeasure Ω} (n : U ≠ V) : ∃ A ∈ U.U, A ∉ V.U := by
  by_contra! h
  exact n (same_measure (Ultrafilter.coe_le_coe.mp (Filter.le_def.mpr h)).symm)

def LargeSets (D : I → Set Ω) := ∀ i, D i ∈ (S i).U

omit [LinearOrder I] in
theorem meet_sets {J : Type*} [Finite J] {D : J → I → Set Ω}
    (h : ∀ j, LargeSets S (D j)) : LargeSets S (fun i => ⋂ j, D j i) :=
  fun i => Filter.iInter_mem.mpr fun j => h j i

omit [LinearOrder I] in
theorem separate [Finite I] :
    ∃ D, LargeSets S D ∧ ∀ i j a, a ∈ D i → a ∈ D j → S i = S j := by
  classical
  have e (i j : I) : ∃ A ∈ (S i).U, S i ≠ S j → Aᶜ ∈ (S j).U := by
    by_cases n : S i = S j
    · exact ⟨Set.univ,Filter.univ_mem,fun h => (h n).elim⟩
    obtain ⟨A,h,b⟩ := different_measure n
    exact ⟨A,h,fun _ => Ultrafilter.compl_mem_iff_notMem.mpr b⟩
  choose F p u using e
  let G := fun i j => if S j = S i then Set.univ else (F j i)ᶜ
  let D := fun i => ⋂ j, F i j ∩ G i j
  refine ⟨D,fun i => Filter.iInter_mem.mpr fun j =>
    (S i).U.inter_mem (p i j) ?_,fun i j a b c => ?_⟩
  · by_cases n : S j = S i
    · simp only [G,if_pos n]
      exact Filter.univ_mem
    simp only [G,if_neg n]
    exact u j i n
  · by_contra n
    have h : a ∈ G j i := (Set.mem_iInter.mp c i).2
    rw [show G j i = (F i j)ᶜ from if_neg n] at h
    exact h (Set.mem_iInter.mp b j).1

abbrev Positions (n : ℕ) := ULift.{v} (Fin n)

def enumerate (A : Finset Ω) : Positions.{v} A.card ≃o A :=
  (show Positions.{v} A.card ≃o Fin A.card from
    ⟨Equiv.ulift,Iff.rfl⟩).trans (A.orderIsoOfFin rfl)

variable [Fintype I]

theorem merge {D : I → Set Ω} (c : ∀ i j a, a ∈ D i → a ∈ D j → S i = S j)
    {x y : I → Ω} (hx : StrictMono x) (hy : StrictMono y)
    (dx : ∀ i, x i ∈ D i) (dy : ∀ i, y i ∈ D i) :
    ∃ (n : ℕ) (e : Positions.{v} n → I) (z : Positions.{v} n → Ω)
        (a b : I → Positions.{v} n),
      StrictMono z ∧ StrictMono a ∧ StrictMono b ∧ x = z ∘ a ∧ y = z ∘ b ∧
      (∀ i, S (e (a i)) = S i) ∧ (∀ i, S (e (b i)) = S i) ∧
      (∀ k, z k ∈ D (e k)) := by
  let A := Finset.univ.image x ∪ Finset.univ.image y
  let t := enumerate.{u,v} A
  let z := fun k => (t k).val
  have mz : StrictMono z := fun _ _ l => t.strictMono l
  have l (k) : ∃ i, z k ∈ D i := by
    rcases Finset.mem_union.mp (t k).2 with m|m
    · obtain ⟨i,_,h⟩ := Finset.mem_image.mp m
      exact ⟨i,by rw [show z k = x i from h.symm]; exact dx i⟩
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp m
    exact ⟨i,by rw [show z k = y i from h.symm]; exact dy i⟩
  choose e de using l
  have fac (w : I → Ω) (mw : StrictMono w) (d : ∀ i, w i ∈ D i) (g : ∀ i, w i ∈ A) :
      ∃ a, StrictMono a ∧ w = z ∘ a ∧ ∀ i, S (e (a i)) = S i := by
    let a := fun i => t.symm ⟨w i,g i⟩
    have r (i) : z (a i) = w i := congrArg Subtype.val (t.apply_symm_apply _)
    refine ⟨a,fun i j h => mz.lt_iff_lt.mp (by rw [r,r];exact mw h),
      funext fun i => (r i).symm,fun i => c _ _ _ (de (a i)) ?_⟩
    rw [r]
    exact d i
  obtain ⟨a,ma,fa,wa⟩ := fac x hx dx fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨b,mb,fb,wb⟩ := fac y hy dy fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨_,e,z,a,b,mz,ma,mb,fa,fb,wa,wb,de⟩

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.different_measure
#print axioms LogicUnity.CrossRepo.MixedIter.meet_sets
#print axioms LogicUnity.CrossRepo.MixedIter.separate
#print axioms LogicUnity.CrossRepo.MixedIter.merge
