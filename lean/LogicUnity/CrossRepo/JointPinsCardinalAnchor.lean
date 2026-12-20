import LogicUnity.CrossRepo.JointPinsCardinalProfiles

/-!
# Eventual agreement for a single missing seed

After one slice, all old points have preimages under the first shift.
Only the missing seed varies. Every finite test can therefore be read
using unary traces of the native language. Countable completeness
combines the bounds for the formulas and rows on a finite test.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Traces

variable {H : Set Ω}
open Classical in
noncomputable def dropFirst (b : Ω) (p : I) : I :=
  if h : p ∈ Set.range (up M) then h.choose else konst M b

theorem returns (b : Ω) : Function.LeftInverse (dropFirst (M:=M) b) (up M) := by
  intro p
  have h : up M p ∈ Set.range (up M) := Set.mem_range_self p
  exact (dif_pos h).trans (up_strict.injective h.choose_spec)

abbrev zone (M : NormalMeasure Ω) :=
  insert (seed (M:=M) 0) (Set.range (up M))

theorem first_constant (M : NormalMeasure Ω) :
    {a | slice (seed (M:=M) 0) a = konst M a} ∈ M.U := by
  refine Filter.mem_of_superset (uncons (val_seed (M:=M) 0)) fun a h => ?_
  change AE M _ at h
  apply (eq_iff_ae _ _).mpr
  refine ((h.inter (val_slice (seed (M:=M) 0) a)).inter (val_konst a)).mono ?_
  rintro w ⟨⟨l,v⟩,q⟩
  exact (Eq.trans v l).trans (Eq.symm q)

theorem return_slice {p : I} (h : p ∈ zone M) :
    {b | slice p b = dropFirst b p} ∈ M.U := by
  by_cases t : p ∈ Set.range (up M)
  · obtain ⟨z,rfl⟩ := t
    exact Filter.mem_of_superset (slice_up z) fun b r => Eq.trans r (returns b z).symm
  refine Filter.mem_of_superset ?_ fun b r => Eq.trans r (Eq.symm (dif_neg t))
  rw [show p = s 0 from h.resolve_right t]
  exact first_constant M

theorem finite_return (B : Finset I) (h : (B : Set I) ⊆ zone M) :
    {b | DiagramOn (B : Set I) (dropFirst b)} ∈ M.U := by
  have w := all_countable (M:=M) (fun p : B => {b | slice p.val b = dropFirst b p.val})
    (fun p => return_slice (h p.property))
  exact Filter.mem_of_superset (M.U.inter_mem (slice_finite B) w)
    fun _ v => diagram_congr v.1 (fun p m => v.2 ⟨p,m⟩)

theorem positions (x : ℕ → I) (n : ℕ) :
    ∃ (L : List ℕ) (z : ℕ → I), ∀ b (i : ℕ), i < n →
      dropFirst b (x i) = plug L (konst M b) z i := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let L := (List.range n).filter fun i => decide (x i ∉ Set.range (up M))
  refine ⟨L,dropFirst d ∘ x,fun b i l => ?_⟩
  have t : i ∈ L ↔ x i ∉ Set.range (up M) := by
    simp only [L,List.mem_filter,List.mem_range,l,true_and,decide_eq_true_eq]
  by_cases w : x i ∈ Set.range (up M)
  · have q : i ∉ L := fun r => (t.mp r) w
    simp only [plug,dropFirst,if_neg q,Function.comp_apply,dif_pos w]
  simp only [plug,dropFirst,if_pos (t.mpr w),dif_neg w]

theorem fm_tail (h : H ∈ M.U) (u : ∀ P, Uniform M (family Ω P) H)
    (φ : Fm) (x : ℕ → I) (m : {b | Sat φ x ↔ Sat φ (dropFirst b ∘ x)} ∈ M.U) :
    ∃ c, ∀ b ∈ H, c < b → (Sat φ x ↔ Sat φ (dropFirst b ∘ x)) := by
  obtain ⟨L,z,e⟩ := positions x (bd φ)
  let P : Probe := .inl (φ,L)
  have t (b) : Sat φ (dropFirst b ∘ x) ↔ truth P (konst M b) z z := sat_congr φ (e b)
  obtain ⟨c,w⟩ := curve (p:=Sat φ x) h u P z z
    (Filter.mem_of_superset m fun b g => Iff.trans g (t b))
  exact ⟨c,fun b p l => (w b p l).trans (t b).symm⟩

theorem row_tail (h : H ∈ M.U) (u : ∀ P, Uniform M (family Ω P) H)
    (n : ℕ) (x y : ℕ → I)
    (m : {b | E n x y ↔ E n (dropFirst b ∘ x) (dropFirst b ∘ y)} ∈ M.U) :
    ∃ c, ∀ b ∈ H, c < b → (E n x y ↔ E n (dropFirst b ∘ x) (dropFirst b ∘ y)) := by
  obtain ⟨L,z,e⟩ := positions x (n+1)
  obtain ⟨K,r,g⟩ := positions y (n+1)
  let P : Probe := .inr (n,L,K)
  have t (b) : E n (dropFirst b ∘ x) (dropFirst b ∘ y) ↔ truth P (konst M b) z r :=
    row_congr (fun i l => e b i (Nat.lt_succ_of_le l)) (fun i l => g b i (Nat.lt_succ_of_le l))
  obtain ⟨c,w⟩ := curve (p:=E n x y) h u P z r
    (Filter.mem_of_superset m fun b f => Iff.trans f (t b))
  exact ⟨c,fun b p l => (w b p l).trans (t b).symm⟩

end Traces

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.returns
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.first_constant
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.finite_return
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.fm_tail
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.row_tail
