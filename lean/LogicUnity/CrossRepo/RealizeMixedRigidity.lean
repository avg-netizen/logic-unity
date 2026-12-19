import LogicUnity.CrossRepo.RealizeMixedGeneration

/-!
# Intrinsic order, seeds and labels

Preserving the ground unary functions entails strict monotonicity.
Among nonconstant points, the seeds are precisely those at which every
regressive unary evaluation is constant. Unary tests read their measures.
-/

namespace LogicUnity.CrossRepo.MixedIter

open SubtleOmega
open Function (update)

universe u v
variable {Ω : Type u} [LinearOrder Ω] {I : Type v} [LinearOrder I] (S : I → NormalMeasure Ω)

theorem coordinate (i : I) (A : Set Ω) : AE S {s | s i ∈ A} ↔ A ∈ (S i).U := by
  refine ⟨fun h => ?_,ae_seed S i A⟩
  by_contra n
  obtain ⟨_,x,y⟩ := (h.inter (ae_seed S i Aᶜ (Ultrafilter.compl_mem_iff_notMem.mpr n))).ne
  exact y x

theorem seed_lt (i : I) (f : Ω → Ω) :
    unary S f (seed S i) < seed S i ↔ {a | f a < a} ∈ (S i).U :=
  coordinate S i {a | f a < a}

theorem seed_eq (i : I) (f : Ω → Ω) (c : Ω) :
    unary S f (seed S i) = konst S c ↔ {a | f a = c} ∈ (S i).U :=
  (mk_eq S).trans (coordinate S i {a | f a = c})

theorem marked_iff (x : Ult S) :
    x ∈ Set.range (seed S) ↔ (∀ c, konst S c < x) ∧
      ∀ f, unary S f x < x → ∃ c, unary S f x = konst S c := by
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨fun c => konst_lt_seed S c i,fun f h => ?_⟩
    obtain ⟨c,e⟩ := TriplesMeasureSeeds.fodor (S i) ((seed_lt S i f).mp h)
    exact ⟨c,(seed_eq S i _ _).mpr e⟩
  rintro ⟨high,reg⟩
  have ne : (support S x).Nonempty := by
    by_contra n
    obtain ⟨c,e⟩ := (support_empty S x).mp (Finset.not_nonempty_iff_eq_empty.mp n)
    exact (high c).ne e.symm
  obtain ⟨i,hi⟩ := ne
  have le : seed S i ≤ x := le_of_not_gt fun v =>
    lt_irrefl i ((lt_seed_iff S x i).mp v i hi)
  rcases le.eq_or_lt with e|lt
  · exact ⟨i,e⟩
  obtain ⟨f,u⟩ := decode_seed S x hi
  obtain ⟨c,z⟩ := reg f (u.trans_lt lt)
  exact ((konst_lt_seed S c i).ne (z.symm.trans u)).elim

open Classical in
noncomputable def test (A : Set Ω) (a b : Ω) (x : Ω) := if x ∈ A then a else b

theorem seed_test (i : I) (A : Set Ω) {a b : Ω} (n : a ≠ b) :
    unary S (test A a b) (seed S i) = konst S a ↔ A ∈ (S i).U := by
  rw [seed_eq,show {z | test A a b z = a} = A by ext; simp [test,n.symm]]

theorem lt_test (x : Ult S) (f g : Ω → Ω) {a b : Ω} (n : a ≠ b) :
    unary S f x < unary S g x ↔
      unary S (test {z | f z < g z} a b) x = konst S a := by
  rw [←mk_out S x,unary_mk,unary_mk,unary_mk,mk_lt,konst,mk_eq]
  simp [Fn.post,test,n.symm]

variable {J : Type v} [LinearOrder J] {T : J → NormalMeasure Ω}
  {S} {F : Ult S → Ult T}

theorem Commutes.mono (h : Commutes S T F) : StrictMono F := by
  intro x y l
  obtain ⟨s,d⟩ := ((lt_iff_ae S x y).mp l).ne
  have n : val S x s ≠ val S y s := ne_of_lt d
  obtain ⟨z,_,⟨f,rfl⟩,⟨g,rfl⟩⟩ := shared S x y
  rw [h,h,lt_test _ _ _ _ n,←h,←h.constant]
  exact congrArg F ((lt_test _ _ _ _ n).mp l)

theorem Commutes.marks (h : Commutes S T F) (i : I) : F (seed S i) ∈ Set.range (seed T) := by
  have w := (marked_iff S _).mp (Set.mem_range_self i)
  apply (marked_iff T _).mpr
  refine ⟨fun c => ?_,fun f a => ?_⟩
  · rw [←h.constant]
    exact h.mono (w.1 _)
  rw [←h,h.mono.lt_iff_lt] at a
  obtain ⟨c,r⟩ := w.2 f a
  exact ⟨c,by rw [←h,r,h.constant]⟩

theorem Commutes.label (h : Commutes S T F) {i : I} {j : J} (e : F (seed S i) = seed T j) :
    T j = S i := by
  obtain ⟨a⟩ := TriplesMeasureSeeds.nonempty_of_normalMeasure (S i)
  obtain ⟨b,l⟩ := (S i).U.nonempty_of_mem ((S i).tail a)
  have n : a ≠ b := ne_of_lt l
  apply same_measure
  refine Ultrafilter.ext fun A => ?_
  rw [←seed_test T j A n,←seed_test S i A n,←e,←h,←h.constant,h.mono.injective.eq_iff]

end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.marked_iff
#print axioms LogicUnity.CrossRepo.MixedIter.seed_test
#print axioms LogicUnity.CrossRepo.MixedIter.Commutes.mono
#print axioms LogicUnity.CrossRepo.MixedIter.Commutes.marks
#print axioms LogicUnity.CrossRepo.MixedIter.Commutes.label
