import LogicUnity.Lanes.AstraC4.ThreeComponentCore
import LogicUnity.Lanes.AstraC4.TwoPlusTwoFinite
import LogicUnity.Lanes.AstraC4.ComponentRestriction

/-! On a two-state component, two binary differences annihilate
even when separated by an arbitrary word of binary and ternary digits. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module DifferenceSpace
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The binary difference determines a common invariant line for all five digits.
No digit is assumed invertible. -/
theorem LinearRadix.difference_line {F T A B C : Module.End ℝ V}
    (R : LinearRadix F T A B C) (dim : finrank ℝ V = 2) (ne : T ≠ F)
    (sq : (T-F)*(T-F)=0) (sep : (T-F)*F*(T-F)=0) :
    let D := T-F
    D.range = D.ker ∧ finrank ℝ D.ker=1 ∧
    ∀ x ∈ D.ker, F x ∈ D.ker ∧ T x ∈ D.ker ∧ A x ∈ D.ker ∧ B x ∈ D.ker ∧ C x ∈ D.ker := by
  intro D
  have pos : 1 ≤ finrank ℝ D.range :=
    Submodule.one_le_finrank_iff.mpr (fun h=>ne (sub_eq_zero.mp (LinearMap.range_eq_bot.mp h)))
  have bound : finrank ℝ D.ker ≤ 1 := by
    have := D.finrank_range_add_finrank_ker
    omega
  have line : D.range = D.ker := by
    apply Submodule.eq_of_le_of_finrank_le _ (bound.trans pos)
    rintro _ ⟨v,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun sq v)
  have one : finrank ℝ D.ker=1 := bound.antisymm (line ▸ pos)
  refine ⟨line,one,?_⟩
  intro x hx
  have tx : T x=F x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  have fx : F x ∈ D.ker := by
    obtain ⟨u,rfl⟩ := (show x ∈ D.range from line.symm ▸ hx)
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun sep u)
  have tfx : T (F x)=F (F x) := sub_eq_zero.mp (LinearMap.mem_ker.mp fx)
  have eqA : D (A x) = B (F x) - A (F x) := by
    change T (A x) - F (A x) = _
    rw [show T (A x)=B (T x) from LinearMap.congr_fun R.t0 x,tx,
      show F (A x)=A (F x) from LinearMap.congr_fun R.f0 x]
  have eqC : D (C x) = C (F x) - B (F x) := by
    change T (C x) - F (C x) = _
    rw [show T (C x)=C (T x) from LinearMap.congr_fun R.t2 x,tx,
      show F (C x)=B (F x) from LinearMap.congr_fun R.f2 x]
  have kill (v : V) (zero : F x=0 → D v=0) (ann : F (D v)=0) : D v=0 := by
    by_contra n
    have span : Submodule.span ℝ {D v} = D.ker := by
      apply Submodule.eq_of_le_of_finrank_le
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (line ▸ LinearMap.mem_range_self D v)
      · rw [one,finrank_span_singleton n]
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (show x ∈ Submodule.span ℝ {D v} from span.symm ▸ hx)
    apply n
    apply zero
    rw [←hc,map_smul,ann,smul_zero]
  have az : D (A x)=0 := by
    apply kill _ (by intro h; rw [eqA,h,map_zero,map_zero,sub_zero])
    rw [eqA,map_sub,show F (B (F x))=A (T (F x)) from LinearMap.congr_fun R.f1 _,tfx,
      show F (A (F x))=A (F (F x)) from LinearMap.congr_fun R.f0 _,sub_self]
  have cz : D (C x)=0 := by
    apply kill _ (by intro h; rw [eqC,h,map_zero,map_zero,sub_zero])
    have mem : D (C x) ∈ D.ker := line ▸ LinearMap.mem_range_self _ _
    have eq : T (D (C x))=F (D (C x)) := sub_eq_zero.mp (LinearMap.mem_ker.mp mem)
    rw [←eq,eqC,map_sub,show T (C (F x))=C (T (F x)) from LinearMap.congr_fun R.t2 _,tfx,
      show T (B (F x))=C (F (F x)) from LinearMap.congr_fun R.t1 _,sub_self]
  refine ⟨fx,tx.symm ▸ fx,LinearMap.mem_ker.mpr az,?_,LinearMap.mem_ker.mpr cz⟩
  apply LinearMap.mem_ker.mpr
  change T (B x)-F (B x)=0
  rw [show T (B x)=C (F x) from LinearMap.congr_fun R.t1 _,
    show F (B x)=A (T x) from LinearMap.congr_fun R.f1 _,tx,
    sub_eq_zero.mp (eqC.symm.trans cz),sub_eq_zero.mp (eqA.symm.trans az),sub_self]

theorem finite_component_difference_line (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (ne : (componentMinor I pair .t).mulVecLin ≠ (componentMinor I pair .f).mulVecLin)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0)) :
    let M := fun a => (componentMinor I pair a).mulVecLin
    let D := M .t - M .f
    D.range = D.ker ∧ finrank ℝ D.ker = 1 ∧
    ∀ a, IsDigit a → ∀ x ∈ D.ker, M a x ∈ D.ker := by
  intro M D
  have Z := two_state_minor_word_zero_of_nonpersistent I o pair hc finite
  have sq : D*D=0 := by
    simpa only [word_cons,word_nil,if_true,mul_one] using Z [true,true] (by decide)
  have sep : D*M .f*D=0 := by
    simpa only [word_cons,word_nil,if_true,Bool.false_eq_true,if_false,mul_one,mul_assoc] using
      Z [true,false,true] (by decide)
  obtain ⟨line,one,inv⟩ := (componentMinor_linearRadix I o pair hc hw).difference_line
    (by simp) ne sq sep
  refine ⟨line,one,?_⟩
  intro a ha x hx
  obtain ⟨f,t,b,c,d⟩ := inv x hx
  cases a <;> first | exact ha.elim | assumption

/-- Arbitrary intervening digit words are allowed, even when both
binary actions are singular. -/
theorem finite_component_mixed_word_zero (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (w : List Sym) (digits : ∀ a ∈ w, IsDigit a) :
    let M := fun a => (componentMinor I pair a).mulVecLin
    let D := M .t - M .f
    D * (w.map M).prod * D = 0 := by
  intro M D
  by_cases eq : M .t=M .f
  · simp [D,eq]
  obtain ⟨line,_,inv⟩ := finite_component_difference_line I hw o pair hc eq finite
  apply LinearMap.ext
  intro x
  apply LinearMap.mem_ker.mp
  change (w.map M).prod (D x) ∈ D.ker
  induction w with
  | nil =>
    simp only [List.map_nil,List.prod_nil,Module.End.one_apply]
    exact line ▸ LinearMap.mem_range_self D x
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply]
    exact inv a (digits a (by simp)) _ (ih (fun b hb=>digits b (List.mem_cons_of_mem _ hb)))

/-- In a word of arbitrary digits and differences, the first difference
enters the invariant line and the second kills it. -/
theorem finite_component_two_differences (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (w : List ThreeBlockFactor) (count : 2 ≤ w.countP Option.isNone) :
    ∀ v, threeBlockAction (fun a => (componentMinor I pair a).mulVecLin) w v = 0 := by
  let M := fun a => (componentMinor I pair a).mulVecLin
  let D := M .t-M .f
  have inv (a : Sym) (ha : IsDigit a) (x : Fin 2→ℝ) (hx : x∈D.ker) : M a x∈D.ker := by
    by_cases e : M .t=M .f
    · simp [D,e]
    exact (finite_component_difference_line I hw o pair hc e finite).2.2 a ha _ hx
  have sq : D*D=0 := by
    simpa only [word_cons,word_nil,if_true,mul_one] using
      two_state_minor_word_zero_of_nonpersistent I o pair hc finite [true,true] (by decide)
  intro v
  have both (s : List ThreeBlockFactor) :
      (1≤s.countP Option.isNone → threeBlockAction M s v ∈ D.ker) ∧
      (2≤s.countP Option.isNone → threeBlockAction M s v = 0) := by
    induction s with
    | nil => simp
    | cons a w ih =>
      cases a with
      | none =>
        simp only [List.countP_cons,Option.isNone_none,↓reduceIte,threeBlockAction,
          List.map_cons,List.prod_cons,Module.End.mul_apply,Option.elim_none]
        exact ⟨fun _=>LinearMap.mem_ker.mpr (LinearMap.congr_fun sq (threeBlockAction M w v)),
          fun h=>LinearMap.mem_ker.mp (ih.1 (by omega))⟩
      | some a =>
        simp only [List.countP_cons,Option.isNone_some,Bool.false_eq_true,↓reduceIte,
          threeBlockAction,List.map_cons,List.prod_cons,Module.End.mul_apply,Option.elim_some]
        exact ⟨fun h=>inv a.val a.property _ (ih.1 (by omega)), fun h=>by
          change M a.val (threeBlockAction M w v)=0
          rw [ih.2 (by omega),map_zero]⟩
  exact (both w).2 count

end LogicUnity.Lanes.AstraC4
