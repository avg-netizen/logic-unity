
import LogicUnity.CrossRepo.DotIClosureShiftNativeReflect

namespace LogicUnity.CrossRepo.DotIClosureShiftNative
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureLinked
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {c : Ω} {f : Ω→Ω} {xs zs : List Ω} {l : ℕ}

theorem shape_iff_map (sf : StrictMono f) :
    ShapedFacts.Shape (xs.map f) l ↔ ShapedFacts.Shape xs l := by
  simp only [ShapedFacts.Shape,List.length_map,List.pairwise_map,sf.lt_iff_lt]

/-- Failure of an image reflection test either hits an omitted
input or already has a smaller native sign defect. Here the latter
possibility is excluded by LowerExact. -/
def InputHole (f : Ω→Ω) (c : Ω) (xs : List Ω) (l : ℕ) : Prop :=
  Refl (BelowR Fact c) xs c l ∧
    ∃ F : Finset Ω,(∀ z∈F,z<f c) ∧
      (¬∃ h,Test (BelowR Fact (f c)) (xs.map f) l F h) ∧
      ∃ z∈F,z∉Set.range f

/-- A genuine source test fails, but in the image every actual
response to that image test must use an omitted output. -/
def OutputHole (f : Ω→Ω) (c : Ω) (xs : List Ω) (l : ℕ) : Prop :=
  Refl (BelowR Fact (f c)) (xs.map f) (f c) l ∧
    ∃ F : Finset Ω,(∀ z∈F,z<c) ∧
      (¬∃ h,Test (BelowR Fact c) xs l F h) ∧
      ∀ h,Test (BelowR Fact (f c)) (xs.map f) l (F.image f) h →
        ∃ z∈F,h (f z)∉Set.range f

theorem refl_input_hole (sf : StrictMono f) (E : LowerExact f c)
    (Z : ∀ z∈xs,z<c) (R : Refl (BelowR Fact c) xs c l)
    (N : ¬Refl (BelowR Fact (f c)) (xs.map f) (f c) l) :
    InputHole f c xs l := by
  classical
  change ¬∀ F : Finset Ω,(∀ z∈F,z<f c)→∃ h,Test (BelowR Fact (f c)) (xs.map f) l F h at N
  push Not at N
  obtain ⟨F,L,N⟩:=N
  refine ⟨R,F,L,fun ⟨h,T⟩=>N h T,?_⟩
  by_contra! ran
  obtain ⟨h,T⟩:=test_forward sf E Z R F L ran
  exact N h T

theorem refl_output_hole (sf : StrictMono f) (E : LowerExact f c)
    (R : Refl (BelowR Fact (f c)) (xs.map f) (f c) l)
    (N : ¬Refl (BelowR Fact c) xs c l) :
    OutputHole f c xs l := by
  classical
  change ¬∀ F : Finset Ω,(∀ z∈F,z<c)→∃ h,Test (BelowR Fact c) xs l F h at N
  push Not at N
  obtain ⟨F,L,N⟩:=N
  refine ⟨R,F,L,fun ⟨h,T⟩=>N h T,?_⟩
  intro h T
  by_contra! ran
  obtain ⟨k,Q⟩:=test_reverse sf E F L h T ran
  exact N k Q

def BasicInputHole (f : Ω→Ω) (c : Ω) (xs : List Ω) (l : ℕ) :=
  InputHole f c xs l ∨ (l=3 ∧ xs.length=5 ∧ InputHole f c (xs.drop 3) 1)

def BasicOutputHole (f : Ω→Ω) (c : Ω) (xs : List Ω) (l : ℕ) :=
  OutputHole f c xs l ∨ (l=3 ∧ xs.length=5 ∧ OutputHole f c (xs.drop 3) 1)

theorem basic_input_hole (sf : StrictMono f) (E : LowerExact f c)
    (B : Basic (BelowR Fact c) c (xs++[c]) l)
    (N : ¬Basic (BelowR Fact (f c)) (f c) (xs.map f++[f c]) l) :
    BasicInputHole f c xs l := by
  classical
  have Z : ∀ z∈xs,z<c := fun z hz=>(List.pairwise_append.mp B.1.1).2.2 _ hz _ (by simp)
  have R : Refl (BelowR Fact c) xs c l := by simpa only [List.dropLast_concat] using B.2.1
  rcases Classical.em (Refl (BelowR Fact (f c)) (xs.map f) (f c) l) with r|r
  · right
    by_contra! n
    apply N
    refine ⟨?_,by simpa only [List.dropLast_concat] using r,?_⟩
    · have S := (shape_iff_map (xs:=xs++[c]) (l:=l) sf).mpr B.1
      simpa only [List.map_append,List.map_singleton] using S
    intro hl len
    have len' : xs.length=5 := by simp at len;omega
    have B' := B.2.2 hl (by simp [len'])
    have sh := (shape_iff_map (xs:=(xs++[c]).drop 3) (l:=1) sf).mpr B'.1
    refine ⟨by simpa only [List.map_drop,List.map_append,List.map_singleton] using sh,?_⟩
    have D : (xs++[c]).drop 3=xs.drop 3++[c] := by
      rw [List.drop_append_of_le_length (by omega)]
    have R' : Refl (BelowR Fact c) (xs.drop 3) c 1 := by simpa only [D,List.dropLast_concat] using B'.2
    by_contra! N'
    have D' : (xs.map f++[f c]).drop 3=(xs.drop 3).map f++[f c] := by
      rw [←List.map_singleton,←List.map_append,←List.map_drop,D,List.map_append,List.map_singleton]
    rw [D',List.dropLast_concat] at N'
    exact n hl len' (refl_input_hole sf E (fun _ z=>Z _ (List.mem_of_mem_drop z)) R' N')
  exact .inl (refl_input_hole sf E Z R r)

theorem basic_output_hole (sf : StrictMono f) (E : LowerExact f c)
    (B : Basic (BelowR Fact (f c)) (f c) (xs.map f++[f c]) l)
    (N : ¬Basic (BelowR Fact c) c (xs++[c]) l) :
    BasicOutputHole f c xs l := by
  classical
  have R : Refl (BelowR Fact (f c)) (xs.map f) (f c) l := by
    simpa only [List.dropLast_concat] using B.2.1
  rcases Classical.em (Refl (BelowR Fact c) xs c l) with r|r
  · right
    by_contra! n
    apply N
    refine ⟨?_,by simpa only [List.dropLast_concat] using r,?_⟩
    · apply (shape_iff_map sf).mp
      simpa only [List.map_append,List.map_singleton] using B.1
    intro hl len
    have len' : xs.length=5 := by simp at len;omega
    have B' := B.2.2 hl (by simp [len'])
    refine ⟨?_,?_⟩
    · apply (shape_iff_map sf).mp
      simpa only [List.map_drop,List.map_append,List.map_singleton] using B'.1
    have D : (xs++[c]).drop 3=xs.drop 3++[c] := by
      rw [List.drop_append_of_le_length (by omega)]
    have D' : (xs.map f++[f c]).drop 3=(xs.drop 3).map f++[f c] := by
      rw [←List.map_singleton,←List.map_append,←List.map_drop,D,List.map_append,List.map_singleton]
    have R' : Refl (BelowR Fact (f c)) ((xs.drop 3).map f) (f c) 1 := by
      simpa only [D',List.dropLast_concat] using B'.2
    rw [D,List.dropLast_concat]
    by_contra! N'
    exact n hl len' (refl_output_hole sf E R' N')
  exact .inl (refl_output_hole sf E R r)

#print axioms refl_input_hole
#print axioms refl_output_hole
#print axioms basic_input_hole
#print axioms basic_output_hole
end LogicUnity.CrossRepo.DotIClosureShiftNative
