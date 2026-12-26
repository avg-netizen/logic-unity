-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightChartRows; 15 of 102 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightPure
import LogicUnity.CrossRepo.RnCarlson2016BasicLemmasDeferred

/-! # DotWilkenHeightChartRows

2 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`nativePull`, `nativePull_iff`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 Pull)

open RnKappaRecursion RnCarlsonIncompressible

open RnCarlson2016BasicLemmasDeferred (CoversFixed rows1_imp_rel1)

open RnSerialCalibration (rows_le)

open Alexander313.Carlson (coreBound FirstCondition LinkedCondition)

def nativePull (rows : Rows) (a b : O) (side : O → O → Prop) : Prop :=
  ∀ X Y : Finset O, (∀ x∈X,x<a) → (∀ y∈Y,a≤y ∧ y<b) →
    ∃ f : O→O, CoversFixed rows X Y f ∧
      (∀ x∈X,∀ y∈Y,x<f y) ∧ (∀ y∈Y,f y<a) ∧ ∀ y∈Y,side y (f y)

theorem nativePull_iff {rows : Rows} {a b : O} {side : O → O → Prop} :
    nativePull rows a b side ↔ Pull 1 (rows 1) (rows 2) a b side := by
  constructor
  · intro h X Y x y _
    obtain ⟨f,⟨hf,fx⟩,sep,bd,lk⟩ := h X Y x y
    exact ⟨f,DotWilkenHeightPure.cover_one.2
      ⟨hf.1,fun i hi j hj=>⟨hf.2.1 i hi j hj,hf.2.2 i hi j hj⟩,fx⟩,sep,bd,lk⟩
  · intro h X Y x y
    obtain ⟨f,hf,sep,bd,lk⟩ := h X Y x y (DotWilkenHeightPure.closed_one _)
    obtain ⟨m,rows,fx⟩ := DotWilkenHeightPure.cover_one.1 hf
    exact ⟨f,⟨⟨m,fun i hi j hj=>(rows i hi j hj).1,fun i hi j hj=>(rows i hi j hj).2⟩,fx⟩,sep,bd,lk⟩

end LogicUnity.CrossRepo.DotWilkenHeight
