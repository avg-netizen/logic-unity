-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightChainUpperPieces; 43 of 72 lines, cut by cut.py.
-- Author: Codex (note A-R1815, which presents the file).
import LogicUnity.CrossRepo.HeightChainUpperReplay
import LogicUnity.CrossRepo.RnKappaIndex

/-! # HeightChainUpperPieces

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightChainUpper:
`Pieces`, `pieces`.
-/

namespace LogicUnity.CrossRepo.HeightChainUpper

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace install install_same install_before Links)

open scoped Ordinal Classical

variable {R : Rows} {A B : ℕ → O} {S U V : Finset O}

variable {N n i j k : ℕ} {a b c d x y u v z : O} {f g : O → O} {t r : Trace}

open RnSerialCalibration (rows_refl rows_le rows2_rows1)

open RnAnFamily (rows1_between)

open RnKappaIndex (rows1_trans)

open RnAllRowCore313 (rowTwo_between_of_rowOne)

structure Pieces (R : Rows) (S U V : Finset O) (c d : O) : Prop where
  head : c ∈ S
  eq : insert c U ∪ V = S
  last : d ∈ S
  cd : c ≤ d
  edge : R 1 c d
  left : U ⊂ S
  right : V ⊂ S
  interval : ∀ x ∈ U, c < x ∧ x ≤ d ∧ R 1 c x
  rest : ∀ y ∈ V, d < y
  split : FreeSplit R (insert c U) V

theorem pieces (hR : presents (· ≤ 2) false R) (s : S.Nonempty) :
    ∃ U V c d, Pieces R S U V c d := by
  let c := S.min' s
  have cs : c ∈ S := S.min'_mem _
  have first (y) (m : y ∈ S) : c ≤ y := S.min'_le _ m
  let D := S.filter fun x => R 1 c x
  have dc : c ∈ D := Finset.mem_filter.mpr ⟨cs,rows_refl hR (by decide) (by decide) _⟩
  let q : D.Nonempty := ⟨c,dc⟩
  let d := D.max' q
  have ds : d ∈ S ∧ R 1 c d := Finset.mem_filter.mp (D.max'_mem q)
  let U := D.erase c
  let V := S \ D
  have e : insert c U = D := Finset.insert_erase dc
  have sub : D ⊆ S := Finset.filter_subset _ _
  have cd := first d ds.1
  have last (y) (m : y ∈ V) : d < y := by
    obtain ⟨u,v⟩ := Finset.mem_sdiff.mp m
    exact lt_of_not_ge fun l => v (Finset.mem_filter.mpr
      ⟨u,rows1_between hR (first _ u) l ds.2⟩)
  refine ⟨U,V,c,d,cs,?_,ds.1,cd,ds.2,?_,?_,?_,last,?_⟩
  · rw [e]; exact Finset.union_sdiff_of_subset sub
  · exact ⟨(Finset.erase_subset _ _).trans sub,fun l => Finset.notMem_erase _ _ (l cs)⟩
  · exact ⟨Finset.sdiff_subset,fun l => (Finset.mem_sdiff.mp (l cs)).2 dc⟩
  · intro x hx
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp hx
    exact ⟨lt_of_le_of_ne (first _ (sub m)) ne.symm,D.le_max' _ m,(Finset.mem_filter.mp m).2⟩
  · rw [e]
    intro x hx y hy
    obtain ⟨u,v⟩ := Finset.mem_sdiff.mp hy
    refine ⟨(D.le_max' _ hx).trans_lt (last y hy),?_⟩
    intro w
    exact v (Finset.mem_filter.mpr ⟨u,rows1_trans hR (Finset.mem_filter.mp hx).2 w⟩)

end LogicUnity.CrossRepo.HeightChainUpper
