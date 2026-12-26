-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightChainUpperEnded; 63 of 99 lines, cut by cut.py.
-- Author: Codex (note A-R1815, which presents the file).
import LogicUnity.CrossRepo.HeightChainUpperCompile
import LogicUnity.CrossRepo.HeightWilkenTraceBound

/-! # HeightChainUpperEnded

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightChainUpper:
`small`.
-/

namespace LogicUnity.CrossRepo.HeightChainUpper

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace install install_same install_before Links)

open HeightWilkenTrace (Legal Play)

open RnChainVeblenCube (chainValue)

open DotWilkenHeight (StrictTwoChain chainValue_le_of_nativeChain nativeChainLast)

open scoped Ordinal Classical

variable {R : Rows} {A B : ℕ → O} {S U V : Finset O}

variable {N n i j k : ℕ} {a b c d x y u v z : O} {f g : O → O} {t r : Trace}

open RnSerialCalibration (rows_refl rows_le rows2_rows1)

open RnAnFamily (rows1_between)

open RnKappaIndex (rows1_trans)

open RnAllRowCore313 (rowTwo_between_of_rowOne)

open RnBeyondCore (rows2_trans)

open Proofs.N61 (canonicalRange)

open RnCodedMinima (codeValue_valueIs codeValue_eq_canonical)

open HeightWilkenTrace (Ended)

open RnSerialCalibration (hardWall_zero)

/-- Reinsert a possible zero. The first positive position of a play
must be strictly above zero. No positive edge can start at zero. -/
theorem replay_zero (hR : presents (· ≤ 2) false R)
    (p : Replay R A B 0 (S.erase 0) 0 z f) :
    ∃ g : O → O, (∀ x ∈ S, g x ≤ z) ∧
      (∀ x ∈ S, ∀ y ∈ S, x < y → g x < g y) ∧
      ∀ k ≤ 2, ∀ x ∈ S, ∀ y ∈ S, R k x y → R k (g x) (g y) := by
  let g := fun x => if x = 0 then (0:O) else f x
  have a (x) (h : x ∈ S) (l : 0 < x) : x ∈ S.erase 0 := Finset.mem_erase.mpr ⟨l.ne',h⟩
  have t (x) (h : x ∈ S) (y) (m : y ∈ S) (l : x < y) :
      g x < g y ∧ (R 1 x y → R 1 (g x) (g y)) ∧ (R 2 x y → R 2 (g x) (g y)) := by
    have u := zero_le.trans_lt l
    rcases eq_or_ne x 0 with rfl|e
    · have w := hardWall_zero hR 0 le_rfl y l
      simp only [g,if_pos rfl,if_neg u.ne']
      exact ⟨(p.bounds _ (a _ m l)).1,fun q => (w q).elim,
        fun q => (w (rows2_rows1 hR q)).elim⟩
    simp only [g,if_neg e,if_neg u.ne']
    exact p.pairs x (a _ h (lt_of_le_of_ne zero_le (Ne.symm e))) y (a _ m u) l
  refine ⟨g,?_,fun x h y m l => (t x h y m l).1,?_⟩
  · intro x h
    dsimp only [g]
    split
    · exact zero_le
    · rename_i e
      exact (p.bounds _ (a _ h (lt_of_le_of_ne zero_le (Ne.symm e)))).2
  intro k hk x h y m l
  rcases (rows_le hR hk l).eq_or_lt with rfl|xy
  · rcases Nat.eq_zero_or_pos k with rfl|v
    · exact (hR.1 _ _).mpr le_rfl
    exact rows_refl hR v hk _
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · exact (hR.1 _ _).mpr (t _ h _ m xy).1.le
  · exact (t _ h _ m xy).2.1 l
  · exact (t _ h _ m xy).2.2 l

theorem small (hR : presents (· ≤ 2) false R) (n : ℕ) :
    ∀ x ∈ canonicalRange 2, x < chainValue (n+2) → Ended R (n+1) x := by
  rintro x ⟨d,r,eq⟩ low
  have least := codeValue_valueIs hR r
  rw [codeValue_eq_canonical hR r,eq] at least
  obtain ⟨⟨f,cv,mx⟩,best⟩ := least
  let S := Finset.univ.image f
  have mem (i) : f i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have range (u) (h : u ∈ S.erase 0) : 0 < u ∧ u ≤ x := by
    obtain ⟨e,h⟩ := Finset.mem_erase.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨lt_of_le_of_ne zero_le (Ne.symm e),mx.2 ⟨i,rfl⟩⟩
  have s : Stack R (fun _ => 0) 0 := fun _ h => (Nat.not_lt_zero _ h).elim
  obtain ⟨t,l,p,k⟩ := compile hR s (fun _ _ => le_rfl) zero_le range low
  refine ⟨t,l,p,?_⟩
  intro z h
  obtain ⟨g,q⟩ := k _ _ _ h
  obtain ⟨e,b,inc,rows⟩ := replay_zero hR q
  have copy : covers R 2 d (e ∘ f) :=
    ⟨fun i j h => inc _ (mem i) _ (mem j) (cv.1 h),
      fun a ah i j h => rows a ah _ (mem i) _ (mem j) (cv.2 a ah i j h)⟩
  obtain ⟨i,hi⟩ := mx.1
  have top : IsGreatest (Set.range (e ∘ f)) (e (f i)) := by
    refine ⟨⟨i,rfl⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    have w : f j ≤ f i := (mx.2 ⟨j,rfl⟩).trans_eq hi.symm
    exact copy.1.monotone (cv.1.le_iff_le.mp w)
  exact (best ⟨_,copy,top⟩).trans (b _ (mem i))

end LogicUnity.CrossRepo.HeightChainUpper
