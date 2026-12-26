-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCoreTwoPlainCount; 43 of 64 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadCoreTwoPlainRec
import LogicUnity.CrossRepo.RoadFreeExtMain

/-! (Text of the whole file in the library; not everything it names is kept here.)

# The program's points are well-ordered: the short way, for the count

`points_wf`: the points that the program of `RoadCoreTwoPlain` generates from k points are well-ordered. The proof uses only two things: a model with a chain of k good points
(`RoadFree.chains`), and the extension of coverings (`sq_cov`). It does not use that every possible step is carried out, nor reflection among the generated points, nor the free
extension of `RoadFreeExt*`. This is the form that `lanes/main/agents-2026-12-23/count-program/NOTE.md` counts in Π¹₂-CA₀.
-/

namespace LogicUnity.CoreTwo

open Set LogicUnity.CrossRepo.RoadFree

set_option autoImplicit false

/-- A sequence of steps from the chain of k points; nothing is asked about which steps are carried out. -/
def Steps (k : ℕ) (s : ℕ → Stage) : Prop := s 0 = start k ∧ ∀ n, s (n + 1) = s n ∨ ∃ d G F T μ, Step (s n) (s (n + 1)) d G F T μ

/-- **The extension lemma for the plain stages.** If S satisfies the laws, its relations reflect, and it contains a chain of k points, then all generated points map into S. -/
theorem cov_into {B : Type*} [LinearOrder B] {S : Str B} (hS : Rfl S) {k : ℕ} {s : ℕ → Stage} (hs : Steps k s) {g : ℕ → B} (hm : ∀ i j, i < j → j < k → g i < g j)
    (hE : ∀ i < k, g i ∈ S.E) (h2 : ∀ i j, i < j → j < k → S.R2 (g i) (g j)) : ∃ f, Cov (U s) S f := by
  let f : ℚ → B := fun x => g x.num.toNat
  have hf : ∀ i : ℕ, f i = g i := fun i => by simp [f]
  have mono : ∀ x ∈ (start k).pts, ∀ y ∈ (start k).pts, x < y → f x < f y := by
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, hj, rfl⟩ h
    rw [hf, hf]; exact hm i j (by exact_mod_cast h) hj
  have mem : ∀ x ∈ (start k).pts, f x ∈ S.E := by rintro _ ⟨i, hi, rfl⟩; rw [hf]; exact hE i hi
  have c0 : Cov (toSg (s 0)).K S f := by
    rw [hs.1]
    refine ⟨mono, mem, ?_, ?_⟩
    · rintro x l ⟨h1, h3, i, j, ij, jk, rfl, h4⟩
      have hi : (i : ℚ) ∈ (start k).pts := ⟨i, ij.trans jk, rfl⟩
      have hj : (j : ℚ) ∈ (start k).pts := ⟨j, jk, rfl⟩
      have h5 := map_lt_on (l := [(i : ℚ)]) mono (by simpa using hi) h1.1 h3
      have h6 := map_le_on (l' := [(j : ℚ)]) mono h1.1 (by simpa using hj) h4
      have h7 : S.R1 (f i) [f j] := by rw [hf, hf]; exact hS.laws.sub (h2 i j ij jk)
      exact hS.laws.btw h7 (Pt.map (E := (start k).pts) h1 mono mem) h5 h6
    · rintro x y ⟨i, j, ij, jk, rfl, rfl⟩
      rw [hf, hf]; exact h2 i j ij jk
  obtain ⟨f', h, -⟩ := sq_cov hS (sq_of hs.1 hs.2) c0
  exact ⟨f', h⟩

/-- **The generated points are well-ordered**, for every sequence of steps. -/
theorem steps_wf {k : ℕ} {s : ℕ → Stage} (hs : Steps k s) : (⋃ n, (s n).pts).WellFoundedOn (· < ·) := by
  obtain ⟨⟨T, β, g, hT, hg, -⟩, -⟩ := chains k
  let g' : ℕ → LogicUnity.CrossRepo.RoadFree.O := fun i => if h : i < k then g ⟨i, h⟩ else 0
  have e : ∀ {i} (h : i < k), g' i = g ⟨i, h⟩ := fun h => dif_pos h
  obtain ⟨f, hf⟩ := cov_into (S := T) ⟨hT.gd.laws, hT.r1, hT.r2⟩ hs (g := g') (fun i j ij jk => by rw [e jk, e (ij.trans jk)]; exact hg.mono ij)
    (fun i hi => by rw [e hi]; exact hg.mem _) (fun i j ij jk => by rw [e jk, e (ij.trans jk)]; exact hg.r2 ⟨i, ij.trans jk⟩ ⟨j, jk⟩ (mem_ck2.2 ij))
  refine wellFoundedOn_iff_no_descending_seq.2 fun u hu => ?_
  have hu' : ∀ n, u n ∈ (U s).E := fun n => by rw [u_E]; exact hu n
  have : StrictAnti fun n => f (u n) := strictAnti_nat_of_succ_lt fun n => hf.mono _ (hu' _) _ (hu' _) (u.map_rel_iff.2 (Nat.lt_succ_self n))
  obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := (· < ·)) fun n => f (u n)
  exact hn (this (Nat.lt_succ_self n))

/-- **The points of the program are well-ordered.** -/
theorem points_wf (k : ℕ) : {x | ∃ n, x ∈ (prog k tl n).pts}.WellFoundedOn (· < ·) := by
  have h : Generation k fun n => (prog k tl n).toStage := prog_gen k tl tl_often
  have h' : Steps k fun n => (prog k tl n).toStage := ⟨h.start, h.step⟩
  have e : (⋃ n, (prog k tl n).toStage.pts) = {x | ∃ n, x ∈ (prog k tl n).pts} := by ext x; rw [mem_iUnion]; rfl
  exact e ▸ steps_wf h'

end LogicUnity.CoreTwo
