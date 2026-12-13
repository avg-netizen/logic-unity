import LogicUnity.Lanes.AstraA8.HistoryProfileTransientBoundary
import LogicUnity.Lanes.AstraA8.HistoryGapExample

/-! An old predecessor archive has a finite, exact test. A failed
test has a concrete old edge, not a new unbounded completion trace. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
variable {P Q W : Pat} {r : R} {i : ℕ} {f : ℕ→ℕ} {support : ℕ→Bool}

def archiveGuard (P Q : Pat) (support : ℕ→Bool) (f : ℕ→ℕ) : Bool :=
  (List.range (P.length+1)).all fun x=>
    if decide (0<x) && support x then
      support (predecessor P x) && decide (predecessor Q (f x)=f (predecessor P x))
    else true

theorem archive_guard_iff (F : Ren P.length Q.length (fun x=>support x=true) f) :
    archiveGuard P Q support f=true ↔ ArchiveMap P Q f (fun x=>support x=true) := by
  rw [archiveGuard,List.all_eq_true]
  constructor
  · intro all
    have both (x : ℕ) (hx : support x=true) (pos : 0<x) (le : x≤P.length) :
        support (predecessor P x)=true ∧ predecessor Q (f x)=f (predecessor P x) := by
      have a := all x (List.mem_range.mpr (by omega))
      simpa [pos,hx] using a
    exact ⟨F.small 0 (by decide),F.fix 0 (by decide),F.lt,
      fun x m p le=>(both x m p le).1,fun x m p le=>(both x m p le).2⟩
  intro a x hx
  have le := List.mem_range.mp hx
  by_cases pos : 0<x
  · by_cases mem : support x=true
    · simp [pos,mem,a.closed _ mem pos (by omega),a.edge _ mem pos (by omega)]
    simp [pos,Bool.eq_false_iff.mpr mem]
  simp [pos]

theorem archive_guard_defect (bad : archiveGuard P Q support f=false) :
    ∃ x, 0<x ∧ x≤P.length ∧ support x=true ∧
      (support (predecessor P x)=false ∨ predecessor Q (f x)≠f (predecessor P x)) := by
  have no : ¬archiveGuard P Q support f=true := by rw [bad];decide
  rw [archiveGuard,List.all_eq_true] at no
  push Not at no
  obtain ⟨x,mem,defect⟩ := no
  have le := List.mem_range.mp mem
  by_cases pos : 0<x
  · by_cases sx : support x=true
    · simp only [pos,decide_true,sx,Bool.and_self,if_true] at defect
      refine ⟨x,pos,by omega,sx,?_⟩
      by_cases root : support (predecessor P x)=true
      · exact .inr (fun eq=>defect (by simp [root,eq]))
      exact .inl (Bool.eq_false_iff.mpr root)
    simp [pos,Bool.eq_false_iff.mpr sx] at defect
  simp [pos] at defect

def admitted_name (r : R) (x : ℕ) : Bool :=
  if x<cutLo r then (apEntry r.1 r.2 x).isSome else true

theorem admitted_name_iff : admitted_name r x=true ↔ Dom r x := by
  unfold admitted_name Dom
  by_cases h : x<cutLo r
  · rw [if_pos h]
    simp only [h,true_implies]
    exact Option.isSome_iff_exists
  simp [h]

theorem literal_archive_guard_iff (row : RowAt (W.length+1) r) (hi : 3≤hd r)
    (len : (W.take (cutLo r-1)).length=cutLo r-1) :
    archiveGuard (W.take (cutLo r-1)) W (admitted_name r) (act r)=true ↔
      ArchiveMap (W.take (cutLo r-1)) W (act r) (Dom r) := by
  have shape : (fun x=>admitted_name r x=true)=Dom r := by
    funext x
    exact propext admitted_name_iff
  have F : Ren (W.take (cutLo r-1)).length W.length (Dom r) (act r) := by
    rw [len]
    exact act_ren row hi
  exact shape ▸ archive_guard_iff (shape.symm ▸ F)

/-- An actual bad high-head transient either has a finite old archive
defect, or reaches a precise external read over a ranked prefix. -/
theorem moving_failure_split (v : Valid (W++[r])) (s : Stable (W++[r])) (rk : Ranked W)
    (c : Raw.case (W++[r])=.M) (fail : ¬Ranked (W++[r])) (hi : 3≤hd r)
    (fit : Fits r (spanRows W r)) :
    let H := W.take (cutLo r-1)
    (∃ x, 0<x ∧ x≤H.length ∧ Dom r x ∧
      (¬Dom r (predecessor H x) ∨ predecessor W (act r x)≠act r (predecessor H x))) ∨
    ∃ X D q Y, M (W++[r])=some X ∧
      ReflTransGen (TestStep W) (W++D++[q]) X ∧
      Valid (W++D++[q]) ∧ Stable (W++D++[q]) ∧ A (W++D) ∧
      ¬A (W++D++[q]) ∧ StepR rawStep Y (W++D++[q]) ∧ ¬A Y ∧
      ((Raw.case (W++D++[q])=.M ∧ cutLo q≤W.length) ∨
       (Raw.case (W++D++[q])=.limit ∧ src q≤W.length)) := by
  intro H
  by_cases h : archiveGuard H W (admitted_name r) (act r)=true
  · have row := rowAt_last v
    have bounds := cuts row
    have len : H.length=cutLo r-1 := by unfold H;rw [List.length_take];omega
    exact .inr (archived_transient_boundary v s rk c fail hi fit
      ((literal_archive_guard_iff row hi len).mp h))
  have no := Bool.eq_false_iff.mpr h
  obtain ⟨x,pos,lim,sup,why⟩ := archive_guard_defect no
  refine .inl ⟨x,pos,lim,admitted_name_iff.mp sup,?_⟩
  rcases why with unsupported|bad
  · exact .inl (fun yes=>h_false (admitted_name_iff.mpr yes) unsupported)
  exact .inr bad
where
  h_false {b : Bool} (e : b=true) (d : b=false) : False := by
    rw [d] at e
    contradiction

open History.GapExample in
theorem exact_guard_control :
    let W₀ := History.GapExample.W
    archiveGuard (W₀.take 5) W₀ (admitted_name tag) (act tag)=true ∧
      let X := W₀.take 7++[nodeRow 7 8]
      archiveGuard (X.take 5) X (admitted_name tag) (act tag)=false := by decide

#print axioms archive_guard_iff
#print axioms archive_guard_defect
#print axioms moving_failure_split
#print axioms exact_guard_control
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
