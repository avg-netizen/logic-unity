import LogicUnity.Lanes.AstraA8.HistoryProfileArchiveGuard

/-! For a literal high-head read, fixed old addresses automatically
preserve their predecessor edges. The finite archive test therefore
reduces exactly to the caller's moved input slots. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
variable {W : Pat} {r : R} {i x : ℕ}

def inputArchiveGuard (W : Pat) (r : R) : Bool :=
  (inputs r).all fun x=>
    admitted_name r (predecessor W x) &&
      decide (predecessor W (act r x)=act r (predecessor W x))

theorem predecessor_in_old_prefix (lo : 0<x) (b : x ≤ i) :
    predecessor (W.take i) x=predecessor W x := by
  have e : (W.take i).take i=W.take i := by simp
  exact RawSpineCompletion.preceding_same e lo b

theorem dom_of_before_head (row : RowAt n r) (lo : x<hd r) : Dom r x := by
  intro lower
  have cut := cuts row
  have e : allowed r x := ⟨by omega,.inl lo⟩
  exact ⟨send r x,(dispatch row).mpr ⟨e,rfl⟩⟩

theorem literal_input_guard_iff (v : Valid W) (row : RowAt (W.length+1) r) (hi : 3≤hd r) :
    inputArchiveGuard W r=true ↔
      ArchiveMap (W.take (cutLo r-1)) W (act r) (Dom r) := by
  let H := W.take (cutLo r-1)
  have caps := cuts row
  have gap : hd r≤cutLo r := head_le_cut row.increasing row.step_fits
  have fit : cutLo r-1≤W.length := by omega
  have len : H.length=cutLo r-1 := by unfold H;rw [List.length_take];omega
  have F := act_ren row hi
  have vH := v.prefix
    (List.prefix_of_prefix_length_le v.starts (List.take_prefix (cutLo r-1) W)
      (by change 2≤H.length;omega)) (List.take_prefix (cutLo r-1) W)
  rw [inputArchiveGuard,List.all_eq_true]
  constructor
  · intro all
    have saved (x : ℕ) (dom : Dom r x) (pos : 0<x) (old : x≤H.length) :
        Dom r (predecessor H x) ∧ predecessor W (act r x)=act r (predecessor H x) := by
      have prior : predecessor H x=predecessor W x :=
        predecessor_in_old_prefix (W:=W) (i:=cutLo r-1) pos (by omega)
      have lower : x<cutLo r := by omega
      by_cases fixed : x<hd r
      · have small := predecessor_lt vH pos old
        have below : predecessor H x<hd r := small.trans fixed
        exact ⟨dom_of_before_head row below,by rw [Loose.fix row fixed,Loose.fix row below,prior]⟩
      obtain ⟨y,map⟩ := dom lower
      have member : x∈inputs r := by
        rcases ((dispatch row).mp map).1.2 with early|named|inside
        · exact (fixed early).elim
        · exact named
        omega
      have e := all _ member
      rw [Bool.and_eq_true,admitted_name_iff,decide_eq_true_eq] at e
      exact prior.symm ▸ e
    exact ⟨F.small _ (by decide),F.fix _ (by decide),F.lt,
      fun x m p b=>(saved x m p b).1,fun x m p b=>(saved x m p b).2⟩
  intro book x mx
  have arm := inputs_between row mx
  have pos : 0<x := by omega
  have old : x≤H.length := by omega
  have prior : predecessor H x=predecessor W x := predecessor_in_old_prefix (W:=W) (i:=cutLo r-1) pos (by omega)
  have dom : Dom r x := by
    intro _
    have allow : allowed r x := ⟨by omega,.inr (.inl mx)⟩
    exact ⟨send r x,(dispatch row).mpr ⟨allow,rfl⟩⟩
  have c := book.closed x dom pos old
  have e := book.edge x dom pos old
  rw [prior] at c e
  simp [admitted_name_iff.mpr c,e]

theorem literal_guard_eq_inputs (v : Valid W) (row : RowAt (W.length+1) r) (hi : 3≤hd r) :
    archiveGuard (W.take (cutLo r-1)) W (admitted_name r) (act r)=inputArchiveGuard W r := by
  have bounds := cuts row
  have len : (W.take (cutLo r-1)).length=cutLo r-1 := by rw [List.length_take];omega
  have same := (literal_archive_guard_iff row hi len).trans (literal_input_guard_iff v row hi).symm
  exact Bool.eq_iff_iff.mpr same

theorem input_guard_defect (bad : inputArchiveGuard W r=false) :
    ∃ x∈inputs r, ¬Dom r (predecessor W x) ∨
      predecessor W (act r x)≠act r (predecessor W x) := by
  have fail : ¬inputArchiveGuard W r=true := by rw [bad];decide
  rw [inputArchiveGuard,List.all_eq_true] at fail
  push Not at fail
  obtain ⟨x,m,h⟩ := fail
  refine ⟨x,m,?_⟩
  by_cases supported : Dom r (predecessor W x)
  · exact .inr (fun edge=>h (by simp [admitted_name_iff.mpr supported,edge]))
  exact .inl supported

theorem named_moving_failure_split (v : Valid (W++[r])) (s : Stable (W++[r])) (rk : Ranked W)
    (c : Raw.case (W++[r])=.M) (fail : ¬Ranked (W++[r])) (hi : 3≤hd r)
    (fit : Fits r (spanRows W r)) :
    (∃ x∈inputs r, ¬Dom r (predecessor W x) ∨
      predecessor W (act r x)≠act r (predecessor W x)) ∨
    ∃ X D q Y, M (W++[r])=some X ∧
      Relation.ReflTransGen (TestStep W) (W++D++[q]) X ∧
      Valid (W++D++[q]) ∧ Stable (W++D++[q]) ∧ A (W++D) ∧
      ¬A (W++D++[q]) ∧ RawCallOrder.StepR RawCallOrder.rawStep Y (W++D++[q]) ∧ ¬A Y ∧
      ((Raw.case (W++D++[q])=.M ∧ cutLo q≤W.length) ∨
       (Raw.case (W++D++[q])=.limit ∧ src q≤W.length)) := by
  by_cases gate : inputArchiveGuard W r=true
  · have row := rowAt_last v
    have cuts' := cuts row
    have p : 3≤cutLo r := hi.trans (head_le_cut row.increasing row.step_fits)
    have root : base<+:W := List.prefix_of_prefix_length_le v.starts (List.prefix_append ..)
      (by change 2≤W.length;omega)
    have valid := v.prefix root (List.prefix_append ..)
    exact .inr (archived_transient_boundary v s rk c fail hi fit
      ((literal_input_guard_iff valid row hi).mp gate))
  exact .inl (input_guard_defect (Bool.eq_false_iff.mpr gate))

open History.GapExample in
theorem input_guard_fixture :
    let W₀ := History.GapExample.W
    inputs tag=[3] ∧ inputArchiveGuard W₀ tag=true ∧
    inputArchiveGuard (W₀.take 7++[nodeRow 7 8]) tag=false := by decide

#print axioms literal_input_guard_iff
#print axioms literal_guard_eq_inputs
#print axioms input_guard_fixture
#print axioms input_guard_defect
#print axioms named_moving_failure_split
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
