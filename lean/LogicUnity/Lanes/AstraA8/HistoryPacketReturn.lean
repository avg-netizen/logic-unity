import LogicUnity.Lanes.AstraA8.HistoryPacketPlacement

/-! Discharge the renewed completion debt of a stable donor at a
single matching edge. No full predecessor archive is required. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
variable {W U : Pat} {q r : R}

/-- The placement overloads what counts as the first predecessor of
a moved upper gap. Only crossing the moved lower gap creates new
completion work; equality of full history lists is unnecessary. -/
theorem literal_completion_gap_test (v : Valid (W++[q]))
    (hi : 3≤hd q) (fit : Fits q (spanRows W q))
    (inRead : r∈spanRows W q) (su : suitable r.1=true) (m : gapHi r∈inputs q) :
    let C := W++(spanRows W q).map (mapRow (act q))
    names C (mapRow (act q) r)=[] ↔ predecessor W (act q (gapHi r))≤act q (gapLo r) := by
  intro C
  let t := mapRow (act q) r
  have row := rowAt_last v
  have qcuts := cuts row
  have qhi := (inputs_between row m).2
  have ren := act_ren row hi
  have cp := copied_of_fits v hi fit
  have cv := copied_valid v cp
  have tv : t∈C := List.mem_append_right _ (List.mem_map_of_mem inRead)
  obtain ⟨j,hj,tj⟩ := List.getElem_of_mem tv
  have trow := cv.rows j hj
  rw [tj] at trow
  have ts : suitable t.1=true := by simpa [t,mapRow,suitable] using su
  have bt := gap_bounds trow ts
  have sz := suitable_size trow ts
  have step : r.2=t.2 := rfl
  have len : r.1.length=t.1.length := (List.length_map _).symm
  have srcMem : gapHi r∈r.1 := by
    unfold gapHi
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have ehi : gapHi t=act q (gapHi r) := by simp only [gapHi,t,mapRow,ren.get]
  have elo : gapLo t=act q (gapLo r) := by simp only [gapLo,t,mapRow,ren.get]
  have b : gapHi t≤W.length := by
    rw [ehi]
    exact ren.low (fit.dom _ inRead _ srcMem) (by omega)
  have pre : W<+:C := List.prefix_append ..
  have fitW : 2≤W.length := by
    have h : hd q≤cutLo q := head_le_cut row.increasing row.step_fits
    omega
  have vw := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) fitW) (List.prefix_append ..)
  rw [←ehi,←elo,names,←RawCompletionPrefix.inserted_prefix vw pre b,List.reverse_eq_nil_iff]
  exact RawStableCopy.triv_iff_predecessor vw bt.1 b

/-- A single edge certificate is enough at the moved root of this
particular read. Every unnamed or fixed root is separately harmless. -/
theorem gap_test_preserved_edge (v : Valid (W++[q])) (s : Stable W)
    (hi : 3≤hd q) (fit : Fits q (spanRows W q))
    (inRead : r∈spanRows W q) (su : suitable r.1=true) (m : gapHi r∈inputs q)
    (on : Dom q (predecessor W (gapHi r)))
    (edge : predecessor W (act q (gapHi r))=act q (predecessor W (gapHi r))) :
    let C := W++(spanRows W q).map (mapRow (act q))
    names C (mapRow (act q) r)=[] := by
  have row := rowAt_last v
  have qcuts := cuts row
  have qlo : hd q≤cutLo q := head_le_cut row.increasing row.step_fits
  have lo : 0<cutLo q := by omega
  obtain ⟨k,hk,rEq⟩ := List.getElem_of_mem inRead
  obtain ⟨p,hp⟩ := span_get (P:=W) (r:=q) k hk
  have old : r∈W := by rw [←rEq,hp];exact List.getElem_mem p
  obtain ⟨x,hx,xEq⟩ := List.getElem_of_mem old
  have rrow := v.rows x (by rw [List.length_append];omega)
  rw [List.getElem_append_left hx,xEq] at rrow
  have gap := gap_bounds rrow su
  have sz := suitable_size rrow su
  have low : gapLo r∈r.1 := by
    unfold gapLo
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have fitW : 2≤W.length := by omega
  have vw := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) fitW) (List.prefix_append ..)
  have none : Triv W r := by simpa only [List.append_nil] using s [] _ (by simpa using old) su
  have stop := (RawStableCopy.triv_iff_predecessor vw gap.1 (by omega)).mp none
  apply (literal_completion_gap_test v hi fit inRead su m).mpr
  rw [edge]
  rcases stop.eq_or_lt with e|l
  · rw [e]
  exact ((act_ren row hi).lt on (fit.dom _ inRead _ low) l).le

private theorem sweep_no_open {C B D : Pat} {i : ℕ}
    (placeRows : ∀ j (hj : j<B.length), RowAt (i+j) B[j])
    (quiet : ∀ r∈B, suitable r.1=true → names C r=[]) :
    sweep C i B D=B++D := by
  induction B generalizing i with
  | nil => rfl
  | cons t B ih =>
    have trow : RowAt i t := by
      have h := placeRows 0 (by simp)
      change RowAt (i+0) t at h
      simpa only [Nat.add_zero] using h
    have deeper (j : ℕ) (h : j<B.length) : RowAt (i+1+j) B[j] := by
      have g := placeRows (j+1) (by simp;omega)
      change RowAt (i+(j+1)) B[j] at g
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using g
    rw [sweep,place,ih deeper (fun r m=>quiet r (List.mem_cons_of_mem _ m))]
    by_cases awake : suitable t.1=true
    · have empty := quiet t (by simp) awake
      have iden : sh (i+1) 0=id := by funext x;simp [sh]
      have rowsId : mapRow id=id := by funext x;simp [mapRow]
      rw [if_pos awake,put,empty,no_names trow,List.length_nil,iden,rowsId,List.map_id]
      rfl
    rw [if_neg awake]
    rfl

/-- Compare the actual returned M with the ordinary copy using only
the tests for the moved upper gaps that are read. No check is needed
at a moved input which is never queried by a suitable donor row. -/
theorem literal_quiet_return (v : Valid (W++[q])) (s : Stable W)
    (hi : 3≤hd q) (fit : Fits q (spanRows W q))
    (stop : ∀ r∈spanRows W q, suitable r.1=true → gapHi r∈inputs q →
      predecessor W (act q (gapHi r))≤act q (gapLo r)) :
    M (W++[q])=copied (W++[q]) := by
  let B := (spanRows W q).map (mapRow (act q))
  let C := W++B
  have cp : copied (W++[q])=some C := copied_of_fits v hi fit
  have cv := copied_valid v cp
  rw [cp,(finish_copy v cp).1,finish_block cv s]
  have place (j : ℕ) (hj : j<B.length) : RowAt (W.length+1+j) B[j] := by
    have bound : W.length+j<C.length := by unfold C;rw [List.length_append];omega
    have r := cv.rows (W.length+j) bound
    change RowAt (W.length+j+1) (W++B)[W.length+j] at r
    rw [List.getElem_append_right (by omega)] at r
    simp only [Nat.add_sub_cancel_left] at r
    simpa only [Nat.add_right_comm] using r
  have silent (t : R) (mt : t∈B) (su : suitable t.1=true) : names C t=[] := by
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mt
    have yes : suitable r.1=true := by simpa only [mapRow,suitable,List.length_map] using su
    by_cases reads : gapHi r∈inputs q
    · exact (literal_completion_gap_test v hi fit mr yes reads).mpr (stop _ mr yes reads)
    exact (literal_profile v s hi fit mr yes).trans (if_neg reads)
  rw [sweep_no_open place silent,List.append_nil]

/-- An interior packet name is fenced off from new completion debt
whenever the old source tape is still the prefix supplying its
predecessor. This does not assume a matching bottom seam. -/
theorem packet_interior_quiet {C Z L Tail : Pat} {z : R} {f : ℕ→ℕ}
    {i d n j k : ℕ} (zr : RowAt i z) (awake : suitable z.1=true)
    (vZ : Valid Z) (loc : L.length+1=i+d)
    (jpos : 2≤j) (jfit : j≤(names C z).length) (oldNames : ∀ x∈names C z,x≤n)
    (ord : Increasing (names C z)) (fitZ : ∀ x∈names C z,gapLo z<x ∧ x<gapHi z)
    (fix : ∀ x≤n,f x=x) (top : ∀ x≥i,f x=x+d) (mono : StrictMono f)
    (form : Z=L++(compBlock z i (names C z)).map (mapRow f)++Tail)
    (frame : W=L++((compBlock z i (names C z)).map (mapRow f)).take j)
    (face : q=((compBlock z i (names C z)).map (mapRow f)).getD j ([],0))
    (source : C.take n=W.take n)
    (v : Valid (W++[q])) (s : Stable W) (hi : 3≤hd q) (fit : Fits q (spanRows W q))
    (inRead : r∈spanRows W q) (su : suitable r.1=true)
    (above : 0<k) (early : k+1<j) (root : gapHi r=(names C z).getD k 0) :
    let N := W++(spanRows W q).map (mapRow (act q))
    names N (mapRow (act q) r)=[] := by
  have checks := placed_packet_checks zr awake vZ loc jpos jfit oldNames ord fitZ fix top mono form
  dsimp only at checks
  rw [←frame,←face] at checks
  have named := (checks.1 k early).1
  have edge := checks.2.1 k above early
  let T := names C z
  have kt : k<T.length := by change k<(names C z).length;omega
  have labs : 0<T.getD k 0 ∧ T.getD k 0≤n := by
    rw [List.getD_eq_getElem _ _ kt]
    exact ⟨by have b := fitZ _ (List.getElem_mem kt);omega,oldNames _ (List.getElem_mem kt)⟩
  have same := RawSpineCompletion.preceding_same source labs.1 labs.2
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have eq : predecessor C (T.getD (a+1) 0)=T.getD a 0 := by
    rw [List.getD_eq_getElem _ _ kt,List.getD_eq_getElem _ _ (by omega)]
    exact names_predecessor kt
  have oldNamed : predecessor W (gapHi r)∈inputs q := by
    rw [root,←same,eq]
    exact (checks.1 a (by omega)).1
  have row := rowAt_last v
  have dispatch := (inputs_between row oldNamed).2
  have allowed : Dom q (predecessor W (gapHi r)) := by
    intro h
    have b := cuts row
    exact ⟨send q _, (Wide.dispatch row).mpr ⟨⟨by omega,.inr (.inl oldNamed)⟩,rfl⟩⟩
  have still : predecessor W (act q (gapHi r))=act q (predecessor W (gapHi r)) := by
    rw [root,←same]
    exact edge
  exact gap_test_preserved_edge v s hi fit inRead su (root.symm ▸ named) allowed still

/-- On the next literal M read, a renewed completion can only come
from an original retained name or the one least inserted input:
the number of interior siblings does not add boundary obligations. -/
theorem packet_return_opening {C Z L Tail : Pat} {z : R} {f : ℕ→ℕ}
    {i d n j : ℕ} (zr : RowAt i z) (awake : suitable z.1=true)
    (vZ : Valid Z) (loc : L.length+1=i+d)
    (jpos : 2≤j) (jfit : j≤(names C z).length) (oldNames : ∀ x∈names C z,x≤n)
    (ord : Increasing (names C z)) (fitZ : ∀ x∈names C z,gapLo z<x ∧ x<gapHi z)
    (fix : ∀ x≤n,f x=x) (top : ∀ x≥i,f x=x+d) (mono : StrictMono f)
    (form : Z=L++(compBlock z i (names C z)).map (mapRow f)++Tail)
    (frame : W=L++((compBlock z i (names C z)).map (mapRow f)).take j)
    (face : q=((compBlock z i (names C z)).map (mapRow f)).getD j ([],0))
    (source : C.take n=W.take n)
    (v : Valid (W++[q])) (s : Stable W) (hi : 3≤hd q) (fit : Fits q (spanRows W q))
    (inRead : r∈spanRows W q) (su : suitable r.1=true) :
    let N := W++(spanRows W q).map (mapRow (act q))
    names N (mapRow (act q) r)≠[] →
      gapHi r ∈ (z.1.take z.2).map f ∨ gapHi r=(names C z).getD 0 0 := by
  intro N debt
  have named : gapHi r∈inputs q := by
    by_contra no
    exact debt ((literal_profile v s hi fit inRead su).trans (if_neg no))
  let T := names C z
  have jP : j<(compBlock z i T).length := by rw [comp_block_length];exact Nat.lt_succ_of_le jfit
  have e : inputs q=(z.1.take z.2).map f++T.take (j-1) := by
    rw [face,List.getD_eq_getElem _ _ (by rw [List.length_map];exact jP),List.getElem_map]
    have mapped : inputs (mapRow f (compBlock z i T)[j])=
        (inputs (compBlock z i T)[j]).map f := by
      simp only [inputs,arity,mapRow,List.length_map,List.map_take]
    have original := packet_input_list zr awake (by omega : 0<j) jfit
    rw [List.getD_eq_getElem _ _ jP] at original
    rw [mapped,original,List.map_append]
    congr 1
    conv_rhs => rw [←List.map_id (T.take (j-1))]
    apply List.map_congr_left
    intro x hx
    exact fix x (oldNames x (List.mem_of_mem_take hx))
  rw [e] at named
  rcases List.mem_append.mp named with left|inside
  · exact .inl left
  obtain ⟨k,hk,value⟩ := List.getElem_of_mem inside
  have kL : k<T.length := by simp only [List.length_take] at hk;omega
  have kJ : k+1<j := by simp only [List.length_take] at hk;omega
  have root : gapHi r=T.getD k 0 := by rw [List.getD_eq_getElem _ _ kL];exact value.symm.trans List.getElem_take
  cases k with
  | zero => exact .inr root
  | succ k =>
    exact (debt (packet_interior_quiet zr awake vZ loc jpos jfit oldNames ord fitZ fix top mono form
      frame face source v s hi fit inRead su (by omega) kJ root)).elim

#print axioms packet_return_opening
#print axioms literal_quiet_return
#print axioms packet_interior_quiet
#print axioms literal_completion_gap_test
#print axioms gap_test_preserved_edge
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
