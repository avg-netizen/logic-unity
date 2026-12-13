import LogicUnity.Lanes.AstraA8.HistorySparseFullWorld

/-! In a read of an already completed donor, new completion work is
born exactly at the old-context seam. Count its contribution by the
actual predecessor chains, at any width. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
open RawCompletionLocality RawStableCopy
variable {H K B C D : Pat} {r : R} {L : ℕ→Prop} {f : ℕ→ℕ} {i : ℕ}

theorem open_at_seam (F : Ren H.length K.length L f) (v : Valid (H++B))
    (w : Valid (K++B.map (mapRow f))) (stable : Stable (H++B))
    (on : OnRows L B) (mem : r∈B) (suit : suitable r.1=true) :
    names (K++B.map (mapRow f)) (mapRow f r) ≠ [] ↔
      gapHi r≤H.length ∧ f (gapLo r)<predecessor (K++B.map (mapRow f)) (f (gapHi r)) := by
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem (List.mem_append_right H mem)
  have row := v.rows j hj
  rw [e] at row
  have bs := gap_bounds row suit
  have high : gapHi r≤(H++B).length := by omega
  have oldStop := (triv_iff_predecessor v bs.1 high).mp
    (by simpa only [List.append_nil] using stable [] _ (List.mem_append_right H mem) suit)

  have dst : mapRow f r∈K++B.map (mapRow f) := List.mem_append_right _ (List.mem_map_of_mem mem)
  obtain ⟨k,hk,d⟩ := List.getElem_of_mem dst
  have newRow := w.rows k hk
  rw [d] at newRow
  have suit' : suitable (mapRow f r).1=true := by simpa [mapRow,suitable] using suit
  have ns := gap_bounds newRow suit'
  have high' : gapHi (mapRow f r)≤(K++B.map (mapRow f)).length := by omega
  have emp := names_iff w ns.1 high' (T:=[])
  have gapL : gapLo (mapRow f r)=f (gapLo r) := by simp only [gapLo,mapRow,F.get]
  have gapH : gapHi (mapRow f r)=f (gapHi r) := by simp only [gapHi,mapRow,F.get]
  rw [List.reverse_nil,Wide.Path,gapL,gapH] at emp
  rw [ne_eq,emp,not_le]
  constructor
  · intro open'
    refine ⟨?_,open'⟩
    by_contra! inner
    have p := predecessor_supported v on inner high
    have bounds := suitable_size row suit
    have l : L (gapLo r) := by
      unfold gapLo
      rw [List.getD_eq_getElem _ _ (by omega : r.2-1<r.1.length)]
      exact on _ mem _ (List.getElem_mem _)
    rw [mapped_predecessor F inner high] at open'
    exact oldStop.not_gt ((F.cmp l p).mp open')
  exact And.right

def Debt (C : Pat) (B : Pat) : ℕ :=
  ((B.filter (fun r=>suitable r.1)).map (fun r=>(names C r).length)).sum

theorem sweep_length : (sweep C i B D).length=D.length+B.length+Debt C B := by
  induction B generalizing i with
  | nil => simp [sweep,Debt]
  | cons r B ih =>
    by_cases h : suitable r.1=true
    · rw [sweep,place,if_pos h,put,List.length_append,List.length_map,ih,faces]
      simp only [Debt,List.filter_cons,h,if_true,List.map_cons,List.sum_cons,List.length_cons,
        List.length_append,List.length_map,List.length_range,List.length_nil]
      omega
    rw [sweep,place,if_neg h,List.length_cons,ih]
    have h' := Bool.eq_false_iff.mpr h
    simp only [Debt,List.filter_cons,h',Bool.false_eq_true,if_false,List.length_cons]
    omega

theorem finish_length (v : Valid (K++B)) (st : Stable K) :
    (finish (K++B)).length=K.length+B.length+Debt (K++B) B := by
  rw [finish_block v st,List.length_append,sweep_length,List.length_nil,Nat.zero_add,Nat.add_assoc]

/-- For a reindexed read of a complete donor, all contribution to the
completion cost comes from suitable rows whose upper gap endpoint was
in the old part of the source. -/
theorem finish_seam_cost (F : Ren H.length K.length L f) (v : Valid (H++B))
    (w : Valid (K++B.map (mapRow f))) (stable : Stable (H++B)) (stK : Stable K)
    (on : OnRows L B) :
    (finish (K++B.map (mapRow f))).length = K.length+B.length+
      ((B.filter (fun r=>suitable r.1 && decide (gapHi r≤H.length))).map
        (fun r=>(names (K++B.map (mapRow f)) (mapRow f r)).length)).sum := by
  rw [finish_length w stK,List.length_map]
  congr 1
  let Q := K++B.map (mapRow f)
  change Debt Q (B.map (mapRow f)) = _
  have debt_map (T : Pat) : Debt Q (T.map (mapRow f))=
      ((T.filter (fun r=>suitable r.1)).map (fun r=>(names Q (mapRow f r)).length)).sum := by
    simp only [Debt,List.filter_map,List.map_map,Function.comp_def,mapRow,suitable,List.length_map]
  rw [debt_map]
  have splitCost : ∀ T : Pat, T⊆B →
      ((T.filter (fun r=>suitable r.1)).map (fun r=>(names Q (mapRow f r)).length)).sum =
      ((T.filter (fun r=>suitable r.1 && decide (gapHi r≤H.length))).map
        (fun r=>(names Q (mapRow f r)).length)).sum := by
    intro T sub
    induction T with
    | nil => rfl
    | cons r T ih =>
      have keep := ih (fun _ m=>sub (List.mem_cons_of_mem _ m))
      by_cases h : suitable r.1=true
      · by_cases old : gapHi r≤H.length
        · simp only [List.filter_cons,h,decide_eq_true old,Bool.true_and,if_true,
            List.map_cons,List.sum_cons,keep]
        have e : names Q (mapRow f r)=[] := by
          by_contra ne
          exact old ((open_at_seam F v w stable on (sub (by simp)) h).mp ne).1
        simp only [List.filter_cons,h,decide_eq_false_iff_not.mpr old,Bool.true_and,if_true,
          List.map_cons,List.sum_cons,Bool.false_eq_true,if_false,e,List.length_nil,Nat.zero_add,keep]
      have h' := Bool.eq_false_iff.mpr h
      simpa only [List.filter_cons,h',Bool.false_and,Bool.false_eq_true,if_false] using keep
  exact splitCost B (fun _ h=>h)

/-- Exact length of a literal moving M child over a stable tape.
Only rows whose upper gap endpoint is strictly before the copied
interval contribute to the extra completion length. -/
theorem literal_M_seam_cost {W : Pat} {q : R}
    (v : Valid (W++[q])) (st : Stable W) (hi : 3≤hd q)
    (fit : Fits q (spanRows W q)) :
    let B := spanRows W q
    let C := W++B.map (mapRow (act q))
    ∃ Q, M (W++[q])=some Q ∧
      Q.length = W.length+B.length+
        ((B.filter (fun r=>suitable r.1 && decide (gapHi r<cutLo q))).map
          (fun r=>(names C (mapRow (act q) r)).length)).sum := by
  intro B C
  have row := rowAt_last v
  have bound := cuts row
  have a : 3≤cutLo q := hi.trans (head_le_cut row.increasing row.step_fits)
  let H := W.take (cutLo q-1)
  have len : H.length=cutLo q-1 := by unfold H;rw [List.length_take];omega
  have pre : H++B<+:W := by
    unfold H B spanRows
    rw [←List.take_add]
    exact List.take_prefix ..
  have cp := copied_of_fits v hi fit
  have cw := copied_valid v cp
  have bw : base<+:W := List.prefix_of_prefix_length_le v.starts (List.prefix_append ..)
    (by change 2≤W.length; omega)
  have vw := v.prefix bw (List.prefix_append ..)
  have b : base<+:H++B := List.prefix_of_prefix_length_le bw pre
    (by change 2≤(H++B).length;rw [List.length_append];omega)
  have vv := vw.prefix b pre
  have ss := RawStableFrontier.stable_prefix vw st pre
  have fr : Ren H.length W.length (Dom q) (act q) := by rw [len];exact act_ren row hi
  have on : OnRows (Dom q) B := fit.dom
  obtain ⟨run,_,_⟩ := finish_copy v cp
  refine ⟨finish C,run,?_⟩
  have c := finish_seam_cost fr vv cw ss st on
  have same : ∀ r : R, (gapHi r≤H.length)=(gapHi r<cutLo q) := by
    intro r
    rw [len]
    exact propext (by omega)
  simpa only [same] using c

#print axioms open_at_seam
#print axioms sweep_length
#print axioms finish_seam_cost
#print axioms literal_M_seam_cost
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
