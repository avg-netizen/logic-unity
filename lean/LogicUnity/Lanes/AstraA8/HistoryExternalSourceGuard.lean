import LogicUnity.Lanes.AstraA8.HistoryExternalSliceRebind
import LogicUnity.Lanes.AstraA8.HistoryPaidPredecessorRoutes

/-! When a genuine old M has paid head and source, fixed old names
are not missing. Only a moved actual source can break ordinary
Clear, and the completed read adds the exact packet guard. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {Accept : Pat→Prop} {Γ : List ℕ} {H V : Pat} {r : R} {x : ℕ}

def MovedOldSourcesPaid (Γ : List ℕ) (H V : Pat) (r : R) : Prop :=
  ∀ t∈spanRows (H++V) r,hd r≤src t → 3≤act r (src t) →
    act r (src t)≤H.length → act r (src t)∈Γ

theorem Real.fixed_name_in_old_read_paid (old : Real Accept Γ H)
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (moving : hd r<cutLo r)
    (clear : Clear Γ (H.length+1) (V++[r])) {t : R} (reads : t∈spanRows (H++V) r)
    (inRow : x∈t.1) (above : 3≤x) (below : x<hd r) : x∈Γ := by
  obtain ⟨_,_,_,upper,_,_⟩ := old.split_saved cut
  obtain ⟨_,_,_,top,_,_⟩ := old.split_saved head
  have m := List.mem_of_mem_take reads
  rw [List.drop_append_of_le_length (by omega)] at m
  by_contra absent
  rcases List.mem_append.mp m with prior|new
  · exact below.not_ge (old.free_read_after_saved cut prior inRow above
      (below.trans moving) absent _ head moving).le
  rcases clear t (List.mem_append_left _ new) x inRow with small|paid|internal|free
  · omega
  · exact absent paid
  · omega
  exact below.not_ge (free.1 _ head).le

private theorem moved_old_named (v : Valid (H++V++[r]))
    (part : hd r≤x) (big : 3≤hd r) (old : act r x≤H.length) (fit : Dom r x) :
    act r x∈r.1 := by
  have row := rowAt_last v
  have below : x<cutLo r := by
    by_contra! late
    unfold act at old
    rw [if_neg (not_lt.mpr late),row.own,List.length_append] at old
    omega
  exact (act_old row below ((head_le_cut row.increasing row.step_fits).trans (act_band row fit part))
    (by omega)).2

private theorem read_mapped_src (v : Valid (H++V++[r])) (big : 3≤hd r)
    (fit : Fits r (spanRows (H++V) r)) {t : R} (read : t∈spanRows (H++V) r) :
    src (mapRow (act r) t)=act r (src t) := by
  obtain ⟨_,u⟩ := row_mem v (List.mem_append_left _ (sub_span read))
  exact (act_ren (rowAt_last v) big).src t (fit.dom _ read _ (head_mem u))

private theorem copied_eq_old_frame (_base : 2≤H.length)
    (v : Valid (H++V++[r])) (big : 3≤hd r) (fit : Fits r (spanRows (H++V) r)) :
    copied (H++V++[r])=some (H++(V++(spanRows (H++V) r).map (mapRow (act r)))) := by
  have eq := copied_of_fits v big fit
  simpa only [List.append_assoc] using eq

/-- Exact Clear test for a native ordinary external copy. This uses
the old Real certificates, not a hypothesis that every name in the
older prefix belongs to the saved family. -/
theorem Real.external_prefix_clear_iff (old : Real Accept Γ H)
    (v : Valid (H++V++[r])) (clear : Clear Γ (H.length+1) (V++[r]))
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (moving : hd r<cutLo r) (big : 3≤hd r)
    (fit : Fits r (spanRows (H++V) r))
    {B : Pat} (pre : B<+:spanRows (H++V) r) :
    let U := V++B.map (mapRow (act r))
    Clear Γ (H.length+1) U ↔
      ∀ t∈B,hd r≤src t → 3≤act r (src t) → act r (src t)≤H.length → act r (src t)∈Γ := by
  intro U
  have cp := copied_eq_old_frame old.base.1 v big fit
  have full := copied_valid v cp
  have preU : H++U<+:H++(V++(spanRows (H++V) r).map (mapRow (act r))) := by
    obtain ⟨D,hD⟩ := pre
    refine ⟨D.map (mapRow (act r)),?_⟩
    rw [←hD,List.map_append]
    simp only [U,List.append_assoc]
  have cv := full.prefix ((List.prefix_of_prefix_length_le full.starts
    (List.prefix_append ..) old.base.1).trans (List.prefix_append ..)) preU
  have row := rowAt_last v
  constructor
  · intro paid t m moved named low
    let u := mapRow (act r) t
    have mem : u∈U := List.mem_append_right _ (List.mem_map_of_mem m)
    obtain ⟨_,uRow⟩ := row_mem cv (List.mem_append_right H mem)
    have how := paid u mem _ (src_mem uRow)
    have ident := read_mapped_src v big fit (pre.subset m)
    change src u=act r (src t) at ident
    rcases how with base|slot|internal|free
    · omega
    · exact ident ▸ slot
    · omega
    exact (free.2 rfl).elim
  intro paid u mu y my
  rcases List.mem_append.mp mu with oldRow|copyRow
  · exact clear u (List.mem_append_left _ oldRow) y my
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp copyRow
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
  by_cases small : act r x≤2
  · exact .inl small
  by_cases inside : H.length+1≤act r x
  · exact .inr (.inr (.inl inside))
  by_cases same : x<hd r
  · have e := Loose.fix row same
    rw [e]
    exact .inr (.inl (old.fixed_name_in_old_read_paid head cut moving clear (pre.subset m) mx (by omega) same))
  have nativeName := moved_old_named v (by omega) big (by omega) (fit.dom _ (pre.subset m) _ mx)
  rcases clear r (List.mem_append_right _ (by simp)) _ nativeName with low|save|high|unused
  · omega
  · exact .inr (.inl save)
  · omega
  refine .inr (.inr (.inr ⟨unused.1,?_⟩))
  intro eq
  have ident := read_mapped_src v big fit (pre.subset m)
  have movedSrc : hd r≤src t := by
    by_contra! fixed
    have a := act_band row (fit.dom _ (pre.subset m) _ mx) (by omega)
    have e := Loose.fix row fixed
    rw [ident,e] at eq
    omega
  have same := eq.trans ident
  have payer := paid t m movedSrc (by omega) (by omega)
  exact (lt_irrefl _) (unused.1 _ (same.symm ▸ payer))

theorem Real.external_ordinary_clear_iff (old : Real Accept Γ H)
    (v : Valid (H++V++[r])) (clear : Clear Γ (H.length+1) (V++[r]))
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (moving : hd r<cutLo r) (big : 3≤hd r)
    (fit : Fits r (spanRows (H++V) r)) :
    let U := V++(spanRows (H++V) r).map (mapRow (act r))
    Clear Γ (H.length+1) U ↔ MovedOldSourcesPaid Γ H V r := by
  exact old.external_prefix_clear_iff v clear head cut moving big fit List.prefix_rfl

/-- The ordinary source guard and the packet-name guard together are
an exact condition for native completed Clear. An opened low-head
packet need not pay its free names above the old save family. -/
theorem Real.external_completed_clear_iff (old : Real Accept Γ H)
    (v : Valid (H++V++[r])) (stable : Stable H)
    (clear : Clear Γ (H.length+1) (V++[r]))
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (moving : hd r<cutLo r) (big : 3≤hd r)
    (fit : Fits r (spanRows (H++V) r)) :
    let U := V++(spanRows (H++V) r).map (mapRow (act r))
    Clear Γ (H.length+1) ((finish (H++U)).drop H.length) ↔
      MovedOldSourcesPaid Γ H V r ∧
        ∀ t∈U,suitable t.1=true → PacketNameSafe Γ (H.length+1) t (names (H++U) t) := by
  intro U
  have cp : copied (H++V++[r])=some (H++U) := copied_eq_old_frame old.base.1 v big fit
  have cv := copied_valid v cp
  let B := sweep (H++U) (H.length+1) U []
  have e : finish (H++U)=H++B := finish_block cv stable
  have oldCut : 3≤H.length+1 := by have := old.base.1;omega
  have indexed (j : ℕ) (hj : j<U.length) : RowAt (H.length+1+j) U[j] := by
    have row := cv.rows (H.length+j) (by rw [List.length_append];omega)
    rw [List.getElem_append_right (by omega)] at row
    simpa only [Nat.add_sub_cancel_left,Nat.add_right_comm] using row
  have ordinary := old.external_ordinary_clear_iff v clear head cut moving big fit
  rw [e,List.drop_left]
  change Clear Γ (H.length+1) (sweep (H++U) (H.length+1) U []) ↔ _
  constructor
  · intro paid
    have required : MovedOldSourcesPaid Γ H V r := by
      intro t mt _ above before
      let y := act r (src t)
      have seen : HasSource y U :=
        ⟨mapRow (act r) t,List.mem_append_right _ (List.mem_map_of_mem mt),read_mapped_src v big fit mt⟩
      have seen' : HasSource y B :=
        (sweep_old_source_iff oldCut (by omega) indexed).mpr (.inl (by simpa using seen))
      obtain ⟨u,m,srcEq⟩ := seen'
      have out := M_valid v (((finish_copy v cp).1).trans (congrArg some e))
      obtain ⟨_,uRow⟩ := row_mem out (List.mem_append_right H m)
      have check := paid u m _ (src_mem uRow)
      rcases check with low|old|inside|free
      · omega
      · change y∈Γ
        exact srcEq ▸ old
      · omega
      exact (free.2 rfl).elim
    exact ⟨required,(sweep_clear_iff oldCut le_rfl indexed (ordinary.mpr required) (by simp [Clear])).mp paid⟩
  rintro ⟨oldNames,packets⟩
  exact (sweep_clear_iff oldCut le_rfl indexed (ordinary.mpr oldNames) (by simp [Clear])).mpr packets

/-- In the actual minimum-test comparison, a matched old call
whose moved sources and packet names pass these guards already
has an accessible receiving child. No new rank oracle is needed. -/
theorem Real.matched_external_payment (old : Real Accept Γ H)
    {K Y : Pat} {f : ℕ→ℕ} (move : SparseMove Γ (H.length+1) (V++[r]) f)
    (pin : K.length+1=f (H.length+1))
    (receiving : Real Complete (Γ.map f) K)
    (minimum : NativeMinimalClear H Γ (H.length+1) (V++[r]))
    (v : Valid (H++V++[r])) (w : Valid (K++V.map (mapRow f)++[mapRow f r]))
    (left : Stable H) (right : Stable K)
    (phys : Raw.case (K++V.map (mapRow f)++[mapRow f r])=.M)
    (clear : Clear Γ (H.length+1) (V++[r]))
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (moving : hd r<cutLo r) (big : 3≤hd r)
    (onRead : OnRows (Names Γ (H.length+1) (V++[r])) (spanRows (H++V) r))
    (matchRead : spanRows (K++V.map (mapRow f)) (mapRow f r)=
      (spanRows (H++V) r).map (mapRow f))
    (fit : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r)))
    (routes : DemandedRoutes H K (Names Γ (H.length+1) (V++[r])) f
      (V++(spanRows (H++V) r).map (mapRow (act r))))
    (sources : MovedOldSourcesPaid Γ H V r)
    (packets : ∀ t∈V++(spanRows (H++V) r).map (mapRow (act r)),suitable t.1=true →
      PacketNameSafe Γ (H.length+1) t (names (H++(V++(spanRows (H++V) r).map (mapRow (act r)))) t))
    (step : StepR rawStep Y (K++V.map (mapRow f)++[mapRow f r])) : A Y := by
  by_contra failed
  have pos : 0<cutLo r := by omega
  obtain ⟨D,_,_,_,rNative,bad⟩ := matched_external_debt_has_native_clear_loss move rfl pin
    receiving minimum v w left right phys pos onRead matchRead fit routes step failed
  have F : Ren H.length K.length (Names Γ (H.length+1) (V++[r])) f := by
    have h : H.length=(H.length+1)-1 := by omega
    have k : K.length=f (H.length+1)-1 := by omega
    rw [h,k]
    exact move.ren
  have fitH := (matched_span_copy F v w pos
    (fun x m=>.inr (.inr (.inr ⟨r,List.mem_append_right _ (by simp),m⟩))) onRead matchRead fit).1
  have cp := copied_eq_old_frame old.base.1 v big fitH
  have ord := (finish_copy v cp).1
  rw [rNative,Option.some.injEq] at ord
  have yes := (old.external_completed_clear_iff v left clear head cut moving big fitH).mpr ⟨sources,packets⟩
  rw [←ord,List.drop_left] at yes
  exact bad yes

#print axioms Real.external_ordinary_clear_iff
#print axioms Real.external_completed_clear_iff
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
