import LogicUnity.Lanes.AstraA8.HistoryPacketSourceGuard
import LogicUnity.Lanes.AstraA8.HistoryCompleteRankDebt

/-! A saved source pays a predecessor hop when the predecessor is
itself the literal source of that row. Route checks only need this
at the not-already-paid turns into the old region. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {Accept : Pat→Prop} {Γ : List ℕ} {H U : Pat} {x y : ℕ}

def atAddress (W : Pat) (x : ℕ) : R := W.getD (x-1) ([],0)

def Covered (Γ : List ℕ) (H : Pat) (x : ℕ) : Prop := x≤2 ∨ x∈Γ ∨ H.length<x

theorem Real.source_at_saved (old : Real Accept Γ H) (v : Valid H) (m : y∈Γ) :
    src (atAddress H y)≤2 ∨ src (atAddress H y)∈Γ := by
  induction Γ with
  | nil => simp at m
  | cons a Γ ih =>
    rcases List.mem_cons.mp m with rfl|prev
    · obtain ⟨_,lo,bound,_,saved⟩ := pushed.mp old
      have hi : y-1<H.length := by omega
      let t := atAddress H y
      have e : t=H[y-1] := List.getD_eq_getElem _ _ hi
      have row : RowAt (y-1+1) t := e.symm ▸ v.rows _ hi
      have tRow : RowAt y t := (show y-1+1=y by omega) ▸ row
      have precedes : src t<y := by
        exact tRow.own ▸ src_lt tRow
      have inside : t∈H.drop (y-1) := by
        have h : 0<(H.drop (y-1)).length := by rw [List.length_drop];omega
        have eq : (H.drop (y-1))[0]=t := by simp only [List.getElem_drop,Nat.add_zero,e]
        exact eq ▸ List.getElem_mem h
      rcases saved.1 t inside _ (src_mem tRow) with low|kept|above|free
      · exact .inl low
      · exact .inr (List.mem_cons_of_mem _ kept)
      · omega
      exact (free.2 rfl).elim
    exact (ih old.tail prev).imp_right (List.mem_cons_of_mem _)

theorem Real.source_hop (old : Real Accept Γ H) (v : Valid (H++U))
    (clear : Clear Γ (H.length+1) U) (pos : 0<y) (bound : y≤(H++U).length)
    (covered : Covered Γ H y)
    (isSource : predecessor (H++U) y=src (atAddress (H++U) y)) :
    Covered Γ H (predecessor (H++U) y) := by
  rcases covered with small|saved|within
  · have h := predecessor_lt v pos bound
    exact .inl (h.le.trans small)
  · obtain ⟨_,_,_,limit,_,_⟩ := old.split_saved saved
    have right : y-1<H.length := by omega
    have same : atAddress (H++U) y=atAddress H y := by
      unfold atAddress
      rw [List.getD_append _ _ _ _ right]
    have vH := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) old.base.1)
      (List.prefix_append ..)
    rw [isSource,same]
    exact (old.source_at_saved vH saved).imp_right Or.inl
  · let t := atAddress (H++U) y
    have h : y-1<(H++U).length := by omega
    have below : H.length≤y-1 := by omega
    have addr : t=(H++U)[y-1] := List.getD_eq_getElem _ _ h
    have row : RowAt (y-1+1) t := addr.symm ▸ v.rows _ h
    have mt : t∈U := by
      rw [addr,List.getElem_append_right below]
      exact List.getElem_mem _
    rw [isSource]
    rcases clear t mt _ (src_mem row) with low|paid|fresh|free
    · exact .inl low
    · exact .inr (.inl paid)
    · exact .inr (.inr (show H.length<src t by omega))
    exact (free.2 rfl).elim

/-- Only entrances to a name that isn't already known covered need
a source-equality test. The terminal step at/below the gap floor
is not inserted and is not checked here. -/
def PaidRoute (Γ : List ℕ) (H C : Pat) : ℕ→Row→Prop
  | _,[]=>True
  | y,x::T=>
    (Covered Γ H x ∨ predecessor C y=src (atAddress C y)) ∧ PaidRoute Γ H C x T

theorem Real.path_paid_names (old : Real Accept Γ H) (v : Valid (H++U))
    (clear : Clear Γ (H.length+1) U) {floor : ℕ} {T : Row}
    (above : floor<y) (cap : y≤(H++U).length) (root : Covered Γ H y)
    (path : Path (H++U) floor y T) (guard : PaidRoute Γ H (H++U) y T) :
    ∀ x∈T,Covered Γ H x := by
  induction T generalizing y with
  | nil => simp
  | cons x T ih =>
    obtain ⟨e,lo,tail⟩ := path
    have lt := predecessor_lt v (by omega : 0<y) cap
    have got : Covered Γ H x := guard.1.elim id (fun eq=>
      e ▸ old.source_hop v clear (by omega) cap root eq)
    intro z mz
    rcases List.mem_cons.mp mz with rfl|m
    · exact got
    exact ih lo (by omega) got tail guard.2 _ m

inductive FirstUnpaid (Γ : List ℕ) (H C : Pat) : ℕ → Row → Prop
  | here {y x T} : Covered Γ H y → ¬Covered Γ H x →
      predecessor C y=x → src (atAddress C y)≠x → FirstUnpaid Γ H C y (x::T)
  | later {y x T} : Covered Γ H x → FirstUnpaid Γ H C x T → FirstUnpaid Γ H C y (x::T)

theorem Real.path_first_unpaid (old : Real Accept Γ H) (v : Valid (H++U))
    (clear : Clear Γ (H.length+1) U) {floor : ℕ} {T : Row}
    (above : floor<y) (cap : y≤(H++U).length) (root : Covered Γ H y)
    (path : Path (H++U) floor y T) (debt : ∃ x∈T,¬Covered Γ H x) :
    FirstUnpaid Γ H (H++U) y T := by
  induction T generalizing y with
  | nil => simp at debt
  | cons x T ih =>
    obtain ⟨edge,lo,tail⟩ := path
    have lt := predecessor_lt v (by omega : 0<y) cap
    by_cases paid : Covered Γ H x
    · obtain ⟨z,m,no⟩ := debt
      have prev : z∈T := (List.mem_cons.mp m).resolve_left (fun eq=>no (eq.symm ▸ paid))
      exact .later paid (ih lo (by omega) paid tail ⟨z,prev,no⟩)
    apply FirstUnpaid.here root paid edge
    intro source
    exact paid (edge ▸ old.source_hop v clear (by omega) cap root (edge.trans source.symm))

theorem FirstUnpaid.witness {C : Pat} {T : Row} (d : FirstUnpaid Γ H C y T) :
    ∃ u∈y::T, ∃ x∈T,Covered Γ H u ∧ ¬Covered Γ H x ∧ predecessor C u=x ∧
      src (atAddress C u)≠x := by
  induction d with
  | here covered absent edge wrong =>
    exact ⟨_,List.mem_cons_self ..,_,List.mem_cons_self ..,covered,absent,edge,wrong⟩
  | later covered _ ih =>
    obtain ⟨u,mu,x,mx,ok,notOk,edge,wrong⟩ := ih
    exact ⟨u,List.mem_cons_of_mem _ mu,x,List.mem_cons_of_mem _ mx,ok,notOk,edge,wrong⟩

/-- The exact high-headed completion guards can be discharged by
actual source certificates along the demanded predecessor paths.
This does not require predecessor agreement in unused parts of H. -/
theorem Real.finish_clear_under_source_routes (old : Real Accept Γ H) (v : Valid (H++U))
    (stable : Stable H) (clear : Clear Γ (H.length+1) U)
    (routes : ∀ r∈U,suitable r.1=true →
      Covered Γ H (gapHi r) ∧ PaidRoute Γ H (H++U) (gapHi r) (names (H++U) r).reverse) :
    Clear Γ (H.length+1) ((finish (H++U)).drop H.length) := by
  rw [finish_block v stable,List.drop_left]
  refine Clear.sweep_if_inserted_paid (by have := old.base.1;omega) le_rfl ?_ clear ?_ ?_
  · intro j hj
    have h := v.rows (H.length+j) (by rw [List.length_append];omega)
    rw [List.getElem_append_right (by omega)] at h
    simpa only [Nat.add_sub_cancel_left,Nat.add_right_comm] using h
  · simp [Clear]
  intro r m fit x mx lo ix
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem (List.mem_append_right H m)
  have row := v.rows j hj
  rw [eq] at row
  have b := gap_bounds row fit
  have cap : gapHi r ≤ (H++U).length := by omega
  have path := (names_iff v b.1 cap).mp rfl
  obtain ⟨first,check⟩ := routes r m fit
  rcases old.path_paid_names v clear b.1 cap first path check x (List.mem_reverse.mpr mx) with small|ok|inside
  · omega
  · exact ok
  omega

/-- For an actual internal M, every opened packet starts above the
working boundary. A root below it would have been fixed, along with
its lower endpoint, so both would still see the old quiet gap. -/
theorem Real.internal_open_root_new (old : Real Accept Γ H) {V : Pat} {r t : R}
    (v : Valid (H++V++[r])) (s : Stable (H++V++[r])) (inside : H.length<cutLo r)
    (fit : Fits r (spanRows (H++V) r)) :
    let U := V++(spanRows (H++V) r).map (mapRow (act r))
    t∈U → suitable t.1=true → names (H++U) t≠[] → H.length<gapHi t := by
  intro U mt awake opened
  let W := H++V
  let B := spanRows W r
  have starts : Raw.base<+:H := List.prefix_of_prefix_length_le v.starts
    ((List.prefix_append ..).trans (List.prefix_append ..)) old.base.1
  have vW : Valid W := v.prefix (starts.trans (List.prefix_append ..)) (List.prefix_append ..)
  have vH : Valid H := vW.prefix starts (List.prefix_append ..)
  have sW : Stable W := RawStableFrontier.stable_prefix v s (List.prefix_append ..)
  have cp : copied (W++[r])=some (H++U) := by
    have m := copied_of_fits_pos v (by omega : 0<cutLo r) vW.base_len fit
    simpa only [W,B,U,List.append_assoc] using m
  have vU := copied_valid v cp
  rcases List.mem_append.mp mt with native|born
  · have q : Triv (H++U) t := by
      have v := sW (B.map (mapRow (act r))) t (List.mem_append_right H native) awake
      simpa only [W,U,B,List.append_assoc] using v
    change inserted (H++U) (gapLo t) (gapHi t)=[] at q
    unfold names at opened
    rw [q,List.reverse_nil] at opened
    contradiction
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp born
  have nativeFit : suitable u.1=true := by simpa [mapRow,suitable] using awake
  obtain ⟨j,row⟩ := row_mem vW (sub_span mu)
  obtain ⟨k,out⟩ := row_mem vU (List.mem_append_right H mt)
  obtain ⟨width,_⟩ := suitable_size row nativeFit
  have hhi : u.2<u.1.length := by omega
  have hlo : u.2-1<u.1.length := by omega
  have mapHi : gapHi (mapRow (act r) u)=act r (gapHi u) := by
    unfold gapHi mapRow
    rw [List.getD_eq_getElem _ _ (by simp;omega),List.getElem_map,List.getD_eq_getElem _ _ hhi]
  have mapLo : gapLo (mapRow (act r) u)=act r (gapLo u) := by
    unfold gapLo mapRow
    rw [List.getD_eq_getElem _ _ (by simp;omega),List.getElem_map,List.getD_eq_getElem _ _ hlo]
  by_contra! oldRoot
  have useHi : Dom r (gapHi u) := fit.dom _ mu _ (by
    rw [gapHi,List.getD_eq_getElem _ _ hhi];exact List.getElem_mem _)
  have useLo : Dom r (gapLo u) := fit.dom _ mu _ (by
    rw [gapLo,List.getD_eq_getElem _ _ hlo];exact List.getElem_mem _)
  have left := (gap_bounds out awake).1
  have fHi := old_entry_of_internal_copy (rowAt_last v) (p:=H.length+1) (by omega) useHi (by omega)
  have fLo := old_entry_of_internal_copy (rowAt_last v) (p:=H.length+1) (by omega) useLo (by omega)
  have nativeRoot : gapHi u≤H.length := by omega
  have prior₁ := RawCompletionPrefix.inserted_prefix vH (List.prefix_append H V) (l:=gapLo u) nativeRoot
  have prior₂ := RawCompletionPrefix.inserted_prefix vH (List.prefix_append H U) (l:=gapLo u) nativeRoot
  have quiet : Triv W u := by simpa only [List.append_nil] using sW [] u (sub_span mu) nativeFit
  change inserted (H++V) (gapLo u) (gapHi u)=[] at quiet
  unfold names at opened
  rw [mapHi,mapLo,fHi,fLo,←prior₂,prior₁,quiet,List.reverse_nil] at opened
  contradiction

/-- Any genuine promotion produced by an internal M supplies the
specific high-head path, and its first unpaid turn necessarily uses
a predecessor that is not the native source of its parent row. -/
theorem Real.internal_promotion_first_unpaid (old : Real Accept Γ H) {V Z : Pat} {q : R}
    (v : Valid (H++V++[q])) (s : Stable (H++V++[q]))
    (inside : H.length<cutLo q) (fit : Fits q (spanRows (H++V) q))
    (clear : Clear Γ (H.length+1) (V++[q]))
    (step : M (H++V++[q])=some (H++Z))
    (aboveBase : 3≤x) (older : x≤H.length) (absent : x∉Γ)
    (becameSource : HasSource x Z) :
    let U := V++(spanRows (H++V) q).map (mapRow (act q))
    ∃ r∈U,suitable r.1=true ∧ 3≤hd r ∧ x∈names (H++U) r ∧
      FirstUnpaid Γ H (H++U) (gapHi r) (names (H++U) r).reverse := by
  intro U
  have base := old.base.1
  have links := internal_ordinary_clear v rfl clear base inside fit
  have cp : copied (H++V++[q])=some (H++U) := by
    have m := copied_of_fits_pos v (by omega : 0<cutLo q) (by rw [List.length_append];omega) fit
    simpa only [U,List.append_assoc] using m
  have vU := copied_valid v cp
  have stableH : Stable H := RawStableFrontier.stable_prefix v s
    ((List.prefix_append ..).trans (List.prefix_append ..))
  have noOrdinary : ¬HasSource x U := by
    rintro ⟨r,m,e⟩
    obtain ⟨_,row⟩ := row_mem vU (List.mem_append_right H m)
    rcases links r m _ (src_mem row) with low|paid|hi|free
    · omega
    · exact absent (e ▸ paid)
    · omega
    exact free.2 rfl
  obtain ⟨r,m,awake,high,used⟩ :=
    exact_promoted_source_receipt v stableH (by omega) (by omega) cp step noOrdinary becameSource
  have root := old.internal_open_root_new v s inside fit m awake (List.ne_nil_of_mem used)

  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem (List.mem_append_right H m)
  have rr := vU.rows j hj
  rw [eq] at rr
  have bounds := gap_bounds rr awake
  have cap : gapHi r≤(H++U).length := by omega
  have path := (names_iff vU bounds.1 cap).mp rfl
  refine ⟨r,m,awake,high,used,old.path_first_unpaid vU links bounds.1 cap (.inr (.inr root)) path ?_⟩
  exact ⟨x,List.mem_reverse.mpr used,fun all=>all.elim (fun h=>by omega) (fun h=>h.elim absent (fun b=>by omega))⟩

theorem Real.free_read_after_saved (old : Real Accept Γ H)
    {r : R} (saved : y∈Γ) (rIn : r∈H.drop (y-1)) (mem : x∈r.1) (lo : 3≤x)
    (below : x<y) (absent : x∉Γ) :
    ∀ k∈Γ,k<y → k<x := by
  induction Γ with
  | nil => simp at saved
  | cons a Γ ih =>
    obtain ⟨_,_,_,prior,block⟩ := pushed.mp old
    intro k mk before
    rcases List.mem_cons.mp saved with rfl|sy
    · have kΓ := (List.mem_cons.mp mk).resolve_left (fun eq=>before.ne eq)
      rcases block.1 r rIn x mem with low|paid|inside|free
      · omega
      · exact (absent (List.mem_cons_of_mem _ paid)).elim
      · omega
      exact free.1 k kΓ
    obtain ⟨_,_,_,cap,_,_⟩ := prior.split_saved sy
    rw [List.length_take] at cap
    have kΓ := (List.mem_cons.mp mk).resolve_left (fun eq=>by omega)
    exact ih old.tail sy (fun m=>absent (List.mem_cons_of_mem _ m)) k kΓ before

/-- The first unpaid edge cannot jump beneath an older saved cut.
Its child is above the actual source of the high-head, step≥2
parent, and above every saved name strictly older than that parent.
If the parent is new, the child is above all old saves. -/
theorem Real.unpaid_hop_position (old : Real Accept Γ H) (v : Valid (H++U))
    (clear : Clear Γ (H.length+1) U) (pos : 0<y) (bound : y≤(H++U).length)
    (parent : Covered Γ H y) (edge : predecessor (H++U) y=x)
    (child : ¬Covered Γ H x) :
    let r := atAddress (H++U) y
    3≤hd r ∧ 2≤r.2 ∧ src r<x ∧ x<y ∧ ∀ k∈Γ,k<y → k<x := by
  intro r
  have earlier : x<y := edge ▸ predecessor_lt v pos bound
  have big : 3≤x := by
    by_contra! s
    exact child (.inl (by omega))
  have absent : x∉Γ := fun m=>child (.inr (.inl m))
  have oldName : x≤H.length := by
    by_contra! hi
    exact child (.inr (.inr hi))
  have cut : src r≠x := by
    intro e
    exact child (edge ▸ old.source_hop v clear pos bound parent (edge.trans e.symm))
  have hY : y-1<(H++U).length := by omega
  have er : r=(H++U)[y-1] := List.getD_eq_getElem _ _ hY
  have row : RowAt (y-1+1) r := er.symm ▸ v.rows _ hY
  have pred : fromEnd r.1 3=x := edge
  have high : 3≤hd r := by
    by_contra! low
    apply cut
    rw [src,if_pos low,pred]
  have width : 2≤r.2 := by
    by_contra! little
    have pos := row.step_pos
    have one : r.2=1 := by omega
    apply cut
    rw [src,if_neg (by omega),cutLo,one,pred]
  have order : src r<x := by
    rw [src,if_neg (by omega),cutLo,←pred]
    exact fromEnd_strict row.increasing (by decide) (by omega) row.step_fits
  have use : x∈r.1 := pred ▸ end_mem (by decide) row.nontrivial
  refine ⟨high,width,order,earlier,?_⟩
  intro k mk older
  by_cases inside : y≤H.length
  · have saved := (parent.resolve_left (by omega)).resolve_right (by omega)
    have hi : y-1<H.length := by omega
    have atOld : r=H[y-1] := by rw [er,List.getElem_append_left hi]
    have h : 0<(H.drop (y-1)).length := by rw [List.length_drop];omega
    have eq : (H.drop (y-1))[0]=r := by simp only [List.getElem_drop,Nat.add_zero,atOld]
    exact old.free_read_after_saved saved (eq ▸ List.getElem_mem h) use big earlier absent k mk older
  have m : r∈U := by
    rw [er,List.getElem_append_right (by omega)]
    exact List.getElem_mem _
  rcases clear r m x use with small|paid|fresh|free
  · omega
  · exact (absent paid).elim
  · omega
  exact free.1 k mk

#print axioms Real.path_paid_names
#print axioms Real.finish_clear_under_source_routes
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
