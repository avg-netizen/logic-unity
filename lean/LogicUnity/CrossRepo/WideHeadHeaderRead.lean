import LogicUnity.CrossRepo.WideHeaderRoom
import LogicUnity.CrossRepo.WideStemCarrierPrint

/-! An X request with a separated upper port reads the
literal first row and the entire following frozen header.
It makes the same image as the companion read begun
one row later, while introducing the new first row itself. -/
namespace LogicUnity.CrossRepo.WideHeadHeaderRead

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideHeaderRoom WideHeaderTileView WideHeaderRequest
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmFan
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmExit WideNormalizationTrace
open LogicUnity.CrossRepo.WideStemCarrierPrint (history_has_row)
open LogicUnity.CrossRepo.WideFirstHistory WideHeadRowTrace WideCroppedHeadHistory
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)

theorem head_entry {u v p a c x : ℕ} (uv : u<v) (vp : v<p) (cap : x≤p)
    (support : x<u ∨ x=u ∨ v≤x) :
    apEntry (X_head u v p a c).1 3 x=some (rename u v a c x) := by
  rcases support with low|rfl|high
  · simp [X_head,apEntry,fromEnd,rename,not_lt.mpr cap,low]
  · simp [X_head,apEntry,fromEnd,rename,not_lt.mpr cap,uv]
  · by_cases eq : x=v
    · subst x
      simp [X_head,apEntry,fromEnd,rename,not_lt.mpr cap,show ¬v<u by omega,uv.ne.symm]
    · simp [X_head,apEntry,fromEnd,rename,not_lt.mpr cap,show ¬x<u by omega,
        not_lt.mpr high,show x≠u by omega,eq]
      omega

theorem x_copy_slice (P : Pat) (S : Slice) {u v p a c : ℕ}
    (uv : u<v) (vp : v<p) (b : S.start=v) (e : S.stop=p) (fit : S.Present P)
    (size : P.length≠1)
    (support : ∀ r∈S.rows,∀ x∈r.1,x≤p ∧ (x<u ∨ x=u ∨ v≤x)) :
    copied (P++[X_head u v p a c])=some (P++S.rows.map (mapRow (rename u v a c))) := by
  obtain ⟨Q,D,addr,rfl⟩ := fit
  let t := X_head u v p a c
  let f := rename u v a c
  have sz : S.rows.length=p-v := by unfold Slice.stop at e; omega
  have op : optMap (fun r : Row×ℕ=>(ap r.1 t.1 3).map (fun s=>(s,r.2))) S.rows=
      some (S.rows.map (mapRow f)) := by
    apply optMap_eq_map
    intro r hr
    have a : ap r.1 t.1 3=some (r.1.map f) := by
      apply ap_of_entries (by simp [t,X_head,fromEnd,show v≠0 by omega])
      intro x hx
      exact head_entry uv vp (support r hr x hx).1 (support r hr x hx).2
    rw [a]
    rfl
  have e := copied_block (pre:=Q) (blk:=S.rows) (mid:=D) (t:=t.1) (l:=3) (by simp [t,X_head])
    (by change Q.length+1=v; exact addr.trans b)
    (by change S.rows.length=p-v; exact sz) (by simpa only [List.length_append] using size) op
  exact e

theorem first_image {h l u v a c : ℕ} (hl : h<l) (lo : l+2<u) (uv : u<v) :
    mapRow (rename u v a c) (firstRow h l u v)=firstRow h l a c := by
  have small (x : ℕ) (before : x<u) : rename u v a c x=x := if_pos before
  have up : rename u v a c (v+1)=c+1 := by simpa only [Nat.add_zero] using affine uv 0
  have ea : rename u v a c u=a := by simp [rename]
  have ec : rename u v a c v=c := by simp [rename,not_lt.mpr uv.le,uv.ne.symm]
  simp only [firstRow,X_head,mapRow,List.map_cons,List.map_nil,small h (by omega),small l (by omega),
    small (l+1) (by omega),up,ea,ec]

theorem first_before_companion {k : ℕ} {T : Tile k} (B : HeaderBase T)
    {s t : ℕ} (r : (⟨T.chart.v,[firstRow s t T.chart.u T.chart.v]⟩ : Slice).Present T.chart.older) :
    ∃ P,P.length+1=T.chart.v ∧ B.beforeCompanion=P++[firstRow s t T.chart.u T.chart.v] := by
  have pr : B.beforeCompanion<+:T.chart.older := by
    rw [T.stamp.shape,B.shape]
    exact (List.prefix_append ..).trans (List.prefix_append ..)
  have len : B.beforeCompanion.length=T.chart.v := by have := B.atV; omega
  have row := slice_crop r pr (by simp [Slice.stop,len])
  obtain ⟨P,Q,a,e⟩ := row
  change P.length+1=T.chart.v at a
  change B.beforeCompanion=P++[firstRow s t T.chart.u T.chart.v]++Q at e
  have nil : Q=[] := by
    rw [e,List.length_append,List.length_append,List.length_singleton] at len
    apply List.length_eq_zero_iff.mp
    omega
  exact ⟨P,a,by simpa only [nil,List.append_nil] using e⟩

theorem head_reads_header {k : ℕ} {T : Tile k} (B : HeaderBase T) (q t : ℕ) (P : Pat)
    {a c : ℕ} (addr : P.length+1=c) (above : T.chart.v+2<a) (ac : a<c)
    (kept : T.chart.older<+:P) (stable : Stable P) (frozen : T.frozen q t<+:P) :
    ∃ R : Room T,R.a=a ∧ R.c=c ∧
      Replay 1 (P++[X_head T.chart.u T.chart.v (T.atCopy q t).chart.parent a c])
        ((reheadIn B R).frozen q t) := by
  let u := T.chart.u
  let v := T.chart.v
  let p := (T.atCopy q t).chart.parent
  let W := headerSlice B q t
  obtain ⟨s,l,sl,older,old,trace⟩ := history_has_row T.stamp.firstHistory
  obtain ⟨K,spot,head⟩ := first_before_companion B old
  let r := firstRow s l u v
  let f := rename u v a c
  let S : Slice := ⟨v,[r]++W.rows⟩
  have hi : S.stop=p := by
    have h := headerSlice_stop B q t
    change v+1+W.rows.length=p at h
    simp only [Slice.stop,S,List.length_append,List.length_singleton]
    omega
  have keptS : S.Present P := by
    apply Slice.Present.extend _ frozen
    refine ⟨K,[],spot,?_⟩
    change T.frozen q t=K++([r]++W.rows)++[]
    rw [Tile.frozen,B.shape,head]
    simp [W,headerSlice,r,u,v,List.append_assoc]
  have uv : u<v := T.chart.head_order
  have lo : l+2<u := older
  have av : v+2<a := above
  have vp : v+1<p := (T.atCopy q t).chart.parent_gap
  have support : ∀ row∈S.rows,∀ x∈row.1,x≤p ∧ (x<u ∨ x=u ∨ v≤x) := by
    intro row hr x hx
    rcases List.mem_append.mp hr with first|later
    · obtain rfl := List.mem_singleton.mp first
      simp only [r,firstRow,X_head,List.mem_cons,List.not_mem_nil,or_false] at hx
      omega
    · have e := headerSlice_names B q t row later x hx
      rw [headerSlice_stop] at e
      change x≤p ∧ (x<u ∨ x=u ∨ x=v ∨ v+1≤x) at e
      omega
  have two : 2≤P.length := (T.chart.base_in_older.trans kept).length_le
  have sz : P.length≠1 := by omega
  have cp := x_copy_slice P S (a:=a) (c:=c) uv (by omega) rfl hi keptS sz support
  let Q := P++[firstRow s l a c]
  have keepQ : P<+:Q := List.prefix_append ..
  have read : (⟨c,[firstRow s l a c]⟩ : Slice).Present Q := ⟨P,[],addr,by simp [Q]⟩
  have ancestry := (trace.extend (kept.trans keepQ)).row_history (by omega : l+2<a) ac read
  let R : Room T := ⟨Q,a,c,T.stamp.d,stable_even_suffix stable (by simp [firstRow,X_head,suitable]),
    by simp [Q,addr],ac,ancestry,kept.trans keepQ,above⟩
  let U := reheadIn B R
  have row : mapRow f r=firstRow s l a c := first_image sl older uv
  have im : P++S.rows.map (mapRow f)=U.frozen q t := by
    change P++([r]++([hook B.s B.t B.readStop u v]++(T.layout q).blocks T.chart.parent t)).map (mapRow f)=_
    rw [List.map_append,List.map_append,List.map_singleton,List.map_singleton,row,
      map_hook B.head_order B.old_cut B.head_gap uv]
    change _=(Q++[hook B.s B.t B.readStop a c])++(U.layout q).blocks U.chart.parent t
    rw [←image_layout B R q t]
    simp [Q,f,R,u,v,List.append_assoc]
  rw [im] at cp
  have mv := M_of_triv cp (by
    intro row hr suitableRow
    simpa only [List.append_nil,Tile.frozen] using U.stableCopies q t [] row hr suitableRow)
  have n : p≠2 := by omega
  have cc := case_of_copy sz cp (by simp [X_head,n]) (by simp [X_head])
  exact ⟨R,rfl,rfl,.transient cc mv (.done _)⟩

end LogicUnity.CrossRepo.WideHeadHeaderRead
