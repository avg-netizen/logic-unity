import LogicUnity.CrossRepo.WideEarlyBareRead

/-! If the early companion carried no saved copy, its
new native caller has the earlier cut with the terminal
X removed. That residual odd row now calls the same
older hook with the strictly EARLIER parent as anchor. -/
namespace LogicUnity.CrossRepo.WideEarlyResidual

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideBareWarmTile WideHeaderTileView WideHeaderRequest
open LogicUnity.CrossRepo.WideWarmRun WideWarmRibbon WideWarmExit WideHeadCompletion WideNormalizationTrace
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.WideCleanupLocal (unchanged_completion)

theorem residual_entry {u v p a x : ℕ} (uv : u<v) (vp : v+1<p) (pa : p<a)
    (bound : x≤p) (named : x<u ∨ x=u ∨ x=v ∨ v+1≤x) :
    apEntry (oddHead [u,v,v+1] [] p a).1 3 x=some (rename u v p a x) := by
  let t := (oddHead [u,v,v+1] [] p a).1
  change apEntry t 3 x=some (rename u v p a x)
  have low : fromEnd t 5=v+1 := rfl
  have high : fromEnd t 4=p := rfl
  have own : fromEnd t 2=a+1 := rfl
  have name : t.headD 0=u := rfl
  unfold apEntry
  rw [high,if_neg (not_lt.mpr bound),name,low]
  rcases named with old|uEq|vEq|new
  · simp [rename,old]
  · subst x
    rw [if_neg (lt_irrefl _),if_pos (by omega : u<v+1)]
    have mem : u∈t := by simp [t,oddHead]
    have i : t.idxOf u=0 := by simp [t,oddHead]
    rw [if_pos mem,i]
    simp [t,oddHead,rename]
  · subst x
    rw [if_neg (by omega : ¬v<u),if_pos (Nat.lt_succ_self _)]
    have mem : v∈t := by simp [t,oddHead]
    have i : t.idxOf v=1 := by simp [t,oddHead,show u≠v by omega,show v≠u by omega]
    rw [if_pos mem,i]
    simp [t,oddHead,rename,show ¬v<u by omega,show v≠u by omega]
  · rw [if_neg (by omega : ¬x<u),if_neg (not_lt.mpr new),own]
    simp [rename,show ¬x<u by omega,show x≠u by omega,show x≠v by omega]

theorem odd_returns_old_hook {k : ℕ} {T : Tile k} (B : HeaderBase T) (A : Pat) (a : ℕ)
    (addr : A.length+1=a) (past : T.chart.parent<a) (stable : Stable A)
    (older : T.chart.older<+:A) :
    let Q := A++[firstRow T.chart.u T.chart.v T.chart.parent a]
    Replay 1 (A++ribbonHead [T.chart.u,T.chart.v,T.chart.v+1] [] T.chart.parent a)
      (Q++[hook B.s B.t B.readStop T.chart.parent a]) := by
  let u := T.chart.u
  let v := T.chart.v
  let p := T.chart.parent
  let Q := A++[firstRow u v p a]
  let r := hook B.s B.t B.readStop u v
  let j := hook B.s B.t B.readStop p a
  let t := oddHead [u,v,v+1] [] p a
  have uv := T.chart.head_order
  have vp := T.chart.parent_gap
  have lo := B.head_order
  have hi := B.old_cut
  have prev := B.head_gap
  have base : base<+:A := T.chart.base_in_older.trans older
  have size : Q.length≠1 := by
    have n := base.length_le
    change 2≤A.length at n
    simp only [Q,List.length_append,List.length_singleton]
    omega
  have kept : T.frozen 0 0<+:Q := by
    have h : T.stamp.atomPrefix<+:T.chart.older := by rw [T.stamp.shape]; exact List.prefix_append ..
    simpa only [Tile.frozen,Layout.blocks,List.append_nil] using h.trans (older.trans (List.prefix_append ..))
  have src := (headerSlice_present B 0 0).extend kept
  obtain ⟨L,D,Laddr,eq⟩ := src
  change L.length+1=v+1 at Laddr
  change Q=L++([r]++[])++D at eq
  rw [List.append_nil] at eq
  have im : ap r.1 t.1 3=some j.1 := by
    have f := ap_of_entries (s:=r.1) (t:=t.1) (l:=3) (g:=rename u v p a)
      (by simp [t,oddHead,fromEnd])
      (by
        intro x hx
        have pos : x≤p ∧ (x<u ∨ x=u ∨ x=v ∨ v+1≤x) := by
          simp only [r,hook,List.mem_cons,List.not_mem_nil,or_false] at hx
          omega
        exact residual_entry uv vp past pos.1 pos.2)
    change ap r.1 t.1 3=some _ at f
    have m : mapRow (rename u v p a) r=j := map_hook lo hi prev uv
    rw [show r.1.map (rename u v p a)=(mapRow (rename u v p a) r).1 from rfl,m] at f
    exact f
  have cp := copied_block (pre:=L) (blk:=[r]) (mid:=D) (blk':=[j]) (t:=t.1) (l:=3)
    (by simp [t,oddHead]) (by simpa [t,oddHead,fromEnd] using Laddr)
    (by simp [t,oddHead,fromEnd,p,v,B.parent_eq])
    (by rw [eq] at size; simpa only [List.length_append] using size)
    (by
      simp only [optMap,im,Option.map_some]
      rfl)
  have same : (t.1,3)=t := rfl
  rw [←eq,same] at cp
  have qStable : Stable Q := stable_even_suffix stable (by simp [firstRow,X_head,suitable])
  have mv := unchanged_completion qStable (by simp [j,hook,suitable]) cp
  have cc := case_of_copy size cp (by simp [t,oddHead]) (by simp [t,oddHead])
  have eqHead : A++ribbonHead [u,v,v+1] [] p a=Q++[t] := by
    simp [Q,t,ribbonHead,evens,evenHead,firstRow,X_head,List.range_succ,List.range',List.append_assoc]
  change Replay 1 (A++ribbonHead [u,v,v+1] [] p a) (Q++[j])
  rw [eqHead]
  exact .transient cc mv (.done _)

theorem early_residue_anchor {T : Tile 0} (B : HeaderBase T) (S : HeadSite 0)
    (u : S.u=T.chart.u) (v : S.v=T.chart.v) (p : S.parent=T.chart.parent)
    (w : S.spine=[]) (kept : T.chart.older<+:S.preRows) :
    Replay 1 (S.preRows++ribbonHead [S.u,S.v,S.v+1] S.spine S.parent S.start)
      ((S.preRows++[firstRow S.u S.v S.parent S.start])++
        [hook B.s B.t B.readStop S.parent S.start]) ∧ S.parent<S.start := by
  have gap := S.parent_before.trans S.seam_before
  have r := odd_returns_old_hook B S.preRows S.start S.start_at
    (p ▸ gap) S.stable kept
  exact ⟨by simpa only [u,v,p,w] using r,gap⟩

end LogicUnity.CrossRepo.WideEarlyResidual
