import LogicUnity.CrossRepo.RawValidCompletion
import LogicUnity.Lanes.AstraA6.BlockAmplification

/-! Stable valid prefixes can copy any final interval to a
later disjoint destination. Every suitable copied row reads
the same predecessor, translated exactly when that address
lies in the interval. No completion can alter either copy. -/
namespace LogicUnity.CrossRepo.RawStableCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed

theorem chain_head (P : Pat) {lo hi : ℕ} (lt : lo<hi) :
    chainXs P lo hi hi=hi::chainXs P lo (hi-1) (predecessor P hi) := by
  have e : hi=hi-1+1 := by omega
  conv_lhs => arg 3; rw [e]
  rw [chainXs,if_pos lt]
  rfl

theorem triv_iff_predecessor {P : Pat} (v : Valid P) {r : Row×ℕ}
    (lt : gapLo r<gapHi r) (bounded : gapHi r≤P.length) :
    Triv P r ↔ predecessor P (gapHi r)≤gapLo r := by
  let lo := gapLo r
  let hi := gapHi r
  let next := predecessor P hi
  have hi0 : 0<hi := by omega
  have e : hi=hi-1+1 := by omega
  have p : next<hi := predecessor_lt v hi0 bounded
  change ((chainXs P lo hi hi).drop 1).dropLast=[] ↔ next≤lo
  rw [chain_head P (lo:=lo) (hi:=hi) lt]
  change (chainXs P lo (hi-1) next).dropLast=[] ↔ next≤lo
  constructor
  · intro h
    by_contra b
    have go : lo<next := by omega
    have two : 0<hi-1 := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero two.ne'
    rw [hk,chainXs,if_pos go] at h
    have ne := chain_nonempty P lo k (predecessor P next)
    change (next::chainXs P lo k (predecessor P next)).dropLast=[] at h
    rw [show next::chainXs P lo k (predecessor P next)=[next]++chainXs P lo k (predecessor P next) from rfl,
      List.dropLast_append_of_ne_nil ne] at h
    contradiction
  · intro stop
    cases k : hi-1 with
    | zero => rfl
    | succ k =>
      rw [chainXs,if_neg (not_lt.mpr stop)]
      rfl

theorem triv_of_predecessor {P : Pat} {r : Row×ℕ}
    (lt : gapLo r<gapHi r) (stop : predecessor P (gapHi r)≤gapLo r) : Triv P r := by
  let lo := gapLo r
  let hi := gapHi r
  have e : hi=hi-1+1 := by omega
  change ((chainXs P lo hi hi).drop 1).dropLast=[]
  rw [chain_head P (lo:=lo) (hi:=hi) lt]
  change (chainXs P lo (hi-1) (predecessor P hi)).dropLast=[]
  cases h : hi-1 with
  | zero => rfl
  | succ k =>
    rw [chainXs,if_neg (not_lt.mpr stop)]
    rfl

theorem shift_mono (a d : ℕ) : StrictMono (sh a d) := by
  intro x y xy
  unfold sh
  split <;> split <;> omega

theorem map_getD (f : ℕ→ℕ) (s : Row) {i : ℕ} (inS : i<s.length) :
    (s.map f).getD i 0=f (s.getD i 0) := by
  have inM : i<(s.map f).length := by simpa only [List.length_map] using inS
  rw [List.getD_eq_getElem _ _ inS,List.getD_eq_getElem _ _ inM,List.getElem_map]

theorem fromEnd_map (f : ℕ→ℕ) (s : Row) {i : ℕ} (pos : 0 < i) (fit : i≤s.length) :
    fromEnd (s.map f) i=f (fromEnd s i) := by
  unfold fromEnd
  rw [List.length_map,map_getD f s (by omega)]

theorem predecessor_after_copy {P B Q D : Pat} (old : Valid (P++B)) (kept : P<+:Q)
    {x : ℕ} (pos : 0<x) (inP : x≤(P++B).length) :
    let a := P.length+1
    let d := Q.length-P.length
    let f := sh a d
    predecessor ((Q++B.map (mapRow f))++D) (f x)=f (predecessor (P++B) x) := by
  let a := P.length+1
  let d := Q.length-P.length
  let f := sh a d
  have h := kept.length_le
  have prey := predecessor_lt old pos inP
  have oldIdx : x-1<(P++B).length := by omega
  have oldRow := old.rows (x-1) oldIdx
  change predecessor ((Q++B.map (mapRow f))++D) (f x)=f (predecessor (P++B) x)
  by_cases low : x<a
  · have eq : f x=x := if_pos low
    have eq' : f (predecessor (P++B) x)=predecessor (P++B) x := if_pos (prey.trans low)
    rw [eq,eq']
    unfold predecessor
    have p : x-1<P.length := by omega
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_map]; omega),
      List.getD_eq_getElem _ _ oldIdx,List.getElem_append_left (by simp only [List.length_append,List.length_map]; omega),
      List.getElem_append_left (by omega : x-1<Q.length),List.getElem_append_left p,kept.getElem p]
    rfl
  · have eq : f x=x+d := if_neg low
    have src : P.length≤x-1 := by omega
    have dst : Q.length≤f x-1 := by omega
    have z : f x-1-Q.length=x-1-P.length := by omega
    have idx : f x-1<(Q++B.map (mapRow f)).length := by
      simp only [List.length_append,List.length_map] at inP ⊢
      omega
    have rlen := oldRow.nontrivial
    rw [List.getElem_append_right src] at rlen
    unfold predecessor
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_map] at idx ⊢; omega),
      List.getD_eq_getElem _ _ oldIdx,List.getElem_append_left idx,List.getElem_append_right dst,
      List.getElem_append_right src,List.getElem_map]
    have bs : x-1-P.length<B.length := by simp only [List.length_append] at inP; omega
    have bd : f x-1-Q.length<B.length := by omega
    have pick : B[f x-1-Q.length]=B[x-1-P.length] := by congr 1
    change fromEnd (B[f x-1-Q.length].1.map f) 3=f (fromEnd B[x-1-P.length].1 3)
    rw [pick,fromEnd_map f _ (by decide) rlen]

theorem stable_after_copy {P B Q : Pat} (old : Valid (P++B)) (stable : Stable (P++B))
    (kept : P<+:Q) (qStable : Stable Q) :
    Stable (Q++B.map (mapRow (sh (P.length+1) (Q.length-P.length)))) := by
  let f := sh (P.length+1) (Q.length-P.length)
  intro D r hr suit
  change Triv ((Q++B.map (mapRow f))++D) r
  rcases List.mem_append.mp hr with past|new
  · simpa only [List.append_assoc] using qStable (B.map (mapRow f)++D) r past suit
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp new
    have ss : suitable s.1=true := by simpa only [mapRow,suitable,List.length_map] using suit
    obtain ⟨k,kb,same⟩ := List.getElem_of_mem hs
    have idx : P.length+k<(P++B).length := by simp only [List.length_append]; omega
    have natRow := old.rows (P.length+k) idx
    rw [List.getElem_append_right (Nat.le_add_right ..)] at natRow
    have eB : B[P.length+k-P.length]=B[k] := by congr 1; omega
    rw [eB,same] at natRow
    obtain ⟨l,hi,_,_⟩ := gap_bounds natRow ss
    obtain ⟨sz,l2⟩ := suitable_size natRow ss
    have bound : gapHi s≤(P++B).length := by simp only [List.length_append]; omega
    have first := (triv_iff_predecessor old l bound).mp (by
      simpa only [List.append_nil] using stable [] s (List.mem_append_right _ hs) ss)
    have a : gapLo (mapRow f s)=f (gapLo s) := map_getD f s.1 (i:=s.2-1) (by omega)
    have b : gapHi (mapRow f s)=f (gapHi s) := map_getD f s.1 (i:=s.2) (by omega)
    apply triv_of_predecessor
    · rw [a,b]
      exact shift_mono _ _ l
    · rw [a,b,predecessor_after_copy old kept (by omega) bound]
      exact (shift_mono _ _).monotone first

end LogicUnity.CrossRepo.RawStableCopy
