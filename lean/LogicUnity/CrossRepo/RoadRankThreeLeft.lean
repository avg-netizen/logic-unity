import LogicUnity.CrossRepo.RoadRankTopEntries
/-!
# The three open tapes over S(2,3,4,5)

S = (0,1,2)(0,1,2,3)(0,1,2,3,4). The tapes S(2,3,4,5)(2,5,6), S(2,3,4,5)(0,1,3,5,6) and S(2,3,4,5)(0,1,4,5,6) have a rank (`c_ranked`, `root_ranked`, `unit_ranked`).

In the linked copy a row (x,n,n+1) becomes the row (0,1,2,x+3,n+3,n+4)/3 of the outer site. It aims at an address x+3 of the inner site: at its third name c, at its root block, or at a unit.
For c this is `Stem.child`, for the root block `rooted_receive`, for a unit `rep_block`. New is only that the inner site is opened over the outer one (`open_stem`), so that
blocks of the outer site may be used inside (`outer_block`).
-/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open RoadRank

variable {l o : Site} {h b c a n i : ℕ} {f : ℕ → ℕ} {B E : Pat}

/-- The site with the names f h, f b, f c over the outer site o. -/
noncomputable def inner (r : Over arena l o h b c f) : Deck := ⟨sample arena_per o,[],f h,f b,f c,r.pos,r.lt,r.bc⟩

/-- Rows that are sound at every site opened over the outer site may follow every block that aims at h. -/
theorem open_stem (pos : 0 < B.length) (q : ∀ o f (r : Over arena l o h b c f), AnchorSound (.up (inner r)) (tr f B)) : Stem arena l h b c B := by
  refine ⟨pos,fun o f r D ad u => ?_⟩
  have p := q o f r
  constructor
  · intro t ht
    exact (List.mem_append.mp ht).elim ((u.get r.pos r.lt).1 t) (p.safe t)
  · exact reflect_red arena_per o (p.ready D ad ((visit_view arena_per o []).block u))

/-- Blocks of the outer site may be used at the inner one. -/
theorem outer_block (r : Over arena l o h b c f) (u : Block arena o a n E) : Block arena (.up (inner r)) a n E :=
  (prior_view (inner r)).block ((visit_view arena_per o []).block u)

/-- A stable tape has a rank if the rows of its linked copy are a block that aims at 3. -/
theorem start_of_block {A : Pat} (q : Block arena .start 3 4 (pt 3 4 :: A.map ClaudeRank2Linked.la)) (v : Valid (firstRow ++ A)) (s : Stable (firstRow ++ A)) :
    Ranked (firstRow ++ A) := by
  have r0 : rooted 1 .start [3] ([Stages.pair 0 1 2] ++ proposedStage .start [] 3 0) :=
    ⟨by decide,by simp,_,_,rfl,rfl,⟨rfl,(seed .start).anchor⟩,zero_native_frame .start [] 3,block_root_head ..⟩
  have eq : firstRow ++ ([Stages.pair 0 1 2] ++ proposedStage .start [] 3 0 ++ (pt 3 4 :: A.map ClaudeRank2Linked.la)) = ClaudeRank2Linked.lam (firstRow ++ A) := by
    rw [ClaudeRank2Linked.lam_append]; rfl
  obtain ⟨c,r⟩ := (show Ready .start _ from (rooted_receive r0 (List.mem_cons_self ..) (j := 4) rfl q).get.ready)
    (eq ▸ ClaudeRank2Linked.lam_valid v) (eq ▸ ClaudeRank2Linked.lam_stable v s)
  rw [eq] at r
  obtain ⟨b,_,h⟩ := ClaudeRank2Linked.le_lam v s r
  exact ⟨b,h⟩

theorem start_of_stem {A : Pat} (q : Stem arena .start 3 4 5 (A.map ClaudeRank2Linked.la)) (v : Valid (firstRow ++ A)) (s : Stable (firstRow ++ A)) : Ranked (firstRow ++ A) :=
  start_of_block (q.get (site_node .start 3 4) rfl) v s

/-- S(2,3,4,5) without its first row, at the names h, b, c: the seed, the root block at c+1 and a pair. -/
def pairRows (h b c : ℕ) : Pat := [([h,b,c,c+1],1),([h,b,c,c+1,c+2],2),([c,c+1,c+2,c+3],1)]

theorem pairRows_map (t : Tail c f) : tr f (pairRows h b c) = pairRows (f h) (f b) (f c) := by
  simp [tr,pairRows,mapRow,t.add]

theorem pairRows_eq (d : Deck) : pairRows d.h d.b d.c = [Stages.pair d.h d.b d.c] ++ (rootAt d [] (d.c+1) ++ units ⟨d,d.c,le_rfl⟩ (d.c+1) (d.c+1+(0+1)) [0]) := by
  simp [pairRows,rootAt,units,unit,proposedStage,stageNames,Stages.block,Stages.evens,Stages.cap,Stages.pairs,Stages.pair,Site.h,Site.b,Site.c,List.range'_succ]

theorem seed_rooted (d : Deck) : rooted 0 (.up d) [] [Stages.pair d.h d.b d.c] := ⟨rfl,(seed (.up d)).anchor⟩

theorem pairRows_rich (d : Deck) : AnchorRich (.up d) (pairRows d.h d.b d.c) := by
  rw [pairRows_eq]
  exact (rooted_usable 0).rich ((rooted_usable 0).close (unit_frame d [] (d.c+1) le_rfl (Nat.lt_succ_self _) [0]) rfl (seed_rooted d))

/-- A block that aims at the root block may follow. -/
theorem pairRows_root (d : Deck) (u : Block arena (.up d) (d.c+1) (d.c+3) E) : AnchorRich (.up d) (pairRows d.h d.b d.c ++ E) := by
  rw [pairRows_eq]
  exact rooted_receive (n := 1) (L := [d.c+1]) ⟨Nat.lt_succ_self _,by simp,_,_,rfl,rfl,seed_rooted d,unit_frame d [] (d.c+1) le_rfl (Nat.lt_succ_self _) [0],
    (block_root_head ..).append _⟩ (List.mem_cons_self ..) (by simp [rootAt_len,units,unit,Site.c]) u

/-- A block of the outer site that aims at the pair may follow. -/
theorem pairRows_unit (d : Deck) (u : Block d.M.world d.x (d.c+2) (d.c+3) E) : AnchorRich (.up d) (pairRows d.h d.b d.c ++ E) := by
  let x : Loc := ⟨d,d.c,le_rfl⟩
  have lt : x.base < d.c+1 := Nat.lt_succ_self _
  have r : Rep x (d.c+1) (d.c+2) ([Stages.pair x.base (d.c+1) (d.c+2)] ++ E) := rep_block (rep_pair x _ _) ((loc_prior x).block u) rfl (by simp)
  have g := (r.here lt (k := d.c+2) (w := []) (by omega) rfl (good_nil x _ _)).here (L := []) rfl lt rfl
  have e : pairRows d.h d.b d.c ++ E = [Stages.pair d.h d.b d.c] ++ (rootAt d [] (d.c+1) ++ ([] ++ ([Stages.pair x.base (d.c+1) (d.c+2)] ++ E))) := by
    simp [pairRows,rootAt,x,proposedStage,stageNames,Stages.block,Stages.evens,Stages.cap,Stages.pairs,Stages.pair,Site.h,Site.b,Site.c,List.range'_succ]
  rw [e]
  exact (rooted_usable 0).rich ((rooted_usable 0).close g.2 rfl (seed_rooted d))

/-! ## The three tapes -/

theorem inner_names (r : Over arena l o h b c f) : (inner r).h = f h ∧ (inner r).b = f b ∧ (inner r).c = f c := ⟨rfl,rfl,rfl⟩

/-- S(2,3,4,5)(2,5,6) has a rank. -/
theorem c_ranked : Ranked (AboveStarts.floor.take 4 ++ [([2,5,6],1)]) := by
  have q : Stem arena .start 3 4 5 (pairRows 3 4 5) := open_stem (by decide) fun o f r => by
    rw [pairRows_map r.toTail]; exact (pairRows_rich (inner r)).get
  exact start_of_stem (A := [([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),([2,5,6],1)]) (q.child arena_per (site_node .start 5 8) rfl)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))

/-- S(2,3,4,5)(3,5,6) with rows that aim at the root block. -/
theorem root_stem {E : Pat} (u : Block arena .start 6 8 E) : Stem arena .start 3 4 5 (pairRows 3 4 5 ++ E) := open_stem (by simp [pairRows]) fun o f r => by
  have t := r.toTail
  have m : Map arena .start o 6 8 f := (r.inner (by omega : 5 < 6)).inner (by omega)
  have w := u.map m
  rw [show f 6 = f 5+1 from t.add 1,show f 8 = f 5+3 from t.add 3] at w
  rw [tr_add,pairRows_map t]
  exact (pairRows_root (inner r) (outer_block r w)).get

theorem unit_stem {E : Pat} (u : Block arena .start 7 8 E) : Stem arena .start 3 4 5 (pairRows 3 4 5 ++ E) := open_stem (by simp [pairRows]) fun o f r => by
  have t := r.toTail
  have m : Map arena .start o 7 8 f := (r.inner (by omega : 5 < 7)).inner (by omega)
  have w := u.map m
  rw [show f 7 = f 5+2 from t.add 2,show f 8 = f 5+3 from t.add 3] at w
  rw [tr_add,pairRows_map t]
  exact (pairRows_unit (inner r) ((visit_view arena_per o []).block w)).get

/-- S again at the site a, n, n+1, as a block that aims at a. -/
theorem s_block (a n : ℕ) : Block arena .start a n [pt a n,([a,n,n+1,n+2],1),([a,n,n+1,n+2,n+3],2)] := by
  have q : Stem arena .start a n (n+1) [([a,n,n+1,n+2],1),([a,n,n+1,n+2,n+3],2)] := open_stem (by simp) fun o f r => by
    have t := r.toTail
    have e : tr f [([a,n,n+1,n+2],1),([a,n,n+1,n+2,n+3],2)] = [Stages.pair (inner r).h (inner r).b (inner r).c] ++ rootAt (inner r) [] ((inner r).c+1) := by
      have e1 : f (n+2) = f (n+1)+1 := t.add 1
      have e2 : f (n+3) = f (n+1)+2 := t.add 2
      simp [tr,mapRow,inner,rootAt,e1,e2,proposedStage,stageNames,Stages.block,Stages.evens,Stages.cap,Stages.pairs,Stages.pair,Site.h,Site.b,Site.c,List.range'_succ]
    rw [e]
    exact ((rooted_usable 0).rich ((rooted_usable 0).close (zero_native_frame (.up (inner r)) [] ((inner r).c+1)) rfl (seed_rooted _))).get
  exact q.get (site_node .start a n) rfl

/-- S(2,3,4,5)(0,1,4,5,6) has a rank. -/
theorem unit_ranked : Ranked (AboveStarts.floor.take 4 ++ [([0,1,4,5,6],2)]) := by
  have q := start_of_stem (A := [([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),([4,5,6],1),([4,5,6,7],1),([4,5,6,7,8],2)]) (unit_stem (s_block 7 8))
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  obtain ⟨α,r⟩ := q
  exact ⟨α,(FiveRows.call_iff (by decide) (by decide)).mpr r⟩

/-- S(2,3,4,5)(3,5,6) has a rank. -/
theorem three_ranked : Ranked (AboveStarts.floor.take 4 ++ [([3,5,6],1)]) :=
  start_of_stem (A := [([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),([3,5,6],1)]) (root_stem (site_node .start 6 8))
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))

/-- The seed at the site a, n, n+1, as a block that aims at a. -/
theorem seed_block (a n : ℕ) : Block arena .start a n [pt a n,([a,n,n+1,n+2],1)] := by
  have q : Stem arena .start a n (n+1) [([a,n,n+1,n+2],1)] := open_stem (by simp) fun o f r => by
    have e : tr f [([a,n,n+1,n+2],1)] = [Stages.pair (inner r).h (inner r).b (inner r).c] := by
      have e1 : f (n+2) = f (n+1)+1 := r.toTail.add 1
      simp [tr,mapRow,inner,e1,Stages.pair]
    rw [e]
    exact (seed_rooted (inner r)).2.get
  exact q.get (site_node .start a n) rfl

/-- S(2,3,4,5)(0,1,3,5,6) has a rank. -/
theorem root_ranked : Ranked (AboveStarts.floor.take 4 ++ [([0,1,3,5,6],2)]) := by
  have q := start_of_stem (A := [([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),([3,5,6],1),([3,5,6,7],1)]) (root_stem (seed_block 6 8))
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
  obtain ⟨α,r⟩ := q
  exact ⟨α,(FiveRows.call_iff (by decide) (by decide)).mpr r⟩

/-- Two more open tapes are reached from the first: S(2,3,4,5)(0,1,5,6) and S(2,3,4,5)(1,5,6). -/
theorem c_ranked_two : Ranked (AboveStarts.floor.take 4 ++ [([0,1,5,6],1)]) ∧ Ranked (AboveStarts.floor.take 4 ++ [([1,5,6],1)]) := by
  have a : Ranked (AboveStarts.floor.take 4 ++ [([0,1,5,6],1)]) := AboveStarts.step_ranked 0 5
    (Q := AboveStarts.floor.take 4 ++ [([0,1,5,6],1),([0,1,5,6,7],2),([5,6,7,8],1)]) (by decide) (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
    (by decide) (by decide) (by decide) c_ranked
  exact ⟨a,AboveStarts.step_ranked 0 5 (Q := AboveStarts.floor.take 4 ++ [([1,5,6],1),([1,5,6,7],1),([1,5,6,7,8],2),([6,7,8,9],1)]) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide) (by decide) a⟩

#print axioms c_ranked
#print axioms c_ranked_two
#print axioms root_ranked
#print axioms unit_ranked
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
