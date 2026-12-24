import LogicUnity.CrossRepo.RoadRankLinkFrameLink
import LogicUnity.CrossRepo.ClaudeRank2Linked
/-!
# From nested sites to the start

`ClaudeRank2Linked.le_lam`: if the linked copy of a stable tape has a rank, so has the tape. The linked copy stands at a nested site, with the first row (0,1,2) replaced by
(0,1,2,3,4,5)/3. So rows that are sound at every nested site give a tape with a rank at the start (`start_of_nested`), and lists of units may be used there too.

* `units_ranked`: S followed by any list of units "pair (2,3,k,k+1), then rows (0,1,2,k,n,n+1)/3" has a rank.
* `next_ranked`: S(2,3,4,5)(0,1,2,4,5,6)/3(0,1,2,5,6,7)/3 has a rank.
-/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open RoadRank

/-- The move of the names 0, 1, 2, 3, … of the start to h, b, c, c+1, … -/
def toSite (d : Deck) (u : ℕ) : ℕ := if u = 0 then d.h else if u = 1 then d.b else d.c+(u-2)

/-- Rows that are sound at every nested site with one row between b and c. -/
def Nested (A : Pat) : Prop := ∀ d : Deck, d.c = d.b+1 → AnchorSound (.up d) (tr (toSite d) A)

theorem site_up (d : Deck) (u : ℕ) (h : 2 ≤ u) : toSite d u = d.c+(u-2) := by simp only [toSite]; split_ifs <;> omega

theorem site_tail (d : Deck) : Tail 2 (toSite d) := by
  have := (Site.up d).ord.2.2
  change 2 ≤ d.c at this
  exact ⟨by rw [site_up d 2 le_rfl]; omega,fun u h => by rw [site_up d u h,site_up d 2 le_rfl]; omega⟩

/-- The nested copy as a block at the start. -/
theorem nested_block {A : Pat} (q : Nested A) : Block arena .start 3 4 (pt 3 4 :: tr (·+3) A) := by
  refine ⟨by simp,fun o f a => ?_⟩
  change Site at o
  have lt := a.lt
  have hi : o.c < f 3 := a.pos
  have oo := o.ord
  let e : Deck := ⟨sample arena_per o,[],f 3,f 4,f 4+1,hi,lt,Nat.lt_succ_self _⟩
  have p := q e rfl
  have f0 : f 0 = o.h := a.rel.h
  have f1 : f 1 = o.b := a.rel.b
  have f2 : f 2 = o.c := a.rel.c
  have t := a.toTail
  have eq : tr f (tr (·+3) A) = tr (toSite e) A := by
    rw [tr_comp]
    congr 1
    funext u
    simp only [Function.comp_apply,toSite]
    split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; rfl
    · rw [show u+3 = 4+(u-1) by omega,t.add]; change _ = f 4+1+(u-2); omega
  have b0 : Block arena o (f 3) (f 4) (tr f [pt 3 4]) := by
    have r : tr f [pt 3 4] = [rowNode o (f 3) (f 4)] := by
      simp [tr,pt,mapRow,rowNode,pointRow,f0,f1,f2,show f 5 = f 4+1 from t.add 1]
    rw [r]; exact site_node o _ _
  rw [show pt 3 4 :: tr (·+3) A = [pt 3 4] ++ tr (·+3) A from rfl,tr_add,eq]
  constructor
  · intro r hr
    exact (List.mem_append.mp hr).elim ((b0.get hi lt).1 r) (p.safe r)
  apply reflect_red arena_per o
  exact p.ready _ (by simp [e]) ((visit_view arena_per o []).block b0)

/-- **Rows that are sound at every nested site give a rank at the start.** -/
theorem start_of_nested {A : Pat} (q : Nested A) (len : ∀ r ∈ A, r.1.length ≠ 3) (v : Valid (firstRow ++ A)) (s : Stable (firstRow ++ A)) :
    Ranked (firstRow ++ A) := by
  have r0 : rooted 1 .start [3] ([Stages.pair 0 1 2] ++ proposedStage .start [] 3 0) :=
    ⟨by decide,by simp,_,_,rfl,rfl,⟨rfl,(seed .start).anchor⟩,zero_native_frame .start [] 3,block_root_head ..⟩
  have la : A.map ClaudeRank2Linked.la = tr (·+3) A :=
    List.map_congr_left fun r h => ClaudeRank2Linked.la_long (len r h)
  have eq : firstRow ++ ([Stages.pair 0 1 2] ++ proposedStage .start [] 3 0 ++ (pt 3 4 :: tr (·+3) A)) = ClaudeRank2Linked.lam (firstRow ++ A) := by
    rw [ClaudeRank2Linked.lam_append,la]; rfl
  obtain ⟨c,r⟩ := (show Ready .start _ from (rooted_receive r0 (List.mem_cons_self ..) (j := 4) rfl (nested_block q)).get.ready)
    (eq ▸ ClaudeRank2Linked.lam_valid v) (eq ▸ ClaudeRank2Linked.lam_stable v s)
  rw [eq] at r
  obtain ⟨b,_,h⟩ := ClaudeRank2Linked.le_lam v s r
  exact ⟨b,h⟩

/-! ## Lists of units at the start -/

/-- The pair (2,3,a,a+1)/1 and r rows (0,1,2,a,n,n+1)/3 at a, …, a+r. -/
def startUnit (a : ℕ) : ℕ → Pat
  | 0 => [Stages.pair 2 3 a]
  | r+1 => startUnit a r ++ [pt a (a+(r+1))]

def startUnits : ℕ → List ℕ → Pat
  | _, [] => []
  | a, r::ds => startUnit a r ++ startUnits (a+(r+1)) ds

theorem startUnit_map (d : Deck) (a r : ℕ) (h : 4 ≤ a) : tr (toSite d) (startUnit a r) = unit ⟨d,d.c,le_rfl⟩ (d.c+1) (d.c+(a-2)) r := by
  have e0 : toSite d 0 = d.h := rfl
  have e1 : toSite d 1 = d.b := rfl
  have e2 : toSite d 2 = d.c := by rw [site_up d 2 le_rfl]; rfl
  have e3 : toSite d 3 = d.c+1 := site_up d 3 (by omega)
  induction r with
  | zero =>
    simp only [startUnit,unit,tr,List.map_cons,List.map_nil,Stages.pair,mapRow,e2,e3,site_up d a (by omega),site_up d (a+1) (by omega)]
    rw [show d.c+(a+1-2) = d.c+(a-2)+1 by omega]
  | succ r ih =>
    rw [startUnit,tr_add,ih,unit]
    congr 1
    simp only [tr,List.map_cons,List.map_nil,pt,node,mapRow,e0,e1,e2,site_up d a (by omega),site_up d (a+(r+1)) (by omega),site_up d (a+(r+1)+1) (by omega)]
    rw [show d.c+(a+(r+1)-2) = d.c+(a-2)+(r+1) by omega,show d.c+(a+(r+1)+1-2) = d.c+(a-2)+(r+1)+1 by omega]

theorem startUnits_map (d : Deck) (ds : List ℕ) (a : ℕ) (h : 4 ≤ a) : tr (toSite d) (startUnits a ds) = units ⟨d,d.c,le_rfl⟩ (d.c+1) (d.c+(a-2)) ds := by
  induction ds generalizing a with
  | nil => rfl
  | cons r ds ih =>
    rw [startUnits,tr_add,startUnit_map d a r h,ih _ (by omega),units,show d.c+(a+(r+1)-2) = d.c+(a-2)+(r+1) by omega]

/-- S without its first row, and then a list of units. -/
def unitTail (ds : List ℕ) : Pat := [([0,1,2,3],1),([0,1,2,3,4],2)] ++ startUnits 4 ds

theorem unit_sound (ds : List ℕ) (d : Deck) : AnchorSound (.up d) (tr (toSite d) (unitTail ds)) := by
  have fr := unit_frame d [] (d.c+1) le_rfl (Nat.lt_succ_self _) ds
  have s : rooted 0 (.up d) [] [Stages.pair d.h d.b d.c] := ⟨rfl,(seed (.up d)).anchor⟩
  have r := ((rooted_usable 0).rich ((rooted_usable 0).close fr rfl s)).get
  have e : tr (toSite d) (unitTail ds) = [Stages.pair d.h d.b d.c] ++ (rootAt d [] (d.c+1) ++ units ⟨d,d.c,le_rfl⟩ (d.c+1) (d.c+1+(0+1)) ds) := by
    rw [unitTail,tr_add,startUnits_map d ds 4 le_rfl]
    have e0 : toSite d 0 = d.h := rfl
    have e1 : toSite d 1 = d.b := rfl
    simp only [tr,List.map_cons,List.map_nil,mapRow,e0,e1,site_up d 2 le_rfl,site_up d 3 (by omega),site_up d 4 (by omega)]
    simp [proposedStage,stageNames,Stages.block,Stages.evens,Stages.cap,Stages.pairs,Stages.pair,Site.h,Site.b,Site.c,List.range'_succ]
  rw [e]
  exact r

theorem startUnit_len (a m : ℕ) : ∀ r ∈ startUnit a m, r.1.length ≠ 3 := by
  induction m with
  | zero => intro r h; simp only [startUnit,List.mem_singleton] at h; subst h; simp [Stages.pair]
  | succ m im =>
    intro r h
    rcases List.mem_append.mp h with h | h
    · exact im r h
    · obtain rfl := List.mem_singleton.mp h; simp [pt]

theorem startUnits_len (ds : List ℕ) (a : ℕ) : ∀ r ∈ startUnits a ds, r.1.length ≠ 3 := by
  induction ds generalizing a with
  | nil => intro r h; simp [startUnits] at h
  | cons m ds ih =>
    intro r h
    exact (List.mem_append.mp h).elim (startUnit_len a m r) (ih _ r)

/-- **S with any list of units after it has a rank.** -/
theorem units_ranked (ds : List ℕ) (v : Valid (firstRow ++ unitTail ds)) (s : Stable (firstRow ++ unitTail ds)) : Ranked (firstRow ++ unitTail ds) := by
  refine start_of_nested (fun d _ => unit_sound ds d) (fun r h => ?_) v s
  rcases List.mem_append.mp h with h | h
  · fin_cases h <;> decide
  · exact startUnits_len ds 4 r h

/-- S(2,3,4,5)(0,1,2,4,5,6)/3(0,1,2,5,6,7)/3. -/
def next : Pat := AboveStarts.floor ++ [([0,1,2,5,6,7],3)]

private theorem unit_copies (r : ℕ) : startUnit 4 r = [Stages.pair 2 3 4] ++ RawTransientClosure.copies 5 [pt 4 5] r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [startUnit,ih,RawTransientClosure.copies,← List.append_assoc]
    congr 1
    simp [pt,mapRow,sh]
    omega

theorem next_calls : Branch next (fun m => firstRow ++ unitTail [2^(m+1)]) := by
  have br := read (D := [pt 4 5]) (U := AboveStarts.floor.take 4) (b := 5) (i := 6) (by decide) (by decide)
    (show Valid (AboveStarts.floor.take 4 ++ ([pt 4 5] ++ [pt 5 6])) from valid_iff_syntax.mpr (by decide))
  have e (r : ℕ) : firstRow ++ unitTail [r] = AboveStarts.floor.take 4 ++ RawTransientClosure.copies 5 [pt 4 5] r := by
    rw [unitTail,startUnits,startUnits,List.append_nil,unit_copies]; rfl
  simp only [e]
  exact br

/-- **S(2,3,4,5)(0,1,2,4,5,6)/3(0,1,2,5,6,7)/3 has a rank.** -/
theorem next_ranked : Ranked next := by
  have v : Valid next := valid_iff_syntax.mpr (by decide)
  have s : Stable next := stable_of_local (by decide)
  refine next_calls.iff_rank.mpr fun m => ?_
  obtain ⟨a,b⟩ := next_calls.post v s m
  exact units_ranked _ a b

/-- S(2,3,4,5)(0,1,2,4,5,6)/3(0,1,2,3,4,5,6,7)/4 has a rank: two calls by rule 5 lead to `next`. This is the limit tape `AboveStarts.top` without its last row. -/
theorem top_prefix_ranked : Ranked (AboveStarts.floor ++ [([0,1,2,3,4,5,6,7],4)]) := by
  obtain ⟨α,r⟩ := next_ranked
  exact ⟨α,(FiveRows.call_iff (Q := AboveStarts.floor ++ [([4,5,6,7],1)]) (by decide) (by decide)).mpr
    ((FiveRows.call_iff (Q := next) (by decide) (by decide)).mpr r)⟩

#print axioms units_ranked
#print axioms next_ranked
#print axioms top_prefix_ranked
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
