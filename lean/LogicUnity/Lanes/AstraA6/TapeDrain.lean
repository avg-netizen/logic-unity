import LogicUnity.Lanes.AstraA6.SevenActivation

/-! Exact elimination of the marked tape above any copy invariant.
The same mixed archive index controls new copies, outer replacements
and returns. Gap choices are recorded even during the final run. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode

variable {d n : ℕ}

def ArchiveFrame.cutAt (g : ArchiveFrame) (u : EscapeSite d n) (x : MixedArchiveIndex) : Pat :=
  ((g.cap (g.archiveTape u x.stored)).walkPairWord x.live.word).olderStemCut x.live.stems

namespace FossilPacketMode

def tapeCut (g : FossilPacketMode) (u : EscapeSite d n) (x : MixedArchiveIndex) : Pat :=
  ((g.cap (g.archiveTape u x.stored)).walkPairWord x.live.word).olderStemCut x.live.stems

/-- The branch after a limit step and normalization may itself
have a mixed outer choice. -/
inductive Fall (d n : ℕ) (p : Pat) : Pat → Prop
  | stem {q : Pat} (j l : ℕ) (e : (E p (j+1)).bind (moves l) = some q) : Fall d n p q
  | outer {q : Pat} (j l : ℕ) (u : EscapeSite d n) (r : ℕ) (w : List ℕ) (k : ℕ)
      (e : (E p (j+1)).bind (moves l) = some (u.outerPost r))
      (b : u.outerBranches r w k q) : Fall d n p q

theorem Fall.forward {p q : Pat} (h : Fall d n p q) (lim : Raw.case p = .limit)
    (r : ∃ a, HasRankRaw p a) : ∃ a, HasRankRaw q a := by
  have child {z : Pat} {j l : ℕ} (e : (E p (j+1)).bind (moves l) = some z) :
      ∃ a, HasRankRaw z a := by
    obtain ⟨y,cp,mv⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨_,h⟩ := r
    obtain ⟨a,_,b⟩ := below_E j lim cp h
    exact ⟨a,(moves_rank_iff mv).mp b⟩
  cases h with
  | stem _ _ e => exact child e
  | outer _ _ u r w k e b => exact (u.outerPost_rank_iff_branches r).mp (child e) w k _ b

def Full (g : FossilPacketMode) (u v : EscapeSite d n) : Prop :=
  ∃ m : ℕ, g.Peel (2^(m+1)-1) (g.pushRun u (2^(m+1)-1)) v

def PartialRun (g : FossilPacketMode) (u v : EscapeSite d n) : Prop :=
  ∃ m i : ℕ, i ≤ 2^(m+1)-1 ∧ g.Peel i (g.pushRun u (2^(m+1)-1)) v

/-- An anchor leaf has exhausted storage. A side leaf records the
exact gap site before a nonminimal choice, including at a full return. -/
inductive Drain (g : FossilPacketMode) (I : EscapeSite d n → Prop) :
    EscapeSite d n → MixedArchiveIndex → Bool → EscapeSite d n → Prop
  | push {u v : EscapeSite d n} {x y : MixedArchiveIndex} {side t}
      (lt : y.Below x) (e : Fall d n (g.tapeCut u x) (g.tapeCut v y))
      (b : EntriesBounded v.pre) (a : I v) (tail : Drain g I v y side t) :
      Drain g I u x side t
  | pop {u v s : EscapeSite d n} {xs : List ArchiveMark} {y : MixedArchiveIndex} {side t}
      (path : g.Full (g.archiveTape u xs) s) {z : EscapeSite d n} (ex : s.BareExit z)
      (lt : y.Below ⟨xs,⟨[],0⟩⟩) (e : Fall d n (z.olderStemCut 0) (g.tapeCut v y))
      (b : EntriesBounded v.pre) (a : I v) (tail : Drain g I v y side t) :
      Drain g I u ⟨xs,⟨[],0⟩⟩ side t
  | finish {u v : EscapeSite d n} (path : g.Full u v) :
      Drain g I u ⟨[],⟨[],0⟩⟩ false v
  | side {u v : EscapeSite d n} {xs : List ArchiveMark} (mode : g = gapThree)
      (path : g.PartialRun (g.archiveTape u xs) v) :
      Drain g I u ⟨xs,⟨[],0⟩⟩ true v

def LeafRank (side : Bool) (v : EscapeSite d n) : Prop :=
  if side then gapThree.SideRanks v else anchors.Ranked v

variable {g : FossilPacketMode} {I : EscapeSite d n → Prop}
  {u v : EscapeSite d n} {x : MixedArchiveIndex} {side : Bool}

theorem Drain.leaf (h : g.Drain I u x side v) (b : EntriesBounded u.pre)
    (C : CopyInvariant I) (a : I u) :
    EntriesBounded v.pre ∧ (if side then g = gapThree else I v) := by
  induction h with
  | push _ _ bv av _ ih | pop _ _ _ _ bv av _ ih => exact ih bv av
  | finish path =>
    obtain ⟨_,path⟩ := path
    exact path.lift_base b C a
  | side mode path =>
    obtain ⟨_,_,le,path⟩ := path
    exact ⟨path.bounded_of_le (g.archiveTape_bound _ _ b) le,mode⟩

private theorem Full.ranked (p : g.Full u v) (b : EntriesBounded u.pre)
    (r : ∃ a, HasRankRaw ((g.cap u).olderStemCut 0) a) : anchors.Ranked v := by
  obtain ⟨m,path⟩ := p
  exact ((g.ranked_split v).mp (((g.cap_rank_iff_remainders u b).mp r m).1 _ path)).2

theorem Drain.forward (h : g.Drain I u x side v) (b : EntriesBounded u.pre)
    (r : ∃ a, HasRankRaw (g.tapeCut u x) a) : LeafRank side v := by
  induction h with
  | push _ e bv _ _ ih => exact ih bv (e.forward (EscapeSite.olderStemCut_case _ _) r)
  | @pop u v s xs y flag t path z ex _ e bv _ _ ih =>
    have b' := g.archiveTape_bound u xs b
    have a := path.ranked b' r
    obtain ⟨_,p⟩ := path
    have bs := (pushRun_endpoint p b').1
    have cut := (EscapeSite.anchor_continuation_rank_iff_bareExit _ bs).mp a _ ex
    exact ih bv (e.forward (EscapeSite.olderStemCut_case _ _) cut)
  | finish path => exact path.ranked b r
  | side mode path =>
    subst g
    obtain ⟨m,i,le,path⟩ := path
    have rest := (gapThree.cap_rank_iff_remainders _ (gapThree.archiveTape_bound _ _ b)).mp r m
    rcases le.eq_or_lt with rfl|lt
    · exact ((gapThree.ranked_split _).mp (rest.1 _ path)).1
    · exact rest.2 i lt _ path

theorem fromMoves {p : Pat} (lim : Raw.case p = .limit)
    (children : ∀ j, ∃ q l, (E p (j+1)).bind (moves l) = some q ∧ ∃ a, HasRankRaw q a) :
    ∃ a, HasRankRaw p a := by
  classical
  have h (j : ℕ) : ∃ q a, E p (j+1) = some q ∧ HasRankRaw q a := by
    obtain ⟨_,_,e,a,r⟩ := children j
    obtain ⟨q,cp,mv⟩ := Option.bind_eq_some_iff.mp e
    exact ⟨q,a,cp,(moves_rank_iff mv).mpr r⟩
  choose q a f using h
  exact ⟨_,HasRankRaw.lim a q lim (fun j => (f j).1) (fun j => (f j).2)⟩

private theorem push_proper {xs : List ArchiveMark} (p : ∀ a ∈ xs, a.Proper)
    {a : ArchiveMark} (ha : a.Proper) (q : ℕ) :
    ∀ m ∈ xs ++ List.replicate q a, m.Proper := by
  intro m h
  rcases List.mem_append.mp h with h|h
  · exact p _ h
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact ha

/-- The mixed-index induction needs only a description of the unmarked
run. The run may change the underlying caller while preserving a tape.
P records the obligations still being tested at the current cut. -/
theorem solve_marked (g : ArchiveFrame)
    (P : EscapeSite d n → MixedArchiveIndex → Prop)
    (R : EscapeSite d n → EscapeSite d n → Prop)
    (C : CopyInvariant I)
    (push : ∀ {u v x y}, P u x → MixedArchiveIndex.Below y x →
      Fall d n (g.cutAt u x) (g.cutAt v y) → EntriesBounded v.pre → I v → P v y)
    (pop : ∀ {u v s z xs y}, P u ⟨xs,⟨[],0⟩⟩ → R (g.archiveTape u xs) s → s.BareExit z →
      MixedArchiveIndex.Below y ⟨xs,⟨[],0⟩⟩ → Fall d n (z.olderStemCut 0) (g.cutAt v y) →
      EntriesBounded v.pre → I v → P v y)
    (finish : ∀ u s, EntriesBounded u.pre → I u → P u ⟨[],⟨[],0⟩⟩ → R u s → anchors.Ranked s)
    (bare : ∀ u xs, EntriesBounded u.pre → I u → P u ⟨xs,⟨[],0⟩⟩ →
      (∀ s, R (g.archiveTape u xs) s → EntriesBounded s.pre → g.Tape xs I s → anchors.Ranked s) →
      ∃ a, HasRankRaw ((g.cap (g.archiveTape u xs)).olderStemCut 0) a)
    (b : EntriesBounded u.pre) (a : I u) (p : ∀ m ∈ x.stored, m.Proper)
    (all : P u x) : ∃ r, HasRankRaw (g.cutAt u x) r := by
  induction x using MixedArchiveIndex.below_wf.induction generalizing u with
  | h x ih =>
    rcases x with ⟨xs,⟨w,k⟩⟩
    change ∀ m ∈ xs, m.Proper at p
    cases k with
    | succ k =>
      apply fromMoves (EscapeSite.olderStemCut_case _ _)
      intro j
      obtain ⟨mv,lt⟩ := g.archiveTape_pushStem u xs b w k j
      refine ⟨_,n,mv,ih _ lt b a (push_proper p (.inr (by simp)) _) ?_⟩
      exact push all lt (.stem j n mv) b a
    | zero =>
      rcases List.eq_nil_or_concat' w with rfl|⟨w,r,rfl⟩
      · apply bare u xs b a all
        intro s path bs copy
        rcases List.eq_nil_or_concat' xs with rfl|⟨xs,⟨w,k⟩,rfl⟩
        · exact finish u s b a all path
        have proper := p ⟨w,k⟩ (by simp)
        have tail : ∀ a ∈ xs, a.Proper := fun a ha => p a (List.mem_append_left _ ha)
        obtain ⟨v,bv,av,rfl⟩ := copy
        apply (EscapeSite.anchor_continuation_rank_iff_bareExit _ bs).mpr
        intro z ex
        apply fromMoves (z.olderStemCut_case 0)
        intro j
        cases k with
        | succ k =>
          obtain ⟨t,bt,at',mv,lt⟩ := g.archiveTape_popStem v xs w k C bv av ex j
          refine ⟨_,n,mv,ih _ lt bt at' tail ?_⟩
          exact pop all path ex lt (.stem j n mv) bt at'
        | zero =>
          have ne : w ≠ [] := proper.resolve_right (by simp)
          obtain ⟨w,r,rfl⟩ := (List.eq_nil_or_concat' w).resolve_left ne
          obtain ⟨t,bt,at',mv,br⟩ := g.archiveTape_popOuter v xs w r C bv av ex j
          refine ⟨_,_,mv,(EscapeSite.outerPost_rank_iff_branches _ _).mpr ?_⟩
          intro word k q H
          obtain ⟨rfl,lt⟩ := br word k q H
          apply ih _ lt bt at' tail
          exact pop all path ex lt (.outer j _ _ r word k mv H) bt at'
      · apply fromMoves (EscapeSite.olderStemCut_case _ _)
        intro j
        obtain ⟨mv,br⟩ := g.archiveTape_pushOuter u xs b w r j
        refine ⟨_,_,mv,(EscapeSite.outerPost_rank_iff_branches _ _).mpr ?_⟩
        intro word k q H
        obtain ⟨rfl,lt⟩ := br word k q H
        apply ih _ lt b a (push_proper p (.inl (by simp)) _)
        exact push all lt (.outer j _ _ r word k mv H) b a

theorem tapeCut_rank_iff_drain (C : CopyInvariant I) (b : EntriesBounded u.pre)
    (a : I u) (p : ∀ m ∈ x.stored, m.Proper) :
    (∃ r, HasRankRaw (g.tapeCut u x) r) ↔ ∀ s v, g.Drain I u x s v → LeafRank s v := by
  refine ⟨fun r _ _ h => h.forward b r,?_⟩
  intro all
  refine solve_marked g.frame (fun u x => ∀ s v, g.Drain I u x s v → LeafRank s v)
    g.Full C (fun h lt e bv av _ _ tail => h _ _ (.push lt e bv av tail))
    (fun h path ex lt e bv av _ _ tail => h _ _ (.pop path ex lt e bv av tail))
    (fun _ _ _ _ h path => h _ _ (.finish path)) ?_ b a p all
  intro u xs b a h full
  apply (g.cap_rank_iff_remainders _ (g.archiveTape_bound u xs b)).mpr
  intro m
  let N := 2^(m+1)-1
  have sides (i : ℕ) (le : i ≤ N) (s : EscapeSite d n)
      (path : g.Peel i (g.pushRun (g.archiveTape u xs) N) s) : g.SideRanks s := by
    cases g with
    | anchors => trivial
    | gapThree => exact h true s (.side rfl ⟨m,i,le,path⟩)
  refine ⟨?_,fun i hi => sides i hi.le⟩
  intro s path
  obtain ⟨bs,copy⟩ := path.lift_base (g.archiveTape_bound _ _ b)
    (g.frame.tape_copy xs C) ⟨u,b,a,rfl⟩
  exact (ranked_split g s).mpr ⟨sides _ le_rfl s path, full s ⟨m,path⟩ bs copy⟩

end FossilPacketMode
end LogicUnity.Lanes.AstraA6
