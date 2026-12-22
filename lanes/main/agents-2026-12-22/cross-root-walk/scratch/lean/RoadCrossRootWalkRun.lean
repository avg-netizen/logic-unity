import LogicUnity.CrossRepo.RoadCrossRootWalkCut
import LogicUnity.CrossRepo.RoadCrossRootLimit

/-!
# CROSS-ROOT: names with cuts, constructed and executed

* `walkOf`: for a source `s`, the navigator on the tape `stem ++ im4 T s`. `walkOf_sound`:
  whatever it returns is a name with cuts of that tape. `walkOf_halts`: for every source of
  the class `lv4` it returns, and the name denotes the rank of the source.
  `inplace_walk`, `missed_walk`: the same for every block in place below a self-position base
  and for the chain twin of the tape `missed T`.
* Executed at the epsilon base, by kernel evaluation of the navigator: `seed_run` (7 steps),
  `move_run` (27 steps), `twin_run` (29 steps), `moveSeed_run` (47 steps); with `seed_name`,
  `move_name`, `twin_name`, `moveSeed_name`, `seed_denotes`, `move_denotes`, and the executed
  comparisons `seed_lt_move`, `move_not_lt_seed`, `move_lt_moveSeed`, `move_lt_missed`.
  `first_translated`, `missed_translated`: the Mixed tape `move seed seed` and the tape
  `missed epsStep`, neither of them in a chain cone, with explicit names of their ranks.
* `seed_forced`: every plain walk that names the seed image passes through the tape `zTape`
  (the seed, one successor row, a second copy of `factorRows`) and from there is at least as
  long as the walk of zero calls that removes the second copy.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q N U B R X W : Pat} {xs ys : List ℕ} {a b : O}

/-! ## Names constructed for the classes of the calculus -/

/-- The navigator on the image of a source. -/
def walkOf (T : ℕ → Pat) (fuel : ℕ) (s : Src) : Option (List Step) :=
  nameFor T fuel 0 (stem ++ Src.im4 T s)

theorem walkOf_sound {fuel : ℕ} {s : Src} {ms : List Step} (h : walkOf T fuel s = some ms) :
    nameCut T (0,ms) = some (stem ++ Src.im4 T s) := nameFor_sound h

/-- For every source of the class the navigator returns a name with cuts of its image, and
the name denotes the rank of the source. -/
theorem walkOf_halts (g : Jumps T F) (s : Src) {m : ℕ} (h : s.lv4 = some m) :
    ∃ fuel ms, walkOf T fuel s = some ms ∧ nameCut T (0,ms) = some (stem ++ Src.im4 T s) ∧
      denotesC T (0,ms) (s.term.rank F) := by
  obtain ⟨c,e⟩ := Src.named4 g s h
  obtain ⟨fuel,ms,hn,hc⟩ := nameFor_complete g e
  obtain ⟨_,_,x,rx,dx,_⟩ := nameCut_sound g hc
  rw [hasRankRaw_unique rx (Src.spec4 g s m h).1.rank] at dx
  exact ⟨fuel,ms,hn,hc,dx⟩

/-- Every block in place below a self-position base, followed by one more row. -/
theorem inplace_walk (g : Jumps T F) (n : ℕ) {r : Row × ℕ} (d : InPlace (pb T n) (W ++ [r])) :
    ∃ fuel ms, nameFor T fuel 0 (stem ++ W) = some ms ∧ nameCut T (0,ms) = some (stem ++ W) := by
  obtain ⟨c,e⟩ := named_of_inplace g n d
  exact nameFor_complete g e

/-- The chain twin of `missed T`: the same closing row over the first self-position base. -/
def missedTwin (T : ℕ → Pat) : Pat :=
  stem ++ closeAt (seqB T factorRows 0 0)
    (inscribe (atBlock factorRows) factorRows T (slot (seqB T factorRows 0 0)))

/-- The twin is the child of a path-code name and has the rank of `missed T`. -/
theorem twin_data (g : Jumps T F) :
    (∃ c, nameChild T (0,c) = some (missedTwin T)) ∧
      HasRankRaw (missedTwin T) (sectionAfter F coreBound coreBound ω) ∧
      HasRankRaw (missed T) (sectionAfter F coreBound coreBound ω) := by
  have d0 : InPlace (pb T 0) (factorRows ++ [nodeRow 3 (slot factorRows)]) := by
    rw [pb_zero]
    exact seed_inplace g.toSegment
  have d1 : InPlace (seqB T factorRows 0 0) (factorRows ++ [nodeRow 3 (slot factorRows)]) := by
    rw [seqB_zero]
    exact d0
  have hi : rB F coreBound 0 0 < nextOf (level coreBound F coreBound) coreBound := by
    change zr F (0+1) < _
    rw [zr_succ]
    exact window_lo g.normal g.eps le_rfl strong
  obtain ⟨c,e,_,nm⟩ := twin_named g factor_block d0 factor_block d1 (zr_lt g 0) hi
  obtain ⟨_,_,y,ry,dy,_⟩ := nameChild_sound g e
  have eyz : y = sectionAfter F coreBound coreBound ω := Names.unique dy nm
  exact ⟨⟨c,e⟩,eyz ▸ ry,(missed_block g).rank⟩

/-- The tape `missed T` is in no chain cone; the navigator returns a name of its twin, and
that name denotes the rank of `missed T`. -/
theorem missed_walk (g : Jumps T F) :
    ∃ fuel ms x, nameFor T fuel 0 (missedTwin T) = some ms ∧
      nameCut T (0,ms) = some (missedTwin T) ∧ HasRankRaw (missed T) x ∧ denotesC T (0,ms) x := by
  obtain ⟨⟨c,e⟩,rt,rm⟩ := twin_data g
  obtain ⟨fuel,ms,hn,hc⟩ := nameFor_complete g e
  obtain ⟨_,_,x,rx,dx,_⟩ := nameCut_sound g hc
  rw [hasRankRaw_unique rx rt] at dx
  exact ⟨fuel,ms,_,hn,hc,rm,dx⟩

/-! ## Executed at the epsilon base -/

def seedWalk : List Step := [.cut 9,.call 0,.cut 9,.call 0,.cut 9,.call 0,.cut 9]

def moveWalk : List Step :=
  [.call 0,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 32,
    .call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 32,.call 0,
    .cut 32,.call 0,.cut 32,.call 0,.cut 32]

def twinWalk : List Step :=
  [.call 0,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 32,
    .call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 33,.call 0,.call 0,.call 0,
    .cut 33,.call 0,.cut 33,.call 0,.cut 33,.call 0,.cut 33]

/-- The navigator, run on the seed image with fuel 7, returns `seedWalk`. -/
theorem seed_run : nameFor epsStep 7 0 (stem ++ factorRows) = some seedWalk := by
  decide +kernel

theorem seed_name : nameCut epsStep (0,seedWalk) = some (stem ++ factorRows) :=
  nameFor_sound seed_run

theorem seed_denotes : denotesC epsStep (0,seedWalk) coreBound := by
  obtain ⟨_,_,x,rx,dx,_⟩ := nameCut_sound epsilon_jump seed_name
  rwa [hasRankRaw_unique rx factor_block.rank] at dx

/-- The navigator, run on the image of `move seed seed` with fuel 27, returns `moveWalk`. -/
theorem move_run : walkOf epsStep 27 (.mv .seed .seed) = some moveWalk := by
  decide +kernel

theorem move_name :
    nameCut epsStep (0,moveWalk) = some (stem ++ Src.im4 epsStep (.mv .seed .seed)) :=
  walkOf_sound move_run

theorem move_denotes :
    denotesC epsStep (0,moveWalk) ((Src.mv .seed .seed).term.rank (fun x => ε_ x)) := by
  obtain ⟨_,_,x,rx,dx,_⟩ := nameCut_sound epsilon_jump move_name
  rwa [hasRankRaw_unique rx (Src.spec4 epsilon_jump (.mv .seed .seed) 1 rfl).1.rank] at dx

/-- **The Mixed tape `move seed seed` translated.** The tape `first.tape epsStep` is in no
chain cone; `moveWalk` is a name of its rank. -/
theorem first_translated : ∃ x, HasRankRaw (first.tape epsStep) x ∧
    denotesC epsStep (0,moveWalk) x :=
  ⟨_,(Mixed.literal epsilon_jump first first_legal).2,move_denotes⟩

/-- The navigator, run on the chain twin of `missed epsStep` with fuel 29. -/
theorem twin_run : nameFor epsStep 29 0 (missedTwin epsStep) = some twinWalk := by
  decide +kernel

theorem twin_name : nameCut epsStep (0,twinWalk) = some (missedTwin epsStep) :=
  nameFor_sound twin_run

/-- **The tape that `transFirst` misses, translated**: `twinWalk` is a name of the rank of
`missed epsStep`. -/
theorem missed_translated : ∃ x, HasRankRaw (missed epsStep) x ∧
    denotesC epsStep (0,twinWalk) x := by
  obtain ⟨_,rt,rm⟩ := twin_data epsilon_jump
  obtain ⟨_,_,x,rx,dx,_⟩ := nameCut_sound epsilon_jump twin_name
  rw [hasRankRaw_unique rx rt] at dx
  exact ⟨_,rm,dx⟩

/-- Executed: the rank of `move seed seed` is below the rank of `missed epsStep`. -/
theorem move_lt_missed : cmpCut epsStep (0,moveWalk) (0,twinWalk) = .lt := by
  decide +kernel

def moveSeedWalk : List Step :=
  [.call 1,.cut 29,.call 0,.call 0,.cut 52,.call 0,.cut 52,.call 0,.cut 52,.call 0,.cut 52,
    .call 0,.cut 57,.call 0,.cut 57,.call 0,.cut 57,.call 0,.cut 57,.call 0,.cut 57,.call 0,
    .cut 57,.call 0,.cut 57,.call 0,.cut 57,.call 0,.cut 57,.call 0,.cut 62,.call 0,.cut 62,
    .call 0,.cut 62,.call 0,.cut 62,.call 0,.cut 62,.call 0,.cut 62,.call 0,.cut 62,.call 0,
    .cut 62,.call 0,.cut 62]

/-- A source of level two: the navigator, run on the image of `move (move seed seed) seed`
with fuel 47. The first step is the call with child index 1. -/
theorem moveSeed_run : walkOf epsStep 47 (.mv (.mv .seed .seed) .seed) = some moveSeedWalk := by
  decide +kernel

theorem moveSeed_name : nameCut epsStep (0,moveSeedWalk) =
    some (stem ++ Src.im4 epsStep (.mv (.mv .seed .seed) .seed)) :=
  walkOf_sound moveSeed_run

theorem move_lt_moveSeed : cmpCut epsStep (0,moveWalk) (0,moveSeedWalk) = .lt := by
  decide +kernel

/-- The comparison on names with cuts, executed: the seed is below `move seed seed`. -/
theorem seed_lt_move : ltCut epsStep (0,seedWalk) (0,moveWalk) = true := by
  decide +kernel

theorem move_not_lt_seed : ltCut epsStep (0,moveWalk) (0,seedWalk) = false := by
  decide +kernel

/-! ## Every plain walk to the seed image removes a second copy of the seed by calls -/

theorem pass_prefix (h : Root N) (pre : B <+: N) (w : walk rawStep N xs = some Q)
    (out : ¬ B <+: Q) : ∃ ys, ys.length ≤ xs.length ∧ walk rawStep B ys = some Q := by
  obtain ⟨zs,ys,rfl,_,v⟩ := through h pre w out
  exact ⟨ys,by simp,v⟩

theorem pass_child (h : Root N) {R0 : Pat} (e0 : rawStep N 0 = some R0)
    (w : walk rawStep N xs = some Q) (ne : N ≠ Q) (out : ¬ R0 <+: Q) :
    ∃ ys, ys.length < xs.length ∧ walk rawStep R0 ys = some Q := by
  cases xs with
  | nil => exact (ne (Option.some.inj w)).elim
  | cons i rest =>
    obtain ⟨R,e,f⟩ := Option.bind_eq_some_iff.mp w
    obtain ⟨ys,l,v⟩ := pass_prefix (h.child e) (child_prefix e0 e (Nat.zero_le i)) f out
    exact ⟨ys,by simp; omega,v⟩

def p1 : Pat := stem ++ (factorRows ++ [stub 9])
def p2 : Pat := stem ++ (x2 ++ [nodeRow 11 13])
def p3 : Pat := stem ++ ((factorRows ++ [nodeRow 4 9]) ++
  [([4,9,10,11],1),([4,9,10,11,12],2),([10,11,12,13],1),([4,9,10,13,14],2),([10,13,14,15],1)])
def p4 : Pat := stem ++ (factorRows ++ [nodeRow 4 9])
def p5 : Pat := stem ++ ((factorRows ++ [nodeRow 3 9]) ++
  [([3,9,10,11],1),([3,9,10,11,12],2),([10,11,12,13],1),nodeRow 11 13])
def p6 : Pat := stem ++ (factorRows ++ [nodeRow 3 9])

/-- The seed, one successor row, and a second copy of `factorRows`. -/
def zTape : Pat := stem ++ (factorRows ++ [nodeRow 0 9,([0,1,2,9,10,11],3),([9,10,11,12],1),
  ([9,10,11,12,13],2),([11,12,13,14],1),([0,1,2,12,14,15],3)])

/-- The successor call whose child is the seed image. -/
def zHead : Pat := stem ++ (factorRows ++ [nodeRow 0 9])

theorem e1 : rawStep p1 0 = some p2 := by decide +kernel
theorem e2 : rawStep p2 0 = some p3 := by decide +kernel
theorem e4 : rawStep p4 0 = some p5 := by decide +kernel
theorem e6 : rawStep p6 0 = some zTape := by decide +kernel
theorem c1 : Raw.case p1 = .M := by decide +kernel
theorem c4 : Raw.case p4 = .limit := by decide +kernel
theorem c6 : Raw.case p6 = .limit := by decide +kernel
theorem cz : Raw.case zHead = .successor := by decide +kernel

theorem p1_root (s : Segment T) : p1 <+: family T 0 := by
  obtain ⟨R,hR⟩ := s.head (slot factorRows) (by decide)
  have pre : [stub (slot factorRows)] <+: movePosition T (slot factorRows) := by
    unfold movePosition Product.attach
    rw [hR]
    exact ⟨_,rfl⟩
  have eq : family T 0 = stem ++ closeAt factorRows (movePosition T (slot factorRows)) := by
    rw [← cap_eq]
    rfl
  rw [eq,closeAt]
  exact (List.prefix_append_right_inj stem).mpr
    (((List.prefix_append_right_inj factorRows).mpr pre).trans (List.prefix_append _ _))

/-- **Every plain walk that names the seed image is long.** It is at least four steps longer
than the walk of zero calls from `zTape` to its prefix `zHead`, and that walk arrives. -/
theorem seed_forced (g : Jumps T F) {xs : List ℕ}
    (e : nameWalk T (0,xs) = some (stem ++ factorRows)) :
    ∃ L, L + 4 ≤ xs.length ∧ walk rawStep zTape (List.replicate L 0) = some zHead := by
  obtain ⟨Q,w,c,d⟩ := nameWalk_iff.mp e
  have h0 := (rootAt g 0).1
  have len : Q.length = 9 := by
    have x := congrArg List.length d
    rw [List.length_dropLast] at x
    have y : (stem ++ factorRows).length = 8 := rfl
    omega
  have long : ∀ {X : Pat}, 9 < X.length → ¬ X <+: Q := fun l p => by
    have := p.length_le
    omega
  have nine : ∀ {X : Pat}, X.length = 9 → Raw.case X ≠ .successor → ¬ X <+: Q := fun l n p => by
    obtain rfl := p.eq_of_length_le (by omega)
    exact n c
  have differ : ∀ {X : Pat}, Raw.case X ≠ .successor → X ≠ Q := fun n x => n (x ▸ c)
  have pre1 := p1_root (T:=T) g.toSegment
  obtain ⟨y1,l1,w1⟩ := pass_prefix h0 pre1 w (nine rfl (by rw [c1]; decide))
  have l1' : y1.length ≤ xs.length := l1
  have h1 := h0.reached (reach_pre h0 pre1 (by decide))
  obtain ⟨y2,l2,w2⟩ := pass_child h1 e1 w1 (differ (by rw [c1]; decide))
    (long (show 9 < 13 by decide))
  have h2 := h1.child e1
  obtain ⟨y3,l3,w3⟩ := pass_child h2 e2 w2
    (fun x => by have := congrArg List.length x; rw [len] at this; revert this; decide)
    (long (show 9 < 14 by decide))
  have h3 := h2.child e2
  have pre4 : p4 <+: p3 := (List.prefix_append_right_inj stem).mpr (List.prefix_append _ _)
  obtain ⟨y4,l4,w4⟩ := pass_prefix h3 pre4 w3 (nine rfl (by rw [c4]; decide))
  have h4 := h3.reached (reach_pre h3 pre4 (by decide))
  obtain ⟨y5,l5,w5⟩ := pass_child h4 e4 w4 (differ (by rw [c4]; decide))
    (long (show 9 < 13 by decide))
  have h5 := h4.child e4
  have pre6 : p6 <+: p5 := (List.prefix_append_right_inj stem).mpr (List.prefix_append _ _)
  obtain ⟨y6,l6,w6⟩ := pass_prefix h5 pre6 w5 (nine rfl (by rw [c6]; decide))
  have h6 := h5.reached (reach_pre h5 pre6 (by decide))
  obtain ⟨y7,l7,w7⟩ := pass_child h6 e6 w6 (differ (by rw [c6]; decide))
    (long (show 9 < 14 by decide))
  have hz := h6.child e6
  have preZ : zHead <+: zTape :=
    (List.prefix_append_right_inj stem).mpr ((List.prefix_append_right_inj factorRows).mpr ⟨_,rfl⟩)
  have eqQ : zHead = Q := by
    rcases frozen hz preZ w7 with pre|⟨ys,wy⟩
    · exact pre.eq_of_length_le (by rw [len]; decide)
    · cases ys with
      | nil => exact Option.some.inj wy
      | cons i rest =>
        obtain ⟨R,er,wr⟩ := Option.bind_eq_some_iff.mp wy
        have hd : zHead.dropLast = R := by
          by_cases i0 : i = 0
          · simpa [rawStep,cz,i0] using er
          · simp [rawStep,cz,i0] at er
        have eR : R = stem ++ factorRows := by
          rw [← hd]
          rfl
        subst eR
        obtain ⟨y,le,ry⟩ := DotConeDescent.rank_below_walk factor_block.rank wr
        have rQ : HasRankRaw Q (coreBound+1) := .succ c (d ▸ factor_block.rank)
        rw [← hasRankRaw_unique rQ ry] at le
        exact absurd (lt_add_one coreBound) (not_lt.mpr le)
  subst eqQ
  obtain ⟨L,hL,wL⟩ := zero_least _ le_rfl hz preZ w7
  exact ⟨L,by omega,wL⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.walkOf_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.walkOf_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.inplace_walk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.missed_walk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.seed_run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.seed_name
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.seed_denotes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.move_run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.move_name
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.move_denotes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.twin_run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.twin_name
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.twin_data
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.first_translated
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.missed_translated
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.move_lt_missed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.moveSeed_run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.moveSeed_name
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.move_lt_moveSeed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.seed_lt_move
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.move_not_lt_seed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.seed_forced
