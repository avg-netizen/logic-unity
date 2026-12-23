import LogicUnity.CrossRepo.DotCrossRootMJunkGrammar
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open OmegaLinedSeeds RawCallOrder RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootZeroOne
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- Actual physical own positions surviving the raw erasure. -/
def livePos : ℕ → Pat → List ℕ
  | _,[]=>[]
  | j,r::R=>if keepRow r then j::livePos (j+1) R else livePos (j+1) R

theorem livePos_append (j : ℕ) (R S : Pat) :
    livePos j (R++S)=livePos j R++livePos (j+R.length) S := by
  induction R generalizing j with
  | nil=>simp [livePos]
  | cons r R ih=>
    simp only [List.cons_append,livePos,ih,List.length_cons]
    rw [show j+(R.length+1)=j+1+R.length by omega]
    split <;> rfl

theorem livePos_bounds (j : ℕ) (R : Pat) : ∀ x ∈ livePos j R,j ≤ x ∧ x < j+R.length := by
  induction R generalizing j with
  | nil=>intro x m;contradiction
  | cons r R ih=>
    intro x m
    rw [livePos] at m
    split at m
    · rcases List.mem_cons.mp m with rfl|m
      · simp
      · have q := ih (j+1) x m
        simp;omega
    · have q := ih (j+1) x m
      simp;omega

theorem livePos_inc (j : ℕ) (R : Pat) : Increasing (livePos j R) := by
  induction R generalizing j with
  | nil=>simp [livePos,Increasing]
  | cons r R ih=>
    rw [livePos]
    split
    · exact List.pairwise_cons.mpr ⟨fun x m=>by have q:=livePos_bounds (j+1) R x m;omega,ih _⟩
    · exact ih _

theorem livePos_none (j : ℕ) (R : Pat) (h : R.filter keepRow=[]) : livePos j R=[] := by
  induction R generalizing j with
  | nil=>rfl
  | cons r R ih=>
    by_cases k : keepRow r=true
    · simp [k] at h
    · simp [livePos,k]
      apply ih
      simpa [k] using h

theorem livePos_pad {f : ℕ → ℕ} (h : PadMap f) {j : ℕ} (lo : 0 < j)
    {R : Pat} (v : RowsFrom j R) (nj : NoJunk R) :
    livePos (f j) (padFrom f j R)=(List.range' j R.length).map f := by
  induction R generalizing j with
  | nil=>rfl
  | cons r R ih=>
    rw [padFrom,livePos_append,liveChunk_len h.1,
      show f j+(f (j+1)-f j)=f (j+1) by have := h.1 (show j < j+1 by omega);omega,
      ih (by omega) (rowsFrom_tail v) (fun q m=>nj q (by simp [m]))]
    have kp : keepRow (padRow f j r)=true := by simp [keepRow,isJunk_pad h (rowsFrom_head v),nj r (List.mem_cons_self ..)]
    simp only [liveChunk,livePos,kp,livePos_none _ _ (junkChunk_filter_empty h lo),if_true,
      List.singleton_append,List.length_cons]
    rw [List.range'_succ,List.map_cons]

/-- Read the live embedding directly from the raw tape. Beyond its
last live position extend by successors, which also accounts for
any terminal holes. -/
def readEmbedding (W : Pat) (x : ℕ) : ℕ :=
  if x=0 then 0 else if x ≤ (livePos 1 W).length then (livePos 1 W).getD (x-1) 0
    else W.length+(x-(livePos 1 W).length)

theorem readEmbedding_zero (W : Pat) : readEmbedding W 0=0 := rfl

theorem readEmbedding_strict (W : Pat) : StrictMono (readEmbedding W) := by
  let L := livePos 1 W
  have inc := livePos_inc 1 W
  have b := livePos_bounds 1 W
  intro x y xy
  have yn : y≠0 := by omega
  unfold readEmbedding
  rw [if_neg yn]
  by_cases xz : x=0
  · rw [if_pos xz]
    by_cases yf : y ≤ L.length
    · have i : y-1 < L.length := by omega
      change 0 < (if y ≤ L.length then L.getD (y-1) 0 else W.length+(y-L.length))
      rw [if_pos yf,List.getD_eq_getElem _ _ i]
      exact (b _ (List.getElem_mem i)).1
    · change 0 < (if y ≤ L.length then L.getD (y-1) 0 else W.length+(y-L.length))
      rw [if_neg yf];omega
  · rw [if_neg xz]
    change (if x ≤ L.length then L.getD (x-1) 0 else W.length+(x-L.length)) <
      (if y ≤ L.length then L.getD (y-1) 0 else W.length+(y-L.length))
    by_cases yf : y ≤ L.length
    · have i : x-1 < L.length := by omega
      have j : y-1 < L.length := by omega
      rw [if_pos (by omega),if_pos yf,List.getD_eq_getElem _ _ i,List.getD_eq_getElem _ _ j]
      exact List.pairwise_iff_getElem.mp inc _ _ i j (by omega)
    · rw [if_neg yf]
      by_cases xf : x ≤ L.length
      · have i : x-1 < L.length := by omega
        rw [if_pos xf,List.getD_eq_getElem _ _ i]
        have q := (b _ (List.getElem_mem i)).2
        omega
      · rw [if_neg xf];omega

theorem readEmbedding_pad {f : ℕ → ℕ} (h : PadMap f) {P : Pat} (v : Valid P) (nj : NoJunk P)
    {x : ℕ} (fit : x ≤ P.length+1) : readEmbedding (padFrom f 1 P) x=f x := by
  have rows : RowsFrom 1 P := by intro k fit;simpa [Nat.add_comm] using v.rows k fit
  have e := livePos_pad h (by decide : 0 < 1) rows nj
  rw [padMap_one h] at e
  unfold readEmbedding
  rw [e]
  simp only [List.length_map,List.length_range']
  by_cases z : x=0
  · subst x;simp [padMap_zero h]
  · rw [if_neg z]
    by_cases q : x ≤ P.length
    · rw [if_pos q,List.getD_eq_getElem _ _ (by simp;omega),List.getElem_map,List.getElem_range']
      congr 1;omega
    · rw [if_neg q,padFrom_len h.1,padMap_one h]
      have xx : x=P.length+1 := by omega
      rw [xx,show 1+P.length=P.length+1 by omega]
      have p := h.1.monotone (show 1 ≤ P.length+1 by omega)
      rw [padMap_one h] at p
      omega

def highTest (s : Row) : Bool := s.all (fun x=>decide (3 ≤ x))
def nhTest (r : Row×ℕ) : Bool :=
  highTest r.1 || (decide (r.1.take 3=[0,1,2]) &&
    highTest (r.1.drop 3) && decide ((r.1.length=5 ∧ r.2=2) ∨ (r.1.length=6 ∧ r.2=3)))
def nhPatTest (P : Pat) : Bool :=
  decide (P.take 2=base) && (P.drop 2).all nhTest

theorem highTest_iff (s : Row) : highTest s=true ↔ High s := by
  simp [highTest,High,List.all_eq_true]

theorem nhTest_iff (r : Row×ℕ) : nhTest r=true ↔ NodeHigh r := by
  constructor
  · intro q
    simp only [nhTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,highTest_iff] at q
    rcases q with hi|⟨⟨pre,hi⟩,⟨len,l⟩|⟨len,l⟩⟩
    · exact .high hi
    · have e : r.1=[0,1,2]++r.1.drop 3 := by rw [←pre,List.take_append_drop]
      have z : (r.1.drop 3).length=2 := by simp [List.length_drop,len]
      have eq : r=([0,1,2]++r.1.drop 3,2) := Prod.ext e l
      exact eq.symm ▸ NodeHigh.root z hi
    · have e : r.1=[0,1,2]++r.1.drop 3 := by rw [←pre,List.take_append_drop]
      have z : (r.1.drop 3).length=3 := by simp [List.length_drop,len]
      have eq : r=([0,1,2]++r.1.drop 3,3) := Prod.ext e l
      exact eq.symm ▸ NodeHigh.node z hi
  · intro h
    cases h with
    | high h=>simp [nhTest,(highTest_iff _).mpr h]
    | root ln hi=>simp [nhTest,ln,(highTest_iff _).mpr hi]
    | node ln hi=>simp [nhTest,ln,(highTest_iff _).mpr hi]

theorem nhPatTest_iff (P : Pat) : nhPatTest P=true ↔ NodeHighPat P := by
  constructor
  · intro q
    simp only [nhPatTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,nhTest_iff] at q
    exact ⟨P.drop 2,by rw [←q.1,List.take_append_drop],q.2⟩
  · intro ⟨D,e,s⟩
    subst P
    simp [nhPatTest,show base.length=2 by decide,List.take_left,List.drop_left,List.all_eq_true,nhTest_iff]
    intro a b m
    exact s (a,b) m

/-- Single finite raw-reader check. No future-cone search: the compact
grammar itself proves PositiveCone. -/
def erasureCheck (W : Pat) : Bool :=
  let P := eraseJunk W
  let f := readEmbedding W
  patternSyntax P && nhPatTest P && decide (f 1=1 ∧ f 2=2 ∧ f 3=3) && decide (padFrom f 1 P=W)

theorem erasureCheck_sound {W : Pat} (q : erasureCheck W=true) :
    Valid (eraseJunk W) ∧ ∀ x : O,HasRankRaw W x↔HasRankRaw (eraseJunk W) x := by
  simp only [erasureCheck,Bool.and_eq_true,decide_eq_true_eq,←valid_iff_syntax,nhPatTest_iff] at q
  obtain ⟨⟨⟨v,s⟩,f1,f2,f3⟩,e⟩ := q
  have h : PadMap (readEmbedding W) := by
    refine ⟨readEmbedding_strict W,?_⟩
    intro x hx
    interval_cases x <;> simp [readEmbedding_zero,f1,f2,f3]
  refine ⟨v,fun x=>?_⟩
  conv_lhs => rw [←e]
  exact pad_rank_iff h v (nodeHigh_cone v s) x

theorem erasureCheck_complete {f : ℕ → ℕ} (h : PadMap f) {P : Pat} (v : Valid P) (s : NodeHighPat P) :
    erasureCheck (padFrom f 1 P)=true := by
  have nj := nodeHigh_noJunk s
  have e := eraseJunk_padFrom h v nj
  have eq : padFrom (readEmbedding (padFrom f 1 P)) 1 P=padFrom f 1 P :=
    padFrom_congr (by intro k fit;simpa [Nat.add_comm] using v.rows k fit)
      (fun x hx=>readEmbedding_pad h v nj (by omega))
  have len := v.base_len
  have r1 := readEmbedding_pad h v nj (x:=1) (by omega)
  have r2 := readEmbedding_pad h v nj (x:=2) (by omega)
  have r3 := readEmbedding_pad h v nj (x:=3) (by omega)
  simp [erasureCheck,e,(valid_iff_syntax.mp v),(nhPatTest_iff P).mpr s,eq,r1,r2,r3,padMap_one h,padMap_two h,padMap_three h]

#print axioms erasureCheck_sound
#print axioms erasureCheck_complete
end LogicUnity.CrossRepo.DotCrossRootMJunk
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open OmegaLinedSeeds RawCallOrder RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootZeroOne
open scoped Ordinal

theorem erasureCheck_iff_image (W : Pat) : erasureCheck W=true ↔
    ∃ P f,Valid P ∧ NodeHighPat P ∧ PadMap f ∧ W=padFrom f 1 P := by
  constructor
  · intro q
    simp only [erasureCheck,Bool.and_eq_true,decide_eq_true_eq,←valid_iff_syntax,nhPatTest_iff] at q
    obtain ⟨⟨⟨v,s⟩,f1,f2,f3⟩,e⟩ := q
    refine ⟨eraseJunk W,readEmbedding W,v,s,⟨readEmbedding_strict W,?_⟩,e.symm⟩
    intro x hx
    interval_cases x <;> simp [readEmbedding_zero,f1,f2,f3]
  · rintro ⟨P,f,v,s,h,rfl⟩
    exact erasureCheck_complete h v s

/-- An actual M-bearing regression family, with arbitrarily many
internal inert rows in its copy span. No ordinal example is needed
for the reader's certification. -/
def junkDemo : Pat := base++[nodeRow 0 3,grow 3 4]
def gapDemo (n : ℕ) (x : ℕ) : ℕ := if x ≤ 3 then x else x+n

theorem gapDemo_padMap (n : ℕ) : PadMap (gapDemo n) := by
  refine ⟨?_,?_⟩
  · intro x y h
    unfold gapDemo
    split_ifs <;> omega
  · intro x hx
    simp [gapDemo,hx]

theorem junkDemo_M : Raw.case junkDemo=.M := by decide
theorem junkDemo_valid : Valid junkDemo := valid_iff_syntax.mpr (by decide)
theorem junkDemo_NodeHigh : NodeHighPat junkDemo := (nhPatTest_iff _).mp (by decide)
theorem junkDemo_reader (n : ℕ) : erasureCheck (padFrom (gapDemo n) 1 junkDemo)=true :=
  erasureCheck_complete (gapDemo_padMap n) junkDemo_valid junkDemo_NodeHigh

theorem junkDemo_erase (n : ℕ) : eraseJunk (padFrom (gapDemo n) 1 junkDemo)=junkDemo :=
  eraseJunk_padFrom (gapDemo_padMap n) junkDemo_valid (nodeHigh_noJunk junkDemo_NodeHigh)

/-- Kernel evaluation of raw input with 100 internal junk rows;
not merely reducing by the correctness theorem. -/
theorem junkDemo_run : erasureCheck (padFrom (gapDemo 100) 1 junkDemo)=true := by decide
theorem junkDemo_erase_run : eraseJunk (padFrom (gapDemo 100) 1 junkDemo)=junkDemo := by decide

#print axioms erasureCheck_iff_image
#print axioms junkDemo_reader
#print axioms junkDemo_run
end LogicUnity.CrossRepo.DotCrossRootMJunk
