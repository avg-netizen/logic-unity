import LogicUnity.Lanes.AstraA7.Stages
import LogicUnity.CrossRepo.RawRelativeClosure

/-! The first actual branching for the three-pair tape. The finite initial
path is exact, and its endpoint has a uniform singleton-suffix opening. -/
namespace LogicUnity.CrossRepo.RawThreePairFirst
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA7

def spine25 : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),([2,3,5,6],1),
   ([0,1,2,3,6,7],3),([0,1,2,3,6,7,8],3),([3,6,8,9],1),
   ([0,1,2,6,9,10],3),([0,1,2,3,6,9,10,11],4),([0,1,2,3,6,9,10,11,12],4),
   ([0,1,2,9,12,13],3),([0,1,2,3,9,12,13,14],4),
   ([0,1,2,3,6,9,12,13,14,15],5),([9,12,13,14,15,16],3),
   ([9,12,13,14,15,16,17],3),([9,12,13,15,17,18],3),
   ([9,12,13,14,15,17,18,19],4),([15,17,18,19,20],2),([18,19,20,21],1),
   ([15,17,18,19,21,22],3),([15,17,18,19,21,22,23],3),
   ([15,17,18,21,23,24],3),([15,17,18,19,21,23,24,25],4),
   ([21,23,24,25,26],2)]

def stripe (i : ℕ) : Row×ℕ := ([21,23,24,25,i,i+1],3)
def expanded (n : ℕ) : Pat := spine25++copies 26 [stripe 26] n
def firstLimit : Pat := spine25++[stripe 26]++[nodeRow 26 27]

def mChain : ℕ → Pat → Option Pat
  | 0,P => some P
  | n+1,P => if Raw.case P=.M then (M P).bind (mChain n) else none

theorem rank_M_iff {P Q : Pat} {a : Ordinal.{0}}
    (t : Raw.case P=.M) (e : M P=some Q) : HasRankRaw P a ↔ HasRankRaw Q a := by
  constructor
  · intro rank
    cases rank with
    | trans _ s r =>
      rw [e] at s
      exact Option.some.inj s ▸ r
    | zero s => rw [t] at s; contradiction
    | del s _ => rw [t] at s; contradiction
    | succ s _ => rw [t] at s; contradiction
    | lim _ _ s _ _ => rw [t] at s; contradiction
  exact fun r=>.trans t e r

theorem rank_mChain {P Q : Pat} {a : Ordinal.{0}} {n : ℕ}
    (e : mChain n P=some Q) : HasRankRaw P a ↔ HasRankRaw Q a := by
  induction n generalizing P with
  | zero =>
    change some P=some Q at e
    rw [Option.some.inj e]
  | succ n ih =>
    rw [mChain] at e
    split at e
    · rename_i cs
      cases eq : M P with
      | none => simp [eq] at e
      | some R =>
        simp only [eq,Option.bind_some] at e
        exact (rank_M_iff cs eq).trans (ih e)
    · contradiction

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem first_limit_exact : mChain 19 (Stages.startTape 3)=some firstLimit := by decide

theorem first_limit_valid : Valid firstLimit := valid_iff_syntax.mpr (by decide)
theorem first_limit_kind : Raw.case firstLimit=.limit := by decide

theorem first_child (m : ℕ) : rawStep firstLimit m=some (expanded (2^(m+1))) := by
  let Y := spine25++[stripe 26]
  have eq := node_step (Y:=Y) (a:=26) first_limit_valid (by decide) (by decide) m
  change rawStep firstLimit m=some (Y.take 25++copies 26 (Y.drop 25) (2^(m+1))) at eq
  have l : Y.take 25=spine25 := rfl
  have r : Y.drop 25=[stripe 26] := rfl
  simpa only [l,r,expanded] using eq

theorem three_rank_iff_all_stripes :
    Ranked (Stages.startTape 3) ↔ ∀ m, Ranked (expanded (2^(m+1))) := by
  have a : Ranked (Stages.startTape 3) ↔ Ranked firstLimit :=
    ⟨fun ⟨a,r⟩=>⟨a,(rank_mChain first_limit_exact).mp r⟩,
     fun ⟨a,r⟩=>⟨a,(rank_mChain first_limit_exact).mpr r⟩⟩
  rw [a]
  constructor
  · intro rank m
    have v := raw_call_valid first_limit_valid (first_child m)
    exact (ranked_iff_acc v).mpr
      (((ranked_iff_acc first_limit_valid).mp rank).inv ⟨m,first_child m⟩)
  intro sub
  apply (ranked_iff_acc first_limit_valid).mpr
  refine Acc.intro _ ?_
  intro Q step
  obtain ⟨m,e⟩ := step
  have eq := Option.some.inj (e.symm.trans (first_child m))
  subst Q
  exact (ranked_iff_acc (raw_call_valid first_limit_valid (first_child m))).mp (sub m)

#print axioms rank_M_iff
#print axioms rank_mChain
#print axioms first_limit_exact
#print axioms first_child
#print axioms three_rank_iff_all_stripes
end LogicUnity.CrossRepo.RawThreePairFirst

