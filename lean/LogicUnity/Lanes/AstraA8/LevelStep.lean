import LogicUnity.Lanes.AstraA8.LevelCopy

/-! The two successive calls decrease the number of pairs in the final
body by one. The host retains the earlier body, its root and node. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}


open LogicUnity.Lanes.AstraA (Named.bo Named.pair Named.pairs)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare Stages.startTape)
open LogicUnity.Lanes.AstraA7.Resumption (rt pt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open Two
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7 frame double)
open RawRelativeClosure RawUnderExact
variable {h b k m : ℕ} {D U : Pat}

def runAt (W : Pat) (h c k : ℕ) := W++body h (h+1) c (Floor.bare k)

theorem run_snoc (W : Pat) (h c k : ℕ) :
    let i := c+(1+2*k)
    runAt W h c (k+1)=runAt W h c k++[w5 h (h+1) c i]++[w4 c i (i+1)] := by
  have e : Floor.bare (k+1)=Floor.bare k++Named.pair (3+2*k) := by
    rw [Floor.bare,Named.pairs,←List.append_assoc];rfl
  dsimp only [runAt]
  rw [e,body_add (bare_under _).2.1,←List.append_assoc,List.append_assoc _ [_] [_]]
  congr 1
  simp [Named.pair,nodeRow,tr,mapRow,rename,w4,w5]
  split_ifs <;> omega

theorem run_length (h c k : ℕ) :
    (body h (h+1) c (Floor.bare k)).length=1+2*k := by
  have s := body_len (bare_under k).2.1 h (h+1) c
  cases k with
  | zero => rfl
  | succ k => have := (bare_call k).1;omega

def frameAt (W : Pat) (h c k : ℕ) :=
  frame (runAt W h c k) h (h+1) c (c+(1+2*k))

theorem run_step (hh : 3<h) (bc : h+1<c) (ad : W.length+1=c)
    (u : Under Floor.F (runAt W h c (k+1))) :
    let i := c+(1+2*k)
    let X := runAt W h c (k+1)
    let Y := frameAt W h c k++[w7 h (h+1) c i]
    let Z := runAt (frameAt W h c k) i (i+2) k
    rawStep X 0=some Y ∧ rawStep Y 0=some Z ∧ (Ranked X ↔ Ranked Z) := by
  intro i X Y Z
  have len : (runAt W h c k).length+1=i := by
    rw [runAt,List.length_append,run_length];unfold i;omega
  have ci : c< i := by unfold i;omega
  have eq : X=runAt W h c k++[w5 h (h+1) c i]++[w4 c i (i+1)] := run_snoc ..
  change Under Floor.F X at u
  rw [eq] at u
  have g := AstraA9.under_floor _ u
  have pre := List.prefix_append (runAt W h c k++[w5 h (h+1) c i]) [w4 c i (i+1)]
  have book := g.strict pre (List.prefix_of_prefix_length_le g.valid.starts pre
    (by change 2≤_;simp;omega)) (by intro e;have := congrArg List.length e;simp at this)
  obtain ⟨p,e,l⟩ := book.rootEnd
  have sz : c+(body h (h+1) c (Floor.bare k)).length=i := by rw [run_length]
  obtain ⟨ca,m⟩ := cap_body hh bc ci ad sz p l
  have a : Raw.case X=.M := by rw [eq];exact AstraA9.pair_case p l e
  have b : M X=some Y := by rw [eq];exact AstraA9.M_pair p l e
  exact ⟨by rw [rawStep,a];exact b,by rw [rawStep,show Raw.case Y=.M from ca];exact m,
    (transRank a b).trans (transRank ca m)⟩

def finishAt (W : Pat) (h c : ℕ) : ℕ → Pat
  | 0 => W++[w4 h (h+1) c]
  | k+1 =>
    let i := c+(1+2*k)
    finishAt (frameAt W h c k) i (i+2) k

theorem run_finish (hh : 3<h) (bc : h+1<c) (ad : W.length+1=c)
    (u : Under Floor.F (runAt W h c k)) :
    Under (runAt W h c k) (finishAt W h c k) ∧
    (Ranked (runAt W h c k) ↔ Ranked (finishAt W h c k)) := by
  induction k generalizing W h c with
  | zero =>
    have eq : runAt W h c 0=finishAt W h c 0 := by
      change image W (rename h (h+1) c) base=W++[w4 h (h+1) c]
      rw [image_base];rfl
    rw [eq];exact ⟨.self,Iff.rfl⟩
  | succ k ih =>
    let i := c+(1+2*k)
    obtain ⟨a,b,e⟩ := run_step hh bc ad u
    have reach : Under (runAt W h c (k+1)) (runAt (frameAt W h c k) i (i+2) k) :=
      .step (.step .self ⟨0,a⟩) ⟨0,b⟩
    have len : (frameAt W h c k).length+1=i+2 := by
      simp only [frameAt,frame,runAt,List.length_append,List.length_singleton,run_length,i]
      omega
    have hi : 3< i := by unfold i;omega
    obtain ⟨p,r⟩ := ih hi (by omega) len (under_trans u reach)
    exact ⟨under_trans reach p,e.trans r⟩

#print axioms run_snoc
#print axioms run_length
#print axioms run_step
#print axioms run_finish
end LogicUnity.Lanes.AstraA8.Transform

