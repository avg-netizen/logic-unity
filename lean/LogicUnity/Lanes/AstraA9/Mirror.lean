import LogicUnity.Lanes.AstraA9.Clauses
import LogicUnity.Lanes.AstraA7.TwoSuffix

/-! A translated base node costs one intervening pointer. The whole
limit branch then agrees with the image of the old limit branch. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
variable {P Q H B U V : Pat} {r : R} {x y z i j k h n : ℕ}
open RawOrderedCopy RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption (pt rt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open Two (Assignment image placed)
open LogicUnity.Lanes.AstraA8 (node_run)
variable {d b p : ℕ} {f : ℕ → ℕ}

def spread (U : Pat) (p m : ℕ) :=
  U.take (p-1)++copies p (U.drop (p-1)) (2^(m+1))

theorem copies_assign (a : Assignment d f) (hp : 2≤p) (B : Pat) (n : ℕ) :
    copies (f p) (tr f B) n = tr f (copies p B n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold tr at ih ⊢
    simp only [RawTransientClosure.copies,ih,List.map_append,List.map_map,List.length_map]
    congr 1
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,sh]
    by_cases e : x<p
    · rw [if_pos (a.mono e),if_pos e]
    rw [if_neg e,if_neg (not_lt.mpr (a.mono.monotone (by omega))),a.up x (by omega),
      a.up (x+_) (by omega)]
    omega

theorem spread_image (a : Assignment d f) (ad : V.length=d+1)
    (hp : 2≤p) (le : p≤U.length) (m : ℕ) :
    spread (image V f U) (f p) m = image V f (spread U p m) := by
  unfold spread image tr
  have k : f p-1-V.length=p-1-1 := by rw [a.up p hp]; omega
  have e : V.length<f p := by rw [a.up p hp]; omega
  rw [AstraA8.lay e,k,List.drop_append,List.drop_of_length_le (show V.length≤f p-1 by omega),List.nil_append,k,
    ← List.map_drop,List.drop_drop,show 1+(p-1-1)=p-1 by omega,←List.map_take,
    List.drop_append_of_le_length (by rw [List.length_take]; omega)]
  rw [List.drop_take,List.map_append]
  exact congrArg (fun D => V++(((U.drop 1).take (p-1-1) |>.map (mapRow f))++D))
    (copies_assign a hp _ _)

theorem node_mirror (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (vu : Valid U) (hp : 3≤p) (le : p≤U.length) :
    let f := rename h b (b+1)
    let t := pt p (U.length+1)
    let Z := placed U V h b
    Valid (Z++[mapRow f t]) → Stable (Z++[mapRow f t]) →
    Branch (Z++[mapRow f t]) (fun m => placed (spread U p m) V h b) := by
  intro f t Z w s
  have read : Two.ReadAt (U.length+1) t 2 p := .inr ⟨le_rfl,hp,by omega,rfl⟩
  have br := Two.read_call hh hb ad vu read w s
  have eq : Two.answer U 2 (f p) (f (U.length+1))=[pt (f p) (f (U.length+1))] := by
    simp [Two.answer,tr]
  change Branch _ (fun _ => Z++Two.answer U 2 (f p) (f (U.length+1))) at br
  rw [eq] at br
  have v := (br.post w s 0).1
  have hi : 3≤f p := by unfold f rename; split_ifs <;> omega
  have run (m : ℕ) : rawStep (Z++[pt (f p) (f (U.length+1))]) m =
      some (placed (spread U p m) V h b) := by
    erw [(node_run hi v m).2]
    exact congrArg some (spread_image (Two.assignment hb (by omega : b<b+1))
      (V:=V++[pt h b]) (by simp; omega) (by omega : 2≤p) le m)
  have lim := limit_branch run
  refine ⟨fun m => (lim.call m).trans (br.call 0),?_⟩
  erw [br.iff_rank,forall_const,lim.iff_rank]

#print axioms copies_assign
#print axioms spread_image
#print axioms node_mirror
end LogicUnity.Lanes.AstraA9
