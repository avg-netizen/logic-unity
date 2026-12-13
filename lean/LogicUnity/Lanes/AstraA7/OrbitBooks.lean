import LogicUnity.Lanes.AstraA7.OrbitScript
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {l o : Site} {z : Deck}
variable {L : List ℕ}

theorem bare_len (k) : (Named.pairs 3 k).length=2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Named.pairs,Named.pair,ih,Nat.mul_succ]

theorem bare_script (n) : Script .book ([Stages.pair 0 1 2]++Named.pairs 3 n) := by
  induction n with
  | zero => exact .seed
  | succ n ih =>
    rw [Named.pairs,←List.append_assoc]
    apply ih.extend
    rw [List.length_append,bare_len,show 2+([Stages.pair 0 1 2].length+2*n)=3+2*n by
      simp;omega]
    exact .pair

/-- Bare histories can be extended by every top-level layer. -/
theorem bare_layer (n) (p : Script (.layer [] (3+2*n)) T)
    (v : Valid (Floor.bare n++T)) (s : Stable (Floor.bare n++T)) : Ranked (Floor.bare n++T) := by
  have a : Script .book (([Stages.pair 0 1 2]++Named.pairs 3 n)++T) :=
    (bare_script n).extend (by
      rw [List.length_append,bare_len,List.length_singleton,←Nat.add_assoc];exact p)
  rw [show Floor.bare n++T=firstRow++(([Stages.pair 0 1 2]++Named.pairs 3 n)++T) by
    rw [←List.append_assoc,←List.append_assoc];rfl] at v s ⊢
  exact script_ranked a v s

theorem first_script (m) :
    Script .book ([Stages.pair 0 1 2]++(restart 3++initialRows 5 7 m)) := by
  have t : Script (.layer [3] 5) [rowNode .start 3 5,capRow .start 3 5 6] :=
    .cap .node
  exact .extend .seed (.nest (T:=duo .start 3) (E:=[rowNode .start 3 5,capRow .start 3 5 6]++initialRows 5 7 m) .pair (.ribbon (k:=7) (m:=m) (by decide) t rfl))

theorem floor_script : ∃ S,Floor.F=firstRow++S ∧ Script .book S :=
  ⟨_,rfl,show Script .book ([Stages.pair 0 1 2]++
    (duo .start 3++[rowNode .start 3 5])) from
    .extend .seed (.nest .pair (.read (by simp) .node))⟩

/-- Replay under a node can open an entire translated book.
The empty book above the seed gives precisely an entry. -/
theorem entry_script (hi : 2< i) (ij : i<j) (d : Script (.block i j) D) :
    Script (.block i j) (D++[Stages.pair i j (j+D.length)]) := by
  have h := d.replay hi ij .seed
  have e : tr (substAt .start i j (j+D.length)) [Stages.pair 0 1 2]=
      [Stages.pair i j (j+D.length)] := by
    simp [tr,substAt,Site.h,Site.b,Site.c,Stages.pair,mapRow]
  rwa [e] at h

#print axioms bare_len
#print axioms bare_script
#print axioms bare_layer
#print axioms first_script
#print axioms floor_script
#print axioms entry_script
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
