import LogicUnity.Lanes.AstraA7.OrbitPanel
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {l o : Site} {z : Deck}

def ribbon (x : Mark) (j k n m : ℕ) :=
  [faceRow x.site x.aim j k n]++groupRows j k n m

theorem ribbon_stem (x : Mark) (j k n m) : Stem marked x j k n (ribbon x j k n m) := by
  refine ⟨by simp [ribbon],fun y f a D eq d=>?_⟩
  let l : Level marked := ⟨y,f j,f k,f n,a.pos,a.lt,a.bc⟩
  have t := (mark_face x j k n).map a
  have q := (panel_group marked_per l m).get t (by rw [tr_len];rfl)
  rw [ribbon,tr_add,group_map m a.toTail]
  exact (q.get d eq).get a.pos a.lt

theorem ribbon_block (x : Mark) (j k m) :
    Block marked x j k ([rowNode x.site j k]++ribbon x j k (k+1) m) :=
  (ribbon_stem x j k (k+1) m).get ((mark_view x).block (site_node x.site j k)) rfl

theorem restart_layer (l : Site) (i) :
    Layer l [] i (duo l i++[rowNode l i (i+2),capRow l i (i+2) (i+3)]) :=
  (read_cap l 1 i (i+2) []).join (pair l 0 [] i) rfl

theorem restart_literal (i) : Layer .start [] i (restart i) := restart_layer _ _

theorem first_layer (k) :
    Layer .start [] 3 (restart 3++initialRows 5 7 k) := by
  let x : Mark := ⟨.start,3,by decide⟩
  have t := mark_child (read_cap x.site 1 x.aim 5 []) (ribbon_block x 5 7 k) rfl
  exact t.join (pair .start 0 [] 3) rfl

theorem first_rich (m) :
    Rich .start ([Stages.pair 0 1 2]++(restart 3++initialRows 5 7 (2^(m+1)))) :=
  ((first_layer (2^(m+1))).more (S:=[Stages.pair 0 1 2]) rfl ⟨rfl,seed .start⟩).rich

theorem first_ranked (m) : Ranked (first m) :=
  (first_rich m).get.ready (first_path m).1 (first_path m).2.1

theorem two_ranked : Ranked (Stages.startTape 2) :=
  (exists_congr fun _=>AstraA6.moves_rank_iff Floor.controls.1).mpr
    (start_branch.iff_rank.mpr first_ranked)

theorem remainders (N) : Remainder N := (two_remainder N).mp two_ranked
theorem frontiers (N) : FrontierTest N := (two_frontier N).mp two_ranked

#print axioms ribbon_stem
#print axioms ribbon_block
#print axioms restart_layer
#print axioms restart_literal
#print axioms first_layer
#print axioms first_rich
#print axioms first_ranked
#print axioms two_ranked
#print axioms remainders
#print axioms frontiers
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
