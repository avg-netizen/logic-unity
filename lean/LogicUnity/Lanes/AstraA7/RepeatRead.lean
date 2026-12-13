import LogicUnity.Lanes.AstraA7.RepeatMap
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

theorem placed_size (v : Valid U) (hb : h<b) (ad : V.length+1=b) :
    (placed U V h b).length+1=rename h b (b+1) (U.length+1) := by
  have := v.base_len
  unfold placed
  rw [image_len (by omega) (d:=b+1-2) (by simp;omega),
    (assignment hb (by omega : b<b+1)).up _ (by omega)];omega

theorem no_replay (hh : 3<h) (hb : h<b) (ad : V.length+1=b) (v : Valid U)
    (a : ReadAt (U.length+1) t 2 p)
    (w : Valid (placed (U++[t]) V h b)) (s : Stable (placed (U++[t]) V h b)) :
    Branch (placed (U++[t]) V h b) (fun _=>ask (placed U V h b) (rename h b (b+1) p)) := by
  rw [placed,image_snoc v] at w s ⊢
  have e := read_call hh hb ad v a w s
  rw [ask,placed_size v hb ad]
  simpa only [answer,show 2-2=0 by decide,List.take_zero,show ∀ f,tr f []=[] from fun _=>rfl,
    List.append_nil,placed] using e

theorem placed_spread (hb : h<b) (ad : V.length+1=b)
    (lo : 2≤p) (hi : p≤U.length+1) (k) :
    spreadAt (placed U V h b) (rename h b (b+1) p) k=placed (spreadAt U p k) V h b :=
  (assignment hb (by omega : b<b+1)).spread (by simp;omega) lo hi _

/-- The translated limit takes one M step to the pointer. Its whole
limit family then agrees with the images of the old children. -/
theorem internal_read (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (v : Valid U) (lo : 3≤p) (hi : p≤U.length)
    (w : Valid (placed (U++[pt p (U.length+1)]) V h b))
    (s : Stable (placed (U++[pt p (U.length+1)]) V h b)) :
    Branch (placed (U++[pt p (U.length+1)]) V h b)
      (fun m=>placed (spreadAt U p (2^(m+1))) V h b) := by
  have a : ReadAt (U.length+1) (pt p (U.length+1)) 2 p := .inr ⟨le_rfl,lo,by omega,rfl⟩
  have br := no_replay hh hb ad v a w s
  have wz := (br.post w s 0).1
  have high : 3≤rename h b (b+1) p := by unfold rename;split_ifs <;> omega
  have y : Branch (ask (placed U V h b) (rename h b (b+1) p))
      (fun m=>placed (spreadAt U p (2^(m+1))) V h b) := by
    apply limit_branch
    intro m
    rw [←placed_spread hb ad (by omega) (by omega : p≤U.length+1)]
    exact (node_run high wz m).2
  exact ⟨fun m=>(y.call m).trans (br.call 0),by
    rw [br.iff_rank];simp only [forall_const];exact y.iff_rank⟩

theorem ask_all (lo : 3≤p) (v : Valid (ask U p)) (s : Stable (ask U p)) :
    Ranked (ask U p) ↔ ∀ k,Ranked (spreadAt U p k) := by
  refine ⟨fun r k=>(under_rank v s r (spread_under lo v k)).2.2,?_⟩
  exact fun z=>(limit_branch (fun m=>(node_run lo v m).2)).iff_rank.mpr fun m=>z _

theorem root_read (hh : 3<h) (hb : h<b) (ad : V.length+1=b) (v : Valid U)
    (w : Valid (placed (U++[rt (U.length+1)]) V h b))
    (s : Stable (placed (U++[rt (U.length+1)]) V h b)) :
    Ranked (placed (U++[rt (U.length+1)]) V h b) ↔
      ∀ k,Ranked (V++[pt h b]++copies (b+1) (body h b (b+1) U) k) := by
  have a : ReadAt (U.length+1) (rt (U.length+1)) 2 2 := .inl ⟨rfl,rfl,rfl⟩
  have br := no_replay hh hb ad v a w s
  obtain ⟨vw,sw⟩ := br.post w s 0
  rw [br.iff_rank]
  simp only [forall_const,show rename h b (b+1) 2=b+1 by simp [rename]] at vw sw ⊢
  rw [ask_all (by omega) vw sw]
  simp only [spreadAt,placed,image,show b+1-1=(V++[pt h b]).length by simp;omega,
    List.take_left,List.drop_left,body]

#print axioms placed_size
#print axioms no_replay
#print axioms placed_spread
#print axioms internal_read
#print axioms ask_all
#print axioms root_read
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
