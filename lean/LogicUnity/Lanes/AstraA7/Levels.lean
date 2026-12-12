import LogicUnity.Lanes.AstraA7.TowerExit

/-! Level is a bound on nesting, independent of sibling count and word width.
Both whole-frame calls transport trees at every finite level. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}

namespace Tower
variable {D E : Pat} {g c : ℕ}

inductive Level : ℕ → ℕ → ℕ → Pat → Prop
  | leaf {k h b : ℕ} {w : Word} : Legal w → Level k h b (chunk h b w)
  | child {k h b : ℕ} {D E : Pat} :
      Level (k+1) h b D → Level k b (b+D.length) E → Level (k+1) h b (D++E)
  | resume {k h b : ℕ} {D : Pat} {w : Word} :
      Level (k+1) h b D → Local D.length w → Level (k+1) h b (block b D w)

theorem Level.wide (t : Level k h b D) : 3≤D.length := by
  induction t with
  | leaf => simp
  | child _ _ ih _ => rw [List.length_append];omega
  | resume _ _ ih => rw [block_length];omega

theorem Level.bare_children (t : Level (k+1) h b D) (m) :
    Level (k+1) h b (layer b D m) := by
  induction m with
  | zero => exact t
  | succ m ih =>
    apply Level.child ih
    have r : Legal [] := by simp [Legal]
    simpa [chunk,arg,childBody] using
      (Level.leaf (k:=k) (h:=b) (b:=b+(layer b D m).length) r)

theorem Level.map (t : Level k h b D) {f : ℕ→ℕ} {d : ℕ}
    (fix : ∀ x,x≤3 → f x=x) (up : ∀ x,b≤x → f x=x+d) :
    Level k (f h) (b+d) (D.map (mapRow f)) := by
  induction t with
  | leaf s =>
    rw [whole s fix rfl up]
    exact .leaf s
  | @child k h b D E _ _ ih j =>
    rw [List.map_append]
    apply Level.child (ih up)
    rw [List.length_map,show b+d+D.length=b+D.length+d by omega,←up b le_rfl]
    exact j (fun _ a=>up _ (by omega))
  | @resume k h b D w t s ih =>
    have a : (arg 3 b (b+D.length) w).map (mapRow f)=
        arg 3 (b+d) (b+D.length+d) (w.map (ren id)) := by
      apply map_arg fix (fun _ a=>up _ (by omega)) _ (s.legal t.wide)
      intro x _
      simp only [id,addr]
      split
      · exact fix _ le_rfl
      rw [up _ (by omega)];omega
    have rid : ren id=id := funext fun l=>RawPairWords.ren_id_of (fun _=>rfl) l
    rw [block,List.map_append,a,rid,List.map_id,show b+D.length+d=b+d+D.length by omega]
    simpa only [block,List.length_map] using Level.resume (ih up) (w:=w)
      (by simpa only [List.length_map] using s)

def Safe (h b : ℕ) (D : Pat) :=
  ∀ r∈D, (∀ x∈r.1,x≤3 ∨ x=h ∨ b≤x) ∧ (suitable r.1=true → b≤gapHi r)

theorem safe_arg (hg : g≤3 ∨ g=h) (bi : b≤ i) (s : Legal w) :
    Safe h b (arg g b i w) := by
  induction w generalizing i with
  | nil => simp [Safe,arg]
  | cons l w ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · have z := s l (by simp)
      cases l with
      | root => exact False.elim z
      | ptr p => simp [letter,pt,suitable,addr];split_ifs <;> omega
      | pair q p => simp [letter,face,suitable,addr];split_ifs <;> omega
    exact ih (by omega) (fun _ a=>s _ (List.mem_cons_of_mem _ a)) r hr

theorem Level.safe (t : Level k h b D) : Safe h b D := by
  induction t with
  | @leaf k h b w s =>
    intro r hr
    rcases List.mem_append.mp hr with a|a
    · simp [body] at a
      rcases a with rfl|rfl|rfl <;> simp [pt,face,row,suitable,gapHi] <;> omega
    exact safe_arg (.inr rfl) (by omega) s _ a
  | @child k h b D E t u ih j =>
    intro r hr
    rcases List.mem_append.mp hr with a|a
    · exact ih _ a
    obtain ⟨z,y⟩ := j _ a
    exact ⟨fun x hx=>by have := z _ hx;omega,fun q=>by have := y q;omega⟩
  | @resume k h b D w t s ih =>
    intro r hr
    rcases List.mem_append.mp hr with a|a
    · exact ih _ a
    exact safe_arg (.inl le_rfl) (by omega) (s.legal t.wide) _ a

theorem Level.move (t : Level k h b D) (hh : 3<h) (hb : h<b) (a : U.length+1=b)
    (v : Valid (U++D++[face h b (b+D.length)]))
    (s : Stable (U++D++[face h b (b+D.length)])) :
    ∃ E,Level k b (b+D.length) E ∧
      Branch (U++D++[face h b (b+D.length)]) (fun _=>U++D++E) := by
  have := t.wide
  let f := att h b D.length
  have fix (x) (a : x≤3) : f x=x := if_pos (by omega)
  have up (x) (a : b≤x) : f x=x+D.length := by unfold f att;split_ifs <;> omega
  have z := t.map fix up
  rw [show f h=b by simp [f,att,hb]] at z
  refine ⟨_,z,?_⟩
  apply face_branch (S:=D) rfl a hh hb (by omega) (by simp;omega) v s
  · exact fun r hr=>(t.safe _ hr).2
  · exact fun _=>rfl
  intro no
  exact (no (fun r hr x hx=>by have := (t.safe _ hr).1 _ hx;omega)).elim

theorem Level.shift (t : Level k h b D) (hh : 3<h) (hb : h<b) (a : U.length+1=b)
    (v : Valid (U++D++[pt b (b+D.length)])) :
    let Q := fun m=>U++copies b D (2^(m+1))
    Branch (U++D++[pt b (b+D.length)]) Q ∧
    ∀ m,∃ V E,V.length+1=b+D.length*count m ∧
      Level k h (b+D.length*count m) E ∧ Q m=V++E := by
  intro Q
  constructor
  · apply limit_branch
    intro m
    erw [(node_run (p:=b) (by omega) v m).2,show b-1=U.length by omega,
      List.take_left,List.drop_left]
  intro m
  have z := t.map (f:=sh b (D.length*count m)) (d:=D.length*count m)
    (by intros;unfold sh;split <;> omega) (fun _ hx=>if_neg (not_lt.mpr hx))
  rw [show sh b (D.length*count m) h=h from if_pos hb] at z
  refine ⟨U++copies b D (count m),_,by rw [List.length_append,copies_len];omega,z,?_⟩
  rw [show Q m=U++copies b D (2^(m+1)) from rfl,←count_eq,RawTransientClosure.copies,
    List.append_assoc]

theorem Level.argument_iff (t : Level k h b D) (hb : 3<b) (a : U.length+1=b)
    (u : Local D.length w) (v : Valid (render U b D w)) (s : Stable (render U b D w)) :
    Ranked (render U b D w) ↔
      ∀ y, Route y ⟨U,b,D,w⟩ → Exit y → Ranked (y.U++y.D) := by
  have f : fits ⟨U,b,D,w⟩ := ⟨hb,t.wide,a,u,v,s⟩
  exact (residual f).trans (forall_congr' fun _=>forall_congr' fun _=>forall_congr' fun e=>by
    rw [exit_eq e])

#print axioms Level.wide
#print axioms Level.bare_children
#print axioms Level.map
#print axioms safe_arg
#print axioms Level.safe
#print axioms Level.move
#print axioms Level.shift
#print axioms Level.argument_iff
end Tower
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
