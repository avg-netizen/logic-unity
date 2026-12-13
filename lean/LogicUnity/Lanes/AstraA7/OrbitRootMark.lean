import LogicUnity.Lanes.AstraA7.OrbitRootedStack

/-! Single-aim return with the actual predecessor edge
still available to future wider frames. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7 finish_last)
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}
variable {l o : Site} {z : Deck} {L : List ℕ}

def OnRootMark : Check anchorMarked := fun (x : Mark) i j E =>
  ∀ S T : Pat,x.aim< i → x.site.c+S.length=i → i+T.length=j →
    rooted 1 x.site [x.aim] S → Allows (rooted 1) x.site [x.aim] i T →
      Ready x.site (S++T++E)

variable {x : Mark}

theorem root_mark_extend (q : Allows (rooted 1) x.site [x.aim] i T)
    (u : Moves anchorMarked OnRootMark x i j E) (ad : i+T.length=j) :
    Allows (rooted 1) x.site [x.aim] i (T++E) := by
  have := q.1
  refine ⟨by simp;omega,fun o f a t hi low S eq y=>?_⟩
  rw [tr_add,←List.append_assoc]
  have e : f i+(tr f T).length=f j := by rw [tr_len,←t.add,ad]
  have ij : f i<f j := by rw [tr_len] at e;omega
  let m : Mark := ⟨o,f x.aim,y.1⟩
  have lt := low _ (List.mem_singleton_self _)
  have r := u.map (show Map anchorMarked x m i j f from ⟨t.after (by omega),⟨a,rfl⟩,lt,ij⟩)
  have z := q.2 _ _ a t hi low _ eq y
  have bc := o.ord.2.1
  refine ⟨z.anchor.append _,r.avoid lt ij z.safe (by omega) (marked_free m),
    ?_,(r.get lt ij).2 _ _ lt eq e y (q.map a t)⟩
  intro t ht su
  rcases List.mem_append.mp ht with u|u
  · exact z.high _ u su
  exact (hi.trans ij).le.trans (((r.get lt ij).1 _ u).2 su)

theorem root_mark_many (q : Allows (rooted 1) x.site [x.aim] i T)
    (u : Moves anchorMarked OnRootMark x i j E) (ad : i+T.length=j) (hi : x.aim< i) (k) :
    Allows (rooted 1) x.site [x.aim] i (T++copies j E k) := by
  induction k with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ k ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact root_mark_extend ih (u.slide hi (by have := q.1;omega) _)
      (by rw [List.length_append,copies_len];omega)

theorem root_mark_rules : Rules anchorMarked OnRootMark := by
  constructor
  · intro x i j S T hi eq ad y q
    change Mark at x
    apply ready_step
    intro V _ b v _
    rw [←List.append_assoc,←List.append_assoc V] at v
    have u := read (D:=T) (U:=V++S) (i:=j) ((anchorMarked.high x).trans_lt hi)
      (by rw [List.length_append];omega) (by rwa [←List.append_assoc])
    refine ⟨_,by simpa only [List.append_assoc] using u,fun m=>?_⟩
    exact ⟨_,rfl,(rooted_usable _).rich (q.repeat (rooted_usable _) (x.lt.trans hi) (by simpa) eq y _)⟩
  intro x i j E e S T hi eq ad y q
  change Mark at x
  apply ready_step
  intro V ctx b v s
  rw [←List.append_assoc] at v s
  have ctx' : AnchorMark.real x (V++(S++T)) := by
    obtain ⟨_,_,A,B,rfl,sz,g,_,_⟩ := y
    exact ⟨V,A,ctx,b,sz,(rooted_usable _).rich g,by rw [List.append_assoc,←List.append_assoc];exact List.prefix_append ..⟩
  obtain ⟨p,r,k⟩ := e _ ctx' (by simp only [List.length_append];omega) v s
  refine ⟨p,by rw [←List.append_assoc];exact r,fun m=>?_⟩
  obtain ⟨F,u,a,z⟩ := k m
  exact ⟨_,by rw [a];simp only [List.append_assoc],(rooted_usable _).rich ((rooted_usable _).close (root_mark_many q z ad hi (u+1)) eq y)⟩

theorem root_mark_child (q : Allows (rooted 1) x.site [x.aim] i T)
    (u : Block anchorMarked x i j E) (ad : i+T.length=j) :
    Allows (rooted 1) x.site [x.aim] i (T++E) :=
  root_mark_extend q ⟨u.1,fun _ _ a=>⟨(u.2 _ _ a).1,(u.2 _ _ a).2 _ root_mark_rules⟩⟩ ad

#print axioms root_mark_rules
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
