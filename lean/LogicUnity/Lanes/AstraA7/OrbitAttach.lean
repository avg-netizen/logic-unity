import LogicUnity.Lanes.AstraA7.OrbitAllows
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

variable {K : Env}

def Attach : Check arena := fun (l : Site) i j E =>
  ∀ K : Env,Usable K → ∀ L (S T : Pat),l.c< i → (∀ a∈L,a< i) → l.c+S.length=i → i+T.length=j →
    K l L S → Allows K l L i T → Ready l (S++T++E)

theorem Allows.extend (ok : Usable K) (q : Allows K l L i T) (u : Moves arena Attach l i j E)
    (ad : i+T.length=j) : Allows K l L i (T++E) := by
  have := q.1
  refine ⟨by simp;omega,fun o f a t hi low S eq y=>?_⟩
  rw [tr_add,←List.append_assoc]
  have e : f i+(tr f T).length=f j := by rw [tr_len,←t.add,ad]
  have ij : f i<f j := by rw [tr_len] at e;omega
  have r := u.map (show Map arena l o i j f from ⟨t.after (by omega),a,hi,ij⟩)
  have z := q.2 _ _ a t hi low _ eq y
  have bc := o.ord.2.1
  refine ⟨z.head.trans (List.prefix_append ..),r.avoid hi ij z.safe (by omega) (site_free o),
    ?_,(r.get hi ij).2 K ok _ _ _ hi (by simpa using low) eq e y (q.map a t)⟩
  intro t ht su
  rcases List.mem_append.mp ht with x|x
  · exact z.high _ x su
  exact (hi.trans ij).le.trans (((r.get hi ij).1 _ x).2 su)

theorem Allows.many (ok : Usable K) (q : Allows K l L i T) (u : Moves arena Attach l i j E)
    (ad : i+T.length=j) (ci : l.c< i) (k) : Allows K l L i (T++copies j E k) := by
  induction k with
  | zero => simpa [RawTransientClosure.copies] using q
  | succ k ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact ih.extend ok (u.slide ci (by have := q.1;omega) _) (by rw [List.length_append,copies_len];omega)

theorem attach_rules : Rules arena Attach := by
  constructor
  · intro l i j K ok L S T hi low eq ad y q
    change Site at l
    apply ready_step
    intro V _ b v _
    rw [←List.append_assoc,←List.append_assoc V] at v
    have u := read (D:=T) (U:=V++S) (i:=j) (l.ord.2.2.trans_lt hi)
      (by rw [List.length_append];omega) (by rwa [←List.append_assoc])
    refine ⟨_,by simpa only [List.append_assoc] using u,fun m=>?_⟩
    exact ⟨_,rfl,ok.rich (q.repeat ok hi low eq y _)⟩
  intro l i j E e K ok L S T hi low eq ad y q
  change Site at l
  apply ready_step
  intro V ctx b v s
  rw [←List.append_assoc] at v s
  obtain ⟨p,r,k⟩ := e _ (arena_per l _ _ ctx (List.prefix_append ..))
    (by simp only [List.length_append];omega) v s
  refine ⟨p,by rw [←List.append_assoc];exact r,fun m=>?_⟩
  obtain ⟨F,u,a,z⟩ := k m
  exact ⟨_,by rw [a];simp only [List.append_assoc],ok.rich (ok.close (q.many ok z ad hi (u+1)) eq y)⟩

theorem Allows.child (ok : Usable K) (q : Allows K l L i T) (u : Block arena l i j E)
    (ad : i+T.length=j) : Allows K l L i (T++E) :=
  q.extend ok ⟨u.1,fun _ _ a=>⟨(u.2 _ _ a).1,(u.2 _ _ a).2 _ attach_rules⟩⟩ ad

theorem levels.receive (y : levels n l L S) (m : i∈L) (eq : l.c+S.length=j)
    (u : Block arena l i j E) : Rich l (S++E) := by
  induction n generalizing L with
  | zero => rw [y.1] at m;contradiction
  | succ n ih =>
    cases L with
    | nil => exact False.elim y
    | cons c L =>
      obtain ⟨_,_,A,B,rfl,e,t,q⟩ := y
      rcases List.mem_cons.mp m with rfl|m
      · rw [List.append_assoc]
        exact ((q.child (levels_usable _) u (by rw [List.length_append] at eq;omega)).more e t).rich
      exact ih (q.more e t) m

#print axioms Allows.extend
#print axioms Allows.many
#print axioms attach_rules
#print axioms Allows.child
#print axioms levels.receive
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
