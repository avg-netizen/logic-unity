import LogicUnity.Lanes.AstraA7.OrbitRootDonor

/-! The original read interpreter works at every rooted
depth. Trimming to an older aim does not discard its edge. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {l o : Site} {L : List ℕ} {S A B T V Z D E : Pat} {r t : R} {h b c d i j k m : ℕ} {f : ℕ→ℕ} {n : ℕ} {K : Env}

theorem rooted_receive (y : rooted n l L S) (m : i∈L) (eq : l.c+S.length=j)
    (u : Block arena l i j E) : AnchorRich l (S++E) := by
  induction n generalizing L with
  | zero => rw [y.1] at m;contradiction
  | succ n ih =>
    cases L with
    | nil => exact False.elim y
    | cons c L =>
      obtain ⟨_,_,A,B,rfl,e,t,q,_⟩ := y
      rcases List.mem_cons.mp m with rfl|m
      · rw [List.append_assoc]
        exact (rooted_usable _).rich ((rooted_usable _).close (q.child (rooted_usable _) u (by rw [List.length_append] at eq;omega)) e t)
      exact ih ((rooted_usable _).close q e t) m

theorem rooted_source (y : rooted n l L S) (m : i∈L) :
    l.c< i ∧ ∃ A,A <+: S ∧ l.c+A.length=i ∧ AnchorRich l A := by
  induction n generalizing L S with
  | zero => rw [y.1] at m;contradiction
  | succ n ih =>
    cases L with
    | nil => exact False.elim y
    | cons c L =>
      obtain ⟨h,_,A,B,rfl,e,t,q,_⟩ := y
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨h,A,List.prefix_append ..,e,(rooted_usable _).rich t⟩
      exact ih ((rooted_usable _).close q e t) m

def RootBound (n : ℕ) : Env
  | l,k::j::L,S => l.c<k ∧ (∀ a∈j::L,a<k) ∧ ∃ A D,S=A++D ∧ l.c+A.length=k ∧
      rooted n l (j::L) A ∧ Block arena l j k D
  | _,_,_ => False

theorem Allows.root_bind (q : Allows (RootBound n) l (k::j::L) i T)
    (d : Block arena l j k D) (ad : k+D.length=i) :
    Allows (rooted n) l (j::L) k (D++T) := by
  have := d.1
  refine ⟨by simp;omega,fun o f a t h low S e y=>?_⟩
  rw [tr_add,←List.append_assoc]
  have u : f k+D.length=f i := by rw [←t.add,ad]
  have hj := (rooted_source y (show f j∈(j::L).map f by simp)).1
  have jk := low _ (List.mem_cons_self ..)
  have r := d.map (show Map arena l o j k f from ⟨t,a,hj,jk⟩)
  exact q.2 _ _ a (t.after (by omega)) (by omega)
    (by intro x m;rcases List.mem_cons.mp m with rfl|m;omega;have := low _ m;omega)
    _ (by rw [List.length_append,tr_len];omega)
    ⟨h,by simpa using low,_,_,rfl,e,y,r⟩

theorem root_bound_usable (n) : Usable (push (RootBound n)) := by
  constructor
  · intro l L S y
    cases L with
    | nil => exact False.elim y
    | cons i L =>
      obtain ⟨_,_,_,_,rfl,e,t,q⟩ := y
      match L with
      | [] | [_] => exact False.elim t
      | k::j::L =>
        obtain ⟨_,_,A,D,rfl,d,k',z⟩ := t
        rw [List.append_assoc]
        exact (rooted_usable _).rich ((rooted_usable _).close (q.root_bind z (by rw [List.length_append] at e;omega)) d k')
  intro l L S i T q ad k
  cases L with
  | nil => exact False.elim k
  | cons c L =>
    obtain ⟨h,b,A,B,rfl,e,y,s⟩ := k
    exact ⟨h,b,A,B++T,List.append_assoc ..,e,y,q.join s (by rw [List.length_append] at ad;omega)⟩

theorem RootBound.extend (y : RootBound n l (k::j::L) S) (ad : l.c+S.length=i)
    (q : Allows (RootBound n) l (k::j::L) i T) : AnchorRich l (S++T) := by
  obtain ⟨_,_,A,D,rfl,d,k',z⟩ := y
  rw [List.append_assoc]
  exact (rooted_usable _).rich ((rooted_usable _).close (q.root_bind z (by rw [List.length_append] at ad;omega)) d k')

theorem RootBound.rich (y : RootBound n l (k::j::L) S) : AnchorRich l S := by
  obtain ⟨_,_,A,D,rfl,d,k',z⟩ := y
  exact rooted_receive k' (by simp) d z

theorem root_double_sound (r : Double l i j k m t) (y : RootBound n l (k::j::L) S)
    (ad : l.c+S.length=m) (mem : i∈j::L) : AnchorSound l (S++[t]) := by
  have q := y.rich
  obtain ⟨_,low,A,D,rfl,d,u,z⟩ := y
  obtain ⟨ci,B,pre,e,p⟩ := rooted_source u mem
  have jk := low j (by simp)
  have km : k+D.length=m := by rw [List.length_append] at ad;omega
  have kn : k<m := by have := z.1;omega
  have ij : i≤j := by rcases r with ⟨rfl,_⟩|⟨h,_⟩ <;> omega
  have a := q.get
  have hb := l.ord.1
  have bc := l.ord.2.1
  refine ⟨a.anchor.append _,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact a.safe x h
    obtain rfl := List.mem_singleton.mp h
    rcases r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [capRow,faceRow,suitable,gapHi] <;> omega
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact a.high x h
    obtain rfl := List.mem_singleton.mp h
    rcases r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [capRow,faceRow,suitable,gapHi];omega
  apply ready_internal q (by rcases r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact l.ord.2.2)
  intro V sz v s ca
  have a := r.call_of_high ci jk kn p.get.high sz e (P:=V++(A++D))
    ((List.prefix_append_right_inj _).mpr (pre.trans (List.prefix_append ..))) v s ca
  exact ⟨_,by rw [a];simp only [List.append_assoc],
    rooted_receive u (by simp) d (p.replay (by omega) jk z km)⟩

theorem root_cap (l : Site) (n i k m L) :
    Allows (RootBound n) l (k::i::L) m [capRow l i k m] := by
  refine ⟨by simp,fun o f a t _ _ S e y=>?_⟩
  rw [show tr f [capRow l i k m]=[capRow o (f i) (f k) (f m)] by
    simp [tr,capRow,mapRow,a.h,a.b,a.c,t.add]]
  exact root_double_sound (Or.inl ⟨rfl,rfl⟩) y e (by simp)

theorem root_face_action (l : Site) (n i j k m L) :
    Allows (RootBound n) l (k::j::i::L) m [faceRow l i j k m] := by
  refine ⟨by simp,fun o f a t _ _ S e y=>?_⟩
  rw [show tr f [faceRow l i j k m]=[faceRow o (f i) (f j) (f k) (f m)] by
    simp [tr,faceRow,mapRow,a.h,a.b,a.c,t.add]]
  have ij : f i<f j := by
    obtain ⟨_,_,_,_,_,_,v,_⟩ := y
    cases n with
    | zero => exact False.elim (by have := v.1;contradiction)
    | succ n => exact v.2.1 _ (by simp)
  exact root_double_sound (Or.inr ⟨ij,rfl⟩) y e (by simp)

theorem rooted_read_cap (l : Site) (n i k L) :
    Allows (rooted n) l (i::L) k [rowNode l i k,capRow l i k (k+1)] :=
  (root_cap l n i k (k+1) L).root_bind (site_node l i k) rfl

#print axioms rooted_read_cap
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
