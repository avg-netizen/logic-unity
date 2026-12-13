import LogicUnity.Lanes.AstraA7.OrbitReplay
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

/-- Stack of live aims, following A9 StackAction, now over moving sites. -/
abbrev Env := Site → List ℕ → Pat → Prop
variable {K : Env}

def Allows (K : Env) (l : Site) (L : List ℕ) (i : ℕ) (T : Pat) :=
  0<T.length ∧ ∀ o f,Across l o f → Tail i f → o.c<f i → (∀ a∈L,f a<f i) →
    ∀ S : Pat,o.c+S.length=f i → K o (L.map f) S → Sound o (S++tr f T)

def push (K : Env) : Env
  | l,i::L,S => l.c< i ∧ (∀ a∈L,a< i) ∧ ∃ A B,S=A++B ∧ l.c+A.length=i ∧
      K l L A ∧ Allows K l L i B
  | _,[],_ => False

def levels : ℕ → Env
  | 0 => fun l L S=>L=[] ∧ Rich l S
  | n+1 => push (levels n)

abbrev Layer := Allows (levels 0)

theorem Allows.map (q : Allows K l L i T) (a : Across l o f) (t : Tail i f) :
    Allows K o (L.map f) (f i) (tr f T) := by
  refine ⟨by simpa using q.1,fun m g r u h low=>?_⟩
  rw [tr_comp,List.map_map]
  exact q.2 _ _ (a.comp r) (t.comp u) h fun _ e=>low _ (List.mem_map_of_mem e)

theorem Allows.apply (q : Allows K l L i T) (ci : l.c< i) (low : ∀ a∈L,a< i)
    (ad : l.c+S.length=i) (k : K l L S) : Sound l (S++T) := by
  simpa using q.2 l id (.fixed _ fun _ _=>rfl) ⟨le_rfl,by simp⟩ ci low S ad (by simpa using k)

theorem Allows.join (q : Allows (push K) l (i::L) j E)
    (s : Allows K l L i T) (ad : i+T.length=j) : Allows K l L i (T++E) := by
  have := s.1
  refine ⟨by simp;omega,fun o f a t h low S e k=>?_⟩
  rw [tr_add,←List.append_assoc]
  have u : f i+T.length=f j := by rw [←t.add,ad]
  exact q.2 _ _ a (t.after (by omega)) (by omega)
    (by intro x m;rcases List.mem_cons.mp m with rfl|m;omega;have := low _ m;omega)
    _ (by rw [List.length_append,tr_len];omega)
    ⟨h,by simpa using low,_,_,rfl,e,k,s.map a t⟩

theorem Allows.more (q : Allows (levels n) l L i T) (ad : l.c+S.length=i) (k : levels n l L S) :
    levels n l L (S++T) := by
  cases n with
  | zero =>
    obtain ⟨rfl,r⟩ := k
    refine ⟨rfl,fun o f a t=>?_⟩
    rw [tr_add]
    have u : o.c+S.length=f i := by rw [←a.c,←t.add,ad]
    exact q.2 _ _ a (t.after (by omega)) (by have := r.pos;omega)
      (by simp) _ (by rw [tr_len,u]) ⟨rfl,r.map a t⟩
  | succ n =>
    cases L with
    | nil => exact False.elim k
    | cons c L =>
      obtain ⟨h,b,A,B,rfl,e,y,s⟩ := k
      exact ⟨h,b,A,B++T,List.append_assoc ..,e,y,q.join s (by rw [List.length_append] at ad;omega)⟩

theorem levels.rich (k : levels n l L S) : Rich l S := by
  induction n generalizing L S with
  | zero => exact k.2
  | succ n ih =>
    cases L with
    | nil => exact False.elim k
    | cons i L =>
      obtain ⟨_,_,_,_,rfl,e,y,s⟩ := k
      exact ih (s.more e y)

theorem Allows.slide (q : Allows K l L i T) (ci : l.c< i) (low : ∀ a∈L,a< i) (d) :
    Allows K l L (i+d) (tr (sh i d) T) := by
  have a := q.map (Across.fixed l (f:=sh i d) fun _ h=>if_pos (h.trans_lt ci)) (Tail.shift i d)
  have e : L.map (sh i d)=L :=
    (List.map_congr_left (g:=id) fun x m=>if_pos (low x m)).trans (List.map_id L)
  rwa [e,show sh i d i=i+d from if_neg (by omega)] at a

structure Usable (K : Env) : Prop where
  rich : ∀ {l L S},K l L S → Rich l S
  close : ∀ {l L S i T},Allows K l L i T → l.c+S.length=i → K l L S → K l L (S++T)

theorem levels_usable (n) : Usable (levels n) :=
  ⟨fun k=>levels.rich k,fun q e k=>q.more e k⟩

theorem Usable.push (u : Usable K) : Usable (Orbit.push K) := by
  constructor
  · intro l L S y
    cases L with
    | nil => exact False.elim y
    | cons c L =>
      obtain ⟨_,_,_,_,rfl,e,t,q⟩ := y
      exact u.rich (u.close q e t)
  intro l L S i T q ad k
  cases L with
  | nil => exact False.elim k
  | cons c L =>
    obtain ⟨h,b,A,B,rfl,e,y,s⟩ := k
    exact ⟨h,b,A,B++T,List.append_assoc ..,e,y,q.join s (by rw [List.length_append] at ad;omega)⟩

theorem Allows.repeat (u : Usable K) (q : Allows K l L i T) (ci : l.c< i) (low : ∀ a∈L,a< i)
    (ad : l.c+S.length=i) (k : K l L S) (m) : K l L (S++copies i T m) := by
  induction m with
  | zero => simpa [RawTransientClosure.copies] using k
  | succ m ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact u.close (q.slide ci low _) (by rw [List.length_append,copies_len];omega) ih

#print axioms Allows.map
#print axioms Allows.apply
#print axioms Allows.join
#print axioms Allows.more
#print axioms levels.rich
#print axioms Allows.slide
#print axioms Allows.repeat
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
