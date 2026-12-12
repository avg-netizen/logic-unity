import LogicUnity.Lanes.AstraA7.Tower
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}

namespace Tower
variable {D : Pat} {z : Config} {x y : State}

def baseOf (z : Config) (m : ℕ) := saved z.U z.h z.b [] m
def donor (z : Config) (m : ℕ) := (baseOf z m).drop (z.h-1)
def startAt (z : Config) (m k : ℕ) : State :=
  ⟨(baseOf z m).take (z.h-1),z.h,donor z m,give (donor z m) k⟩

theorem initial_ptr (t : OK z) (e : z.w=[.ptr 4]) (m k : ℕ) :
    fits (startAt z m k) ∧ tape (startAt z m k)=spill z m k := by
  have a := (at_ptr t e).2 m
  obtain ⟨v,s⟩ := (open_root a).post a.v a.s k
  have ad : (baseOf z m).length+1=last z.b [] m := a.atU
  have pos := t.pos
  have lt := t.lt
  have bound : z.h+3≤last z.b [] m := by
    have := count_eq m
    have : 2≤2^(m+1) := Nat.le_self_pow (by omega) _
    simp [last];omega
  have len : z.h+(donor z m).length=last z.b [] m := by
    rw [donor,List.length_drop];omega
  have hd : 3≤(donor z m).length := by omega
  have eq : tape (startAt z m k)=spill z m k := by
    simp only [tape,startAt,give_eq,len];simp only [donor,List.take_append_drop]
    rfl
  refine ⟨⟨pos,hd,?_,give_ok _ hd _,?_,?_⟩,eq⟩
  · change ((baseOf z m).take (z.h-1)).length+1=z.h
    rw [List.length_take];omega
  · change Valid (tape (startAt z m k))
    rw [eq];exact v
  change Stable (tape (startAt z m k))
  rw [eq];exact s

theorem initial (e : Second z) (m k : ℕ) :
    fits (startAt z m k) ∧ tape (startAt z m k)=spill z m k :=
  initial_ptr e.ok (by obtain ⟨_,_,_,_,u⟩ := e;exact u) m k

def Final (y : State) : Prop :=
  ∃ z m k,Second z ∧ Route y (startAt z m k) ∧ Exit y

def DonorTest := ∀ y,Final y → Ranked (y.U++y.D)

theorem exit_eq (e : Exit y) : tape y=y.U++y.D := by
  simp [tape,render,block,e.1,arg]

theorem donor_iff : SpillTest ↔ DonorTest := by
  constructor
  · rintro s y ⟨z,m,k,e,r,a⟩
    obtain ⟨f,h⟩ := initial e m k
    rw [←exit_eq a]
    exact (residual f).mp (h.symm ▸ s _ e m k) _ r a
  intro s z e m k
  obtain ⟨f,h⟩ := initial e m k
  rw [←h,residual f]
  intro y r a
  rw [exit_eq a]
  exact s y ⟨z,m,k,e,r,a⟩

theorem four_donor : FourTest ↔ DonorTest := spill_test.trans donor_iff

theorem k2_donor : Ranked (Stages.startTape 2) ↔ DonorTest := four_iff.trans four_donor

theorem donor_bo (s : DonorTest) : Ranked AstraA.Named.bo := spill_bo (donor_iff.mpr s)

theorem exists_exit (f : fits x) : ∃ y,Route y x ∧ Exit y := by
  induction accessible f with
  | intro x _ ih =>
    by_cases e : Exit x
    · exact ⟨_,.refl,e⟩
    have d : ∃ y,Down y x := by
      obtain ⟨U,b,D,w⟩ := x
      rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
      · have ep : ∃ A : Pat,3≤A.length ∧ D=A++childBody b A := by
          by_contra no;exact e ⟨rfl,no⟩
        obtain ⟨A,h,rfl⟩ := ep
        exact ⟨_,.peel 0 h⟩
      exact ⟨_,.step 0 (f.letters _ (List.mem_append_right _ (List.mem_singleton_self _)))⟩
    obtain ⟨y,r⟩ := d
    obtain ⟨z,u,a⟩ := ih _ r (f.step r)
    exact ⟨z,.tail u r,a⟩

theorem final_exists : ∃ y,Final y := by
  obtain ⟨_,_,_,e⟩ := inhabited_boundary
  obtain ⟨z,t,_⟩ := spill_reached e
  obtain ⟨y,r,f⟩ := exists_exit (initial t 0 0).1
  exact ⟨y,z,0,0,t,r,f⟩

/-- A parent followed by any number of complete child frames. -/
def layer (b : ℕ) (A : Pat) : ℕ → Pat
  | 0 => A
  | k+1 => let D := layer b A k; D++childBody b D

@[simp] theorem layer_len (b A k) : (layer b A k).length=A.length+3*k := by
  induction k with
  | zero => simp [layer]
  | succ k ih => simp [layer,childBody,body,ih];omega

theorem map_layer (hb : 3<b) (A : Pat) (k i : ℕ) :
    (layer b A k).map (mapRow (sh b i))=layer (b+i) (A.map (mapRow (sh b i))) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [layer,List.map_append,ih,childBody,layer_len,List.length_map]
    simp (disch:=omega) [body,pt,face,row,mapRow,sh,show 0<b by omega,show 1<b by omega,show 2<b by omega,hb]
    split_ifs <;> omega

theorem join_layer (e : Second z) (m) :
    donor z m = layer z.h (z.U.drop (z.h-1)) (count m) := by
  have ad := e.ok.atU
  have lt := e.ok.lt
  have pos := e.ok.pos
  have r (k) : z.U.drop (z.h-1) ++ copies z.b (chunk z.h z.b []) k =
      layer z.h (z.U.drop (z.h-1)) k := by
    induction k with
    | zero => simp [layer,RawTransientClosure.copies]
    | succ k ih =>
      rw [RawTransientClosure.copies,←List.append_assoc,ih,layer]
      rw [whole (H:=z.h) (h:=z.h) (b:=z.b)
        (f:=sh z.b ((chunk z.h z.b []).length*k)) (k:=(chunk z.h z.b []).length*k)
        (by simp [Legal]) (by intros;unfold sh;split <;> omega)
        (if_pos lt) (fun _ hx=>if_neg (not_lt.mpr hx)),clen]
      simp only [chunk,arg,List.append_nil,childBody,layer_len,List.length_drop,List.length_nil]
      rw [show z.h+(z.U.length-(z.h-1)+3*k)=z.b+(3+0)*k by omega]
  unfold donor baseOf saved
  rw [List.drop_append_of_le_length (by omega),r]

theorem no_layer (e : Exit y) {A : Pat} (hd : 3≤A.length) (k) :
    y.D ≠ layer y.b A (k+1) := by
  intro u
  exact e.2 ⟨layer y.b A k,by simp;omega,u⟩


/-- An exit cannot retain a whole additional layer above the original
width, except for one last child when the original width was below 3. -/
def Bound (n : ℕ) (x : State) :=
  x.D.length≤n ∨ ∃ A : Pat,∃ k,A.length=n ∧ x.D=layer x.b A (k+1)

theorem Bound.step (f : fits x) (e : Bound n x) (r : Down y x) : Bound n y := by
  rcases e with u|⟨A,k,u,a⟩
  · left
    rcases decrease f r with t|t <;> omega
  cases r with
  | @step U b D w l m t =>
    right
    change D=layer b A (k+1) at a
    have hb : 3<b := f.pos
    cases l with
    | root => exact ⟨A,k,u,a⟩
    | pair => exact ⟨A,k,u,a⟩
    | ptr p =>
      simp only [go]
      split
      · refine ⟨A.map (mapRow (sh b (offset D w m))),k,by simpa using u,?_⟩
        simp only [later,←map_layer hb]
        exact congrArg (List.map _) a
      exact ⟨A,k,u,a⟩
  | @peel U b D m hd =>
    change D++childBody b D=layer b A (k+1) at a
    have len := congrArg List.length a
    simp [childBody,body] at len
    rw [layer] at a
    have same : D=layer b A k := List.append_inj_left a (by rw [layer_len];omega)
    cases k with
    | zero =>
      left
      change D.length≤n
      rw [same,layer,u]
    | succ k => exact .inr ⟨A,k,u,same⟩

theorem width (f : fits x) (h : Bound n x) (r : Route y x) (e : Exit y) :
    y.D.length≤ if 3≤n then n else n+3 := by
  have keep : fits y ∧ Bound n y := by
    clear e
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨f,h⟩
    | head d _ ih => exact ⟨ih.1.step d,ih.2.step ih.1 d⟩
  rcases keep.2 with u|⟨A,k,u,a⟩
  · split <;> omega
  by_cases hd : 3≤n
  · exact (no_layer e (by omega : 3≤A.length) k a).elim
  cases k with
  | zero => rw [a,layer_len,u,if_neg hd]
  | succ k => exact (e.2 ⟨layer y.b A (k+1),by rw [layer_len];omega,a⟩).elim

theorem uniform_width (e : Second z) (m k : ℕ) (r : Route y (startAt z m k)) (a : Exit y) :
    let n := z.b-z.h
    y.D.length≤ if 3≤n then n else n+3 := by
  have t := e.ok
  have := t.atU
  have := t.lt
  have := t.pos
  apply width (initial e m k).1 _ r a
  have q : 2≤2^(m+1) := Nat.le_self_pow (by omega) _
  have q' := count_eq m
  obtain ⟨i,eq⟩ : ∃ i,count m=i+1 := ⟨count m-1,by omega⟩
  exact .inr ⟨z.U.drop (z.h-1),i,by rw [List.length_drop];omega,by
    change donor z m=layer z.h (z.U.drop (z.h-1)) _
    rw [join_layer e,eq]⟩

#print axioms initial_ptr
#print axioms initial
#print axioms exit_eq
#print axioms donor_iff
#print axioms four_donor
#print axioms k2_donor
#print axioms donor_bo
#print axioms exists_exit
#print axioms final_exists
#print axioms layer_len
#print axioms map_layer
#print axioms join_layer
#print axioms no_layer
#print axioms Bound.step
#print axioms width
#print axioms uniform_width
end Tower
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
