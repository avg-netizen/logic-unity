import LogicUnity.Lanes.AstraA9.TapeGrammar
namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawTransientClosure
variable {P Q H B : Pat} {r : R} {a : Key} {x y z i j k n m : ℕ}
  {S : ℕ → Prop} {f : ℕ → ℕ}

def Sim (P Q : Pat) (S : ℕ → Prop) (f : ℕ → ℕ) (n : ℕ) :=
  ∀ a : Key, Live P a → a.onNames S → a.bound ≤ n → Live Q (a.rename f)

def First (P : Pat) (r : R) :=
  ∀ z i, r = w4 z i (i+1) → P.length=i → LastRoot P z i → False

theorem Born.first (b : Book P) (g : Born P r (.aim j)) : First P r := by
  rintro z i rfl e t
  cases g with
  | start h => exact t.noPoints b h

theorem gate_mem (l : Line P r) : gate r ∈ r.1 := by
  cases l <;> simp [gate,w4,w5,w6,seven,face,fromEnd]

theorem gate_map (l : Line P r) (f : ℕ → ℕ) : gate (mapRow f r) = f (gate r) := by
  cases l <;> rfl

def need (r : R) := if r.1.length=7 then gate r+1 else gate r

theorem gate_le (r : R) : gate r ≤ need r := by unfold need; split <;> omega

theorem Sim.step (p : Book P) (q : Book Q) (l : Line P r)
    (s : ∀ x ∈ r.1, S x) (o : StrictMonoOn f {x | S x})
    (k0 : f (P.length+1)=Q.length+1) (k1 : f (P.length+1+1)=Q.length+1+1)
    (u : Sim P Q S f (need r))
    (pr : ∀ z i, r=w4 z i (i+1) → P.length=i → LastRoot P z i →
      Q.length=f i ∧ LastRoot Q (f z) (f i)) :
    Book (Q++[mapRow f r]) ∧ Sim (P++[r]) (Q++[mapRow f r]) S f (P.length+2) := by
  have g : ∀ a, Born P r a → Live (Q++[mapRow f r]) (a.rename f) := by
    intro a b
    cases l with
    | @entry x y k e t =>
      subst k
      have d : y ≤ P.length := t.le
      simp only [w4,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at s
      have t' : Live Q (.link (f x) (f y)) :=
        u _ t ⟨s.1,s.2.1⟩ (show y+1 ≤ P.length+1 by omega)
      have eq : mapRow f (w4 x y (P.length+1)) = w4 (f x) (f y) (Q.length+1) := by
        simp [w4,mapRow,k0,k1]
      rw [eq]
      have ne : P.length+1 ≠ 2 := by have := p.size; omega
      generalize h : P.length+1 = k at b ne k0
      cases b with
      | base => contradiction
      | entry => simp only [Key.rename,k0]
                 exact .fresh rfl (.entry t'.points)
      | start => change Live _ (.aim (f k)); rw [k0]; exact .fresh rfl (.start t'.points)
    | @root x y z k e t =>
      cases b; subst k
      simp only [Key.rename,w5,mapRow,List.map_cons,List.map_nil,k0,k1]
      exact .fresh rfl .root
    | @node x y z j k e t h v =>
      cases b <;> subst k <;> simp only [Key.rename,w6,mapRow,List.map_cons,List.map_nil,k0,k1]
      · exact .fresh rfl .node
      · exact .fresh rfl .edge
    | sealRow => cases b
    | @faceRow x y z a h d k e _ _ _ _ _ =>
      cases b <;> subst k <;> simp only [Key.rename,face,mapRow,List.map_cons,List.map_nil,k0,k1]
      · exact .fresh rfl .faceAim
      · exact .fresh rfl .faceLevel
    | @pair z i e t =>
      have ne : i+1 ≠ 2 := by have := p.size; omega
      generalize h : i+1 = k at b ne
      cases b with
      | base => contradiction
      | entry v | start v => exact (t.noPoints p v).elim
  constructor
  · apply Book.snoc q
    cases l with
    | @entry x y k e t =>
      subst k
      have d : y ≤ P.length := t.le
      simp [w4] at s
      simp only [mapRow,w4,List.map_cons,List.map_nil,k0,k1]
      exact .entry rfl (u _ t ⟨s.1,s.2.1⟩ (show y+1 ≤ P.length+1 by omega))
    | @root x y z k e t =>
      subst k
      have d : z ≤ P.length := t.le
      simp [w5] at s
      simp only [mapRow,w5,List.map_cons,List.map_nil,k0,k1]
      exact .root rfl (u _ t ⟨s.1,s.2.1,s.2.2.1⟩ (show z+1 ≤ P.length+1 by omega))
    | @node x y z j k e t h v =>
      subst k
      simp [w6] at s
      simp only [mapRow,w6,List.map_cons,List.map_nil,k0,k1]
      exact .node rfl (u _ t ⟨s.1,s.2.1,s.2.2.1⟩ h) (o s.2.2.1 s.2.2.2.1 h)
        (u _ v s.2.2.2.1 le_rfl)
    | @sealRow x y z i j k e t h v =>
      subst k
      have d := (v.edgeOrd p).2
      simp [seven] at s
      obtain ⟨sx,sy,sz,si,sj,_⟩ := s
      simp only [mapRow,seven,List.map_cons,List.map_nil,k0,k1]
      exact .sealRow rfl (u _ t ⟨sx,sy,sz⟩ (show z+1≤j+1 by omega))
        (o sz si h) (u _ v ⟨si,sj⟩ le_rfl)
    | @faceRow x y z a h d k e t lt v ah w =>
      subst k
      have bd : d≤P.length := w.le
      have hd := (w.edgeOrd p).2
      simp [face] at s
      obtain ⟨sx,sy,sz,sa,sh,sd,_⟩ := s
      simp only [mapRow,face,List.map_cons,List.map_nil,k0,k1]
      exact .faceRow rfl (u _ t ⟨sx,sy,sz⟩ (show z+1≤P.length+1 by omega))
        (o sz sa lt) (u _ v sa (show a≤P.length+1 by omega)) (o sa sh ah)
        (u _ w ⟨sh,sd⟩ (show d+1≤P.length+1 by omega))
    | @pair z i e t =>
      obtain ⟨d,v⟩ := pr z i rfl e t
      rw [e, d] at k0 k1
      simp only [mapRow,w4,List.map_cons,List.map_nil,k0,k1]
      exact .pair d v
  · intro a t v _
    rcases t.last with ⟨b,_⟩|⟨b,h⟩
    · exact g a b
    apply (u a b v (h.trans (gate_le _))).add
    rw [gate_map l]
    have w := s _ (gate_mem l)
    cases a with
    | link => exact o v.2 w h
    | level => exact o v.2.2 w h
    | aim => exact o.monotoneOn v w h

theorem replay (p : Book P) (q : Book Q) (b : Book (P++B))
    (s : Supports S B) (o : StrictMonoOn f {x | S x})
    (shift : ∀ n, f (P.length+1+n)=Q.length+1+n)
    (init : ∀ r D, B=r::D → Sim P Q S f (need r) ∧
      (∀ z i, r=w4 z i (i+1) → P.length=i → LastRoot P z i →
        Q.length=f i ∧ LastRoot Q (f z) (f i))) :
    Book (Q++B.map (mapRow f)) := by
  induction B generalizing P Q with
  | nil => simpa
  | cons r B ih =>
    rw [← List.singleton_append,← List.append_assoc] at b
    have pp := b.pre (List.prefix_append (P++[r]) B) (by have := p.size; simp; omega)
    have l := (pp.unsnoc p.size).2
    obtain ⟨u,pr⟩ := init r B rfl
    obtain ⟨qq,v⟩ := Sim.step p q l (s r (by simp)) o (shift 0) (shift 1) u pr
    rw [List.map_cons,← List.singleton_append,← List.append_assoc]
    refine ih pp qq b (fun t m => s t (by simp [m])) ?_ ?_
    · intro n
      simpa only [List.length_append,List.length_singleton, Nat.add_assoc, Nat.add_comm 1 n]
        using shift (1+n)
    rintro t D rfl
    constructor
    · intro a h ha _
      apply v a h ha
      have := (h.bounds pp).2.1
      simp at this; omega
    · rintro z i _ e ⟨U,x,y,d⟩
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp d
      simp at e
      subst i
      refine ⟨by simpa using (shift 0).symm, Q,f x,f y,?_⟩
      simp [mapRow,w5,shift 0,shift 1]

theorem Book.rootEnd (b : Book (P++[w5 x y z i])) :
    Book P ∧ P.length+1=i ∧ Live P (.level x y z) := by
  have h : 2 ≤ P.length := by
    have d := b.size
    simp at d
    by_contra! e
    have v := b.starts.eq_of_length (by simp [Raw.base]; omega)
    have t : w5 x y z i ∈ Raw.base := by rw [v]; simp
    simp [Raw.base,w5] at t
  obtain ⟨p,l⟩ := b.unsnoc h
  cases l with
  | root d t => exact ⟨p,d,t⟩

theorem Book.lineMem (p : Book P) (b : Book (P++B)) (t : r∈B) :
    ∃ H, Line H r := by
  obtain ⟨A,D,rfl⟩ := List.append_of_mem t
  rw [← List.singleton_append,← List.append_assoc,← List.append_assoc] at b
  have h := p.size
  exact ⟨_,(b.pre (List.prefix_append _ D) (by simp;omega) |>.unsnoc (by simp;omega)).2⟩

/-- The first row may itself close lower levels. Every replica keeps
enough names for that first row, even after the original aim is gone. -/
theorem copies_book (p : Book P) (b : Book (P++B)) (e : P.length+1=j)
    (start : ∀ r D, B=r::D → First P r ∧ need r=gate r ∧ High (gate r) B) (n : ℕ) :
    Book (P++copies j B n) := by
  suffices Book (P++copies j B n) ∧ ∀ r D, B=r::D → High (gate r) (copies j B n) from this.1
  induction n with
  | zero => simp [copies,p,High]
  | succ n ih =>
    rw [copies,← List.append_assoc]
    constructor
    · apply replay (S:=fun _ => True) p ih.1 b (by simp [Supports]) ((shift_mono _ _).strictMonoOn _)
      · intro m; simp only [sh,List.length_append,copies_len]; split <;> omega
      intro t D d
      refine ⟨?_,fun z i u v w => ((start _ _ d).1 z i u v w).elim⟩
      intro a l _ h
      have u := l.bounds p
      rw [Key.fixed u.2.2 (by intro k hk; unfold sh; rw [if_pos (by omega)])]
      rw [(start _ _ d).2.1] at h
      exact l.more ((ih.2 _ _ d).mono h)
    · intro t D d
      apply High.app.mpr
      refine ⟨ih.2 _ _ d,?_⟩
      intro v m
      obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
      obtain ⟨_,l⟩ := p.lineMem b h
      rw [gate_map l]
      have := (start _ _ d).2.2 r h
      unfold sh; split <;> omega

theorem limit_book (b : Book P) (l : Live P (.aim j)) (m : ℕ) :
    Book (P.take (j-1)++copies j (P.drop (j-1)) (2^(m+1))) := by
  obtain ⟨U,t,V,rfl,e,g,s,u,h⟩ := l.line b (l.aimLo b)
  change U.length+1=j at e
  rw [List.append_assoc, show j-1=U.length by omega,List.take_left,List.drop_left]
  rw [List.append_assoc] at b
  apply copies_book u b e
  intro r D d
  obtain ⟨rfl,rfl⟩ := List.cons.inj d
  refine ⟨g.first u,by cases g <;> rfl,High.app.mpr ⟨by simp [High],s.mono ?_⟩⟩
  change gate t ≤ j
  cases h with
  | node d _ _ v =>
    have := v.le; simp only [Key.endAt] at this
    change _ ≤ j
    simp [gate,w6,fromEnd]; omega
  | sealRow _ _ _ v =>
    have := v.le; simp only [Key.endAt] at this
    simp [gate,seven,fromEnd]; omega
  | _ => simp [gate,w4,w5,face,fromEnd] ; omega

end LogicUnity.Lanes.AstraA9.Tape
