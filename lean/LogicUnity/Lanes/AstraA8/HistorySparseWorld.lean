import LogicUnity.Lanes.AstraA8.HistorySparseNames

/-! Iterated worlds with sparse-name tests. Composition and append
persistence are uniform in the number of saved cuts. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
variable {Γ : List ℕ} {w : World} {f : ℕ→ℕ} {i j a b : ℕ} {B D H K S : Pat}

def Moves (w : World) (Γ : List ℕ) (i : ℕ) (D : Pat) :=
  Clear Γ i D ∧ ∀ B, B<+:D → ∀ f, SparseMove Γ i B f → ∀ K, K.length+1=f i → w (Γ.map f) K →
    Six (K++B.map (mapRow f)) → A (K++B.map (mapRow f))

def push (w : World) (i : ℕ) (Γ : List ℕ) (K : Pat) :=
  w Γ K ∧ 3≤ i ∧ i≤K.length ∧ w Γ (K.take (i-1)) ∧ Moves w Γ i (K.drop (i-1))

def stage : ℕ → World
  | 0 => fun _ K=>2≤K.length ∧ A K
  | n+1 => fun Γ K=>push (stage n) (Γ.headD 0) Γ.tail K

def Real (Γ : List ℕ) := stage Γ.length Γ
abbrev Block := Moves Real
abbrev Stem (Γ : List ℕ) (i : ℕ) := Block (i::Γ)
abbrev Layer (Γ : List ℕ) (i j : ℕ) := Stem (i::Γ) j

theorem pushed : Real (i::Γ) K ↔ push Real i Γ K := by
  simp only [Real,List.length_cons,stage,List.headD_cons,List.tail_cons,push,Moves,List.length_map]

theorem Moves.get (y : Moves w Γ i D) (h : K.length+1=i) (u : w Γ K) (u₀ : 2≤K.length) (s : Six (K++D)) :
    A (K++D) := by
  have mid : mapRow id=id := by funext t;simp [mapRow]
  have m := y.2 D (List.prefix_refl _) id (SparseMove.identity (by
    have h₀ := u₀;omega)) K h
  simp only [List.map_id,mid] at m
  exact m u s

theorem Moves.pre (y : Moves w Γ i D) (m : B<+:D) : Moves w Γ i B :=
  ⟨y.1.pre m,fun _ p=>y.2 _ (p.trans m)⟩

theorem Moves.map (y : Moves w Γ i D) (a : SparseMove Γ i D f) :
    Moves w (Γ.map f) (f i) (D.map (mapRow f)) := by
  refine ⟨Clear.sparse_map y.1 a,?_⟩
  intro B sub g b K len u
  let T := D.take B.length
  have eq : B=T.map (mapRow f) := (List.prefix_iff_eq_take.mp sub).trans (List.map_take ..).symm
  have c : mapRow g ∘ mapRow f=mapRow (g ∘ f) := by funext t;simp [mapRow,List.map_map]
  rw [eq] at b
  rw [eq,List.map_map,c]
  rw [List.map_map] at u
  exact y.2 T (List.take_prefix ..) _ ((a.pre (List.take_prefix ..)).comp b) K len u

theorem Moves.map_ren {L : ℕ→Prop} {n : ℕ} (y : Moves w Γ i D)
    (a : Ren (i-1) n L f) (positive : 3 ≤ i) (saved : ∀ x∈Γ,L x) (rows : OnRows L D) :
    Moves w (Γ.map f) (f i) (D.map (mapRow f)) :=
  y.map (SparseMove.ofRen a positive saved rows)

theorem Real.base (u : Real Γ K) : 2≤K.length ∧ A K := by
  induction Γ with
  | nil => exact u
  | cons i Γ ih => exact ih (pushed.mp u).1

def Persistent (n : ℕ) :=
  ∀ (Γ : List ℕ), Γ.length=n → ∀ K E, Real Γ K → Block Γ (K.length+1) E →
    Six (K++E) → Real Γ (K++E)

theorem Block.join (per : Persistent Γ.length) (y : Block Γ i D) (nz : 0<D.length)
    (z : Stem Γ i j S) (eq : i+D.length=j) : Block Γ i (D++S) := by
  constructor
  · intro r m x mx
    rcases List.mem_append.mp m with m|m
    · exact y.1 _ m _ mx
    have h := z.1 _ m _ mx
    rcases h with h|h|h|h
    · exact .inl h
    · rcases List.mem_cons.mp h with rfl|m
      · exact .inr (.inr (.inl le_rfl))
      exact .inr (.inl m)
    · exact .inr (.inr (.inl (by omega)))
    exact .inr (.inr (.inl (h.1 i (by simp)).le))
  intro B sub f a K len u
  by_cases l : B.length≤D.length
  · exact y.2 B (List.prefix_of_prefix_length_le sub (List.prefix_append ..) l) f a K len u
  obtain ⟨T,rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append ..) sub (le_of_not_ge l)
  rw [List.prefix_append_right_inj] at sub
  rw [List.map_append,←List.append_assoc]
  intro s
  have first : SparseMove Γ i D f := a.pre (List.prefix_append ..)
  let X := D.map (mapRow f)
  have hx : X.length=D.length := List.length_map _
  have v := u.base.1
  have s₁ : Six (K++X) := six_closed.pre s (List.prefix_append ..)
    (List.prefix_of_prefix_length_le s.1.starts (List.prefix_append ..)
      (by change 2≤_;rw [List.length_append];omega))
  have kx := per _ (List.length_map f) K X u (by rw [len];exact y.map first) s₁
  have b : Real ((i::Γ).map f) (K++X) := by
    rw [List.map_cons,pushed]
    refine ⟨kx,by omega,by rw [List.length_append];omega,?_,?_⟩
    · rw [←len,Nat.add_sub_cancel,List.take_left];exact u
    rw [←len,Nat.add_sub_cancel,List.drop_left,len]
    exact y.map first
  exact z.2 T sub f (a.after (by omega)) (K++X)
    (by rw [List.length_append,←eq,a.tail];omega) b s

theorem persistent (n) : Persistent n := by
  induction n with
  | zero =>
    rintro (_|⟨i,Γ⟩) e K E u y s
    · exact ⟨by rw [List.length_append];have := u.base.1;omega,y.get rfl u u.1 s⟩
    simp at e
  | succ n ih =>
    rintro (_|⟨i,Γ⟩) e K E u y s
    · simp at e
    have len := Nat.succ.inj e
    obtain ⟨_,pos,b,old,x⟩ := pushed.mp u
    have z := Block.join (Γ:=Γ) (len.symm ▸ ih) x
      (by rw [List.length_drop];omega) y (by rw [List.length_drop];omega)
    rw [pushed,push,List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega)]
    refine ⟨?_,pos,by rw [List.length_append];omega,old,z⟩
    have eq : K.take (i-1)++(K.drop (i-1)++E)=K++E := by rw [←List.append_assoc,List.take_append_drop]
    rw [←eq] at s ⊢
    exact ih _ len _ _ old (by rw [List.length_take,show min (i-1) K.length+1=i by omega];exact z) s

theorem Real.extend (u : Real Γ K) (y : Block Γ (K.length+1) D) (s : Six (K++D)) :
    Real Γ (K++D) := persistent _ _ rfl _ _ u y s

theorem Layer.child (x : Layer Γ a b i D) (nz : 0<D.length)
    (y : Block (i::b::a::Γ) j S) (eq : i+D.length=j) :
    Layer Γ a b i (D++S) := Block.join (persistent _) x nz y eq

theorem Real.tail (u : Real (i::Γ) K) : Real Γ K := (pushed.mp u).1

theorem Real.cons (u : Real Γ K) (lo : 2≤K.length) (y : Block Γ (K.length+1) D)
    (nz : 0<D.length) (s : Six (K++D)) : Real ((K.length+1)::Γ) (K++D) := by
  rw [pushed,push,Nat.add_sub_cancel,List.take_left,List.drop_left]
  exact ⟨u.extend y s,by omega,by rw [List.length_append];omega,u,y⟩

#print axioms Moves.map
#print axioms Moves.map_ren
#print axioms Block.join
#print axioms persistent
#print axioms Real.extend
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
