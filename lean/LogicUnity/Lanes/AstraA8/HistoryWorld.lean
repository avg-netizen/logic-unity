import LogicUnity.Lanes.AstraA8.TwoDonors

/-! Persistent environments for clean Six. A saved interval has a fixed
left endpoint, and its right endpoint grows with the history. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

abbrev World := List ℕ → Pat → Prop
variable {w : World} {Γ Δ : List ℕ} {f g : ℕ→ℕ}

structure Move (i : ℕ) (f : ℕ→ℕ) : Prop where
  mono : StrictMono f
  fix : ∀ x, x≤2 → f x=x
  add : ∀ d, f (i+d)=f i+d

theorem Move.comp (a : Move i f) (b : Move (f i) g) : Move i (g ∘ f) :=
  ⟨b.mono.comp a.mono,fun x h=>by simp [a.fix x h,b.fix x h],
    fun d=>by simp only [Function.comp_apply,a.add,b.add]⟩

theorem Move.after (a : Move i f) (le : i≤j) : Move j f := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨a.mono,a.fix,fun n=>by rw [Nat.add_assoc,a.add,a.add,Nat.add_assoc]⟩

theorem Move.shift (hi : 3≤ i) (d) : Move i (sh i d) :=
  ⟨shift_mono _ _,fun _ _=>if_pos (by omega),fun _=>by unfold sh;split_ifs <;> omega⟩

theorem Move.total (a : Move i f) (lo : 3≤j) (ij : i≤j) :
    Ren (j-1) (f j-1) (fun _=>True) f := by
  have ge : j≤f j := a.mono.id_le j
  refine ⟨by omega,by omega,by intros;trivial,a.fix,by intros;trivial,?_,fun _ _ h=>a.mono h⟩
  intro x hx
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show j≤x by omega)
  rw [(a.after ij).add];omega

def Tight (Γ : List ℕ) (i : ℕ) (D : Pat) :=
  OnRows (fun x=>x≤2 ∨ x∈Γ ∨ i≤x) D

/-- An external name above all saves may be left free unless it is a source. -/
def Clear (Γ : List ℕ) (i : ℕ) (D : Pat) :=
  ∀ t∈D, ∀ x∈t.1, x≤2 ∨ x∈Γ ∨ i≤x ∨ ((∀ k∈Γ,k<x) ∧ x≠src t)

theorem Clear.pre (u : Clear Γ i D) (m : B<+:D) : Clear Γ i B :=
  fun _ h=>u _ (m.subset h)

theorem Clear.map (u : Clear Γ i D) (a : Move i f) :
    Clear (Γ.map f) (f i) (D.map (mapRow f)) := by
  intro r mr x mx
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp mr
  obtain ⟨z,l,rfl⟩ := List.mem_map.mp mx
  rcases u _ m _ l with h|h|h|⟨b,d⟩
  · exact .inl (by rwa [a.fix z h])
  · exact .inr (.inl (List.mem_map_of_mem h))
  · exact .inr (.inr (.inl (a.mono.monotone h)))
  refine .inr (.inr (.inr ⟨?_,?_⟩))
  · intro k mk
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mk
    exact a.mono (b _ my)
  rw [(a.total (le_max_right i 3) (le_max_left i 3)).src t trivial]
  exact a.mono.injective.ne d

def Moves (w : World) (Γ : List ℕ) (i : ℕ) (D : Pat) :=
  Clear Γ i D ∧ ∀ B, B<+:D → ∀ f, Move i f → ∀ K, K.length+1=f i → w (Γ.map f) K →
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

theorem Moves.get (y : Moves w Γ i D) (h : K.length+1=i) (u : w Γ K) (s : Six (K++D)) :
    A (K++D) := by
  have mid : mapRow id=id := by funext t;simp [mapRow]
  have m := y.2 D (List.prefix_refl _) id ⟨strictMono_id,by intros;rfl,by intros;rfl⟩ K h
  simp only [List.map_id,mid] at m
  exact m u s

theorem Moves.pre (y : Moves w Γ i D) (m : B<+:D) : Moves w Γ i B :=
  ⟨y.1.pre m,fun _ p=>y.2 _ (p.trans m)⟩

theorem Moves.map (y : Moves w Γ i D) (a : Move i f) :
    Moves w (Γ.map f) (f i) (D.map (mapRow f)) := by
  refine ⟨y.1.map a,?_⟩
  intro B sub g b K len u
  let T := D.take B.length
  have eq : B=T.map (mapRow f) := (List.prefix_iff_eq_take.mp sub).trans (List.map_take ..).symm
  have c : mapRow g ∘ mapRow f=mapRow (g ∘ f) := by funext t;simp [mapRow,List.map_map]
  rw [eq,List.map_map,c]
  rw [List.map_map] at u
  exact y.2 T (List.take_prefix ..) _ (a.comp b) K len u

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
  let X := D.map (mapRow f)
  have hx : X.length=D.length := List.length_map _
  have v := u.base.1
  have s₁ : Six (K++X) := six_closed.pre s (List.prefix_append ..)
    (List.prefix_of_prefix_length_le s.1.starts (List.prefix_append ..)
      (by change 2≤_;rw [List.length_append];omega))
  have kx := per _ (List.length_map f) K X u (by rw [len];exact y.map a) s₁
  have b : Real ((i::Γ).map f) (K++X) := by
    rw [List.map_cons,pushed]
    refine ⟨kx,by omega,by rw [List.length_append];omega,?_,?_⟩
    · rw [←len,Nat.add_sub_cancel,List.take_left];exact u
    rw [←len,Nat.add_sub_cancel,List.drop_left,len]
    exact y.map a
  exact z.2 T sub f (a.after (by omega)) (K++X)
    (by rw [List.length_append,←eq,a.add];omega) b s

theorem persistent (n) : Persistent n := by
  induction n with
  | zero =>
    rintro (_|⟨i,Γ⟩) e K E u y s
    · exact ⟨by rw [List.length_append];have := u.base.1;omega,y.get rfl u s⟩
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

#print axioms Move.comp
#print axioms Move.after
#print axioms Move.shift
#print axioms Move.total
#print axioms Clear.pre
#print axioms Clear.map
#print axioms pushed
#print axioms Moves.get
#print axioms Moves.pre
#print axioms Moves.map
#print axioms Real.base
#print axioms Block.join
#print axioms persistent
#print axioms Real.extend
#print axioms Layer.child
#print axioms Real.tail
#print axioms Real.cons
end LogicUnity.Lanes.AstraA8.Transform.History
