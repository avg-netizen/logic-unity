import LogicUnity.Lanes.AstraA8.HistorySparseFinish

/-! Saved-world persistence depends on prefix closure of the syntax, not
on clean width six. This instance includes the full completed calculus. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
open LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {w : World} {f : ℕ→ℕ} {i j a b : ℕ} {B D H K S : Pat}
variable {Accept : Pat→Prop}

structure PrefixClass (Accept : Pat→Prop) : Prop where
  valid : ∀ {P}, Accept P → Valid P
  pre : ∀ {P Q}, Accept P → Q<+:P → base<+:Q → Accept Q

def Moves (Accept : Pat→Prop) (w : World) (Γ : List ℕ) (i : ℕ) (D : Pat) :=
  Clear Γ i D ∧ ∀ B, B<+:D → ∀ f, SparseMove Γ i B f → ∀ K, K.length+1=f i → w (Γ.map f) K →
    Accept (K++B.map (mapRow f)) → A (K++B.map (mapRow f))

def push (Accept : Pat→Prop) (w : World) (i : ℕ) (Γ : List ℕ) (K : Pat) :=
  w Γ K ∧ 3≤ i ∧ i≤K.length ∧ w Γ (K.take (i-1)) ∧ Moves Accept w Γ i (K.drop (i-1))

def stage (Accept : Pat→Prop) : ℕ → World
  | 0 => fun _ K=>2≤K.length ∧ A K
  | n+1 => fun Γ K=>push Accept (stage Accept n) (Γ.headD 0) Γ.tail K

def Real (Accept : Pat→Prop) (Γ : List ℕ) := stage Accept Γ.length Γ
abbrev Block (Accept : Pat→Prop) := Moves Accept (Real Accept)
abbrev Stem (Accept : Pat→Prop) (Γ : List ℕ) (i : ℕ) := Block Accept (i::Γ)
abbrev Layer (Accept : Pat→Prop) (Γ : List ℕ) (i j : ℕ) := Stem Accept (i::Γ) j

theorem pushed : Real Accept (i::Γ) K ↔ push Accept (Real Accept) i Γ K := by
  simp only [Real,List.length_cons,stage,List.headD_cons,List.tail_cons,push,Moves,List.length_map]

theorem Moves.get (y : Moves Accept w Γ i D) (h : K.length+1=i) (u : w Γ K) (u₀ : 2≤K.length) (s : Accept (K++D)) :
    A (K++D) := by
  have mid : mapRow id=id := by funext t;simp [mapRow]
  have m := y.2 D (List.prefix_refl _) id (SparseMove.identity (by
    have h₀ := u₀;omega)) K h
  simp only [List.map_id,mid] at m
  exact m u s

theorem Moves.pre (y : Moves Accept w Γ i D) (m : B<+:D) : Moves Accept w Γ i B :=
  ⟨y.1.pre m,fun _ p=>y.2 _ (p.trans m)⟩

theorem Moves.map (y : Moves Accept w Γ i D) (a : SparseMove Γ i D f) :
    Moves Accept w (Γ.map f) (f i) (D.map (mapRow f)) := by
  refine ⟨Clear.sparse_map y.1 a,?_⟩
  intro B sub g b K len u
  let T := D.take B.length
  have eq : B=T.map (mapRow f) := (List.prefix_iff_eq_take.mp sub).trans (List.map_take ..).symm
  have c : mapRow g ∘ mapRow f=mapRow (g ∘ f) := by funext t;simp [mapRow,List.map_map]
  rw [eq] at b
  rw [eq,List.map_map,c]
  rw [List.map_map] at u
  exact y.2 T (List.take_prefix ..) _ ((a.pre (List.take_prefix ..)).comp b) K len u

theorem Moves.map_ren {L : ℕ→Prop} {n : ℕ} (y : Moves Accept w Γ i D)
    (a : Ren (i-1) n L f) (positive : 3 ≤ i) (saved : ∀ x∈Γ,L x) (rows : OnRows L D) :
    Moves Accept w (Γ.map f) (f i) (D.map (mapRow f)) :=
  y.map (SparseMove.ofRen a positive saved rows)

theorem Real.base (u : Real Accept Γ K) : 2≤K.length ∧ A K := by
  induction Γ with
  | nil => exact u
  | cons i Γ ih => exact ih (pushed.mp u).1

def Persistent (Accept : Pat→Prop) (n : ℕ) :=
  ∀ (Γ : List ℕ), Γ.length=n → ∀ K E, Real Accept Γ K → Block Accept Γ (K.length+1) E →
    Accept (K++E) → Real Accept Γ (K++E)

theorem Block.join (policy : PrefixClass Accept) (per : Persistent Accept Γ.length) (y : Block Accept Γ i D) (nz : 0<D.length)
    (z : Stem Accept Γ i j S) (eq : i+D.length=j) : Block Accept Γ i (D++S) := by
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
  have s₁ : Accept (K++X) := policy.pre s (List.prefix_append ..)
    (List.prefix_of_prefix_length_le (policy.valid s).starts (List.prefix_append ..)
      (by change 2≤_;rw [List.length_append];omega))
  have kx := per _ (List.length_map f) K X u (by rw [len];exact y.map first) s₁
  have b : Real Accept ((i::Γ).map f) (K++X) := by
    rw [List.map_cons,pushed]
    refine ⟨kx,by omega,by rw [List.length_append];omega,?_,?_⟩
    · rw [←len,Nat.add_sub_cancel,List.take_left];exact u
    rw [←len,Nat.add_sub_cancel,List.drop_left,len]
    exact y.map first
  exact z.2 T sub f (a.after (by omega)) (K++X)
    (by rw [List.length_append,←eq,a.tail];omega) b s

theorem persistent (policy : PrefixClass Accept) (n) : Persistent Accept n := by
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
    have z := Block.join (Γ:=Γ) policy (len.symm ▸ ih) x
      (by rw [List.length_drop];omega) y (by rw [List.length_drop];omega)
    rw [pushed,push,List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega)]
    refine ⟨?_,pos,by rw [List.length_append];omega,old,z⟩
    have eq : K.take (i-1)++(K.drop (i-1)++E)=K++E := by rw [←List.append_assoc,List.take_append_drop]
    rw [←eq] at s ⊢
    exact ih _ len _ _ old (by rw [List.length_take,show min (i-1) K.length+1=i by omega];exact z) s

theorem Real.extend (policy : PrefixClass Accept) (u : Real Accept Γ K) (y : Block Accept Γ (K.length+1) D) (s : Accept (K++D)) :
    Real Accept Γ (K++D) := persistent policy _ _ rfl _ _ u y s

theorem Layer.child (policy : PrefixClass Accept) (x : Layer Accept Γ a b i D) (nz : 0<D.length)
    (y : Block Accept (i::b::a::Γ) j S) (eq : i+D.length=j) :
    Layer Accept Γ a b i (D++S) := Block.join policy (persistent policy _) x nz y eq

theorem Real.tail (u : Real Accept (i::Γ) K) : Real Accept Γ K := (pushed.mp u).1

theorem Real.cons (policy : PrefixClass Accept) (u : Real Accept Γ K) (lo : 2≤K.length) (y : Block Accept Γ (K.length+1) D)
    (nz : 0<D.length) (s : Accept (K++D)) : Real Accept ((K.length+1)::Γ) (K++D) := by
  rw [pushed,push,Nat.add_sub_cancel,List.take_left,List.drop_left]
  exact ⟨u.extend policy y s,by omega,by rw [List.length_append];omega,u,y⟩


def Complete (P : Pat) := Valid P ∧ Stable P

theorem complete_policy : PrefixClass Complete :=
  ⟨fun h=>h.1,fun h pre b=>⟨h.1.prefix b pre,RawStableFrontier.stable_prefix h.1 h.2 pre⟩⟩

/-- A completion-aware M transfer in the unrestricted-width stable
class. All newly completed gaps are internal to the written suffix;
the accessible block certificate is supplied for the native finish. -/
theorem Real.completed_M {L : ℕ→Prop} {q : R}
    (F : Ren H.length K.length L f) (v : Valid (H++B)) (vK : Valid (K++[q]))
    (left : Stable H) (right : Stable K) (saved : ∀ x∈Γ,L x) (rows : OnRows L B)
    (all : ∀ r∈B, suitable r.1=true → H.length≤gapLo r)
    (copied_eq : copied (K++[q])=some (K++B.map (mapRow f)))
    (real : Real Complete (Γ.map f) K)
    (cert : Block Complete Γ (H.length+1) ((finish (H++B)).drop H.length)) :
    let Q := K++((finish (H++B)).drop H.length).map (mapRow f)
    M (K++[q])=some Q ∧ Complete Q ∧ Real Complete (Γ.map f) Q := by
  intro Q
  obtain ⟨run,w,stable⟩ := finish_copy vK copied_eq
  have e : finish (K++B.map (mapRow f))=Q :=
    finish_of_internal_gaps F v (copied_valid vK copied_eq) left right rows all
  rw [e] at run w stable
  have h := cert.map_ren (by simpa using F) (by have := F.baseLen;omega) saved
    (internal_finish_support F v left rows all)
  have pos : f (H.length+1)=K.length+1 := by rw [F.shift _ (by omega)];have := F.le;omega
  rw [pos] at h
  exact ⟨run,⟨w,stable⟩,real.extend complete_policy h ⟨w,stable⟩⟩

theorem ranked_completed_M {L : ℕ→Prop} {q : R}
    (F : Ren H.length K.length L f) (v : Valid (H++B)) (vK : Valid (K++[q]))
    (left : Stable H) (right : Stable K) (saved : ∀ x∈Γ,L x) (rows : OnRows L B)
    (all : ∀ r∈B, suitable r.1=true → H.length≤gapLo r)
    (copied_eq : copied (K++[q])=some (K++B.map (mapRow f)))
    (cs : Raw.case (K++[q])=.M) (real : Real Complete (Γ.map f) K)
    (cert : Block Complete Γ (H.length+1) ((finish (H++B)).drop H.length)) :
    Ranked (K++[q]) := by
  obtain ⟨run,_,paid⟩ := real.completed_M F v vK left right saved rows all copied_eq cert
  apply (ranked_iff_acc vK).mpr
  refine Acc.intro _ ?_
  rintro Y ⟨i,eq⟩
  rw [step_M cs run eq]
  exact paid.base.2

#print axioms persistent
#print axioms Real.cons
#print axioms complete_policy
#print axioms Real.completed_M
#print axioms ranked_completed_M
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
