import LogicUnity.Lanes.AstraA9.Grammar

/-! Replay a segment with an increasing partial renaming. At the first
row we only need the live names at or below its gate. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw
variable {P Q H B : Pat} {r : R} {a : Key} {x y z i j k n m : ℕ}
  {S : ℕ → Prop} {f : ℕ → ℕ}

def Supports (S : ℕ → Prop) (B : Pat) := ∀ r ∈ B, ∀ x ∈ r.1, S x
def Sim (P Q : Pat) (S : ℕ → Prop) (f : ℕ → ℕ) (n : ℕ) :=
  ∀ a : Key, Live P a → a.onNames S → a.bound ≤ n → Live Q (a.rename f)

def First (P : Pat) (r : R) :=
  ∀ z i, r = w4 z i (i+1) → P.length=i → LastRoot P z i → False

theorem Born.first (b : Book P) (g : Born P r (.aim j)) : First P r := by
  rintro z i rfl e t
  cases g with
  | start h => exact t.noPoints b h

theorem gate_mem (l : Line P r) : gate r ∈ r.1 := by
  cases l <;> simp [gate,w4,w5,w6,fromEnd]

theorem gate_map (l : Line P r) (f : ℕ → ℕ) : gate (mapRow f r) = f (gate r) := by
  cases l <;> rfl

theorem Sim.step (p : Book P) (q : Book Q) (l : Line P r)
    (s : ∀ x ∈ r.1, S x) (o : StrictMonoOn f {x | S x})
    (k0 : f (P.length+1)=Q.length+1) (k1 : f (P.length+1+1)=Q.length+1+1)
    (u : Sim P Q S f (gate r))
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
    | @pair z i e t =>
      obtain ⟨d,v⟩ := pr z i rfl e t
      rw [e, d] at k0 k1
      simp only [mapRow,w4,List.map_cons,List.map_nil,k0,k1]
      exact .pair d v
  · intro a t v _
    rcases t.last with ⟨b,_⟩|⟨b,h⟩
    · exact g a b
    apply (u a b v h).add
    rw [gate_map l]
    have w := s _ (gate_mem l)
    cases a with
    | link => exact o v.2 w h
    | level => exact o v.2.2 w h
    | aim => exact o.monotoneOn v w h

theorem replay (p : Book P) (q : Book Q) (b : Book (P++B))
    (s : Supports S B) (o : StrictMonoOn f {x | S x})
    (shift : ∀ n, f (P.length+1+n)=Q.length+1+n)
    (init : ∀ r D, B=r::D → Sim P Q S f (gate r) ∧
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

end LogicUnity.Lanes.AstraA9
