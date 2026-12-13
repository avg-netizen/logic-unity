import LogicUnity.Lanes.AstraA9.Closed

namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawRelativeClosure
open LogicUnity.Lanes.AstraA7 (Floor.F)
variable {P Q H B : Pat} {r : R} {x y z i j k : ℕ}

/-- The level entry records the two earlier names. The second name
points to a node that uses the first as its target. -/
def Triple (P : Pat) (x y z : ℕ) :=
  (x=0 ∧ y=1 ∧ z=2) ∨
  (3≤x ∧ x<y ∧ y<z ∧ Points P x y ∧ w4 x y z ∈ P)

def Shape (P : Pat) (k : ℕ) (r : R) :=
  (∃ x y, r=w4 x y k) ∨
  ∃ x y z, Triple P x y z ∧
    (r=w5 x y z k ∨ (∃ j, r=w6 x y z j k) ∨ ∃ i, k=i+2 ∧ r=w7 x y z i ∧ k=P.length)

theorem Live.triple (p : Book P) (l : Live P (.level x y z)) (h : P <+: Q) :
    Triple Q x y z := by
  rcases l.levelInfo p with u|⟨U,V,rfl,d,g,w,t⟩
  · exact .inl u
  have ⟨lo,xy⟩ := t.edgeOrd w
  obtain ⟨a,b,c,v⟩ := t.points
  exact .inr ⟨lo,xy,(l.ord p).2,⟨a,b,c,h.sublist.subset (by simp [v])⟩,
    h.sublist.subset (l.entryRow p)⟩

theorem Triple.read (g : G P) (t : Triple P x y z) :
    (x=0 ∧ y=1 ∧ z=2) ∨ (3≤x ∧ x<y ∧ y<z ∧
      (∃ a b c, P[y-1]?=some (w6 a b c x y)) ∧ P[z-1]?=some (w4 x y z)) := by
  have read : ∀ r ∈ P, P[fromEnd r.1 2 - 1]? = some r := by
    intro r m
    obtain ⟨n,h,rfl⟩ := List.getElem_of_mem m
    rw [(g.valid.rows n h).own,Nat.add_sub_cancel,List.getElem?_eq_getElem h]
  rcases t with base|⟨lo,xy,yz,⟨a,b,c,m⟩,v⟩
  · exact .inl base
  · exact .inr ⟨lo,xy,yz,⟨a,b,c,read _ m⟩,read _ v⟩

theorem Book.shape (b : Book P) (h : P <+: Q) (m : r ∈ P)
    (d : 3 ≤ fromEnd r.1 2) : Shape Q (fromEnd r.1 2) r := by
  induction b with
  | base =>
    simp [Raw.base] at m
    rcases m with rfl|rfl <;> simp [fromEnd] at d
  | @snoc U t p l ih =>
    have u := (List.prefix_append U [t]).trans h
    rcases List.mem_append.mp m with m|m
    · exact ih u m
    obtain rfl := List.mem_singleton.mp m
    cases l with
    | entry | pair => exact .inl ⟨_,_,rfl⟩
    | root _ v => exact .inr ⟨_,_,_,v.triple p u,.inl rfl⟩
    | node _ v _ _ => exact .inr ⟨_,_,_,v.triple p u,.inr (.inl ⟨_,rfl⟩)⟩

theorem G.shape (g : G P) (m : r ∈ P) (d : 3 ≤ fromEnd r.1 2) :
    Shape P (fromEnd r.1 2) r := by
  cases g with
  | plain b => exact b.shape (List.prefix_refl _) m d
  | @cap U x y z i p e l =>
    rcases List.mem_append.mp m with m|m
    · exact (frame_book p l e).shape (List.prefix_append ..) m d
    obtain rfl := List.mem_singleton.mp m
    refine .inr ⟨x,y,z,l.triple p (((List.prefix_append ..).trans
      (List.prefix_append ..)).trans (List.prefix_append ..)),.inr (.inr ⟨i,rfl,rfl,?_⟩)⟩
    change i+2=_
    simp only [List.length_append,List.length_singleton]; omega

theorem floor_shape (h : Under Floor.F P) (lo : 3≤k) (hi : k≤P.length) :
    Shape P k P[k-1] := by
  have g := under_floor P h
  have e : fromEnd P[k-1].1 2=k := by
    rw [(g.valid.rows (k-1) (by omega)).own]; omega
  simpa only [e] using g.shape (r:=P[k-1]) (List.getElem_mem ..)
    (by rw [e]; exact lo)

theorem width_bound (h : Under Floor.F P) (r : R) (m : r ∈ P) :
    r.1.length ≤ 7 := by
  have g := under_floor P h
  by_cases d : 3 ≤ fromEnd r.1 2
  · have s := g.shape m d
    generalize fromEnd r.1 2=k at s
    rcases s with ⟨x,y,rfl⟩|⟨x,y,z,_,rfl|⟨j,rfl⟩|⟨i,_,rfl,_⟩⟩ <;>
      simp [w4,w5,w6,w7]
  obtain ⟨U,t⟩ := g.valid.starts
  obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem m
  rw [(g.valid.rows n hn).own] at d
  subst P
  have u : n=0 ∨ n=1 := by omega
  rcases u with rfl|rfl <;> simp [base]

end LogicUnity.Lanes.AstraA9
