import LogicUnity.Lanes.AstraA7.TreeDepth
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
variable {h b i j k p q n m d : ℕ} {w v : Word} {l : L} {U Z D E : Pat}
open Tree
variable {t u x y : Tree}

variable {V W P Q : Pat}

/-- Carry existence and the converse rank implication along the same path. -/
def Pick (P Q : Pat) := Calls Q P ∧ (Ranked Q → Ranked P)

theorem Pick.trans (a : Pick P Q) (c : Pick Q W) : Pick P W :=
  ⟨c.1.trans a.1,a.2 ∘ c.2⟩

theorem choose_one {α : Type} {s : α → Prop} {out : α → Pat} (ex : ∃ i,s i)
    (r : (∀ i,s i → Ranked (out i)) → Ranked P) :
    ∃ i,s i ∧ (Ranked (out i) → Ranked P) := by
  by_cases a : Ranked P
  · exact ⟨_,ex.choose_spec,fun _=>a⟩
  by_contra no
  apply a;apply r
  intro j t
  by_contra n
  exact no ⟨j,t,fun y=>(n y).elim⟩

theorem select {F : ℕ → Pat} (f : Branch P F) : ∃ m,Pick P (F m) := by
  obtain ⟨m,_,z⟩ := choose_one (out:=F) (s:=fun _=>True) ⟨0,trivial⟩
    (fun g=>f.iff_rank.mpr fun m=>g m trivial)
  exact ⟨_,(f.call m).to_reflTransGen,z⟩

theorem pick_root (a : Has t h b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++D)) (s : Stable (U++D)) :
    ∃ V,AtRoot U h (U++D) V ∧ (Ranked (showAt V h (V.length+1) []) → Ranked (U++D)) := by
  have z := finish a hh hb ad v s
  exact choose_one (out:=fun V=>showAt V h (V.length+1) []) z.1 z.2.mpr

/-- The first external L is reached with unchanged D. -/
theorem read_until (f : Tower.Ready U b D (.ptr 4::w)) :
    ∃ v, Tower.Ready U b D (v++[.ptr 4]) ∧
      Pick (render U b D (.ptr 4::w)) (render U b D (v++[.ptr 4])) := by
  suffices ∀ x : Tower.State,Acc Tower.Down x → fits x → ∀ w,x.w=.ptr 4::w →
      ∃ v,Tower.Ready x.U x.b x.D (v++[.ptr 4]) ∧
        Pick (tape x) (render x.U x.b x.D (v++[.ptr 4])) from
    this ⟨U,b,D,.ptr 4::w⟩ (Tower.accessible f) f w rfl
  intro x ax
  induction ax with
  | intro x _ ih =>
    rintro g w e
    obtain ⟨A,c,B,u⟩ := x
    change u=_ at e
    subst u
    rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
    · exact ⟨[],g,.refl,id⟩
    let W := L.ptr 4::w
    change Tower.Ready A c B (W++[l]) at g
    by_cases h : l=.ptr 4
    · subst l;exact ⟨W,g,.refl,id⟩
    obtain ⟨m,r⟩ := select (Tower.step g)
    let z := go A c B W l m
    have d : Tower.Down z ⟨A,c,B,W++[l]⟩ :=
      .step m (g.letters _ (List.mem_append_right _ (List.mem_singleton_self _)))
    have u : z.U=A ∧ z.b=c ∧ z.D=B ∧ W <+: z.w := by
      unfold z
      cases l with
      | root => simp [go]
      | ptr p =>
        simp only [go,if_neg (show p≠4 by rintro rfl;contradiction)]
        exact ⟨trivial,trivial,trivial,(Tower.keep B.length W 0 p m).1⟩
      | pair q p => exact ⟨rfl,rfl,rfl,(Tower.keep B.length W q p m).2⟩
    obtain ⟨a,b,d',T,t⟩ := u
    obtain ⟨v,p,q⟩ := ih _ d (fits.step (x:=⟨A,c,B,W++[l]⟩) g d) (w++T) t.symm
    rw [a,b,d'] at p q
    exact ⟨v,p,r.trans q⟩

theorem Forest.extend (a : Has t h b D) (ad : U.length+1=b) (f : Forest b (U++D) V) :
    ∃ E, V=U++E ∧ D<+:E ∧ ∃ u,Has u h b E := by
  induction f with
  | nil => exact ⟨_,rfl,by simp,_,a⟩
  | @snoc V F u _ c ih =>
    obtain ⟨E,rfl,p,y,g⟩ := ih
    rw [List.length_append,show U.length+E.length+1=b+E.length by omega] at c
    exact ⟨E++F,List.append_assoc ..,p.trans (List.prefix_append ..),_,.child g c⟩

def Tall (h : ℕ) (n : ℕ) (D : Pat) :=
  ∃ T : List ℕ,T <+: heads D ∧ T.length=n ∧ T.Pairwise (· < ·) ∧ ∀ i∈T,h≤ i

theorem Tall.extend (a : Tall h n D) (p : D<+:E) : Tall h n E := by
  obtain ⟨T,q,l,u,g⟩ := a
  obtain ⟨F,rfl⟩ := p
  exact ⟨T,q.trans (by rw [heads_append];simp),l,u,g⟩

theorem Tall.more (a : Tall b n E) (hb : h<b) (s : Legal w) :
    Tall h (n+1) (chunk h b w++E) := by
  obtain ⟨T,q,l,u,g⟩ := a
  refine ⟨h::T,?_,by simp [l],List.pairwise_cons.mpr ⟨fun i t=>hb.trans_le (g i t),u⟩,?_⟩
  · rw [heads_append,heads_chunk s,List.singleton_append]
    obtain ⟨V,r⟩ := q
    exact ⟨V,by rw [←r];rfl⟩
  intro i t
  rcases List.mem_cons.mp t with rfl|t
  · exact le_rfl
  exact hb.le.trans (g _ t)

theorem Tall.bound (p : Tall h n D) (a : Level k h b D) : n≤k+1 := by
  obtain ⟨T,q,rfl,u,_⟩ := p
  suffices ∀ S, S <+: heads D → S.Pairwise (· < ·) → S.length≤k+1 from this T q u
  clear * - a
  induction a with
  | leaf s =>
    intro S r _
    rw [heads_chunk s] at r
    have := r.length_le
    simp at this;omega
  | @resume k h b D w r s ih =>
    rw [block,heads_append,heads_arg (s.legal r.wide),List.append_nil]
    exact ih
  | @child k h b D E r s ih j =>
    intro S p a
    rw [heads_append] at p
    by_cases small : S.length≤(heads D).length
    · exact ih _ (List.prefix_of_prefix_length_le p (List.prefix_append ..) small) a
    obtain ⟨Z,e⟩ := List.prefix_of_prefix_length_le (List.prefix_append _ (heads E)) p
      (le_of_not_ge small)
    subst S
    rw [List.prefix_append_right_inj] at p
    rw [List.length_append] at small
    obtain ⟨T,q,g,_⟩ := bounds r
    obtain ⟨W,l,_,_⟩ := bounds s
    have m : b∈Z := by
      rw [l] at p
      exact (List.prefix_of_prefix_length_le (show [b]<+:b::W from ⟨W,rfl⟩) p
        (by simp;omega)).subset (List.mem_singleton_self _)
    have y := (List.pairwise_append.mp a).2.2
    have z := j Z p (List.pairwise_append.mp a).2.1
    have e : T=[] := by
      by_contra ne
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil T ne
      exact (not_lt.mpr (g i hi)) (y i (by rw [q];simp [hi]) b m)
    simp [q,e];omega

#print axioms Pick.trans
#print axioms choose_one
#print axioms select
#print axioms pick_root
#print axioms read_until
#print axioms Forest.extend
#print axioms Tall.extend
#print axioms Tall.more
#print axioms Tall.bound
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest
