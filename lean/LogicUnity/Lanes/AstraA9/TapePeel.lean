import LogicUnity.Lanes.AstraA9.TapeWindow

namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawStableFrontier
open RawAffineTransient RawRelativeClosure RawUnderExact RawMacroLeaves LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA8 (hd)
variable {P Q H Z : Pat} {r : R} {c : Clause} {x y z i j k a h b : ℕ}

theorem one_row (p : Book P) (l : Live P (.level x y z)) (hx : 3≤x) (h b k : ℕ) :
    let D := (span P z (z+1)).map (mapRow (place x y z h b k))
    D=[w4 h b k] ∨ ∃ u v w a, w<z ∧ D=[face u v w a h b k] := by
  obtain ⟨xy,yz⟩ := l.ord p
  rcases l.levelInfo p with ⟨rfl,_⟩|⟨U,B,t,rfl,d,_,q,_,ent⟩
  · omega
  have eq : span (U++[t]++B) z (z+1)=[t] := span_eq d (by simp [d]) B
  have line := ((p.pre (List.prefix_append _ B) (by simp;omega)).unsnoc q.size).2
  let f := place x y z h b k
  have fx : f x=h := by simp [f,place,xy.ne,xy.trans yz]
  have fy : f y=b := by simp [f,place,not_lt.mpr xy.le]
  have fz : f z=k := by unfold f place;split_ifs <;> omega
  have fn : f (z+1)=k+1 := by unfold f place;split_ifs <;> omega
  dsimp only
  rw [eq,List.map_singleton]
  cases ent with
  | four =>
    left
    change [mapRow f _]=_
    simp [w4,mapRow,fx,fy,fz,fn]
  | eight u v w a =>
    cases line with
    | faceRow _ l wa _ ax _ =>
      have ⟨uv,vw⟩ := l.ord q
      refine .inr ⟨u,v,w,a,by omega,?_⟩
      have fix : ∀ i, i<x → f i=i := by intro i hi; exact if_pos hi
      change [mapRow f _]=_
      simp [face,mapRow,fx,fy,fz,fn,fix u (by omega),fix v (by omega),fix w (by omega),fix a ax]

/-- The one-row double reads only a level entry. A face there produces
another face on a strictly earlier level, over exactly the same prefix. -/
def Long (c : Clause) :=
  ∀ P r Q, Rule c P r Q → Under post (P++[r]) → 3≤hd r →
    Raw.case (P++[r])=.M → Ranked P → cutLo r+1<cutHi r →
    ¬ Covered P (P++[r]) → ¬ Covered P Q → Ranked Q

def Wide := Singles ∧ Long .cap ∧ Long .face

theorem Wide.double (d : Wide) (t : Rule c P r Q) (isD : c=.cap ∨ c=.face)
    (u : Under post (P++[r])) (high : 3≤hd r ∨ c=.face)
    (m : Raw.case (P++[r])=.M) (a : Ranked P) : Ranked Q := by
  generalize eq : cutLo r=n
  induction n using Nat.strong_induction_on generalizing r c Q with
  | h n ih =>
    have y := under_trans at_post u
    obtain ⟨v,s,_⟩ := under_two _ y
    have ma := (t.call v s m).1
    have child : Under post Q := .step u ⟨0,by erw [RawCallOrder.rawStep,m];exact ma⟩
    by_cases hx : 3≤hd r
    · by_cases long : cutLo r+1<cutHi r
      · by_cases old : Covered P (P++[r]) ∨ Covered P Q
        · exact t.covered u m a old
        have g : Long c := isD.elim (fun e=>e.symm ▸ d.2.1) (fun e=>e.symm ▸ d.2.2)
        exact g _ _ _ t u hx m a long (fun w=>old (.inl w)) (fun w=>old (.inr w))
      have one : cutHi r=cutLo r+1 := by have := (cuts (rowAt_last v)).1;omega
      have aux : ∃ h b k, P.length+1=k ∧ Live P (.link h b) ∧
          (Q=P++[w4 h b k] ∨ ∃ x y z j, z<n ∧ Q=P++[face x y z j h b k]) := by
        cases t with
        | @cap P x y z h b k p e l _ lk =>
          refine ⟨h,b,k,e,lk,?_⟩
          change h=z+1 at one
          change z=n at eq
          rw [one,←eq]
          rcases one_row p l hx (z+1) b k with g|⟨x,y,z,j,lo,g⟩
          · exact .inl (by rw [g])
          exact .inr ⟨x,y,z,j,lo,by rw [g]⟩
        | @faceRow P x y z j h b k p e l _ _ _ lk =>
          refine ⟨h,b,k,e,lk,?_⟩
          change j=z+1 at one
          change z=n at eq
          rw [one,←eq]
          rcases one_row p l hx h b k with g|⟨x,y,z,j,lo,g⟩
          · exact .inl (by rw [g])
          exact .inr ⟨x,y,z,j,lo,by rw [g]⟩
        | _ => simp at isD
      have p := (post_under _ u).pre (List.prefix_append ..) (by
        have sz := v.base_len
        by_contra! bad
        have len : (P++[r]).length=2 := by simp at sz ⊢;omega
        simp [Raw.case,len] at m)
      obtain ⟨h,b,k,e,lk,rfl|⟨x,y,z,j,lt,rfl⟩⟩ := aux
      · exact d.1.entry p e lk child a
      obtain ⟨w,_,_⟩ := under_two _ (under_trans at_post child)
      obtain ⟨_,line⟩ := (post_under _ child).unsnoc p.size
      cases line with
      | faceRow _ lv zj aim jh _ =>
        by_cases cp : copied (P++[face x y z j h b k])=none
        · obtain ⟨α,rk⟩ := a
          have sz := p.size
          exact ⟨α,.del (by rw [Raw.case,if_neg (by simp;omega),if_pos cp]) (by simpa using rk)⟩
        have cm := Two.can_move (rowAt_last w) (show 2≤z by have := lv.ord p;omega)
          (w.prefix p.starts (List.prefix_append ..)) cp
        have tt := Rule.faceRow p e lv zj aim jh lk
        apply (tt.rank (under_trans at_post child) cm).mpr
        exact ih z lt tt (.inr rfl) child (.inr rfl) cm rfl
    obtain rfl := high.resolve_left hx
    cases t with
    | faceRow p e lv lo _ ah lk =>
      rcases lv.base_or_high p with ⟨rfl,rfl,rfl⟩|h
      · exact (ranked_iff_child v m ma).mp (d.1.base_face p e lo ah lk u a)
      exact (hx h).elim

theorem last_split : Ranked (Stages.startTape 2) ↔
    Outstanding .entry ∧ Outstanding .root ∧ Outstanding .node ∧ Long .cap ∧ Long .face := by
  constructor
  · intro a
    obtain ⟨e,r,n,c,f⟩ := frontier.mp a
    exact ⟨e,r,n,fun P t Q l u h m b _=>c P t Q l u h m b,
      fun P t Q l u h m b _=>f P t Q l u h m b⟩
  rintro ⟨e,r,n,c,f⟩
  have s : Singles := by
    intro k d P t Q l u ne m a
    have np : k≠.pair := by rcases d with rfl|rfl|rfl <;> decide
    by_cases old : Covered P (P++[t]) ∨ Covered P Q
    · exact l.covered u m a old
    have h : Outstanding k := by rcases d with rfl|rfl|rfl <;> assumption
    exact h _ _ _ l u (l.high np m ne) m a (fun w=>old (.inl w)) (fun w=>old (.inr w))
  have d : Wide := ⟨s,c,f⟩
  apply frontier.mpr
  exact ⟨e,r,n,fun _ _ _ t u h m a _ _=>d.double t (.inl rfl) u (.inl h) m a,
    fun _ _ _ t u h m a _ _=>d.double t (.inr rfl) u (.inl h) m a⟩

#print axioms last_split
end LogicUnity.Lanes.AstraA9.Tape
