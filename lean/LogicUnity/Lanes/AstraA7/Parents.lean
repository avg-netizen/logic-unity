import LogicUnity.Lanes.AstraA7.Levels
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}

variable {x y : Config}

theorem Closed.left (e : Closed (w++v)) : Closed w :=
  fun _ hl=>e _ (List.mem_append_left _ hl)

theorem Closed.map (e : Closed w) {f : ℕ→ℕ} (a : f 3=3) (b : f 4=4)
    (u : ∀ i,i≤f i) : Closed (w.map (ren f)) := by
  intro l hl
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  rcases e _ hr with rfl|g
  · left;simp [key,ren,a,b]
  right
  intro i hi
  rw [RawPairWords.names_ren] at hi
  obtain ⟨_,ha,rfl⟩ := List.mem_map.mp hi
  exact (g _ ha).trans (u _)

theorem Closed.step (e : Closed x.w) (r : Next y x) : Closed y.w := by
  cases r with
  | @apply U h b w l m t =>
    change Closed (w++[l]) at e
    have z := e l (List.mem_append_right _ (List.mem_singleton_self l))
    cases l with
    | root => exact e.left
    | ptr p =>
      simp [key,names] at z
      simp only [child,if_neg (show p≠4 by omega)]
      have g : Closed (w.drop (p-7)) := fun _ u=>e.left _ (List.mem_of_mem_drop u)
      have r (k) : Closed (blocks p (w.drop (p-7)) k) := by
        induction k with
        | zero => simp [Closed,blocks]
        | succ k ih =>
          intro i hi
          rcases List.mem_append.mp hi with a|a
          · exact ih _ a
          exact g.map (f:=sh p _) (if_pos (by omega)) (if_pos (by omega))
            (by intros;unfold sh;split <;> omega) _ a
      intro i hi
      rcases List.mem_append.mp hi with a|a
      · exact e.left _ (List.mem_of_mem_take a)
      exact r _ _ a
    | pair q p =>
      simp [key,names] at z
      rcases z with ⟨rfl,rfl⟩|⟨hq,hp⟩
      · exact e.left
      simp only [child,if_neg (show p≠4 by omega),attachAt]
      split
      · intro i hi
        rcases List.mem_append.mp hi with a|a
        · exact e.left _ a
        have g : Closed (w.drop (p-7)) := fun _ u=>e.left _ (List.mem_of_mem_drop u)
        exact g.map (f:=att q p _) (if_pos (by omega)) (if_pos (by omega))
          (by intros;unfold att;split_ifs <;> omega) _ a
      exact e.left

def Parent (x : Config) :=
  ∃ g,3<g ∧ g<x.h ∧ x.U.drop (x.h-1)=chunk g x.h [key]

theorem parent_step (t : OK x) (e : Closed x.w) (r : Next y x) (u : y.w=[key]) :
    Parent y := by
  cases r with
  | @apply U h b w l m s =>
    change Fit U h b (w++[l]) at t
    have z := e l (List.mem_append_right _ (List.mem_singleton_self l))
    have a := t.atU
    have hh := t.pos
    have hb := t.lt
    rcases z with rfl|z
    · change w=[key] at u
      subst w
      refine ⟨h,hh,hb,?_⟩
      change (U++chunk h b [key]).drop (b-1)=_
      rw [show b-1=U.length by omega,List.drop_left]
      rfl
    have small : w.length≤1 := by
      have eq := (keep (U:=U) (h:=h) (b:=b) w l m).length_le
      rw [u] at eq;exact eq
    have v := t.v
    rw [snoc] at v
    have inc := (rowAt_last v).increasing
    cases l with
    | root => exact False.elim s
    | ptr p =>
      simp [names] at z
      simp [letter,pt,Increasing,List.pairwise_cons,addr,show p≠3 by omega] at inc
      simp only [child,if_neg (show p≠4 by omega)] at u
      have len := congrArg List.length u
      rw [repeatAt,List.length_append,RawPairWords.blocks_len,List.length_drop,List.length_singleton] at len
      have d : 2≤2^(m+1) := Nat.le_self_pow (by omega) _
      have := Nat.mul_le_mul (show 1≤w.length-(p-7) by omega) d
      omega
    | pair q p =>
      simp [names] at z
      have qp := s.2.1
      simp [letter,face,Increasing,List.pairwise_cons,addr,show p≠3 by omega,
        show q≠3 by omega] at inc
      omega

theorem First.parent (t : First y) : Parent y := by
  obtain ⟨x,⟨U,d,a,r,f,_,e,c⟩,path,eq⟩ := t
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp path with rfl|path
  · obtain ⟨V,h,b,w⟩ := x
    change w=_ at eq
    subst w
    have u := congrArg List.getLast? c
    change (showAt V h b ([]++[key])).getLast?=_ at u
    rw [snoc,endFour,List.getLast?_concat,List.getLast?_concat] at u
    simp [key,letter,pt,face] at u
  obtain ⟨z,u,v⟩ := Relation.TransGen.head'_iff.mp path
  have g : Closed z.w := by
    clear u eq
    induction v using Relation.ReflTransGen.head_induction_on with
    | refl => exact e
    | head d _ ih => exact ih.step d
  exact parent_step (along f v).1 g u eq


#print axioms Closed.left
#print axioms Closed.map
#print axioms Closed.step
#print axioms parent_step
#print axioms First.parent

namespace Tower

/-- The core saved by the second phase. The initial frame still carries
its singleton key. Each later sibling carries a nonempty local argument. -/
inductive Core (g b : ℕ) : Pat → Prop
  | first : Core g b (chunk g b [key])
  | add {A : Pat} {w : Word} : Core g b A → Local 3 w → w≠[] →
      Core g b (A++chunk b (b+A.length) w)

variable {g : ℕ} {A : Pat}

theorem Core.level (t : Core g b A) : Level 1 g b A := by
  induction t with
  | first => exact .leaf (by simp [Legal,key,legal,slot])
  | add _ s _ ih => exact .child ih (.leaf (s.legal le_rfl))

theorem Core.long (t : Core g b A) : 4≤A.length := by
  induction t with
  | first => simp
  | add _ _ _ ih => rw [List.length_append];omega

theorem Core.shift (r : Core g b A) (hg : 3<g) (gb : g<b) (d : ℕ) :
    Core g (b+d) (A.map (mapRow (sh b d))) := by
  have fix (x) (u : x≤3) : sh b d x=x := if_pos (by omega)
  induction r with
  | first =>
    rw [whole (h:=g) (b:=b) (k:=d) (w:=[key]) (by simp [Legal,key,legal,slot])
      fix (show sh b d g=g from if_pos gb) (fun _ hx=>if_neg (not_lt.mpr hx))]
    exact .first
  | @add A w _ s ne ih =>
    rw [List.map_append,whole (h:=b) (b:=b+A.length) (k:=d) (s.legal le_rfl)
      fix (show sh b d b=b+d from if_neg (by omega)) (fun _ hx=>if_neg (by omega)),
      show b+A.length+d=b+d+A.length by omega]
    simpa only [List.length_map] using Core.add ih s ne

theorem Core.save (r : Core g h A) (hh : 3<h) (a : h+A.length=b)
    (s : Local 3 w) (ne : w≠[]) (k) :
    Core g h (A++copies b (chunk h b w) k) := by
  have lt : h<b := by have := r.long;omega
  induction k with
  | zero => simpa [RawTransientClosure.copies] using r
  | succ k ih =>
    rw [RawTransientClosure.copies,←List.append_assoc,whole (h:=h) (b:=b)
      (f:=sh b ((chunk h b w).length*k)) (k:=(chunk h b w).length*k)
      (s.legal le_rfl) (by intros;unfold sh;split <;> omega)
      (if_pos lt) (fun _ hx=>if_neg (not_lt.mpr hx))]
    simpa only [List.length_append,copies_len,←Nat.add_assoc,a] using Core.add ih s ne

def Stock (x : Config) :=
  ∃ g,3<g ∧ g<x.h ∧ Core g x.h (x.U.drop (x.h-1))

theorem stock_step (t : OK x) (e : Stock x) (s : Local 3 x.w) (r : Next y x)
    (ne : y.w≠[]) : Stock y ∧ Local 3 y.w := by
  cases r with
  | @apply U h b w l m _ =>
    change Fit U h b (w++[l]) at t
    change Local 3 (w++[l]) at s
    have u := s l (List.mem_append_right _ (List.mem_singleton_self _))
    cases l with
    | root => exact False.elim u
    | pair q p =>
      simp only [child,if_neg (show p≠4 by have := u.2.2;omega)]
      exact ⟨e,s.left.put_ok u.2.2 u.2.1⟩
    | ptr p =>
      rcases u with rfl|hp
      · obtain ⟨g,hg,gh,a⟩ := e
        have ad := t.atU
        have hh := t.pos
        have lt := t.lt
        refine ⟨⟨g,hg,gh,?_⟩,s.left⟩
        change Core g h ((U++copies b (chunk h b w) (count m)).drop (h-1))
        rw [List.drop_append_of_le_length (by omega)]
        change Core g h (U.drop (h-1)) at a
        exact a.save hh (by rw [List.length_drop];omega) s.left ne _
      simp only [child,if_neg (show p≠4 by omega)]
      exact ⟨e,s.left.rep_ok hp m⟩

theorem second_stock (e : Second y) : Stock y := by
  obtain ⟨x,m,t,r,h⟩ := e
  have f := (resume t.ok (by obtain ⟨_,_,_,u⟩ := t;exact u)).2 m
  have g : Stock (resumed x m) := by
    obtain ⟨z,a,b,c⟩ := t.parent
    exact ⟨z,a,b,by change Core z x.h (x.U.drop (x.h-1));rw [c];exact .first⟩
  have s : Local 3 (resumed x m).w := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact .inl rfl
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
    exact ⟨.inl rfl,by decide,le_rfl⟩
  suffices ∀ z,Saved.Route z (resumed x m) → z.w≠[] → Stock z ∧ Local 3 z.w from
    (this _ r (by simp [h])).1
  intro z path
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _=>⟨g,s⟩
  | head d p ih =>
    intro ne
    obtain ⟨u,v⟩ := ih (by cases d;simp)
    exact stock_step (along f p).1 u v d ne


theorem Core.ends (r : Core g b A) (hg : 3<g) (gb : g<b) :
    ∃ V h c w, A=V++chunk h c w ∧ 3<h ∧ h<c ∧ b+V.length=c ∧
      Legal w ∧ (w=[key] ∨ Local 3 w ∧ w≠[]) := by
  cases r with
  | first => exact ⟨[],g,b,[key],rfl,hg,gb,rfl,by simp [Legal,key,legal,slot],.inl rfl⟩
  | @add V w t s ne =>
    have := t.long
    exact ⟨V,b,_,w,rfl,by omega,by omega,rfl,s.legal le_rfl,.inr ⟨s,ne⟩⟩

theorem Core.not_bare (r : Core g b A) (hg : 3<g) (gb : g<b) (V : Pat) :
    A ≠ V++childBody b V := by
  obtain ⟨P,h,c,w,rfl,_,_,_,s,u⟩ := r.ends hg gb
  have ne : w≠[] := by rcases u with rfl|u; simp;exact u.2
  rcases RawPairWords.nil_or_snoc w with e|⟨w,l,rfl⟩
  · contradiction
  have t := s _ (List.mem_append_right _ (List.mem_singleton_self _))
  intro eq
  rw [show V++childBody b V=V++[pt b (b+V.length),face b (b+V.length) (b+V.length+1)]++
    [row b (b+V.length) (b+V.length+1) (b+V.length+2) .root] by simp [childBody,body]] at eq
  change showAt P h c (w++[l])=V++[pt b (b+V.length),face b (b+V.length) (b+V.length+1)]++
    [row b (b+V.length) (b+V.length+1) (b+V.length+2) .root] at eq
  have ee := congrArg List.getLast? eq
  rw [Saved.snoc,List.getLast?_concat,List.getLast?_concat] at ee
  cases l <;> simp [letter,face,pt,row,legal] at t ee

def Based (g n : ℕ) (z : State) :=
  ∃ A k, 3<g ∧ g<z.b ∧ Core g z.b A ∧ A.length=n ∧ z.D=layer z.b A k

variable {X Y : State}

theorem Based.step (r : Based g n X) (d : Down Y X) : Based g n Y := by
  obtain ⟨A,k,hg,gb,t,len,eq⟩ := r
  cases d with
  | @step U b D w l m _ =>
    change D=layer b A k at eq
    change g<b at gb
    change Core g b A at t
    cases l with
    | root => exact ⟨A,k,hg,gb,t,len,eq⟩
    | pair => exact ⟨A,k,hg,gb,t,len,eq⟩
    | ptr p =>
      simp only [go]
      split
      · have z : 3<b := by omega
        refine ⟨_,k,hg,?_,t.shift hg gb (offset D w m),by simpa using len,?_⟩
        · dsimp;omega
        simp only [later,←map_layer z]
        exact congrArg (List.map _) eq
      exact ⟨A,k,hg,gb,t,len,eq⟩
  | @peel U b D m hd =>
    change D++childBody b D=layer b A k at eq
    cases k with
    | zero => exact (t.not_bare hg gb D eq.symm).elim
    | succ k =>
      have u := congrArg List.length eq
      simp [childBody,body] at u
      rw [layer] at eq
      have a : D=layer b A k := List.append_inj_left eq (by rw [layer_len];omega)
      exact ⟨A,k,hg,gb,t,len,a⟩

theorem core_fixed (t : Second y) (m k : ℕ) (r : Route X (startAt y m k)) (e : Exit X)
    (hg : 3<g) (gb : g<y.h) (c : Core g y.h (y.U.drop (y.h-1))) :
    (g<X.b ∧ Core g X.b X.D) ∧ X.D.length=y.b-y.h := by
  have init : Based g (y.b-y.h) (startAt y m k) := by
    have a := t.ok.atU
    have b := t.ok.lt
    have := t.ok.pos
    exact ⟨_,_,hg,gb,c,by rw [List.length_drop];omega,join_layer t m⟩
  have z : Based g (y.b-y.h) X := by
    clear e
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact init
    | head d _ ih => exact ih.step d
  obtain ⟨A,j,hg2,gb2,c2,len,eq⟩ := z
  cases j with
  | zero => rw [eq,layer];exact ⟨⟨gb2,c2⟩,len⟩
  | succ j => exact (no_layer e c2.level.wide j eq).elim

theorem core_exit (t : Second y) (m k : ℕ) (r : Route X (startAt y m k)) (e : Exit X) :
    (∃ g,3<g ∧ g<X.b ∧ Core g X.b X.D) ∧ X.D.length=y.b-y.h := by
  obtain ⟨g,hg,gb,c⟩ := second_stock t
  obtain ⟨⟨gX,u⟩,v⟩ := core_fixed t m k r e hg gb c
  exact ⟨⟨g,hg,gX,u⟩,v⟩

theorem Final.reenter (r : Final X) :
    ∃ x : Config, OK x ∧ code x=X.U++X.D ∧ (x.w=[key] ∨ Local 3 x.w ∧ x.w≠[]) := by
  obtain ⟨z,m,k,t,p,e⟩ := r
  obtain ⟨⟨g,hg,gb,c⟩,len⟩ := core_exit t m k p e
  obtain ⟨V,h,b,w,a,hh,hb,ad,s,u⟩ := c.ends hg gb
  have f : fits X := by
    clear e a ad c gb len
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact (initial t m k).1
    | head d _ ih => exact ih.step d
  have atX := f.atU
  have eq : code ⟨X.U++V,h,b,w⟩=X.U++X.D := by simp [code,showAt,a,List.append_assoc]
  have e' := eq.trans (exit_eq e).symm
  exact ⟨_,⟨hh,hb,by change (X.U++V).length+1=b;rw [List.length_append];omega,s,
    show Valid (code _) from e'.symm ▸ (show Valid (tape X) from f.v),
    show Stable (code _) from e'.symm ▸ (show Stable (tape X) from f.s)⟩,eq,u⟩

#print axioms Core.level
#print axioms Core.long
#print axioms Core.shift
#print axioms Core.save
#print axioms stock_step
#print axioms second_stock
#print axioms Core.ends
#print axioms Core.not_bare
#print axioms Based.step
#print axioms core_fixed
#print axioms core_exit
#print axioms Final.reenter
end Tower
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
