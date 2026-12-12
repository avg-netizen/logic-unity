import LogicUnity.Lanes.AstraA7.TreeOrder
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

def Result (t : Tree) (U : Pat) (h b : ℕ) (P : Pat) :=
  ∃ u E n, Less u t ∧ Has u h b E ∧ P=U++copies b E (n+1)

def Progress (t : Tree) (U : Pat) (h b : ℕ) (D : Pat) :=
  ∃ Q, Branch (U++D) Q ∧ ∀ m, Result t U h b (Q m)

theorem once (a : Less u t) (c : Has u h b D) : Result t U h b (U++D) :=
  ⟨u,D,0,a,c,by rw [copies_one]⟩

theorem leaf_step (f : Fit U h b (w++[l])) :
    Progress (leaf (w++[l])) U h b (chunk h b (w++[l])) := by
  have s := f.letters.left
  have z := f.endLetter
  have hh := f.pos
  have hb := f.lt
  cases l with
  | root => exact False.elim z
  | ptr p =>
    rcases z with rfl|hp
    · refine ⟨_,shift_frame f,fun m=>⟨_,_,count m,.letter (pop_short w _),.base s,?_⟩⟩
      rw [RawTransientClosure.copies,whole (H:=h) (h:=h) (b:=b)
        (f:=sh b ((chunk h b w).length*count m)) (k:=(chunk h b w).length*count m)
        s (by intros;unfold sh;split <;> omega) (if_pos hb)
        (fun _ hx=>if_neg (not_lt.mpr hx)),clen]
      simp [showAt,saved,last,List.append_assoc]
    exact ⟨_,repeat_step f hp,fun m=>once (.letter (repeat_short _ hp _)) (.base (s.rep hp m))⟩
  | pair q p =>
    obtain ⟨sq,qp,rfl|hp⟩ := z
    · have : q=3 := by unfold slot at sq;omega
      subst q
      refine ⟨_,move_frame f,fun m=>?_⟩
      have a : Has (add (leaf w) (leaf w)) h b
          (chunk h b w++chunk b (b+(chunk h b w).length) w) := .child (.base s) (.base s)
      simpa [key,showAt,push,top,List.append_assoc,Nat.add_assoc] using
        once (U:=U) (.redirect (pop_short w key)) a
    exact ⟨_,attach_step f hp,fun _=>once (.letter (attach_short _ _ hp)) (.base (s.attached hp qp))⟩

theorem smaller (a : Has t h b D) (s : Local D.length v)
    (r : Short (word D.length v) w) :
    ∃ u, Less u (localArg t w) ∧ Has u h b (block b D v) := by
  by_cases e : v=[]
  · exact ⟨_,.done,by simpa [e,block,arg] using a⟩
  exact ⟨_,.resume r,.arg a s e⟩

theorem local_step (a : Has t h b D) (f : Tower.Ready U b D (w++[l])) :
    Progress (localArg t (word D.length (w++[l]))) U h b (block b D (w++[l])) := by
  have z := f.letters _ (List.mem_append_right _ (List.mem_singleton_self _))
  have s := f.letters.left
  have d := a.wide
  have ew : word D.length (w++[l])=word D.length w++[l] := by simp [word]
  rw [ew]
  cases l with
  | root => exact False.elim z
  | ptr p =>
    rcases z with rfl|hp
    · refine ⟨fun m=>U++copies b (block b D w) (2^(m+1)),limit_branch ?_,fun m=>?_⟩
      · intro m
        have v := f.v
        rw [Tower.snoc] at v
        change rawStep (render U b D (w++[.ptr 4])) m=_
        rw [Tower.snoc]
        erw [(node_run (p:=b) f.pos.le v m).2,render,
          show b-1=U.length by have := f.atU;omega,List.take_left,List.drop_left]
      obtain ⟨u,r,c⟩ := smaller a s (pop_short _ (.ptr 4))
      exact ⟨u,_,count m,r,c,by rw [count_eq]⟩
    refine ⟨_,internal f hp,fun m=>?_⟩
    obtain ⟨u,r,c⟩ := smaller (w:=word D.length w++[.ptr p]) a (s.rep_ok hp m)
      (by rw [rep_eq d hp];exact repeat_short _ (by omega) _)
    exact once r c
  | pair q p =>
    have hp := z.2.2
    refine ⟨_,pair f hp,fun m=>?_⟩
    obtain ⟨u,r,c⟩ := smaller (w:=word D.length w++[.pair q p]) a (s.put_ok hp z.2.1)
      (by rw [put_eq d hp];exact attach_short _ _ (by omega))
    exact once r c

theorem child_step (a : Has t h b D) (hb : 3<b)
    (r : Progress u (U++D) b (b+D.length) E) :
    Progress (add t u) U h b (D++E) := by
  obtain ⟨Q,f,g⟩ := r
  refine ⟨Q,by rw [←List.append_assoc];exact f,fun m=>?_⟩
  obtain ⟨y,F,n,d,c,e⟩ := g m
  rw [e,List.append_assoc]
  exact once (.siblings _ d) (a.copies c hb _)

theorem return_step (a : Has t h b D) (hb : 3<b) (ad : U.length+1=b)
    (v : Valid (U++(D++chunk b (b+D.length) [])))
    (s : Stable (U++(D++chunk b (b+D.length) []))) :
    Progress (add t (leaf [])) U h b (D++chunk b (b+D.length) []) := by
  have d := a.wide
  rw [←List.append_assoc] at v s
  have f : Fit (U++D) b (b+D.length) [] :=
    ⟨hb,by omega,by rw [List.length_append];omega,by simp [Legal],v,s⟩
  refine ⟨_,by rw [←List.append_assoc];exact open_root f,fun m=>?_⟩
  rw [←give_eq]
  have g := give_ok D d m
  exact once (.release (local_acc g d)) (.arg a g (by simp [give]))

theorem advance (a : Has t h b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++D)) (s : Stable (U++D)) :
    (t=leaf [] ∧ D=chunk h b []) ∨ Progress t U h b D := by
  induction a generalizing U with
  | @base w h b r =>
    rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
    exact .inr (leaf_step ⟨hh,hb,ad,r,v,s⟩)
  | @arg t h b D w r g ne _ =>
    rcases RawPairWords.nil_or_snoc w with e|⟨w,l,rfl⟩
    · contradiction
    exact .inr (local_step r ⟨by omega,r.wide,ad,g,v,s⟩)
  | @child t u h b D E a c _ j =>
    have d := a.wide
    right
    rcases j (U:=U++D) (by omega) (by omega) (by rw [List.length_append];omega)
      (by rw [List.append_assoc];exact v) (by rw [List.append_assoc];exact s) with ⟨rfl,rfl⟩|r
    · exact return_step a (by omega) ad v s
    exact child_step a (by omega) r

#print axioms once
#print axioms leaf_step
#print axioms smaller
#print axioms local_step
#print axioms child_step
#print axioms return_step
#print axioms advance
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest
