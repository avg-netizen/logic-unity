import LogicUnity.Lanes.AstraA7.SavedCopy
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}

structure Config where
  U : Pat
  h : ℕ
  b : ℕ
  w : Word

def code (x : Config) := showAt x.U x.h x.b x.w
def OK (x : Config) := Fit x.U x.h x.b x.w

def child (U : Pat) (h b : ℕ) (w : Word) (l : L) (m : ℕ) : Config :=
  match l with
  | .root => ⟨U,h,b,w⟩
  | .ptr p => if p=4 then ⟨saved U h b w m,h,last b w m,w⟩
    else ⟨U,h,b,repeatAt w p m⟩
  | .pair q p => if p=4 then ⟨push U h b w,b,top b w,w⟩
    else ⟨U,h,b,attachAt w q p⟩

inductive Next : Config → Config → Prop
  | apply {U : Pat} {h b : ℕ} {w : Word} {l : L} (m : ℕ) : legal l → Next (child U h b w l m) ⟨U,h,b,w++[l]⟩

variable {x y : Config}

theorem Fit.endLetter (t : Fit U h b (w++[l])) : legal l :=
  t.letters l (List.mem_append_right _ (List.mem_singleton_self l))

theorem reflect (t : Fit U h b (w++[l])) :
    Branch (showAt U h b (w++[l])) (fun m=>code (child U h b w l m)) := by
  have u := t.endLetter
  cases l with
  | root => exact False.elim u
  | ptr p =>
    rcases u with rfl|hp
    · exact shift_frame t
    simpa only [code,child,if_neg (show p≠4 by omega)] using repeat_step t hp
  | pair q p =>
    obtain ⟨sq,qp,rfl|hp⟩ := u
    · have : q=3 := by unfold slot at sq;omega
      subst q;exact move_frame t
    simpa only [code,child,if_neg (show p≠4 by omega)] using attach_step t hp

theorem OK.step (f : OK x) (d : Next y x) : OK y := by
  cases d with
  | @apply U h b w l m u =>
    change Fit U h b (w++[l]) at f
    obtain ⟨v,s⟩ := (reflect f).post f.v f.s m
    have pos := f.pos
    have lt := f.lt
    have a := f.atU
    refine ⟨?_,?_,?_,?_,v,s⟩
    · cases l <;> simp only [child] <;> try trivial
      all_goals split_ifs <;> dsimp <;> omega
    · cases l <;> simp only [child] <;> try trivial
      all_goals split_ifs <;> simp only [last,top] <;> omega
    · cases l <;> simp only [child] <;> try trivial
      all_goals split_ifs <;>
        simp only [last,saved,top,push,showAt,List.length_append,copies_len,clen] <;> omega
    cases l with
    | root => exact False.elim u
    | ptr p =>
      rcases u with rfl|hp
      · exact f.letters.left
      simpa only [child,if_neg (show p≠4 by omega)] using f.letters.left.rep hp m
    | pair q p =>
      obtain ⟨_,qp,rfl|hp⟩ := u
      · exact f.letters.left
      simpa only [child,if_neg (show p≠4 by omega)] using f.letters.left.attached hp qp

theorem shorter (d : Next y x) : Short y.w x.w := by
  cases d with
  | @apply U h b w l m u =>
    cases l with
    | root => exact False.elim u
    | ptr p =>
      rcases u with rfl|hp
      · exact pop_short w _
      simpa only [child,if_neg (show p≠4 by omega)] using repeat_short w hp m
    | pair q p =>
      obtain ⟨_,_,rfl|hp⟩ := u
      · exact pop_short w _
      simpa only [child,if_neg (show p≠4 by omega)] using attach_short w q hp

theorem next_accessible (f : OK x) : Acc Next x := by
  suffices ∀ w, Acc Short w → ∀ z : Config,z.w=w → Acc Next z from
    this _ (accessible f.letters) _ rfl
  intro w a
  induction a with
  | intro w _ ih =>
    rintro z rfl
    exact .intro _ fun y e=>ih _ (shorter e) y rfl

theorem forward (f : OK x) (d : Next y x) (r : Ranked (code x)) : Ranked (code y) := by
  cases d with
  | apply m _ => exact (reflect f).iff_rank.mp r m

theorem backward (f : OK x) (nil : x.w=[] → Ranked (code x))
    (ih : ∀ y,Next y x → Ranked (code y)) : Ranked (code x) := by
  obtain ⟨U,h,b,w⟩ := x
  rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
  · exact nil rfl
  change Fit U h b (w++[l]) at f
  exact (reflect f).iff_rank.mpr fun m=>ih _ (.apply m f.endLetter)

abbrev Route := Relation.ReflTransGen Next

theorem along (f : OK x) (e : Route y x) : OK y ∧ (Ranked (code x) → Ranked (code y)) := by
  unfold Route at e
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨f,id⟩
  | head d _ ih => exact ⟨ih.1.step d,fun r=>forward ih.1 d (ih.2 r)⟩

theorem keep (w : Word) (l : L) (m) : w <+: (child U h b w l m).w := by
  cases l with
  | root => simp [child]
  | ptr p =>
    simp only [child]
    split
    · simp
    have e : 2^(m+1)=count m+1 := (count_eq _).symm
    obtain ⟨T,t⟩ := RawPairWords.blocks_head p (w.drop (p-7)) (count m)
    exact ⟨T,by simp only [repeatAt,e,t,←List.append_assoc,List.take_append_drop]⟩
  | pair q p =>
    simp only [child]
    split
    · simp
    simp only [attachAt]
    split <;> simp

theorem singleton (f : OK x) (head : x.w=l::w) :
    (∃ y,Route y x ∧ y.w=[l]) ∧
    (Ranked (code x) ↔ ∀ y,Route y x → y.w=[l] → Ranked (code y)) := by
  induction next_accessible f generalizing w with
  | intro x _ ih =>
    have r : Ranked (code x) → ∀ y,Route y x → y.w=[l] → Ranked (code y) :=
      fun a _ e _=>(along f e).2 a
    obtain ⟨U,h,b,z⟩ := x
    change z=_ at head
    subst z
    rcases RawPairWords.nil_or_snoc w with rfl|⟨w,t,rfl⟩
    · exact ⟨⟨_,.refl,rfl⟩,r,fun e=>e _ .refl rfl⟩
    let W := l::w
    change Fit U h b (W++[t]) at f
    have go (m) :
        (∃ y,Route y (child U h b W t m) ∧ y.w=[l]) ∧
        (Ranked (code (child U h b W t m)) ↔
          ∀ y,Route y (child U h b W t m) → y.w=[l] → Ranked (code y)) := by
      obtain ⟨v,e⟩ := keep (U:=U) (h:=h) (b:=b) W t m
      have d : Next (child U h b W t m) ⟨U,h,b,W++[t]⟩ := .apply m f.endLetter
      exact ih _ d (OK.step (x:=⟨U,h,b,W++[t]⟩) f d) (w:=w++v) e.symm
    obtain ⟨y,d,p⟩ := (go 0).1
    refine ⟨⟨y,.tail d (.apply 0 f.endLetter),p⟩,r,?_⟩
    intro all
    apply (reflect f).iff_rank.mpr
    exact fun m=>(go m).2.mpr fun z e a=>all z (.tail e (.apply m f.endLetter)) a

#print axioms Fit.endLetter
#print axioms reflect
#print axioms OK.step
#print axioms shorter
#print axioms next_accessible
#print axioms forward
#print axioms backward
#print axioms along
#print axioms keep
#print axioms singleton
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
