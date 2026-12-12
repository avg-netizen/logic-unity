import LogicUnity.Lanes.AstraA7.Closure
import LogicUnity.CrossRepo.RawPairEncoding

/-! Relative names 3 and 4 denote the two parameters of the saved frame.
Positions 5 and 6 are reserved. The argument starts at 7. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}

def addr (h b x : ℕ) := if x=3 then h else b+(x-4)

def slot (x : ℕ) := x=3 ∨ x=4 ∨ 7≤x

def legal : L → Prop
  | .root => False
  | .ptr p => p=4 ∨ 7≤p
  | .pair q p => slot q ∧ q<p ∧ (p=4 ∨ 7≤p)

def Legal (w : Word) := ∀ l∈w, legal l

theorem Legal.good (s : Legal w) : RawPairWords.Good w := by
  intro l hl
  have := s l hl
  cases l <;> simp [legal,slot,RawPairWords.GoodL] at * <;> omega

theorem Legal.left (s : Legal (w++v)) : Legal w :=
  fun _ h=>s _ (List.mem_append_left _ h)

theorem Legal.drop (s : Legal w) (k) : Legal (w.drop k) :=
  fun _ h=>s _ (List.mem_of_mem_drop h)

theorem slots (s : legal l) : ∀ x∈names l, slot x := by
  cases l <;> simp [legal,slot,names] at * <;> omega

theorem mono (hb : h<b) (hx : 3≤ i) (hy : 3≤j) :
    addr h b i < addr h b j ↔ i<j := by unfold addr;split_ifs <;> omega

def letter (h b i : ℕ) : L → R
  | .root => rt i
  | .ptr p => pt (addr h b p) i
  | .pair q p => face (addr h b q) (addr h b p) i

def arg (h b : ℕ) : ℕ → Word → Pat
  | _,[] => []
  | i,l::w => letter h b i l :: arg h b (i+1) w

@[simp] theorem length (h b i : ℕ) (w : Word) : (arg h b i w).length=w.length := by
  induction w generalizing i <;> simp [arg, *]

theorem append (h b i : ℕ) (w v : Word) :
    arg h b i (w++v)=arg h b i w++arg h b (i+w.length) v := by
  induction w generalizing i with
  | nil => simp [arg]
  | cons l w ih => simp [arg,ih,show i+1+w.length=i+(w.length+1) by omega]

theorem map_arg {H B d : ℕ} {f g : ℕ→ℕ}
    (fix : ∀ x,x≤3 → f x=x) (up : ∀ x,i≤x → f x=x+d)
    (comm : ∀ x,slot x → f (addr h b x)=addr H B (g x))
    (s : Legal w) :
    (arg h b i w).map (mapRow f)=arg H B (i+d) (w.map (ren g)) := by
  induction w generalizing i with
  | nil => rfl
  | cons l w ih =>
    have sl := s l (by simp)
    have e : letter H B (i+d) (ren g l)=mapRow f (letter h b i l) := by
      have c x hx := comm x (slots sl x hx)
      cases l <;> simp [names] at c <;>
        simp [letter,ren,rt,pt,face,mapRow,up i le_rfl,up (i+1) (by omega), *] <;>
        omega
    simp only [arg,List.map_cons,←e,ih (i:=i+1) (fun _ t=>up _ (by omega))
      (fun x hx=>s x (by simp [hx])),show i+1+d=i+d+1 by omega]

theorem dry (s : Legal w) : ∀ r∈arg h b i w, suitable r.1=false := by
  induction w generalizing i with
  | nil => simp [arg]
  | cons l w ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · have := s l (by simp)
      cases l <;> simp [legal,letter,pt,face,suitable] at *
    exact ih (fun x hx=>s x (by simp [hx])) _ hr

def Gap (q p : ℕ) (S : Pat) := ∀ r∈S, ∀ x∈r.1,x≤q ∨ p≤x

theorem gap_iff (hh : 3≤h) (hb : h<b) (hq : 3≤q) (qp : q<p)
    (ai : addr h b p≤ i) (s : Legal w) :
    Gap (addr h b q) (addr h b p) (arg h b i w) ↔ Clear q p w := by
  have low : 3≤addr h b q := by unfold addr;split <;> omega
  have cmp x (hx : slot x) :
      (addr h b x≤addr h b q ∨ addr h b p≤addr h b x) ↔ (x≤q ∨ p≤x) := by
    unfold slot at hx
    simp only [←Nat.not_lt,mono hb hq (by omega : 3≤x),mono hb (by omega : 3≤x) (by omega : 3≤p)]
  induction w generalizing i with
  | nil => simp [arg,Gap,Clear]
  | cons l w ih =>
    have eq : (∀ x∈(letter h b i l).1,x≤addr h b q ∨ addr h b p≤x) ↔
        ∀ x∈names l,x≤q ∨ p≤x := by
      have c x hx := cmp x (slots (s l (by simp)) x hx)
      cases l with
      | root => simp [letter,rt,names];omega
      | ptr a => simp [letter,pt,names,c a (by simp [names])];omega
      | pair a z => simp [letter,face,names,c a (by simp [names]),c z (by simp [names])];omega
    specialize ih (i:=i+1) (by omega) (fun x hx=>s x (by simp [hx]))
    simp only [Gap,Clear,arg,List.forall_mem_cons] at ih ⊢
    exact and_congr eq ih

def pad : Word := [.root,.root,.root,.root]

def Short (v w : Word) := ∃ u, StepR u (pad++w) ∧ pad++v <+: u

theorem accessible (s : Legal w) : Acc Short w := by
  have g : RawPairWords.Good pad := by simp [RawPairWords.Good,pad,RawPairWords.GoodL]
  suffices ∀ u, Acc StepR u → ∀ v, pad++v <+: u → Acc Short v from
    this _ (RawPairWords.good_accessible _ (RawPairWords.good_append.mpr ⟨g,s.good⟩)) w (by simp)
  intro u a
  induction a with
  | intro u _ ih =>
    rintro v ⟨t,rfl⟩
    rcases RawPairWords.nil_or_snoc t with rfl|⟨t,l,rfl⟩
    · rw [List.append_nil] at ih
      exact .intro _ fun _ ⟨_,e,p⟩=>ih _ e _ p
    obtain ⟨T,e⟩ := RawPairWords.step_extends (pad++v++t) l
    exact ih _ ⟨0,by rw [←List.append_assoc];exact e⟩ v ⟨t++T,by simp⟩

theorem pop_short (w : Word) (l : L) : Short w (w++[l]) := by
  obtain ⟨T,e⟩ := RawPairWords.step_extends (pad++w) l
  exact ⟨_,⟨0,by rw [←List.append_assoc];exact e⟩,T,rfl⟩

def repeatAt (w : Word) (p m : ℕ) :=
  w.take (p-7)++blocks p (w.drop (p-7)) (2^(m+1))

def attachAt (w : Word) (q p : ℕ) :=
  let S := w.drop (p-7)
  if Clear q p S then w++S.map (ren (att q p S.length)) else w

theorem repeat_short (w : Word) (hp : 7≤p) (m) : Short (repeatAt w p m) (w++[.ptr p]) := by
  refine ⟨_,⟨m,by rw [←List.append_assoc,RawPairWords.step_ptr]⟩,?_⟩
  rw [List.take_append,List.take_of_length_le (by change 4≤_;omega),
    List.drop_append,List.drop_of_length_le (by change 4≤_;omega),List.nil_append,
    show p-3-pad.length=p-7 by change _-4=_;omega,List.append_assoc]
  exact ⟨[],by simp [repeatAt]⟩

theorem attach_short (w : Word) (q) (hp : 7≤p) : Short (attachAt w q p) (w++[.pair q p]) := by
  refine ⟨pad++attachAt w q p,⟨0,?_⟩,by simp⟩
  rw [←List.append_assoc,RawPairWords.step_pair,if_pos rfl,List.drop_append,
    List.drop_of_length_le (by change 4≤_;omega),List.nil_append,
    show p-3-pad.length=p-7 by change _-4=_;omega]
  unfold attachAt
  dsimp only
  split <;> simp [List.append_assoc, *]


theorem transport (s : Legal w) {f : ℕ→ℕ} (up : ∀ x,x≤f x)
    (ok : ∀ x,slot x → slot (f x)) (lt : ∀ l∈w,∀ a∈names l,∀ b∈names l,a<b → f a<f b) :
    Legal (w.map (ren f)) := by
  intro l hl
  obtain ⟨l,hlw,rfl⟩ := List.mem_map.mp hl
  have u := s l hlw
  have r x hx := ok x (slots u x hx)
  cases l with
  | root => exact u
  | ptr a =>
    have := r a (by simp [names])
    have := up a
    simp [legal,ren,slot] at *;omega
  | pair a b =>
    have z := lt _ hlw a (by simp [names]) b (by simp [names]) u.2.1
    have := r b (by simp [names])
    have := up b
    refine ⟨r a (by simp [names]),z,?_⟩
    simp [legal,slot] at *;omega

theorem Legal.rep (s : Legal w) (hp : 7≤p) (m) : Legal (repeatAt w p m) := by
  have go (k) : Legal (blocks p (w.drop (p-7)) k) := by
    induction k with
    | zero => simp [Legal,blocks]
    | succ k ih =>
      intro l hl
      rcases List.mem_append.mp hl with t|t
      · exact ih _ t
      exact transport (s.drop _) (f:=sh p _) (by intro;unfold sh;split <;> omega)
        (by unfold slot sh;intros;split <;> omega)
        (by unfold sh;intros;split_ifs <;> omega) _ t
  intro l hl
  rcases List.mem_append.mp hl with t|t
  · exact s _ (List.mem_of_mem_take t)
  exact go _ _ t

theorem Legal.attached (s : Legal w) (hp : 7≤p) (qp : q<p) : Legal (attachAt w q p) := by
  unfold attachAt
  dsimp only
  split
  · rename_i clear
    intro l hl
    rcases List.mem_append.mp hl with t|t
    · exact s _ t
    apply transport (s.drop _) (f:=att q p _) _ _ _ _ t
    · intro;unfold att;split_ifs <;> omega
    · unfold slot att;intros;split_ifs <;> omega
    · intro r hr x hx y hy xy
      have := clear r hr x hx
      have := clear r hr y hy
      have : 0<(w.drop (p-7)).length := List.length_pos_of_mem hr
      unfold att;split_ifs <;> omega
  exact s

#print axioms Legal.good
#print axioms Legal.left
#print axioms Legal.drop
#print axioms slots
#print axioms mono
#print axioms length
#print axioms append
#print axioms map_arg
#print axioms dry
#print axioms gap_iff
#print axioms accessible
#print axioms pop_short
#print axioms repeat_short
#print axioms attach_short
#print axioms transport
#print axioms Legal.rep
#print axioms Legal.attached
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
