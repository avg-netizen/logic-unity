import LogicUnity.Lanes.AstraA7.ActivationWord

/-! For a nonempty parent, use three preceding rows as padding. The
public name is 7, and internal names start at 7 plus the parent length.
Only internal steps use the padding. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
open Tree
variable {h b c d m n p q i : ℕ} {U V W D E F P : Pat} {w v : Word} {l : L}

variable {k : ℕ}

def nearL (k : ℕ) : L → Prop
  | .root => False
  | .ptr p => p=7 ∨ k+8≤p
  | .pair q p => (q=7 ∨ k+8≤q) ∧ q<p ∧ k+8≤p

def Near (k : ℕ) (w : Word) := ∀ l∈w,nearL k l

theorem Near.legal (s : Near k w) : Legal w := by
  intro l a
  have := s l a
  cases l <;> simp [nearL,Saved.legal,slot] at * <;> omega

theorem Near.left (s : Near k (w++v)) : Near k w := fun _ a=>s _ (List.mem_append_left _ a)

theorem Near.rep_ok (u : Near k w) (hp : k+8≤p) (m) : Near k (rep (k+4) w p m) := by
  have ok (j) : Near k (blocks p (w.drop (p-(k+8))) j) := by
    induction j with
    | zero => simp [Near,blocks]
    | succ j ih =>
      intro l t
      rcases List.mem_append.mp t with t|t
      · exact ih _ t
      obtain ⟨a,g,rfl⟩ := List.mem_map.mp t
      have r := u a (List.mem_of_mem_drop g)
      cases a <;> simp [nearL,ren,sh] at r ⊢ <;> split_ifs <;> omega
  intro l t
  rcases List.mem_append.mp t with t|t
  · exact u _ (List.mem_of_mem_take t)
  exact ok _ _ t

theorem Near.put_ok (u : Near k w) (hp : k+8≤p) (qp : q<p) :
    Near k (put (k+4) w q p) := by
  unfold put;dsimp only
  split
  · rename_i cl
    intro l t
    rcases List.mem_append.mp t with t|t
    · exact u _ t
    obtain ⟨a,g,rfl⟩ := List.mem_map.mp t
    have r := u a (List.mem_of_mem_drop g)
    have := List.length_pos_of_mem g
    have c := cl a g
    cases a <;> simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,nearL,ren,att,names] at r c ⊢ <;> split_ifs <;> omega
  exact u

def narrow (k c : ℕ) (D : Pat) (w : Word) := D++arg 4 (c-3) (c+(k+1)) w

theorem narrow_map {f : ℕ→ℕ} (fix : ∀ x,x≤3 → f x=x) (up : ∀ x,c≤x → f x=x+d)
    (hc : 8≤c) (s : Near k w) :
    (narrow k c D w).map (mapRow f)=narrow k (c+d) (D.map (mapRow f)) w := by
  suffices ∀ i,c≤ i → (arg 4 (c-3) i w).map (mapRow f)=arg 4 (c+d-3) (i+d) w by
    rw [narrow,narrow,List.map_append,this _ (by omega),Nat.add_right_comm c (k+1)]
  have co (x : ℕ) (hx : 7≤x) : f (addr 4 (c-3) x)=addr 4 (c+d-3) x := by
    unfold addr;rw [if_neg (by omega),if_neg (by omega),up _ (by omega)];omega
  induction w with
  | nil => intros;rfl
  | cons l w ih =>
    intro i hi
    have z := s l (by simp)
    simp only [arg,List.map_cons,ih (fun _ u=>s _ (List.mem_cons_of_mem _ u)) (i+1) (by omega),
      show i+1+d=i+d+1 by omega]
    congr 1
    cases l with
    | root => exact False.elim z
    | ptr p =>
      simp [letter,pt,mapRow,fix,co p (by unfold nearL at z;simp at z;omega),
        up i hi,up (i+1) (by omega)];omega
    | pair q p =>
      simp only [nearL] at z
      simp [letter,face,mapRow,fix,co p (by omega),co q (by omega),
        up i hi,up (i+1) (by omega)];omega

theorem narrow_safe (bc : b≤c) (hc : 8≤c) (s : Near k w) (a : Safe h b D) :
    Safe h b (narrow k c D w) := by
  intro r hr
  rcases List.mem_append.mp hr with hr|hr
  · exact a _ hr
  suffices ∀ i,c≤ i → Safe h b (arg 4 (c-3) i w) from this _ (by omega) _ hr
  clear * - s hc bc
  induction w with
  | nil => simp [Safe,arg]
  | cons l w ih =>
    intro i hi r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · have z := s l (by simp)
      cases l with
      | root => exact False.elim z
      | ptr | pair =>
        simp only [nearL] at z
        simp [letter,pt,face,suitable,addr];split_ifs <;> omega
    exact ih (fun _ u=>s _ (List.mem_cons_of_mem _ u)) (i+1) (by omega) _ hr

def sendNear (k m : ℕ) : Word := .ptr 7 :: List.replicate (count m+1) (.pair 7 (k+8))

theorem send_ok (k m) : Near k (sendNear k m) := by
  intro l r
  rcases List.mem_cons.mp r with rfl|r
  · exact .inl rfl
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp r
  exact ⟨.inl rfl,by omega,le_rfl⟩

theorem send_eq (k) (hc : 8≤c) (U D : Pat) (m) :
    U++narrow k c D (sendNear k m)=run (U++D) c (c+(k+1)) [] (count m) := by
  have g := batch_arg 4 (c-3) 7 (k+8) (count m+1)
  have x : addr 4 (c-3) 7=c := by simp [addr];omega
  have y : addr 4 (c-3) (k+8)=c+(k+1) := by unfold addr;split <;> omega
  rw [x,y] at g
  simp only [narrow,sendNear,arg,letter,x,g,run,List.append_assoc,List.singleton_append]

theorem padding (ad : U.length+1=c) (hc : 8≤c) (sz : D.length=k+1) :
    ∃ V B : Pat,V.length+1=c-3 ∧ B.length=k+4 ∧
      ∀ w,U++narrow k c D w=draw V 4 (c-3) B w := by
  refine ⟨U.take (c-4),U.drop (c-4)++D,by rw [List.length_take];omega,
    by rw [List.length_append,List.length_drop];omega,fun w=>?_⟩
  have l : (U.drop (c-4)++D).length=k+4 := by rw [List.length_append,List.length_drop];omega
  simp only [draw,mix,l,show c-3+(k+4)=c+(k+1) by omega,narrow,←List.append_assoc,List.take_append_drop]

theorem narrow_internal (ad : U.length+1=c) (hc : 8≤c) (sz : D.length=k+1)
    (g : Near k (w++[.ptr p])) (hp : k+8≤p)
    (v : Valid (U++narrow k c D (w++[.ptr p]))) (s : Stable (U++narrow k c D (w++[.ptr p]))) :
    Branch (U++narrow k c D (w++[.ptr p])) (fun m=>U++narrow k c D (rep (k+4) w p m)) := by
  obtain ⟨V,B,a,l,e⟩ := padding ad hc sz
  simp only [e] at v s ⊢
  simpa only [l] using internalKeys (U:=V) (h:=4) (b:=c-3) (D:=B) (p:=p) (w:=w)
    ⟨by decide,by omega,by omega,a,g.legal,v,s⟩ (by omega)

theorem narrow_pair (ad : U.length+1=c) (hc : 8≤c) (sz : D.length=k+1)
    (g : Near k (w++[.pair q p])) (hp : k+8≤p)
    (v : Valid (U++narrow k c D (w++[.pair q p]))) (s : Stable (U++narrow k c D (w++[.pair q p]))) :
    Branch (U++narrow k c D (w++[.pair q p])) (fun _=>U++narrow k c D (put (k+4) w q p)) := by
  obtain ⟨V,B,a,l,e⟩ := padding ad hc sz
  simp only [e] at v s ⊢
  simpa only [l] using pairKeys (U:=V) (h:=4) (b:=c-3) (D:=B) (q:=q) (p:=p) (w:=w)
    ⟨by decide,by omega,by omega,a,g.legal,v,s⟩ (by omega)

#print axioms Near.legal
#print axioms Near.left
#print axioms Near.rep_ok
#print axioms Near.put_ok
#print axioms narrow_map
#print axioms narrow_safe
#print axioms send_ok
#print axioms send_eq
#print axioms padding
#print axioms narrow_internal
#print axioms narrow_pair
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
