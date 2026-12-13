import LogicUnity.Lanes.AstraA7.StemReturn

/-! At the earlier cut a retained face is a key. The only other addresses
in the newly opened suffix are internal to the word. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
open Tree
variable {h b c d m n p q i : ℕ} {U V W D E F P : Pat} {w v : Word} {l : L}

def keysAt (d : ℕ) (w : Word) :=
  Legal w ∧ ∀ l∈w, l=key ∨ ∀ x∈names l,d+4≤x

theorem keysAt.left (s : keysAt d (w++v)) : keysAt d w :=
  ⟨s.1.left,fun _ t=>s.2 _ (List.mem_append_left _ t)⟩

theorem keysAt.lifted (s : keysAt d w) (a : v <:+ w) {f : ℕ→ℕ}
    (fix : ∀ x,x≤4 → f x=x) (up : ∀ x,x≤f x) :
    ∀ l∈v.map (ren f), l=key ∨ ∀ x∈names l,d+4≤x := by
  intro l hl
  obtain ⟨z,r,rfl⟩ := List.mem_map.mp hl
  rcases s.2 z (a.subset r) with rfl|g
  · left;simp [ren,key,fix]
  right
  rw [RawPairWords.names_ren]
  intro x t
  obtain ⟨y,yv,rfl⟩ := List.mem_map.mp t
  exact le_trans (g _ yv) (up _)

theorem keysAt.repeat (s : keysAt d w) (hd : 3≤d) (hp : d+4≤p) (m) :
    keysAt d (rep d w p m) := by
  refine ⟨?_,?_⟩
  · have ok (k) : Legal (blocks p (w.drop (p-(d+4))) k) := by
      induction k with
      | zero => simp [Legal,blocks]
      | succ k ih =>
        intro l t
        rcases List.mem_append.mp t with t|t
        · exact ih _ t
        exact transport (s.1.drop _) (f:=sh p _) (by intro;unfold sh;split <;> omega)
          (by unfold slot sh;intros;split <;> omega)
          (by unfold sh;intros;split_ifs <;> omega) _ t
    intro l t
    rcases List.mem_append.mp t with t|t
    · exact s.1 _ (List.mem_of_mem_take t)
    exact ok _ _ t
  intro l t
  rcases List.mem_append.mp t with t|t
  · exact s.2 _ (List.mem_of_mem_take t)
  generalize 2^(m+1)=k at t
  induction k with
  | zero => simp [blocks] at t
  | succ k ih =>
    rcases List.mem_append.mp t with t|t
    · exact ih t
    exact s.lifted (List.drop_suffix _ _) (f:=sh p _)
      (by intros;unfold sh;split <;> omega) (by intro;unfold sh;split <;> omega) l t

theorem keysAt.put (s : keysAt d w) (hd : 3≤d) (hq : d+4≤q) (qp : q<p) :
    keysAt d (Tower.put d w q p) := by
  unfold Tower.put
  dsimp only
  split
  · rename_i clear
    constructor
    · intro l hl
      rcases List.mem_append.mp hl with t|t
      · exact s.1 _ t
      apply transport (s.1.drop _) (f:=att q p _) _ _ _ _ t
      · intro;unfold att;split_ifs <;> omega
      · unfold slot att;intros;split_ifs <;> omega
      · intro r hr x hx y hy xy
        have := clear r hr x hx
        have := clear r hr y hy
        have : 0<(w.drop (p-(d+4))).length := List.length_pos_of_mem hr
        unfold att;split_ifs <;> omega
    intro l hl
    rcases List.mem_append.mp hl with t|t
    · exact s.2 _ t
    exact s.lifted (List.drop_suffix _ _) (f:=att q p _)
      (by intros;unfold att;split_ifs <;> omega) (by intro;unfold att;split_ifs <;> omega) l t
  exact s

def mix (h b : ℕ) (D : Pat) (w : Word) := D++arg h b (b+D.length) w
def draw (U : Pat) (h b : ℕ) (D : Pat) (w : Word) := U++mix h b D w

@[simp] theorem mix_length (h b D w) : (mix h b D w).length=D.length+w.length := by
  simp [mix]

structure FitKeys (U : Pat) (h b : ℕ) (D : Pat) (w : Word) : Prop where
  pos : 3<h
  lt : h<b
  wide : 3≤D.length
  atU : U.length+1=b
  letters : Legal w
  v : Valid (draw U h b D w)
  s : Stable (draw U h b D w)

theorem snoc (U h b D w l) :
    draw U h b D (w++[l])=draw U h b D w++[letter h b (b+D.length+w.length) l] := by
  simp [draw,mix,append,arg]

theorem splitKeys (ad : U.length+1=b) (hp : D.length+4≤p) (le : addr h b p≤(draw U h b D w).length) :
    let P := draw U h b D (w.take (p-(D.length+4)))
    P.length+1=addr h b p ∧
    draw U h b D w=P++arg h b (addr h b p) (w.drop (p-(D.length+4))) := by
  intro P
  have ax : addr h b p=b+(p-4) := if_neg (by omega)
  simp only [draw,List.length_append,mix_length] at le
  constructor
  · simp only [P,draw,List.length_append,mix_length,List.length_take];omega
  conv_lhs => rw [←List.take_append_drop (p-(D.length+4)) w]
  simp only [P,draw,mix,append,List.append_assoc,
    show b+D.length+(w.take (p-(D.length+4))).length=addr h b p by rw [List.length_take];omega]

theorem internalKeys (t : FitKeys U h b D (w++[.ptr p])) (hp : D.length+4≤p) :
    Branch (draw U h b D (w++[.ptr p])) (fun m=>draw U h b D (rep D.length w p m)) := by
  apply limit_branch
  intro m
  have z := t.v
  have hd := t.wide
  have hh := t.pos
  have hb := t.lt
  rw [snoc] at z ⊢
  change Valid (draw U h b D w++[pt (addr h b p) (b+D.length+w.length)]) at z
  obtain ⟨le,e⟩ := node_run (p:=addr h b p) (by unfold addr;split <;> omega) z m
  obtain ⟨adr,split⟩ := splitKeys t.atU hp le
  erw [e,split,show addr h b p-1=(draw U h b D (w.take (p-(D.length+4)))).length by omega,
    List.take_left,List.drop_left]
  have ad := t.atU
  simp only [draw,List.length_append,mix_length] at le
  rw [repeat_arg hh.le hb (by omega : 7≤p) ((t.letters.left).drop _)]
  simp only [draw,mix,rep,append,List.append_assoc,
    show b+D.length+(w.take (p-(D.length+4))).length=addr h b p by
      rw [List.length_take];unfold addr at *;split_ifs at * <;> omega]

theorem pairKeys (t : FitKeys U h b D (w++[.pair q p])) (hp : D.length+4≤p) :
    Branch (draw U h b D (w++[.pair q p])) (fun _=>draw U h b D (put D.length w q p)) := by
  have z := t.v
  have u := t.s
  have hh := t.pos
  have hb := t.lt
  have hd := t.wide
  have qp := (show slot q ∧ q<p ∧ _ from
    t.letters _ (List.mem_append_right _ (List.mem_singleton_self _))).2.1
  have hq : 3≤q := by
    have z := (show slot q ∧ q<p ∧ _ from
      t.letters _ (List.mem_append_right _ (List.mem_singleton_self _))).1
    unfold slot at z;omega
  have low : 3<addr h b q := by unfold addr;split <;> omega
  have lt := (mono hb (by omega : 3≤q) (by omega : 3≤p)).mpr qp
  rw [snoc] at z u ⊢
  have ad := t.atU
  have ln : (draw U h b D w).length+1=b+D.length+w.length := by
    simp only [draw,List.length_append,mix_length];omega
  have bn : addr h b p<b+D.length+w.length := by
    have inc := (rowAt_last z).increasing
    simp [letter,face,Increasing,List.pairwise_cons] at inc;omega
  obtain ⟨adr,split⟩ := splitKeys (h:=h) (w:=w) ad hp (by omega)
  let S := w.drop (p-(D.length+4))
  have s : Legal S := (t.letters.left).drop _
  have eq := gap_iff hh.le hb (show 3≤q by omega) qp le_rfl s
  apply face_branch split adr low lt bn ln z u
  · intro r hr su; simp [dry s r hr] at su
  · intro g
    have cl := eq.mp g
    change draw U h b D (if Clear q p S then _ else _) = _
    rw [if_pos cl,length, map_arg (H:=h) (B:=b) (g:=att q p S.length) (d:=S.length)
      (by intros;unfold att;split_ifs <;> omega)
      (by intros;unfold att S;split_ifs <;> omega) _ s]
    · simp only [draw,mix,append,List.append_assoc]
      have x : addr h b p=b+(p-4) := if_neg (by omega)
      rw [show b+D.length+w.length=addr h b p+S.length by unfold S;rw [List.length_drop];omega]
    intro x hx
    unfold slot at hx
    have xq := mono hb (show 3≤x by omega) (show 3≤q by omega)
    have xp := mono hb (show 3≤x by omega) (show 3≤p by omega)
    unfold att
    simp only [xq,xp,S]
    split_ifs <;> unfold addr <;> split_ifs <;> omega
  intro g
  change draw U h b D (if Clear q p S then _ else _) = _
  rw [if_neg (mt eq.mpr g)]

#print axioms keysAt.left
#print axioms keysAt.lifted
#print axioms keysAt.repeat
#print axioms keysAt.put
#print axioms mix_length
#print axioms snoc
#print axioms splitKeys
#print axioms internalKeys
#print axioms pairKeys
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
