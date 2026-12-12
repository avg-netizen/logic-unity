import LogicUnity.Lanes.AstraA7.SavedEscape

/-! A frame of arbitrary width. The entire interval D, including any older
frames it contains, is a parameter. Only the leading name is public. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}

namespace Tower
variable {D : Pat} {d : ℕ}

def localL (d : ℕ) : L → Prop
  | .root => False
  | .ptr p => p=4 ∨ d+4≤p
  | .pair q p => (q=4 ∨ d+4≤q) ∧ q<p ∧ d+4≤p

def Local (d : ℕ) (w : Word) := ∀ l∈w,localL d l

def word (d : ℕ) (w : Word) : Word := List.replicate (d-3) .root ++ w

def rep (d : ℕ) (w : Word) (p m : ℕ) :=
  w.take (p-(d+4))++blocks p (w.drop (p-(d+4))) (2^(m+1))

def put (d : ℕ) (w : Word) (q p : ℕ) :=
  let S := w.drop (p-(d+4))
  if Clear q p S then w++S.map (ren (att q p S.length)) else w

theorem Local.legal (u : Local d w) (hd : 3≤d) : Legal w := by
  intro l hl
  have := u _ hl
  cases l <;> simp [localL,Saved.legal,slot] at * <;> omega

theorem Local.left (u : Local d (w++v)) : Local d w :=
  fun _ a=>u _ (List.mem_append_left _ a)

theorem rep_eq (hd : 3≤d) (hp : d+4≤p) (w m) :
    word d (rep d w p m)=repeatAt (word d w) p m := by
  unfold word rep repeatAt
  rw [List.take_append,List.take_of_length_le (show (List.replicate (d-3) L.root).length≤p-7 by simp;omega),
    List.drop_append,List.drop_of_length_le (show (List.replicate (d-3) L.root).length≤p-7 by simp;omega),List.nil_append,
    List.length_replicate,show p-7-(d-3)=p-(d+4) by omega,List.append_assoc]

theorem put_eq (hd : 3≤d) (hp : d+4≤p) (w q) :
    word d (put d w q p)=attachAt (word d w) q p := by
  unfold word put attachAt
  rw [List.drop_append,List.drop_of_length_le (show (List.replicate (d-3) L.root).length≤p-7 by simp;omega),List.nil_append,
    List.length_replicate,show p-7-(d-3)=p-(d+4) by omega]
  dsimp only
  split <;> simp [List.append_assoc, *]

theorem Local.rep_ok (u : Local d w) (hp : d+4≤p) (m) : Local d (rep d w p m) := by
  have ok (k) : Local d (blocks p (w.drop (p-(d+4))) k) := by
    induction k with
    | zero => simp [Local,blocks]
    | succ k ih =>
      intro l t
      rcases List.mem_append.mp t with t|t
      · exact ih _ t
      obtain ⟨a,g,rfl⟩ := List.mem_map.mp t
      have r := u a (List.mem_of_mem_drop g)
      cases a <;> simp [localL,ren,sh] at r ⊢ <;> split_ifs <;> omega
  intro l t
  rcases List.mem_append.mp t with t|t
  · exact u _ (List.mem_of_mem_take t)
  exact ok _ _ t

theorem Local.put_ok (u : Local d w) (hp : d+4≤p) (qp : q<p) :
    Local d (put d w q p) := by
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
    cases a <;> simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,localL,ren,att,names] at r c ⊢ <;> split_ifs <;> omega
  exact u

def block (b : ℕ) (D : Pat) (w : Word) := D++arg 3 b (b+D.length) w
def render (U : Pat) (b : ℕ) (D : Pat) (w : Word) := U++block b D w

@[simp] theorem block_length (b D w) : (block b D w).length=D.length+w.length := by
  simp [block]

structure Ready (U : Pat) (b : ℕ) (D : Pat) (w : Word) : Prop where
  pos : 3<b
  wide : 3≤D.length
  atU : U.length+1=b
  letters : Local D.length w
  v : Valid (render U b D w)
  s : Stable (render U b D w)

theorem snoc (U b D w l) :
    render U b D (w++[l])=render U b D w++[letter 3 b (b+D.length+w.length) l] := by
  simp [render,block,append,arg]

theorem cut (ad : U.length+1=b) (hp : D.length+4≤p) (le : addr 3 b p≤(render U b D w).length) :
    let P := render U b D (w.take (p-(D.length+4)))
    P.length+1=addr 3 b p ∧
    render U b D w=P++arg 3 b (addr 3 b p) (w.drop (p-(D.length+4))) := by
  intro P
  have ax : addr 3 b p=b+(p-4) := if_neg (by omega)
  simp only [render,List.length_append,block_length] at le
  constructor
  · simp only [P,render,List.length_append,block_length,List.length_take];omega
  conv_lhs => rw [←List.take_append_drop (p-(D.length+4)) w]
  simp only [P,render,block,append,List.append_assoc,
    show b+D.length+(w.take (p-(D.length+4))).length=addr 3 b p by rw [List.length_take];omega]

theorem internal (t : Ready U b D (w++[.ptr p])) (hp : D.length+4≤p) :
    Branch (render U b D (w++[.ptr p])) (fun m=>render U b D (rep D.length w p m)) := by
  apply limit_branch
  intro m
  have z := t.v
  have hd := t.wide
  have hb := t.pos
  rw [snoc] at z ⊢
  change Valid (render U b D w++[pt (addr 3 b p) (b+D.length+w.length)]) at z
  obtain ⟨le,e⟩ := node_run (p:=addr 3 b p) (by unfold addr;split <;> omega) z m
  obtain ⟨adr,split⟩ := cut t.atU hp le
  erw [e,split,show addr 3 b p-1=(render U b D (w.take (p-(D.length+4)))).length by omega,
    List.take_left,List.drop_left]
  have ad := t.atU
  simp only [render,List.length_append,block_length] at le
  rw [repeat_arg le_rfl hb (by omega : 7≤p) ((t.letters.left.legal hd).drop _)]
  simp only [render,block,rep,append,List.append_assoc,
    show b+D.length+(w.take (p-(D.length+4))).length=addr 3 b p by
      rw [List.length_take];unfold addr at *;split_ifs at * <;> omega]

theorem pair (t : Ready U b D (w++[.pair q p])) (hp : D.length+4≤p) :
    Branch (render U b D (w++[.pair q p])) (fun _=>render U b D (put D.length w q p)) := by
  have z := t.v
  have u := t.s
  have hb := t.pos
  have hd := t.wide
  obtain ⟨hq,qp,_⟩ : (q=4 ∨ D.length+4≤q) ∧ q<p ∧ _ :=
    t.letters _ (List.mem_append_right _ (List.mem_singleton_self _))
  have low : 3<addr 3 b q := by unfold addr;split <;> omega
  have lt := (mono hb (by omega : 3≤q) (by omega : 3≤p)).mpr qp
  rw [snoc] at z u ⊢
  have ad := t.atU
  have ln : (render U b D w).length+1=b+D.length+w.length := by
    simp only [render,List.length_append,block_length];omega
  have bn : addr 3 b p<b+D.length+w.length := by
    have inc := (rowAt_last z).increasing
    simp [letter,face,Increasing,List.pairwise_cons] at inc;omega
  obtain ⟨adr,split⟩ := cut (w:=w) ad hp (by omega)
  let S := w.drop (p-(D.length+4))
  have s : Legal S := (t.letters.left.legal hd).drop _
  have eq := gap_iff le_rfl hb (show 3≤q by omega) qp le_rfl s
  apply face_branch split adr low lt bn ln z u
  · intro r hr su; simp [dry s r hr] at su
  · intro g
    have cl := eq.mp g
    change render U b D (if Clear q p S then _ else _) = _
    rw [if_pos cl,length, map_arg (H:=3) (B:=b) (g:=att q p S.length) (d:=S.length)
      (by intros;unfold att;split_ifs <;> omega)
      (by intros;unfold att S;split_ifs <;> omega) _ s]
    · simp only [render,block,append,List.append_assoc]
      have x : addr 3 b p=b+(p-4) := if_neg (by omega)
      rw [show b+D.length+w.length=addr 3 b p+S.length by unfold S;rw [List.length_drop];omega]
    intro x hx
    unfold slot at hx
    have xq := mono hb (show 3≤x by omega) (show 3≤q by omega)
    have xp := mono hb (show 3≤x by omega) (show 3≤p by omega)
    unfold att
    simp only [xq,xp,S]
    split_ifs <;> unfold addr <;> split_ifs <;> omega
  intro g
  change render U b D (if Clear q p S then _ else _) = _
  rw [if_neg (mt eq.mpr g)]


def offset (D : Pat) (w : Word) (m : ℕ) := (D.length+w.length)*count m
def earlier (U : Pat) (b : ℕ) (D : Pat) (w : Word) (m : ℕ) :=
  U++copies b (block b D w) (count m)
def later (b : ℕ) (D : Pat) (w : Word) (m : ℕ) :=
  D.map (mapRow (sh b (offset D w m)))

theorem external (t : Ready U b D (w++[.ptr 4])) :
    Branch (render U b D (w++[.ptr 4])) (fun m=>
      render (earlier U b D w m) (b+offset D w m) (later b D w m) w) := by
  apply limit_branch
  intro m
  have hb := t.pos
  have ad := t.atU
  have z := t.v
  rw [snoc] at z ⊢
  change Valid (render U b D w++[pt b (b+D.length+w.length)]) at z
  erw [(node_run (p:=b) hb.le z m).2]
  rw [render,show b-1=U.length by omega,List.take_left,List.drop_left,←count_eq,
    RawTransientClosure.copies,block_length]
  let k := offset D w m
  have a : (arg 3 b (b+D.length) w).map (mapRow (sh b k))=
      arg 3 (b+k) (b+D.length+k) (w.map (ren id)) := by
    apply map_arg (f:=sh b k) (by intros;unfold sh;split <;> omega) (fun _ t=>if_neg (by omega))
      _ (t.letters.left.legal t.wide)
    intro x hx
    simp only [id]
    unfold addr sh
    split_ifs <;> omega
  have rid : ren id=id := funext fun l=>RawPairWords.ren_id_of (fun _=>rfl) l
  change some (U++(copies b (block b D w) (count m)++(block b D w).map (mapRow (sh b k))))=_
  simp only [render,block,List.map_append,a,rid,List.map_id,earlier,later,List.length_map,
    show b+D.length+k=b+k+D.length by omega,List.append_assoc]
  rfl

#print axioms Local.legal
#print axioms Local.left
#print axioms rep_eq
#print axioms put_eq
#print axioms Local.rep_ok
#print axioms Local.put_ok
#print axioms block_length
#print axioms snoc
#print axioms cut
#print axioms internal
#print axioms pair
#print axioms external
end Tower
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
