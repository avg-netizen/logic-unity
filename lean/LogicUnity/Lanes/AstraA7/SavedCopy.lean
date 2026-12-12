import LogicUnity.Lanes.AstraA7.SavedWord
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}

structure Branch (P : Pat) (Q : ℕ→Pat) : Prop where
  call : ∀ m, Relation.TransGen (RawCallOrder.StepR rawStep) (Q m) P
  iff_rank : Ranked P ↔ ∀ m, Ranked (Q m)

theorem Branch.post {P : Pat} {Q : ℕ→Pat} (r : Branch P Q)
    (v : Valid P) (s : Stable P) (m) : Valid (Q m) ∧ Stable (Q m) := by
  have go : ∀ T, Relation.TransGen (RawCallOrder.StepR rawStep) T P → Valid T ∧ Stable T := by
    intro T e
    induction e using Relation.TransGen.head_induction_on with
    | single step => exact ⟨raw_call_valid v step.choose_spec,raw_stable v s step⟩
    | head step _ ih => exact ⟨raw_call_valid ih.1 step.choose_spec,raw_stable ih.1 ih.2 step⟩
  exact go _ (r.call m)

theorem limit_branch {P : Pat} {Q : ℕ→Pat}
    (e : ∀ m, rawStep P m=some (Q m)) : Branch P Q := by
  have ca : case P=.limit := by
    have t := e 1
    cases c : case P <;> simp [rawStep,c] at t ⊢
  refine ⟨fun m=>.single ⟨m,e m⟩,?_⟩
  simp only [rawStep,ca] at e
  constructor
  · rintro ⟨_,a⟩ m
    obtain ⟨β,_,b⟩ := below_E m ca (e m) a
    exact ⟨β,b⟩
  · intro r
    unfold Ranked at r
    choose f hf using r
    exact ⟨_,.lim f Q ca e hf⟩

variable {a c : ℕ}
private theorem to_pair {Z : Pat} (v : Valid (Z++[face a b c])) (s : Stable Z)
    (_ha : 3<a) :
    case (Z++[face a b c])=.M ∧
    M (Z++[face a b c])=some (Z++[Stages.pair a b c]) := by
  have z : Z.length≠1 := by
    have := v.starts.length_le
    change 2≤_ at this
    have lc : c=Z.length+1 := (rowAt_last v).own
    have inc := (rowAt_last v).increasing
    simp [face,Increasing,List.pairwise_cons] at inc;omega
  have cp : copied (Z++[face a b c])=some (Z++[Stages.pair a b c]) := by
    obtain ⟨D,rfl⟩ := (v.dropLast (by simp;have := v.base_len; simp at this;omega)).starts
      |> fun h => (show base<+:Z by simpa using h)
    apply copied_block (pre:=[([0,1,2],1)]) (blk:=[([0,1,2,3],1)]) (mid:=D)
      (t:=[0,1,2,3,a,b,c,c+1]) (l:=4) (by simp) rfl rfl (by simp;omega)
    simp [optMap,ap,apEntry,fromEnd,Stages.pair,show c+3-2=c+1 by omega]
  constructor
  · rw [Raw.case,if_neg (by simp;omega),cp,if_neg (by simp)]
    unfold face
    rw [kind_concat z]
    simp
  simpa [Packets.attach,Packets.faces,Stages.pair,suitable] using Packets.M_attach v s cp


theorem face_branch {S : Pat} (split : Z=U++S) (ad : U.length+1=b)
    (ha : 3<a) (ab : a<b) (bn : b<n) (ln : Z.length+1=n)
    (v : Valid (Z++[face a b n])) (s : Stable (Z++[face a b n]))
    (safe : ∀ r∈S, suitable r.1=true → b≤gapHi r)
    (Q : Pat) (yes : Gap a b S → Q=Z++S.map (mapRow (att a b S.length)))
    (no : ¬Gap a b S → Q=Z) : Branch (Z++[face a b n]) (fun _=>Q) := by
  have st := stable_prefix v s (List.prefix_append ..)
  obtain ⟨ca,ma⟩ := to_pair v st ha
  let t := Stages.pair a b n
  have vp : Valid (Z++[t]) := M_valid v ma
  have head : 3≤hd t := ha.le
  have span : spanRows Z t=S := by
    rw [spanRows,split,show cutLo t-1=U.length by change b-1=_;omega,List.drop_left,
      show cutHi t-cutLo t=S.length by change n-b=_;rw [split,List.length_append] at ln;omega,
      List.take_length]
  have one : RawCallOrder.StepR rawStep (Z++[t]) (Z++[face a b n]) :=
    ⟨0,by simp only [rawStep,ca];exact ma⟩
  have first : Ranked (Z++[face a b n]) ↔ Ranked (Z++[t]) :=
    exists_congr fun _=>AstraA6.moves_rank_iff (k:=1) (by rw [moves,if_pos ca,ma];rfl)
  suffices e : rawStep (Z++[t]) 0=some Q ∧ (Ranked (Z++[t]) ↔ Ranked Q) from
    ⟨fun _=>.head ⟨0,e.1⟩ (.single one),by simpa using first.trans e.2⟩
  by_cases g : Gap a b S
  · have vz := vp.prefix (List.prefix_of_prefix_length_le vp.starts (List.prefix_append ..)
      (by change 2≤Z.length;omega)) (List.prefix_append ..)
    have bd := valid_suffix_bounds vz split ad
    have len : n-b=S.length := by rw [split,List.length_append] at ln;omega
    have cp : copied (Z++[t])=some Q := by
      rw [yes g,copied_form vp head,span,←len]
      suffices u : optMap (remap t) S=some (S.map (mapRow (att a b (n-b)))) by rw [u];rfl
      apply optMap_eq_map
      intro r hr
      unfold remap t Stages.pair
      simp only [RawPairEncoding.ap_pair (show b≠0 by omega)]
      rw [optMap_eq_map (g:=att a b (n-b)) (fun x hx=>
        RawPairEncoding.apEntry_pair_keep ab bn (by have := bd r hr x hx;omega) (g _ hr _ hx))]
      rfl
    have cb := high_case vp head (fits_of_copy vp head (by simp [cp]))
    have mb := Five.scheduled vp st cp (by
      intro r hr su mv
      rw [span] at hr
      exact False.elim (not_lt.mpr (safe _ hr su) mv.2))
    exact ⟨by simp [rawStep,cb,mb],exists_congr fun _=>
      AstraA6.moves_rank_iff (k:=1) (by rw [moves,if_pos cb,mb];rfl)⟩
  · have cp : copied (Z++[t])=none := by
      by_contra bad
      have f := fits_of_copy vp head bad
      rw [span] at f
      apply g
      intro r hr x hx
      obtain ⟨_,e⟩ := f r hr x hx
      by_contra missing
      rw [show apEntry t.1 t.2 x=none from
        RawPairEncoding.apEntry_pair_none bn (show a<x by omega) (by omega)] at e
      contradiction
    have cb : case (Z++[t])=.del := by simp [Raw.case,cp,show Z.length+1≠2 by omega]
    rw [no g]
    refine ⟨by simp [rawStep,cb],?_⟩
    suffices eq : Ranked (Z++[t]) ↔ Ranked (Z++[t]).dropLast by simpa using eq
    apply exists_congr
    intro α
    constructor
    · intro e
      cases e
      case del _ r => exact r
      all_goals simp_all
    exact fun r=>.del cb r

def body (h b : ℕ) : Pat :=
  [pt h b,face h b (b+1),row h b (b+1) (b+2) .root]

def chunk (h b : ℕ) (w : Word) := body h b ++ arg h b (b+3) w
def showAt (U : Pat) (h b : ℕ) (w : Word) := U++chunk h b w

@[simp] theorem clen (h b : ℕ) (w : Word) : (chunk h b w).length=3+w.length := by
  simp [chunk,body];omega

theorem snoc (U : Pat) (h b : ℕ) (w : Word) (l : L) :
    showAt U h b (w++[l])=showAt U h b w++[letter h b (b+3+w.length) l] := by
  simp [showAt,chunk,append,arg]

structure Fit (U : Pat) (h b : ℕ) (w : Word) : Prop where
  pos : 3<h
  lt : h<b
  atU : U.length+1=b
  letters : Legal w
  v : Valid (showAt U h b w)
  s : Stable (showAt U h b w)

theorem whole {H : ℕ} {f : ℕ→ℕ} (s : Legal w)
    (fix : ∀ x,x≤3 → f x=x) (fh : f h=H) (up : ∀ x,b≤x → f x=x+k) :
    (chunk h b w).map (mapRow f)=chunk H (b+k) w := by
  have a : (arg h b (b+3) w).map (mapRow f)=arg H (b+k) (b+3+k) (w.map (ren id)) := by
    apply map_arg fix (fun x t=>up x (by omega)) _ s
    intro x hx
    unfold addr
    simp only [id]
    split
    · exact fh
    rw [up _ (by omega)];omega
  have rid : ren id=id := funext fun l=>RawPairWords.ren_id_of (fun _=>rfl) l
  simp [chunk,a,rid,body,mapRow,pt,face,row,fix,fh,up b le_rfl,up (b+1) (by omega),
    up (b+2) (by omega),up (b+2+1) (by omega),show b+3+k=b+k+3 by omega]
  omega


def push (U : Pat) (h b : ℕ) (w : Word) := showAt U h b w
def top (b : ℕ) (w : Word) := b+3+w.length
def saved (U : Pat) (h b : ℕ) (w : Word) (m : ℕ) :=
  U++copies b (chunk h b w) (count m)
def last (b : ℕ) (w : Word) (m : ℕ) := b+(3+w.length)*count m

theorem shift_eq (t : Fit U h b (w++[.ptr 4])) (m) :
    rawStep (showAt U h b (w++[.ptr 4])) m=
      some (showAt (saved U h b w m) h (last b w m) w) := by
  have hh := t.pos
  have hb := t.lt
  have ad := t.atU
  have z := t.v
  rw [snoc] at z ⊢
  change Valid (showAt U h b w++[pt b (top b w)]) at z
  erw [(node_run (p:=b) (by omega) z m).2]
  rw [showAt,show b-1=U.length by omega,List.take_left,List.drop_left,←count_eq,
    RawTransientClosure.copies,whole (H:=h) (h:=h) (b:=b) (f:=sh b ((chunk h b w).length*count m)) (k:=(chunk h b w).length*count m) t.letters.left (by intros;unfold sh;split <;> omega)
      (if_pos hb) (fun _ hx=>if_neg (not_lt.mpr hx)),clen]
  simp [showAt,saved,last,List.append_assoc]

theorem shift_frame (t : Fit U h b (w++[.ptr 4])) :
    Branch (showAt U h b (w++[.ptr 4]))
      (fun m=>showAt (saved U h b w m) h (last b w m) w) := by
  exact limit_branch (shift_eq t)

theorem move_frame (t : Fit U h b (w++[.pair 3 4])) :
    Branch (showAt U h b (w++[.pair 3 4]))
      (fun _=>showAt (push U h b w) b (top b w) w) := by
  have hh := t.pos
  have hb := t.lt
  have ad := t.atU
  have z := t.v
  have u := t.s
  rw [snoc] at z u ⊢
  apply face_branch (Z:=showAt U h b w) (a:=h) (b:=b) (n:=top b w)
    (S:=chunk h b w) rfl ad hh hb (by unfold top;omega)
    (by simp only [showAt,List.length_append,clen,top];omega) z u
  · intro r hr su
    rcases List.mem_append.mp hr with hr|hr
    · simp [body] at hr
      rcases hr with rfl|rfl|rfl <;> simp [pt,face,row,suitable,gapHi] at *
    simp [dry t.letters.left _ hr] at su
  · intro _
    rw [whole (H:=b) (k:=(chunk h b w).length) t.letters.left
      (by intros;unfold att;split_ifs <;> omega) (by simp [att,hb])
      (by intros;unfold att;split_ifs <;> omega),clen,
      show b+(3+w.length)=top b w by unfold top;omega]
    rfl
  intro g
  exfalso
  apply g
  have cl : Clear 3 4 w := by intro l hl x hx;omega
  have r : Gap h b (arg h b (b+3) w) :=
    (gap_iff hh.le hb (q:=3) (p:=4) le_rfl (by decide) (i:=b+3)
      (by change b≤_;omega) t.letters.left).mpr cl
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · simp [body] at hx
    rcases hx with rfl|rfl|rfl <;> simp [pt,face,row] <;> omega
  exact r _ hx

theorem repeat_arg (hh : 3≤h) (hb : h<b) (hp : 7≤p) (s : Legal w) (k) :
    copies (addr h b p) (arg h b (addr h b p) w) k =
    arg h b (addr h b p) (blocks p w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have lo : b<addr h b p := by unfold addr;split <;> omega
    rw [RawTransientClosure.copies,ih,blocks,append,RawPairWords.blocks_len,length]
    congr 1
    apply map_arg (f:=sh (addr h b p) (w.length*k)) (by intros;unfold sh;split <;> omega) (fun _ hx=>if_neg (not_lt.mpr hx)) _ s
    intro x hx
    unfold slot at hx
    unfold sh addr
    split_ifs <;> omega

def front (U : Pat) (h b : ℕ) (w : Word) (p : ℕ) := showAt U h b (w.take (p-7))

theorem cut_arg (ad : U.length+1=b) (hp : 7≤p) (le : addr h b p≤(showAt U h b w).length) :
    (front U h b w p).length+1=addr h b p ∧
    showAt U h b w=front U h b w p++arg h b (addr h b p) (w.drop (p-7)) := by
  have addr_eq : addr h b p=b+(p-4) := if_neg (by omega)
  simp only [showAt,List.length_append,clen] at le
  constructor
  · simp only [front,showAt,List.length_append,clen,List.length_take];omega
  conv_lhs => rw [←List.take_append_drop (p-7) w]
  simp only [front,showAt,chunk,append,List.append_assoc,
    show b+3+(w.take (p-7)).length=addr h b p by rw [List.length_take];omega]

theorem repeat_eq (t : Fit U h b (w++[.ptr p])) (hp : 7≤p) (m) :
    rawStep (showAt U h b (w++[.ptr p])) m=some (showAt U h b (repeatAt w p m)) := by
  have z := t.v
  have hh := t.pos
  have hb := t.lt
  rw [snoc] at z ⊢
  change Valid (showAt U h b w++[pt (addr h b p) (top b w)]) at z
  obtain ⟨le,e⟩ := node_run (p:=addr h b p) (by unfold addr;split <;> omega) z m
  obtain ⟨adr,split⟩ := cut_arg t.atU hp le
  erw [e,split,show addr h b p-1=(front U h b w p).length by omega,
    List.take_left,List.drop_left,repeat_arg hh.le hb hp (t.letters.left.drop _)]
  have ad := t.atU
  simp only [showAt,List.length_append,clen] at le
  simp only [front,showAt,chunk,repeatAt,append,List.append_assoc,
    show b+3+(w.take (p-7)).length=addr h b p by rw [List.length_take];unfold addr at *;split_ifs at * <;> omega]


theorem repeat_step (t : Fit U h b (w++[.ptr p])) (hp : 7≤p) :
    Branch (showAt U h b (w++[.ptr p])) (fun m=>showAt U h b (repeatAt w p m)) := by
  exact limit_branch (repeat_eq t hp)

theorem attach_step (t : Fit U h b (w++[.pair q p])) (hp : 7≤p) :
    Branch (showAt U h b (w++[.pair q p])) (fun _=>showAt U h b (attachAt w q p)) := by
  have z := t.v
  have u := t.s
  have hh := t.pos
  have hb := t.lt
  obtain ⟨hq,qp,_⟩ : slot q ∧ q<p ∧ _ := t.letters _ (List.mem_append_right _ (List.mem_singleton_self _))
  unfold slot at hq
  have low : 3<addr h b q := by unfold addr;split <;> omega
  have lt := (mono hb (by omega : 3≤q) (by omega : 3≤p)).mpr qp
  rw [snoc] at z u ⊢
  have ad := t.atU
  have ln : (showAt U h b w).length+1=top b w := by
    simp only [showAt,List.length_append,clen,top];omega
  have bn : addr h b p<top b w := by
    have inc := (rowAt_last z).increasing
    simp [letter,face,Increasing,List.pairwise_cons,top] at inc ⊢
    omega
  obtain ⟨adr,split⟩ := cut_arg (h:=h) (w:=w) ad hp (by omega)
  let S := w.drop (p-7)
  have s : Legal S := t.letters.left.drop _
  have eq := gap_iff hh.le hb (show 3≤q by omega) qp le_rfl s
  apply face_branch split adr low lt bn ln z u
  · intro r hr su; simp [dry s r hr] at su
  · intro g
    have cl := eq.mp g
    change showAt U h b (if Clear q p S then _ else _) = _
    rw [if_pos cl,length, map_arg (H:=h) (B:=b) (g:=att q p S.length) (d:=S.length)
      (by intros;unfold att;split_ifs <;> omega)
      (by intros;unfold att S;split_ifs <;> omega) _ s]
    · simp only [showAt,chunk,append,List.append_assoc]
      have x : addr h b p=b+(p-4) := if_neg (by omega)
      simp only [top] at bn
      rw [show b+3+w.length=addr h b p+S.length by unfold S;rw [List.length_drop];omega]
    intro x hx
    unfold slot at hx
    have xq := mono hb (show 3≤x by omega) (show 3≤q by omega)
    have xp := mono hb (show 3≤x by omega) (show 3≤p by omega)
    unfold att
    simp only [xq,xp,S]
    split_ifs <;> unfold addr <;> split_ifs <;> omega
  intro g
  change showAt U h b (if Clear q p S then _ else _) = _
  rw [if_neg (mt eq.mpr g)]

#print axioms Branch.post
#print axioms limit_branch
#print axioms face_branch
#print axioms clen
#print axioms snoc
#print axioms whole
#print axioms shift_eq
#print axioms shift_frame
#print axioms move_frame
#print axioms repeat_arg
#print axioms cut_arg
#print axioms repeat_eq
#print axioms repeat_step
#print axioms attach_step
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
