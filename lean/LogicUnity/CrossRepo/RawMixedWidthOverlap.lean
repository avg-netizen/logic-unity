import LogicUnity.CrossRepo.RawParametricOverlap

/-! Unlike a constant-width ribbon, this tape can hold any word
over the widths available at its archive anchor. The exact
two-M bipartition replays the entire word, in order, at a new
receiver. Thus different widths genuinely run in one literal
recursion, rather than being summed as independent callers. -/
namespace LogicUnity.CrossRepo.RawMixedWidthOverlap
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawReplicaSweep RawThreePairFirst
open LogicUnity.Lanes.AstraA7.Resumption LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open scoped Ordinal
private abbrev O := Ordinal.{0}
abbrev R := Row×ℕ
variable {U Z : Pat} {q w h b j : ℕ}


private abbrev marker := RawParametricOverlap.mark
private abbrev buffer := RawParametricOverlap.buffer
abbrev ready := RawParametricOverlap.ready
private abbrev ready_append := @RawParametricOverlap.ready_append

def widthOK (q w : ℕ) : Prop := 3≤w ∧ w≤q
def WordOK (q : ℕ) (W : List ℕ) : Prop := ∀ w∈W,widthOK q w

def letters (q w : ℕ) : Row := (0::List.range' 2 (w-2))++[q]
def ribbon (q w h b j : ℕ) : R :=
  (letters q w++[h,b]++List.range' (b+1) (w-3)++[j,j+1,j+2],w)
def pair (q w h b j : ℕ) : Pat := [marker q j,ribbon q w h b j]

def pairs (q h b k : ℕ) : List ℕ → Pat
  | [] => []
  | w::W => pair q w h b k++pairs q h b (k+2) W

def run (q : ℕ) (U : Pat) (W : List ℕ) : Pat :=
  let h := U.length+1
  let b := h+1
  U++[marker q h]++buffer q b++pairs q h b (h+q) W

private theorem letters_len (ok : widthOK q w) : (letters q w).length=w := by
  have := ok.1
  simp [letters]
  omega

private theorem letters_bound (ok : widthOK q w) {x : ℕ} (m : x∈letters q w) : x≤q := by
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_cons.mp m with rfl|m
    · omega
    obtain ⟨k,_,rfl⟩ := List.mem_range'.mp m
    have := ok.2
    simp at *
    omega
  · obtain rfl := List.mem_singleton.mp m
    omega

private theorem letters_inc (ok : widthOK q w) : Increasing (letters q w) := by
  have lo := ok.1
  have hi := ok.2
  refine List.pairwise_append.mpr ⟨List.pairwise_cons.mpr ⟨?_,List.pairwise_lt_range'⟩,by simp,?_⟩
  · intro x m
    obtain ⟨k,_,rfl⟩ := List.mem_range'.mp m
    omega
  · intro x mx y my
    obtain rfl := List.mem_singleton.mp my
    rcases List.mem_cons.mp mx with rfl|mx
    · omega
    obtain ⟨k,_,rfl⟩ := List.mem_range'.mp mx
    simp at *
    omega
theorem ribbon_len (ok : widthOK q w) : (ribbon q w h b j).1.length=2*w+2 := by
  have wl := letters_len ok
  simp only [ribbon,List.length_append,List.length_cons,List.length_nil,List.length_range',wl]
  have := ok.1
  omega

theorem ribbon_cuts (ok : widthOK q w) :
    cutLo (ribbon q w h b j)=h ∧ cutHi (ribbon q w h b j)=b := by
  have len := letters_len ok
  constructor
  · change (ribbon q w h b j).1.getD ((ribbon q w h b j).1.length-(w+2)) 0=h
    rw [ribbon_len ok,show 2*w+2-(w+2)=(letters q w).length by omega]
    simp only [ribbon,List.append_assoc]
    rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  · change (ribbon q w h b j).1.getD ((ribbon q w h b j).1.length-(w+1)) 0=b
    rw [ribbon_len ok,show 2*w+2-(w+1)=(letters q w).length+1 by omega]
    simp only [ribbon,List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by omega),show (letters q w).length+1-(letters q w).length=1 by omega]
    rfl

private theorem ribbon_last {A : Row} {k : ℕ} (pos : 0<k) (fit : k≤3) :
    fromEnd (A++[j,j+1,j+2]) k=fromEnd [j,j+1,j+2] k := by
  unfold fromEnd
  simp only [List.length_append,List.length_cons,List.length_nil]
  rw [List.getD_append_right _ _ _ _ (by omega),show A.length+3-k-A.length=3-k by omega]

private theorem ribbon_at (ok : widthOK q w) (head : q<h) (hb : h+1=b) (fit : b+(w-3)<j) :
    RowAt (j+1) (ribbon q w h b j) := by
  have len := ribbon_len (h:=h) (b:=b) (j:=j) ok
  have lower := ok.1
  refine ⟨?_,by omega,?_,?_,?_⟩
  · change Increasing (letters q w++[h,b]++List.range' (b+1) (w-3)++[j,j+1,j+2])
    have inc := letters_inc ok
    have lo := ok.1
    have mid : Increasing (letters q w++[h,b]) := by
      refine List.pairwise_append.mpr ⟨inc,by simp [Increasing,List.pairwise_cons];omega,?_⟩
      intro x mx y my
      have lx := letters_bound ok mx
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at my
      rcases my with rfl|rfl <;> omega
    have up : ∀ x∈(letters q w++[h,b] : Row),x≤b := by
      intro x mem
      rcases List.mem_append.mp mem with mem|mem
      · exact (letters_bound ok mem).trans (by omega)
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl|rfl <;> omega
    have tail : ∀ x∈List.range' (b+1) (w-3), b < x ∧ x < j := by
      intro x mem
      obtain ⟨k,_,rfl⟩ := List.mem_range'.mp mem
      simp at *
      omega
    have extended : Increasing ((letters q w++[h,b])++List.range' (b+1) (w-3)) :=
      List.pairwise_append.mpr ⟨mid,List.pairwise_lt_range',fun x mx y my=>
        (up _ mx).trans_lt (tail _ my).1⟩
    refine List.pairwise_append.mpr ⟨extended,by simp [Increasing,List.pairwise_cons],?_⟩
    intro x mx y my
    have lx : x<j := (List.mem_append.mp mx).elim
      (fun z=>(up _ z).trans_lt (by omega)) (fun z=>(tail _ z).2)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at my
    rcases my with rfl|rfl|rfl <;> omega
  · change fromEnd (_++[j,j+1,j+2]) 2=j+1
    rw [ribbon_last (by decide) (by decide)]
    rfl
  · change fromEnd (_++[j,j+1,j+2]) 1=j+1+1
    rw [ribbon_last (by decide) (by decide)]
    rfl
  · change StepAllowed (ribbon q w h b j).1.length w
    rw [len]
    have := ok.1
    simp [StepAllowed];omega


@[simp] theorem pairs_len (q h b : ℕ) (W : List ℕ) (k : ℕ) :
    (pairs q h b k W).length=2*W.length := by
  induction W generalizing k with
  | nil => rfl
  | cons w W ih => simp [pairs,pair,ih];omega

theorem pairs_append (q h b : ℕ) (W V : List ℕ) (k : ℕ) :
    pairs q h b k (W++V)=pairs q h b k W++pairs q h b (k+2*W.length) V := by
  induction W generalizing k with
  | nil => simp [pairs]
  | cons w W ih =>
    rw [List.cons_append,pairs,pairs,ih,List.append_assoc]
    simp only [List.length_cons]
    rw [show k+2+2*W.length=k+2*(W.length+1) by omega]

theorem run_len (a : ready q U) (W : List ℕ) : (run q U W).length=U.length+q+2*W.length := by
  simp only [run,List.length_append,List.length_singleton,RawParametricOverlap.buffer_len a.1,pairs_len]
  have := a.1
  omega

private theorem full_eq (a : ready q U) (W : List ℕ) :
    run q U (W++[w])=run q U W++pair q w (U.length+1) (U.length+2) ((run q U W).length+1) := by
  rw [run_len a W]
  have eq : U.length+1+q+2*W.length=U.length+q+2*W.length+1 := by omega
  simp only [run,pairs_append,List.append_assoc,eq,pairs,List.append_nil]

private theorem extend_state (a : ready q U) {W : List ℕ} (ok : widthOK q w)
    (v : Valid (run q U W)) (s : Stable (run q U W)) :
    Valid (run q U (W++[w])) ∧ Stable (run q U (W++[w])) := by
  let P := run q U W
  let j := P.length+1
  let h := U.length+1
  let b := h+1
  have au : ready q P := by
    simpa only [P,run,List.append_assoc] using
      (ready_append a ([marker q h]++buffer q b++pairs q h b (h+q) W))
  have validZ := valid_snoc v (RawParametricOverlap.mark_at (j:=j) au.1
    (by have := au.2.1;change _<P.length+1;omega))
  have stableZ := RawParametricOverlap.mark_keep au s
  have len : (P++[marker q j]).length+1=j+1 := by simp [j]
  have fit : b+(w-3)<j := by
    have l := run_len a W
    have := a.1
    have := ok.2
    dsimp [b,h,j,P]
    omega
  have row := ribbon_at ok (by have := a.2.1;change _<U.length+1;omega : q<h) (rfl : h+1=b) fit
  rw [full_eq a W]
  change Valid (P++[marker q j,ribbon q w h b j]) ∧ Stable (P++[marker q j,ribbon q w h b j])
  rw [←List.singleton_append,←List.append_assoc]
  exact ⟨valid_snoc validZ (len.symm ▸ row),
    stable_append_unsuitable stableZ (by
      unfold suitable
      rw [ribbon_len ok]
      simp)⟩
private theorem index_at {t : Row} (ht : Increasing t) {k x : ℕ}
    (fit : k<t.length) (e : t.getD k 0=x) : t.idxOf x=k := by
  rw [List.getD_eq_getElem _ _ fit] at e
  have m : x∈t := e ▸ List.getElem_mem _
  have a := List.idxOf_lt_length_of_mem m
  have p := List.getElem_idxOf a
  rcases lt_trichotomy (t.idxOf x) k with lt|eq|gt
  · have v := List.pairwise_iff_getElem.mp ht _ _ a fit lt
    rw [p,e] at v
    omega
  · exact eq
  · have v := List.pairwise_iff_getElem.mp ht _ _ fit a gt
    rw [p,e] at v
    omega

private theorem getD_left {A B : Row} {k : ℕ} (h : k<A.length) :
    (A++B).getD k 0=A.getD k 0 := List.getD_append _ _ _ _ h


private theorem letter_get_last (ok : widthOK q w) :
    (letters q w).getD (w-1) 0=q := by
  let L : Row := 0::List.range' 2 (w-2)
  have lo := ok.1
  have len : L.length=w-1 := by simp [L];omega
  change (L++[q]).getD (w-1) 0=q
  rw [←len,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
  rfl
private theorem wide_ap (ok : widthOK q w) (head : q<h) (hb : h+1=b) (fit : b+(w-3)<j) :
    remap (ribbon q w h b j) (marker q h)=
      some (RawDoubleOverlapPairs.narrowed h b j) := by
  let t := (ribbon q w h b j).1
  have sz := ribbon_len (h:=h) (b:=b) (j:=j) ok
  have row := ribbon_at ok head hb fit
  have cuts := ribbon_cuts (h:=h) (b:=b) (j:=j) ok
  have cl : fromEnd t (w+2)=h := cuts.1
  have ch : fromEnd t (w+1)=b := cuts.2
  have own : fromEnd t 2=j+1 := row.own
  have hd : t.headD 0=0 := rfl
  have qlen := letters_len ok
  have lo := ok.1
  have wq := ok.2
  have g0 : t.getD 0 0=0 := rfl
  have g2 : t.getD 1 0=2 := by
    have nz : 0<w-2 := by omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero nz.ne'
    simp [t,ribbon,letters,hm,List.range'_succ,List.getD]
  have gq : t.getD (w-1) 0=q := by
    change ((letters q w++[h,b]++List.range' (b+1) (w-3))++[j,j+1,j+2]).getD (w-1) 0=q
    simp only [List.append_assoc]
    rw [getD_left (by omega : w-1<(letters q w).length)]
    exact letter_get_last ok
  have gJ : t.getD (2*w-1) 0=j := by
    let A := letters q w++[h,b]++List.range' (b+1) (w-3)
    have len : A.length=2*w-1 := by simp [A,qlen];omega
    change (A++[j,j+1,j+2]).getD (2*w-1) 0=j
    rw [←len,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  have atH : t.getD w 0=h := by
    change t.getD (t.length-(w+2)) 0=h at cl
    have nt : t.length=2*w+2 := sz
    rwa [nt,show 2*w+2-(w+2)=w by omega] at cl
  have atB : t.getD (w+1) 0=b := by
    change t.getD (t.length-(w+1)) 0=b at ch
    have nt : t.length=2*w+2 := sz
    rwa [nt,show 2*w+2-(w+1)=w+1 by omega] at ch
  have nt : t.length=2*w+2 := sz
  have named {k x : ℕ} (hk : k<t.length) (eq : t.getD k 0=x) (small : x<h) : apEntry t w x=some (t.getD (k+w) 0) := by
    have idx := index_at row.increasing hk eq
    have mem : x∈t := by
      rw [List.getD_eq_getElem _ _ hk] at eq
      exact eq ▸ List.getElem_mem _
    rw [apEntry,ch,hd,cl,if_neg (by omega),if_neg (by omega),if_pos small,if_pos mem,idx]
  have p0 : apEntry t w 0=some h := by
    simpa only [Nat.zero_add,atH] using named (by omega : 0<t.length) g0 (by omega)
  have p2 : apEntry t w 2=some b := by
    simpa only [Nat.add_comm 1 w,atB] using named (by omega : 1<t.length) g2 (by omega)
  have pq : apEntry t w q=some j := by
    have ar : w-1+w=2*w-1 := by omega
    have out : t.getD (w-1+w) 0=j := by rw [ar,gJ]
    simpa only [out] using named (by omega : w-1<t.length) gq (by omega)
  have ph : apEntry t w h=some (j+1) := by
    rw [apEntry,ch,hd,cl,own,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    congr 1;omega
  have pb : apEntry t w (h+1)=some (j+2) := by
    rw [apEntry,ch,hd,cl,own,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    congr 1;omega
  change (ap [0,2,q,h,h+1] t w).map (fun w=>(w,2))=_
  rw [ap,cl,if_neg (by omega)]
  simp [optMap,p0,p2,pq,ph,pb,RawDoubleOverlapPairs.narrowed]

private theorem wide_first (v : Valid (Z++[ribbon q w h b j])) (s : Stable Z)
    (ok : widthOK q w) (head : q<h) (hb : h+1=b) (fit : b+(w-3)<j) (zlen : Z.length=j)
    (atH : Z.getD (h-1) ([],0)=marker q h) (atJ : Z.getD (j-1) ([],0)=marker q j) :
    Raw.case (Z++[ribbon q w h b j])=.M ∧
      M (Z++[ribbon q w h b j])=some (Z++[RawDoubleOverlapPairs.narrowed h b j]) := by
  let A := Z.take (h-1)
  let B := Z.drop h
  have lo := ok.1
  let t := ribbon q w h b j
  let r := RawDoubleOverlapPairs.narrowed h b j
  have prof : Z=A++[marker q h]++B := by
    have take := List.take_succ_eq_append_getElem (l:=Z) (i:=h-1) (by omega)
    rw [←List.getD_eq_getElem _ _ (by omega),atH,show h-1+1=h by omega] at take
    rw [←take]
    exact (List.take_append_drop ..).symm
  have pin : A.length+1=h := by simp [A,List.length_take];omega
  have cuts := ribbon_cuts (h:=h) (b:=b) (j:=j) ok
  have sz := ribbon_len (h:=h) (b:=b) (j:=j) ok
  have apc : optMap (remap t) [marker q h]=some [r] := by
    simp only [optMap,t,r,wide_ap ok head hb fit]
  have nz : A.length+[marker q h].length+B.length≠1 := by
    have l := congrArg List.length prof
    simp only [List.length_append] at l
    omega
  have cp : copied (Z++[t])=some (Z++[r]) := by
    rw [prof]
    exact copied_block (pre:=A) (blk:=[marker q h]) (mid:=B) (t:=t.1) (l:=w)
      (by change w+2≤(ribbon q w h b j).1.length;omega)
      (by change A.length+1=fromEnd t.1 (w+2); exact pin.trans cuts.1.symm)
      (by change 1=fromEnd t.1 (w+1)-fromEnd t.1 (w+2);rw [show fromEnd t.1 (w+1)=b from cuts.2,show fromEnd t.1 (w+2)=h from cuts.1];omega)
      nz apc
  have st : Stable (Z++[r]) := by
    intro D x mx su
    rcases List.mem_append.mp mx with old|new
    · simpa only [List.append_assoc] using s ([r]++D) x old su
    obtain rfl := List.mem_singleton.mp new
    have eq : predecessor ((Z++[r])++D) j=q := by
      unfold predecessor
      rw [List.append_assoc,List.getD_append _ _ _ _ (by omega),atJ]
      rfl
    exact triv_of_predecessor (r:=r) (by change b < j;omega)
      (by change predecessor ((Z++[r])++D) j≤b;rw [eq];omega)
  have ka : Raw.case (Z++[t])=.M := by
    rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton];omega),
      cp,if_neg (by simp)]
    change kind (Z++[(t.1,t.2)])=.M
    rw [kind_concat (by omega)]
    change (if _ ∧ (ribbon q w h b j).1.length=6 ∧ w=3 then _ else _)=_
    rw [sz]
    simp [show 2*w+2≠5 by omega,show 2*w+2≠6 by omega]
  exact ⟨ka,M_of_triv cp (by simpa only [List.append_nil] using st [])⟩



private theorem shift_letters (ok : widthOK q w) {a d : ℕ} (hi : q<a) :
    (letters q w).map (sh a d)=letters q w := by
  calc
    _ = List.map id (letters q w) := by
      apply List.map_congr_left
      intro x m
      have := letters_bound ok m
      exact if_pos (by omega)
    _ = _ := List.map_id _

private theorem pair_high {a d : ℕ} (ok : widthOK q w) (hq : q<a) (ah : a≤h) (ab : a≤b) (aj : a≤j) :
    tr (sh a d) (pair q w h b j)=pair q w (h+d) (b+d) (j+d) := by
  have t := RawParametricOverlap.shift_range_high (d:=d) (n:=w-3) (show a≤b+1 by omega)
  have lo := ok.1
  have hi := ok.2
  simp [pair,marker,RawParametricOverlap.mark,ribbon,tr,mapRow,shift_letters ok hq,t,sh,show 0<a by omega,
    show 2<a by omega,hq,show ¬h<a by omega,show ¬b<a by omega,
    show ¬j<a by omega,show ¬j+1<a by omega,show ¬j+2<a by omega,
    show b+1+d=b+d+1 by omega,show j+1+d=j+d+1 by omega,show j+2+d=j+d+2 by omega]

private theorem pair_low {a d : ℕ} (ok : widthOK q w) (hq : q<a) (ah : h<a) (ab : b+(w-3)<a) (aj : a≤j) :
    tr (sh a d) (pair q w h b j)=pair q w h b (j+d) := by
  have t := RawParametricOverlap.shift_range_low (d:=d) (n:=w-3) (show b+1+(w-3)≤a by omega)
  have lo := ok.1
  have hi := ok.2
  simp [pair,marker,RawParametricOverlap.mark,ribbon,tr,mapRow,shift_letters ok hq,t,sh,show 0<a by omega,
    show 2<a by omega,hq,ah,show b<a by omega,
    show ¬j<a by omega,show ¬j+1<a by omega,show ¬j+2<a by omega,
    show j+1+d=j+d+1 by omega,show j+2+d=j+d+2 by omega]

private theorem pairs_high {a d : ℕ} {W : List ℕ} (ok : WordOK q W) (hq : q<a)
    (ah : a≤h) (ab : a≤b) (aj : a≤j) :
    tr (sh a d) (pairs q h b j W)=pairs q (h+d) (b+d) (j+d) W := by
  induction W generalizing j with
  | nil => rfl
  | cons w W ih =>
    rw [pairs,pairs,tr_add,pair_high (ok w (List.mem_cons_self ..)) hq ah ab aj,
      ih (fun x hx=>ok x (List.mem_cons_of_mem _ hx)) (by omega),show j+2+d=j+d+2 by omega]

private theorem pairs_low {a d : ℕ} {W : List ℕ} (ok : WordOK q W) (hq : q<a) (ah : h<a)
    (ab : b+(q-3)<a) (aj : a≤j) :
    tr (sh a d) (pairs q h b j W)=pairs q h b (j+d) W := by
  induction W generalizing j with
  | nil => rfl
  | cons w W ih =>
    have aw := ok w (List.mem_cons_self ..)
    have ww := aw.2
    rw [pairs,pairs,tr_add,pair_low aw hq ah (by omega) aj,
      ih (fun x hx=>ok x (List.mem_cons_of_mem _ hx)) (by omega),show j+2+d=j+d+2 by omega]
theorem run_returns (a : ready q U) {W : List ℕ}
    (ok : WordOK q W) (tail : widthOK q w)
    (v : Valid (run q U W)) (s : Stable (run q U W))
    (vv : Valid (run q U (W++[w]))) (out : Stable (run q (run q U W) W)) :
    mChain 2 (run q U (W++[w]))=some (run q (run q U W) W) := by
  let P := run q U W
  let j := P.length+1
  let h := U.length+1
  let b := h+1
  let Z := P++[marker q j]
  let A := U++[marker q h]
  let D := buffer q b++pairs q h b (h+q) W
  let f := sh h (j-h)
  let r := RawDoubleOverlapPairs.narrowed h b j
  have qh : q<h := by have := a.2.1;dsimp [h];omega
  have hh : 3≤h := by have := a.1;omega
  have pj : P.length+1=j := rfl
  have Zj : Z.length=j := by simp [Z];omega
  have eq : run q U (W++[w])=Z++[ribbon q w h b j] := by
    rw [full_eq a W]
    simp only [Z,P,j,h,b,pair,List.append_assoc,List.cons_append,List.nil_append]
  rw [eq] at vv
  have PB : P=A++D := by simp only [P,A,D,run,h,b,List.append_assoc,List.cons_append,List.nil_append]
  have ar : ready q P := by
    rw [PB]
    exact ready_append (ready_append a _) _
  have stZ : Stable Z := RawParametricOverlap.mark_keep ar s
  have aL : A.length+1=b := by simp [A,h,b]
  have dL : D.length=j-b := by
    have sz := congrArg List.length PB
    simp only [List.length_append] at sz
    have bl : A.length+1=b := aL
    dsimp [j]
    omega
  have fit : b+(w-3)<j := by
    have l := run_len a W
    have := a.1
    have := tail.2
    dsimp [b,h,j,P]
    omega
  have bj : b<j := by omega
  have href : Z.getD (h-1) ([],0)=marker q h := by
    dsimp only [Z]
    rw [PB,List.append_assoc A D]
    change ((U++[marker q h])++(D++[marker q j])).getD (h-1) ([],0)=_
    rw [List.append_assoc U [marker q h],show h-1=U.length by simp [h],
      List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  have jref : Z.getD (j-1) ([],0)=marker q j := by
    dsimp only [Z]
    rw [show j-1=P.length by simp [j],List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  obtain ⟨c₁,m₁⟩ := wide_first vv stZ tail qh (rfl : h+1=b) fit Zj href jref
  have src : Valid (A++D) := PB ▸ v
  have bd := valid_suffix_bounds src rfl aL
  have transD : tr f D=buffer q (j+1)++pairs q j (j+1) (j+q) W := by
    have h0 : h+(j-h)=j := by omega
    have h1 : b+(j-h)=j+1 := by omega
    have h2 : h+q+(j-h)=j+q := by omega
    change tr (sh h (j-h)) (buffer q b++pairs q h b (h+q) W)=_
    rw [tr_add,RawParametricOverlap.buffer_shift hh (by omega),pairs_high ok qh le_rfl (by omega) (by omega),
      h0,h1,h2]
  have cp : copied (Z++[r])=some (run q P W) := by
    have opt : optMap (remap r) D=some (tr f D) := by
      apply optMap_eq_map
      intro t m
      unfold remap
      change Option.map (fun w=>(w,t.2)) (ap t.1 (RawDoubleOverlapPairs.narrowed h b j).1 2)=_
      rw [ap_of_entries (g:=f) (t:=(RawDoubleOverlapPairs.narrowed h b j).1) (l:=2) (by change ¬(5 < 4 ∨ b=0);omega)
        (fun x hx=>RawParametricOverlap.narrow_entry hh rfl bj (by have := bd t m x hx;omega))]
      rfl
    have e : Z=A++D++[marker q j] := by dsimp only [Z];rw [PB]
    have nz : A.length+D.length+[marker q j].length≠1 := by simp only [List.length_singleton];omega
    have c := copied_block (t:=r.1) (l:=2) (show 4≤r.1.length by change 4≤5;decide) aL
      (by change D.length=j-b;exact dL) nz opt
    change copied ((A++D++[marker q j])++[r])=some ((A++D++[marker q j])++tr f D) at c
    rw [←e,transD] at c
    simpa only [Z,run,j,List.append_assoc,List.cons_append,List.nil_append] using c
  have c₂ : Raw.case (Z++[r])=.M := by
    rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton];omega),
      cp,if_neg (by simp)]
    change kind (Z++[([h,b,j,j+1,j+2],2)])=.M
    rw [kind_concat (by omega)]
    simp [show h≠0 by omega]
  have m₂ := M_of_triv cp (by simpa only [List.append_nil] using out [])
  rw [eq,mChain,if_pos c₁,m₁,Option.bind_some,mChain,if_pos c₂,m₂,Option.bind_some,mChain]


theorem run_exact (a : ready q U) (v : Valid U) (s : Stable U) {β : O} (rr : HasRankRaw U β)
    (W : List ℕ) (ok : WordOK q W) :
    Valid (run q U W) ∧ Stable (run q U W) ∧ HasRankRaw (run q U W) (β+ω*((2^W.length:ℕ):O)) := by
  induction W using List.reverseRecOn generalizing U β with
  | nil =>
    exact RawParametricOverlap.run_exact a v s rr 0
  | append_singleton W w ih =>
    have pre : WordOK q W := fun x hx=>ok x (List.mem_append_left _ hx)
    have tail : widthOK q w := ok w (by simp)
    obtain ⟨vp,sp,rp⟩ := ih a v s rr pre
    have ap : ready q (run q U W) := by
      rw [run]
      exact ready_append (ready_append (ready_append a _) _) _
    obtain ⟨_,so,ro⟩ := ih ap vp sp rp pre
    obtain ⟨vn,sn⟩ := extend_state a tail vp sp
    refine ⟨vn,sn,(rank_mChain (run_returns a pre tail vp sp vn so)).mpr ?_⟩
    rw [List.length_append,List.length_singleton]
    have dbl : ((2^(W.length+1):ℕ):O)=((2^W.length:ℕ):O)+((2^W.length:ℕ):O) := by
      rw [←Nat.cast_add,pow_succ];congr 1;omega
    rw [dbl,mul_add,←add_assoc]
    exact ro

#print axioms run_returns
#print axioms run_exact
def repeatWord (W : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => repeatWord W n++W

theorem repeat_length (W : List ℕ) (n : ℕ) : (repeatWord W n).length=W.length*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatWord,ih,Nat.mul_succ]

theorem repeat_OK {W : List ℕ} (ok : WordOK q W) (n : ℕ) : WordOK q (repeatWord W n) := by
  induction n with
  | zero => intro w h; contradiction
  | succ n ih =>
    intro w h
    rcases List.mem_append.mp h with pre|last
    · exact ih _ pre
    · exact ok _ last

def boundary (q : ℕ) (U : Pat) (W : List ℕ) : Pat :=
  run q U W++[nodeRow (U.length+q+1) ((run q U W).length+1)]

private theorem copies_pairs (a : ready q U) {W : List ℕ} (ok : WordOK q W) (n : ℕ) :
    let h := U.length+1
    let b := h+1
    let k := h+q
    copies k (pairs q h b k W) n=pairs q h b k (repeatWord W n) := by
  intro h b k
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatWord,pairs_append,RawTransientClosure.copies,ih,pairs_len,repeat_length]
    congr 1
    have qlt : q<k := by dsimp [k,h];omega
    have hlt : h<k := by have := a.1;dsimp [k];omega
    have blt : b+(q-3)<k := by have := a.1;dsimp [b,k];omega
    calc
      _ = pairs q h b (k+(2*W.length)*n) W := pairs_low ok qlt hlt blt le_rfl
      _ = _ := by rw [Nat.mul_assoc]

private theorem boundary_shape (a : ready q U) (v : Valid U) (s : Stable U) {β : O} {W : List ℕ}
    (r : HasRankRaw U β) (ok : WordOK q W) (nonempty : W≠[]) :
    Valid (boundary q U W) ∧ Stable (boundary q U W) ∧ Raw.case (boundary q U W)=.limit := by
  let Y := run q U W
  let k := U.length+q+1
  have ad : 3≤k := by have := a.1;dsimp [k];omega
  have yf : k≤Y.length := by
    have := List.length_pos_of_ne_nil nonempty
    dsimp [Y,k]
    rw [run_len a W];omega
  obtain ⟨yv,ys,yr⟩ := run_exact a v s r W ok
  have row : RowAt (Y.length+1) (nodeRow k (Y.length+1)) := by
    rw [nodeRow,if_neg (by omega)]
    refine ⟨?_,by change 3≤6;decide,rfl,rfl,by change StepAllowed 6 3;simp [StepAllowed]⟩
    simp [Increasing,List.pairwise_cons]
    omega
  refine ⟨valid_snoc yv row,stable_append_unsuitable ys ?_,?_⟩
  · simp [nodeRow,show k≠0 by omega,suitable]
  · obtain ⟨F,e⟩ := yv.starts
    change base++F=Y at e
    change Raw.case (Y++[nodeRow k (Y.length+1)])=.limit
    rw [←e,case_node,if_neg (by omega)]

theorem boundary_expand (a : ready q U) (v : Valid U) (s : Stable U) {β : O} {W : List ℕ}
    (r : HasRankRaw U β) (ok : WordOK q W) (nonempty : W≠[]) (m : ℕ) :
    rawStep (boundary q U W) m=some (run q U (repeatWord W (2^(m+1)))) := by
  let Y := run q U W
  let h := U.length+1
  let b := h+1
  let k := h+q
  have eq : boundary q U W=Y++[nodeRow k (Y.length+1)] := by
    have f : U.length+q+1=k := by dsimp [k,h];omega
    simp only [boundary,Y,f]
  obtain ⟨bv,_,bc⟩ := boundary_shape a v s r ok nonempty
  have ad : 3≤k := by have := a.1;dsimp [k];omega
  have yf : k≤Y.length := by
    have := List.length_pos_of_ne_nil nonempty
    dsimp [Y,k,h]
    rw [run_len a W];omega
  have e := node_step (eq ▸ bv) ad yf m
  have pre : Y=run q U []++pairs q h b k W := by
    simp only [Y,run,pairs,List.nil_append,List.append_nil,h,b,k]
  have atPre : (run q U []).length=k-1 := by
    rw [run_len a []]
    dsimp [k,h]
    omega
  have prefixEq : Y.take (k-1)=run q U [] := by
    rw [pre]
    exact List.take_left' atPre
  have tailEq : Y.drop (k-1)=pairs q h b k W := by
    rw [pre]
    exact List.drop_left' atPre
  rw [←eq,prefixEq,tailEq,copies_pairs a ok] at e
  simpa only [run,pairs,List.append_nil,h,b,k] using e

theorem boundary_rank (a : ready q U) (v : Valid U) (s : Stable U) {β : O} {W : List ℕ}
    (r : HasRankRaw U β) (ok : WordOK q W) (nonempty : W≠[]) :
    Valid (boundary q U W) ∧ Stable (boundary q U W) ∧ HasRankRaw (boundary q U W) (β+ω*ω) := by
  obtain ⟨valid,stable,kind⟩ := boundary_shape a v s r ok nonempty
  refine ⟨valid,stable,?_⟩
  let f (m : ℕ) : O := β+ω*((2^(W.length*(2^(m+1))):ℕ):O)
  have proof (m : ℕ) : HasRankRaw (run q U (repeatWord W (2^(m+1)))) (f m) := by
    simpa only [repeat_length,f] using
      (run_exact a v s r _ (repeat_OK ok (2^(m+1)))).2.2
  have cofinal : (⨆ m,f m)=β+ω*ω := by
    have core : (⨆ m : ℕ,ω*((2^(W.length*(2^(m+1))):ℕ):O))=ω*ω := by
      rw [←iSup_mul_natCast]
      apply le_antisymm
      · exact Ordinal.iSup_le fun m=>Ordinal.le_iSup (fun k : ℕ=>ω*(k:O)) (2^(W.length*(2^(m+1))))
      · apply Ordinal.iSup_le
        intro k
        have wpos : 1≤W.length := List.length_pos_of_ne_nil nonempty
        have d : 2^(k+1) ≤ W.length*(2^(k+1)) := by
          simpa using (Nat.mul_le_mul_right (2^(k+1)) wpos)
        have bound : k ≤ 2^(W.length*(2^(k+1))) :=
          (Nat.lt_two_pow_self (n:=k)).le.trans <|
            (Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=k+1);omega))
        exact (mul_le_mul_right (by exact_mod_cast bound) ω).trans
          (Ordinal.le_iSup (fun m : ℕ=>ω*((2^(W.length*(2^(m+1))):ℕ):O)) k)
    have bounded : BddAbove (Set.range fun m : ℕ=>ω*((2^(W.length*(2^(m+1))):ℕ):O)) := by
      refine ⟨ω*ω,?_⟩
      rintro _ ⟨m,rfl⟩
      rw [←iSup_mul_natCast]
      exact Ordinal.le_iSup _ (2^(W.length*(2^(m+1))))
    rw [←core,(Ordinal.isNormal_add_right β).map_iSup bounded]
  rw [←cofinal]
  exact .lim f (fun m=>run q U (repeatWord W (2^(m+1)))) kind
    (fun m=>by simpa only [rawStep,kind] using boundary_expand a v s r ok nonempty m) proof

private theorem pair_present {W : List ℕ} {k h b : ℕ} (m : w∈W) :
    ∃ j,ribbon q w h b j∈pairs q h b k W := by
  induction W generalizing k with
  | nil => contradiction
  | cons u W ih =>
    rcases List.mem_cons.mp m with eq|m
    · exact ⟨k,List.mem_append_left _ (by simp [pair,eq])⟩
    · obtain ⟨j,mj⟩ := ih m
      exact ⟨j,List.mem_append_right _ mj⟩

theorem width_occurs (a : ready q U) {W : List ℕ} (ok : WordOK q W) (m : w∈W) :
    ∃ r∈boundary q U W,r.1.length=2*w+2 ∧ r.2=w := by
  obtain ⟨j,mem⟩ := pair_present (q:=q) (k:=U.length+1+q) (h:=U.length+1) (b:=U.length+2) m
  exact ⟨_,List.mem_append_left _ (List.mem_append_right _ mem),ribbon_len (ok _ m),rfl⟩

theorem literal_mixed_widths {W : List ℕ} (lo : 3≤q) (ok : WordOK q W) (nonempty : W≠[]) :
    ∃ P, Valid P ∧ Stable P ∧ HasRankRaw P (ω*ω) ∧
      ∀ w∈W, ∃ r∈P,r.1.length=2*w+2 ∧ r.2=w := by
  obtain ⟨a,v,s,r⟩ := RawParametricOverlap.prepared_exact (q:=q) lo
  obtain ⟨vp,sp,rp⟩ := boundary_rank a v s r ok nonempty
  exact ⟨_,vp,sp,by simpa using rp,fun _ m=>width_occurs a ok m⟩

private theorem list_bound (W : List ℕ) :
    3≤W.foldr max 3 ∧ ∀ x∈W,x≤W.foldr max 3 := by
  induction W with
  | nil => simp
  | cons w W ih =>
    refine ⟨ih.1.trans (le_max_right ..),?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact le_max_left ..
    · exact (ih.2 _ m).trans (le_max_right ..)

theorem literal_any_width_word {W : List ℕ} (lo : ∀ w∈W,3≤w) (nonempty : W≠[]) :
    ∃ P, Valid P ∧ Stable P ∧ HasRankRaw P (ω*ω) ∧
      ∀ w∈W, ∃ r∈P,r.1.length=2*w+2 ∧ r.2=w :=
  literal_mixed_widths (list_bound W).1 (fun w m=>⟨lo _ m,(list_bound W).2 _ m⟩) nonempty

#print axioms boundary_rank
#print axioms literal_mixed_widths

end LogicUnity.CrossRepo.RawMixedWidthOverlap
