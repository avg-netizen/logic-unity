import LogicUnity.CrossRepo.RawMixedSeamExample
import LogicUnity.CrossRepo.WideCleanupLocal

/-! A non-native double-overlap family with *unbounded width*.
The widened second column is paid for by real buffer addresses,
not by increasing the affine displacement of the second read.
An older deletion marker remains readable after every return. -/
namespace LogicUnity.CrossRepo.RawParametricOverlap
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawReplicaSweep RawThreePairFirst
open LogicUnity.Lanes.AstraA7.Resumption LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open scoped Ordinal
private abbrev O := Ordinal.{0}
abbrev R := Row×ℕ
variable {U Z : Pat} {q h b j : ℕ}

def mark (q j : ℕ) : R := ([0,2,q,j,j+1],2)
def letters (q : ℕ) : Row := 0::List.range' 2 (q-1)
def ribbon (q h b j : ℕ) : R :=
  (letters q++[h,b]++List.range' (b+1) (q-3)++[j,j+1,j+2],q)
def inert (i : ℕ) : R := ([0,i,i+1],1)
def fillers (i n : ℕ) : Pat := (List.range' i n).map inert
def buffer (q b : ℕ) : Pat := [rt b,pt b (b+1)]++fillers (b+2) (q-3)
def pair (q h b j : ℕ) : Pat := [mark q j,ribbon q h b j]
def pairs (q h b j : ℕ) : ℕ → Pat
  | 0 => []
  | n+1 => pairs q h b j n++pair q h b (j+2*n)
def ready (q : ℕ) (U : Pat) : Prop := 3 ≤ q ∧ q ≤ U.length ∧ predecessor U q ≤ 2
def run (q : ℕ) (U : Pat) (n : ℕ) : Pat :=
  let h := U.length+1
  let b := h+1
  U++[mark q h]++buffer q b++pairs q h b (h+q) n

theorem ready_append (a : ready q U) (D : Pat) : ready q (U++D) := by
  refine ⟨a.1,by have := a.2.1;simp;omega,?_⟩
  unfold predecessor at *
  rw [List.getD_append _ _ _ _ (by have := a.1;have := a.2.1;omega)]
  exact a.2.2

theorem mark_at (lo : 3 ≤ q) (hi : q < j) : RowAt j (mark q j) := by
  refine ⟨?_,by change 3≤5;decide,rfl,rfl,by simp [mark,StepAllowed]⟩
  simp [mark,Increasing,List.pairwise_cons]
  omega

theorem mark_keep (a : ready q U) (s : Stable U) :
    Stable (U++[mark q (U.length+1)]) := by
  intro D r m su
  rcases List.mem_append.mp m with old|new
  · simpa only [List.append_assoc] using s ([mark q (U.length+1)]++D) r old su
  obtain rfl := List.mem_singleton.mp new
  exact triv_of_predecessor (r:=mark q (U.length+1))
    (by change 2<q;have := a.1;omega) (ready_append (ready_append a _) D).2.2

private theorem mark_delete (v : Valid U) (a : ready q U) :
    Raw.case (U++[mark q (U.length+1)])=.del := by
  obtain ⟨S,e⟩ := v.starts
  let P : Pat := [([0,1,2],1)]
  let C := ([([0,1,2,3],1)]++S).take (q-2)
  let D := ([([0,1,2,3],1)]++S).drop (q-2)
  have eq : U=P++C++D := by
    rw [List.append_assoc,List.take_append_drop]
    exact e.symm
  have len : C.length=q-2 := by
    have := a.2.1
    have old : U.length=2+S.length := by rw [←e];simp [base];omega
    simp only [C,List.length_take,List.length_append,List.length_singleton]
    omega
  have hd : ([0,1,2,3],1)∈C := by
    have pos : 0<q-2 := by have := a.1;omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    simp [C,hm]
  rw [eq]
  apply WideCleanupLocal.case_block_missing (P:=P) (B:=C) (D:=D)
  · change 4≤5;decide
  · rfl
  · exact len
  · simp only [P,List.length_singleton,len]
    have := a.1
    omega
  · refine ⟨_,hd,1,by decide,by change 0≤1;decide,by change 1<2;decide,?_⟩
    have z := a.1
    have n := a.2.1
    change 1 ∉ [0,2,q,(P++C++D).length+1,(P++C++D).length+2]
    simp only [List.mem_cons,List.mem_nil_iff,or_false]
    have wz : (P++C++D).length=U.length := congrArg List.length eq.symm
    omega

private theorem filler_snoc (i n : ℕ) :
    fillers i (n+1)=fillers i n++[inert (i+n)] := by
  unfold fillers
  rw [←List.range'_append]
  simp

private theorem fill_exact (v : Valid U) (s : Stable U) {β : O} (r : HasRankRaw U β) (n : ℕ) :
    Valid (U++fillers (U.length+1) n) ∧ Stable (U++fillers (U.length+1) n) ∧
      HasRankRaw (U++fillers (U.length+1) n) β := by
  induction n with
  | zero => simpa [fillers] using And.intro v (And.intro s r)
  | succ n ih =>
    let V := U++fillers (U.length+1) n
    have a : V.length+1=U.length+1+n := by simp [V,fillers];omega
    have pos : 0<V.length+1 := by omega
    have vr : RowAt (V.length+1) (inert (V.length+1)) := by
      exact ⟨by simp [inert,Increasing,List.pairwise_cons],by change 3≤3;decide,rfl,rfl,by simp [inert,StepAllowed]⟩
    have step : Raw.case (V++[inert (V.length+1)])=.del := by
      have len : 2≤V.length := ih.1.base_len
      rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton];omega)]
      have cp : copied (V++[inert (V.length+1)])=none := by
        rw [inert,copied_concat (by omega : V.length≠1)]
        rfl
      simp [cp]
    rw [filler_snoc,←List.append_assoc,←a]
    exact ⟨valid_snoc ih.1 vr,stable_append_unsuitable ih.2.1 (by change suitable [0,V.length+1,V.length+2]=false; rfl),
      .del step (by simpa using ih.2.2)⟩

theorem ribbon_len (lo : 3 ≤ q) : (ribbon q h b j).1.length=2*q+2 := by
  simp [ribbon,letters]
  omega

theorem ribbon_cuts (lo : 3 ≤ q) :
    cutLo (ribbon q h b j)=h ∧ cutHi (ribbon q h b j)=b := by
  have len : (letters q).length=q := by simp [letters];omega
  constructor
  · change (ribbon q h b j).1.getD ((ribbon q h b j).1.length-(q+2)) 0=h
    rw [ribbon_len lo,show 2*q+2-(q+2)=(letters q).length by omega]
    simp only [ribbon,List.append_assoc]
    rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  · change (ribbon q h b j).1.getD ((ribbon q h b j).1.length-(q+1)) 0=b
    rw [ribbon_len lo,show 2*q+2-(q+1)=(letters q).length+1 by omega]
    simp only [ribbon,List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by omega),show (letters q).length+1-(letters q).length=1 by omega]
    rfl

private theorem letters_bound (lo : 3≤q) {x : ℕ} (m : x∈letters q) : x≤q := by
  rcases List.mem_cons.mp m with rfl|m
  · omega
  obtain ⟨k,_,rfl⟩ := List.mem_range'.mp m
  simp at *
  omega

private theorem ribbon_last {A : Row} {k : ℕ} (pos : 0<k) (fit : k≤3) :
    fromEnd (A++[j,j+1,j+2]) k=fromEnd [j,j+1,j+2] k := by
  unfold fromEnd
  simp only [List.length_append,List.length_cons,List.length_nil]
  rw [List.getD_append_right _ _ _ _ (by omega),show A.length+3-k-A.length=3-k by omega]

private theorem ribbon_at (lo : 3≤q) (head : q<h) (hb : h+1=b) (fit : b+(q-3)<j) :
    RowAt (j+1) (ribbon q h b j) := by
  have len := ribbon_len (h:=h) (b:=b) (j:=j) lo
  refine ⟨?_,by omega,?_,?_,?_⟩
  · change Increasing (letters q++[h,b]++List.range' (b+1) (q-3)++[j,j+1,j+2])
    have inc : Increasing (letters q) := by
      refine List.pairwise_cons.mpr ⟨?_,List.pairwise_lt_range'⟩
      intro x m
      obtain ⟨k,_,rfl⟩ := List.mem_range'.mp m
      omega
    have mid : Increasing (letters q++[h,b]) := by
      refine List.pairwise_append.mpr ⟨inc,by simp [Increasing,List.pairwise_cons];omega,?_⟩
      intro x mx y my
      have lx := letters_bound lo mx
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at my
      rcases my with rfl|rfl <;> omega
    have up : ∀ x∈(letters q++[h,b] : Row),x≤b := by
      intro x mem
      rcases List.mem_append.mp mem with mem|mem
      · exact (letters_bound lo mem).trans (by omega)
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl|rfl <;> omega
    have tail : ∀ x∈List.range' (b+1) (q-3), b < x ∧ x < j := by
      intro x mem
      obtain ⟨k,_,rfl⟩ := List.mem_range'.mp mem
      simp at *
      omega
    have extended : Increasing ((letters q++[h,b])++List.range' (b+1) (q-3)) :=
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
  · change StepAllowed (ribbon q h b j).1.length q
    rw [len]
    simp [StepAllowed];omega

@[simp] theorem pairs_len (q h b j n : ℕ) : (pairs q h b j n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,ih,pair];omega

@[simp] theorem buffer_len (lo : 3≤q) : (buffer q b).length=q-1 := by
  simp [buffer,fillers]
  omega

theorem run_len (a : ready q U) (n : ℕ) : (run q U n).length=U.length+q+2*n := by
  simp only [run,List.length_append,List.length_singleton,buffer_len a.1,pairs_len]
  have := a.1
  omega

private theorem full_eq (a : ready q U) (n : ℕ) :
    run q U (n+1)=run q U n++pair q (U.length+1) (U.length+2) ((run q U n).length+1) := by
  rw [run_len a n]
  have eq : U.length+1+q+2*n=U.length+q+2*n+1 := by omega
  simp only [run,pairs,List.append_assoc,eq]

private theorem mark_state (v : Valid U) (s : Stable U) (a : ready q U) {β : O} (r : HasRankRaw U β) :
    Valid (U++[mark q (U.length+1)]) ∧ Stable (U++[mark q (U.length+1)]) ∧
      HasRankRaw (U++[mark q (U.length+1)]) β := by
  exact ⟨valid_snoc v (mark_at a.1 (by have := a.2.1;omega)),mark_keep a s,
    .del (mark_delete v a) (by simpa using r)⟩

private theorem zero_state (v : Valid U) (s : Stable U) (a : ready q U) {β : O} (r : HasRankRaw U β) :
    Valid (run q U 0) ∧ Stable (run q U 0) ∧ HasRankRaw (run q U 0) (β+ω) := by
  let A := U++[mark q (U.length+1)]
  obtain ⟨av,ast,ar⟩ := mark_state v s a r
  let B := RawDoubleOverlapPairs.run A 0
  have vb := (RawDoubleOverlapPairs.run_valid_stable av ast 0).1
  have sb := (RawDoubleOverlapPairs.run_valid_stable av ast 0).2
  have rb := RawDoubleOverlapPairs.zero_pairs_rank av ast ar
  have e : run q U 0=B++fillers (B.length+1) (q-3) := by
    simp [run,buffer,pairs,B,A,RawDoubleOverlapPairs.run,RawDoubleOverlapPairs.pairs,List.append_assoc]
  rw [e]
  exact fill_exact vb sb rb (q-3)

private theorem extend_state (a : ready q U) {n : ℕ}
    (v : Valid (run q U n)) (s : Stable (run q U n)) :
    Valid (run q U (n+1)) ∧ Stable (run q U (n+1)) := by
  let P := run q U n
  let j := P.length+1
  let h := U.length+1
  let b := h+1
  have au : ready q P := by
    simpa only [P,run,List.append_assoc] using
      (ready_append a ([mark q h]++buffer q b++pairs q h b (h+q) n))
  have validZ := valid_snoc v (mark_at (j:=j) au.1 (by have := au.2.1;change _<P.length+1;omega))
  have stableZ := mark_keep au s
  have len : (P++[mark q j]).length+1=j+1 := by simp [j]
  have fit : b+(q-3)<j := by
    have l := run_len a n
    have := a.1
    dsimp [b,h,j,P]
    omega
  have row := ribbon_at a.1 (by have := a.2.1;change _<U.length+1;omega : q<h) (rfl : h+1=b) fit
  rw [full_eq a n]
  change Valid (P++[mark q j,ribbon q h b j]) ∧ Stable (P++[mark q j,ribbon q h b j])
  rw [←List.singleton_append,←List.append_assoc]
  exact ⟨valid_snoc validZ (len.symm ▸ row),
    stable_append_unsuitable stableZ (by
      unfold suitable
      rw [ribbon_len a.1]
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

private theorem letter_get_last (lo : 3≤q) :
    (letters q).getD (q-1) 0=q := by
  let L := List.range' 2 (q-1)
  change (0::L).getD (q-1) 0=q
  have e : q-1=(q-2)+1 := by omega
  have idx : q-2 < L.length := by simp [L];omega
  rw [e]
  change L.getD (q-2) 0=q
  change q-2 < (List.range' 2 (q-1)).length at idx
  change (List.range' 2 (q-1)).getD (q-2) 0=q
  rw [List.getD_eq_getElem _ _ idx,List.getElem_range']
  omega

private theorem wide_ap (lo : 3≤q) (head : q<h) (hb : h+1=b) (fit : b+(q-3)<j) :
    remap (ribbon q h b j) (mark q h)=
      some (RawDoubleOverlapPairs.narrowed h b j) := by
  let t := (ribbon q h b j).1
  have sz := ribbon_len (h:=h) (b:=b) (j:=j) lo
  have row := ribbon_at lo head hb fit
  have cuts := ribbon_cuts (h:=h) (b:=b) (j:=j) lo
  have cl : fromEnd t (q+2)=h := cuts.1
  have ch : fromEnd t (q+1)=b := cuts.2
  have own : fromEnd t 2=j+1 := row.own
  have hd : t.headD 0=0 := rfl
  have qlen : (letters q).length=q := by simp [letters];omega
  have g0 : t.getD 0 0=0 := rfl
  have g2 : t.getD 1 0=2 := by
    have nz : 0<q-1 := by omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero nz.ne'
    simp [t,ribbon,letters,hm,List.range'_succ,List.getD]
  have gq : t.getD (q-1) 0=q := by
    change ((letters q++[h,b]++List.range' (b+1) (q-3))++[j,j+1,j+2]).getD (q-1) 0=q
    simp only [List.append_assoc]
    rw [getD_left (by omega : q-1<(letters q).length)]
    exact letter_get_last lo
  have gJ : t.getD (2*q-1) 0=j := by
    let A := letters q++[h,b]++List.range' (b+1) (q-3)
    have len : A.length=2*q-1 := by simp [A,qlen];omega
    change (A++[j,j+1,j+2]).getD (2*q-1) 0=j
    rw [←len,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  have atH : t.getD q 0=h := by
    change t.getD (t.length-(q+2)) 0=h at cl
    have nt : t.length=2*q+2 := sz
    rwa [nt,show 2*q+2-(q+2)=q by omega] at cl
  have atB : t.getD (q+1) 0=b := by
    change t.getD (t.length-(q+1)) 0=b at ch
    have nt : t.length=2*q+2 := sz
    rwa [nt,show 2*q+2-(q+1)=q+1 by omega] at ch
  have nt : t.length=2*q+2 := sz
  have named {k x : ℕ} (hk : k<t.length) (eq : t.getD k 0=x) (small : x<h) : apEntry t q x=some (t.getD (k+q) 0) := by
    have idx := index_at row.increasing hk eq
    have mem : x∈t := by
      rw [List.getD_eq_getElem _ _ hk] at eq
      exact eq ▸ List.getElem_mem _
    rw [apEntry,ch,hd,cl,if_neg (by omega),if_neg (by omega),if_pos small,if_pos mem,idx]
  have p0 : apEntry t q 0=some h := by
    simpa only [Nat.zero_add,atH] using named (by omega : 0<t.length) g0 (by omega)
  have p2 : apEntry t q 2=some b := by
    simpa only [Nat.add_comm 1 q,atB] using named (by omega : 1<t.length) g2 (by omega)
  have pq : apEntry t q q=some j := by
    have ar : q-1+q=2*q-1 := by omega
    have out : t.getD (q-1+q) 0=j := by rw [ar,gJ]
    simpa only [out] using named (by omega : q-1<t.length) gq (by omega)
  have ph : apEntry t q h=some (j+1) := by
    rw [apEntry,ch,hd,cl,own,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    congr 1;omega
  have pb : apEntry t q (h+1)=some (j+2) := by
    rw [apEntry,ch,hd,cl,own,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    congr 1;omega
  change (ap [0,2,q,h,h+1] t q).map (fun w=>(w,2))=_
  rw [ap,cl,if_neg (by omega)]
  simp [optMap,p0,p2,pq,ph,pb,RawDoubleOverlapPairs.narrowed]

private theorem wide_first (v : Valid (Z++[ribbon q h b j])) (s : Stable Z)
    (lo : 3≤q) (head : q<h) (hb : h+1=b) (fit : b+(q-3)<j) (zlen : Z.length=j)
    (atH : Z.getD (h-1) ([],0)=mark q h) (atJ : Z.getD (j-1) ([],0)=mark q j) :
    Raw.case (Z++[ribbon q h b j])=.M ∧
      M (Z++[ribbon q h b j])=some (Z++[RawDoubleOverlapPairs.narrowed h b j]) := by
  let A := Z.take (h-1)
  let B := Z.drop h
  let t := ribbon q h b j
  let r := RawDoubleOverlapPairs.narrowed h b j
  have prof : Z=A++[mark q h]++B := by
    have take := List.take_succ_eq_append_getElem (l:=Z) (i:=h-1) (by omega)
    rw [←List.getD_eq_getElem _ _ (by omega),atH,show h-1+1=h by omega] at take
    rw [←take]
    exact (List.take_append_drop ..).symm
  have pin : A.length+1=h := by simp [A,List.length_take];omega
  have cuts := ribbon_cuts (h:=h) (b:=b) (j:=j) lo
  have sz := ribbon_len (h:=h) (b:=b) (j:=j) lo
  have apc : optMap (remap t) [mark q h]=some [r] := by
    simp only [optMap,t,r,wide_ap lo head hb fit]
  have nz : A.length+[mark q h].length+B.length≠1 := by
    have l := congrArg List.length prof
    simp only [List.length_append] at l
    omega
  have cp : copied (Z++[t])=some (Z++[r]) := by
    rw [prof]
    exact copied_block (pre:=A) (blk:=[mark q h]) (mid:=B) (t:=t.1) (l:=q)
      (by change q+2≤(ribbon q h b j).1.length;omega)
      (by change A.length+1=fromEnd t.1 (q+2); exact pin.trans cuts.1.symm)
      (by change 1=fromEnd t.1 (q+1)-fromEnd t.1 (q+2);rw [show fromEnd t.1 (q+1)=b from cuts.2,show fromEnd t.1 (q+2)=h from cuts.1];omega)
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
    change (if _ ∧ (ribbon q h b j).1.length=6 ∧ q=3 then _ else _)=_
    rw [sz]
    simp [show 2*q+2≠5 by omega,show 2*q+2≠6 by omega]
  exact ⟨ka,M_of_triv cp (by simpa only [List.append_nil] using st [])⟩

theorem shift_range_high {a d i n : ℕ} (hi : a ≤ i) :
    (List.range' i n).map (sh a d)=List.range' (i+d) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.range'_succ,List.map_cons,sh,if_neg (by omega)]
    rw [ih (by omega),show i+1+d=i+d+1 by omega]

theorem shift_range_low {a d i n : ℕ} (hi : i+n≤a) :
    (List.range' i n).map (sh a d)=List.range' i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,sh,if_pos (by omega)]
    rw [ih (by omega)]

private theorem shift_letters (lo : 3≤q) {a d : ℕ} (hi : q<a) :
    (letters q).map (sh a d)=letters q := by
  calc
    _ = List.map id (letters q) := by
      apply List.map_congr_left
      intro x m
      have := letters_bound lo m
      exact if_pos (by omega)
    _ = _ := List.map_id _

private theorem pair_high {a d : ℕ} (lo : 3≤q) (hq : q<a) (ah : a≤h) (ab : a≤b) (aj : a≤j) :
    tr (sh a d) (pair q h b j)=pair q (h+d) (b+d) (j+d) := by
  have t := shift_range_high (d:=d) (n:=q-3) (show a≤b+1 by omega)
  simp [pair,mark,ribbon,tr,mapRow,shift_letters lo hq,t,sh,show 0<a by omega,
    show 2<a by omega,hq,show ¬h<a by omega,show ¬b<a by omega,
    show ¬j<a by omega,show ¬j+1<a by omega,show ¬j+2<a by omega,
    show b+1+d=b+d+1 by omega,show j+1+d=j+d+1 by omega,show j+2+d=j+d+2 by omega]

private theorem pair_low {a d : ℕ} (lo : 3≤q) (hq : q<a) (ah : h<a) (ab : b+(q-3)<a) (aj : a≤j) :
    tr (sh a d) (pair q h b j)=pair q h b (j+d) := by
  have t := shift_range_low (d:=d) (n:=q-3) (show b+1+(q-3)≤a by omega)
  simp [pair,mark,ribbon,tr,mapRow,shift_letters lo hq,t,sh,show 0<a by omega,
    show 2<a by omega,hq,ah,show b<a by omega,
    show ¬j<a by omega,show ¬j+1<a by omega,show ¬j+2<a by omega,
    show j+1+d=j+d+1 by omega,show j+2+d=j+d+2 by omega]

private theorem pairs_high {a d : ℕ} (lo : 3≤q) (hq : q<a) (ah : a≤h) (ab : a≤b) (aj : a≤j) (n : ℕ) :
    tr (sh a d) (pairs q h b j n)=pairs q (h+d) (b+d) (j+d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs,pairs,tr_add,ih,pair_high lo hq ah ab (by omega)]
    congr 2
    omega

private theorem pairs_low {a d : ℕ} (lo : 3≤q) (hq : q<a) (ah : h<a)
    (ab : b+(q-3)<a) (aj : a≤j) (n : ℕ) :
    tr (sh a d) (pairs q h b j n)=pairs q h b (j+d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs,pairs,tr_add,ih,pair_low lo hq ah ab (by omega)]
    congr 2
    omega

theorem buffer_shift {a d : ℕ} (lo : 3≤a) (hi : a≤b) :
    tr (sh a d) (buffer q b)=buffer q (b+d) := by
  have fe : tr (sh a d) (fillers (b+2) (q-3))=fillers (b+d+2) (q-3) := by
    unfold fillers
    rw [←show (List.range' (b+2) (q-3)).map (sh a d)=List.range' (b+d+2) (q-3) by
      rw [shift_range_high (by omega),show b+2+d=b+d+2 by omega]]
    simp only [tr,List.map_map]
    apply List.map_congr_left
    intro x m
    obtain ⟨k,_,rfl⟩ := List.mem_range'.mp m
    simp [inert,mapRow,sh,show 0<a by omega,show ¬b+2+k<a by omega,
      show ¬b+2+k+1<a by omega]
    omega
  rw [buffer,buffer,tr_add,fe]
  simp [tr,rt,pt,mapRow,sh,show 0<a by omega,show 1<a by omega,show 2<a by omega,
    show ¬b<a by omega,show ¬b+1<a by omega,show ¬b+2<a by omega,
    show b+1+d=b+d+1 by omega,show b+2+d=b+d+2 by omega]

theorem narrow_entry (hh : 3≤h) (hb : b=h+1) (bj : b < j) {x : ℕ} (bound : x≤j) :
    apEntry (RawDoubleOverlapPairs.narrowed h b j).1 2 x=some (sh h (j-h) x) := by
  by_cases small : x < h
  · simp [RawDoubleOverlapPairs.narrowed,apEntry,fromEnd,List.getD,small,sh,not_lt.mpr bound]
  by_cases atH : x=h
  · subst x
    simp [RawDoubleOverlapPairs.narrowed,apEntry,fromEnd,List.getD,sh,
      show ¬j < h by omega,show h < b by omega]
    omega
  have above : ¬x < b := by omega
  simp [RawDoubleOverlapPairs.narrowed,apEntry,fromEnd,List.getD,sh,not_lt.mpr bound,small,above]
  omega

theorem run_returns (a : ready q U) {n : ℕ}
    (v : Valid (run q U n)) (s : Stable (run q U n))
    (vv : Valid (run q U (n+1))) (out : Stable (run q (run q U n) n)) :
    mChain 2 (run q U (n+1))=some (run q (run q U n) n) := by
  let P := run q U n
  let j := P.length+1
  let h := U.length+1
  let b := h+1
  let Z := P++[mark q j]
  let A := U++[mark q h]
  let D := buffer q b++pairs q h b (h+q) n
  let f := sh h (j-h)
  let r := RawDoubleOverlapPairs.narrowed h b j
  have qh : q<h := by have := a.2.1;dsimp [h];omega
  have hh : 3≤h := by have := a.1;omega
  have pj : P.length+1=j := rfl
  have Zj : Z.length=j := by simp [Z];omega
  have eq : run q U (n+1)=Z++[ribbon q h b j] := by
    rw [full_eq a n]
    simp only [Z,P,j,h,b,pair,List.append_assoc,List.cons_append,List.nil_append]
  rw [eq] at vv
  have PB : P=A++D := by simp only [P,A,D,run,h,b,List.append_assoc,List.cons_append,List.nil_append]
  have ar : ready q P := by
    rw [PB]
    exact ready_append (ready_append a _) _
  have stZ : Stable Z := mark_keep ar s
  have aL : A.length+1=b := by simp [A,h,b]
  have dL : D.length=j-b := by
    have sz := congrArg List.length PB
    simp only [List.length_append] at sz
    have bl : A.length+1=b := aL
    dsimp [j]
    omega
  have fit : b+(q-3)<j := by
    have l := run_len a n
    have := a.1
    dsimp [b,h,j,P]
    omega
  have bj : b<j := by omega
  have href : Z.getD (h-1) ([],0)=mark q h := by
    dsimp only [Z]
    rw [PB,List.append_assoc A D]
    change ((U++[mark q h])++(D++[mark q j])).getD (h-1) ([],0)=_
    rw [List.append_assoc U [mark q h],show h-1=U.length by simp [h],
      List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  have jref : Z.getD (j-1) ([],0)=mark q j := by
    dsimp only [Z]
    rw [show j-1=P.length by simp [j],List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  obtain ⟨c₁,m₁⟩ := wide_first vv stZ a.1 qh (rfl : h+1=b) fit Zj href jref
  have src : Valid (A++D) := PB ▸ v
  have bd := valid_suffix_bounds src rfl aL
  have transD : tr f D=buffer q (j+1)++pairs q j (j+1) (j+q) n := by
    have h0 : h+(j-h)=j := by omega
    have h1 : b+(j-h)=j+1 := by omega
    have h2 : h+q+(j-h)=j+q := by omega
    change tr (sh h (j-h)) (buffer q b++pairs q h b (h+q) n)=_
    rw [tr_add,buffer_shift hh (by omega),pairs_high a.1 qh le_rfl (by omega) (by omega),
      h0,h1,h2]
  have cp : copied (Z++[r])=some (run q P n) := by
    have opt : optMap (remap r) D=some (tr f D) := by
      apply optMap_eq_map
      intro t m
      unfold remap
      change Option.map (fun w=>(w,t.2)) (ap t.1 (RawDoubleOverlapPairs.narrowed h b j).1 2)=_
      rw [ap_of_entries (g:=f) (by change ¬(5 < 4 ∨ b=0);omega)
        (fun x hx=>narrow_entry hh rfl bj (by have := bd t m x hx;omega))]
      rfl
    have e : Z=A++D++[mark q j] := by dsimp only [Z];rw [PB]
    have nz : A.length+D.length+[mark q j].length≠1 := by simp only [List.length_singleton];omega
    have c := copied_block (t:=r.1) (l:=2) (show 4≤r.1.length by change 4≤5;decide) aL
      (by change D.length=j-b;exact dL) nz opt
    change copied ((A++D++[mark q j])++[r])=some ((A++D++[mark q j])++tr f D) at c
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

theorem run_exact (a : ready q U) (v : Valid U) (s : Stable U) {β : O} (rr : HasRankRaw U β) (n : ℕ) :
    Valid (run q U n) ∧ Stable (run q U n) ∧ HasRankRaw (run q U n) (β+ω*((2^n:ℕ):O)) := by
  induction n generalizing U β with
  | zero => simpa using zero_state v s a rr
  | succ n ih =>
    obtain ⟨vp,sp,rp⟩ := ih a v s rr
    have ap : ready q (run q U n) := by
      rw [run]
      exact ready_append (ready_append (ready_append a _) _) _
    obtain ⟨_,so,ro⟩ := ih ap vp sp rp
    obtain ⟨vn,sn⟩ := extend_state a vp sp
    refine ⟨vn,sn,(rank_mChain (run_returns a vp sp vn so)).mpr ?_⟩
    have dbl : ((2^(n+1):ℕ):O)=((2^n:ℕ):O)+((2^n:ℕ):O) := by
      rw [←Nat.cast_add,pow_succ];congr 1;omega
    rw [dbl,mul_add,←add_assoc]
    exact ro

#print axioms run_returns
#print axioms run_exact

def boundary (q : ℕ) (U : Pat) : Pat :=
  run q U 1++[nodeRow (U.length+q+1) ((run q U 1).length+1)]

private theorem copies_pair (a : ready q U) (n : ℕ) :
    let h := U.length+1
    let b := h+1
    let k := h+q
    copies k (pair q h b k) n=pairs q h b k n := by
  intro h b k
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RawTransientClosure.copies,ih,pairs]
    congr 1
    have sz : (pair q h b k).length=2 := rfl
    rw [sz]
    have qlt : q<k := by dsimp [k,h];omega
    have hlt : h<k := by have := a.1;dsimp [k];omega
    have blt : b+(q-3)<k := by have := a.1;dsimp [b,k];omega
    exact pair_low a.1 qlt hlt blt le_rfl

private theorem boundary_shape (a : ready q U) (v : Valid U) (s : Stable U) {β : O}
    (r : HasRankRaw U β) :
    Valid (boundary q U) ∧ Stable (boundary q U) ∧ Raw.case (boundary q U)=.limit := by
  let Y := run q U 1
  let k := U.length+q+1
  have ad : 3≤k := by have := a.1;dsimp [k];omega
  have yf : k≤Y.length := by dsimp [Y,k];rw [run_len a 1];omega
  obtain ⟨yv,ys,yr⟩ := run_exact a v s r 1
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

theorem boundary_expand (a : ready q U) (v : Valid U) (s : Stable U) {β : O}
    (r : HasRankRaw U β) (m : ℕ) :
    rawStep (boundary q U) m=some (run q U (2^(m+1))) := by
  let Y := run q U 1
  let h := U.length+1
  let b := h+1
  let k := h+q
  have eq : boundary q U=Y++[nodeRow k (Y.length+1)] := by
    have f : U.length+q+1=k := by dsimp [k,h];omega
    simp only [boundary,Y,f]
  obtain ⟨bv,_,bc⟩ := boundary_shape a v s r
  have ad : 3≤k := by have := a.1;dsimp [k];omega
  have yf : k≤Y.length := by dsimp [Y,k,h];rw [run_len a 1];omega
  have e := node_step (eq ▸ bv) ad yf m
  have pre : Y=run q U 0++pair q h b k := by
    simp only [Y,run,pairs,List.nil_append,List.append_nil,h,b,k,Nat.mul_zero,Nat.add_zero]
  have atPre : (run q U 0).length=k-1 := by
    rw [run_len a 0]
    dsimp [k,h]
    omega
  have prefixEq : Y.take (k-1)=run q U 0 := by
    rw [pre]
    exact List.take_left' atPre
  have tailEq : Y.drop (k-1)=pair q h b k := by
    rw [pre]
    exact List.drop_left' atPre
  rw [←eq,prefixEq,tailEq,copies_pair a] at e
  simpa only [run,pairs,List.append_nil,h,b,k] using e

theorem boundary_rank (a : ready q U) (v : Valid U) (s : Stable U) {β : O} (r : HasRankRaw U β) :
    Valid (boundary q U) ∧ Stable (boundary q U) ∧ HasRankRaw (boundary q U) (β+ω*ω) := by
  obtain ⟨valid,stable,kind⟩ := boundary_shape a v s r
  refine ⟨valid,stable,?_⟩
  let f (m : ℕ) : O := β+ω*((2^(2^(m+1)):ℕ):O)
  have proof (m : ℕ) : HasRankRaw (run q U (2^(m+1))) (f m) :=
    (run_exact a v s r _).2.2
  have cofinal : (⨆ m,f m)=β+ω*ω := by
    have core : (⨆ m : ℕ,ω*((2^(2^(m+1)):ℕ):O))=ω*ω := by
      rw [←iSup_mul_natCast]
      apply le_antisymm
      · exact Ordinal.iSup_le fun m=>Ordinal.le_iSup (fun k : ℕ=>ω*(k:O)) (2^(2^(m+1)))
      · apply Ordinal.iSup_le
        intro k
        have bound : k ≤ 2^(2^(k+1)) :=
          (Nat.lt_two_pow_self (n:=k)).le.trans <|
            (Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=k+1);omega))
        exact (mul_le_mul_right (by exact_mod_cast bound) ω).trans
          (Ordinal.le_iSup (fun m : ℕ=>ω*((2^(2^(m+1)):ℕ):O)) k)
    have bounded : BddAbove (Set.range fun m : ℕ=>ω*((2^(2^(m+1)):ℕ):O)) := by
      refine ⟨ω*ω,?_⟩
      rintro _ ⟨m,rfl⟩
      rw [←iSup_mul_natCast]
      exact Ordinal.le_iSup _ (2^(2^(m+1)))
    rw [←core,(Ordinal.isNormal_add_right β).map_iSup bounded]
  rw [←cofinal]
  exact .lim f (fun m=>run q U (2^(m+1))) kind
    (fun m=>by simpa only [rawStep,kind] using boundary_expand a v s r m) proof

def prepared (q : ℕ) : Pat := base++fillers 3 (q-2)

theorem prepared_exact (lo : 3≤q) :
    ready q (prepared q) ∧ Valid (prepared q) ∧ Stable (prepared q) ∧ HasRankRaw (prepared q) 0 := by
  have len : (prepared q).length=q := by simp [prepared,base,fillers];omega
  refine ⟨⟨lo,len.ge,?_⟩,?_⟩
  · unfold predecessor prepared
    rw [List.getD_append_right _ _ _ _ (by change 2≤q-1;omega),
      show q-1-base.length=q-3 by change q-1-2=q-3;omega]
    have k : q-3 < (fillers 3 (q-2)).length := by simp [fillers];omega
    rw [List.getD_eq_getElem _ _ k]
    change fromEnd ((List.range' 3 (q-2)).map inert)[q-3].1 3≤2
    rw [List.getElem_map]
    change 0≤2
    decide
  · exact fill_exact (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
      (show HasRankRaw base 0 from .zero (by decide)) (q-2)

theorem unbounded_double_overlap (q : ℕ) (lo : 3≤q) :
    ∃ P, Valid P ∧ Stable P ∧ HasRankRaw P (ω*ω) ∧
      ∃ r∈P,r.1.length=2*q+2 ∧ r.2=q := by
  obtain ⟨a,v,s,r⟩ := prepared_exact (q:=q) lo
  obtain ⟨vp,sp,rp⟩ := boundary_rank a v s r
  refine ⟨boundary q (prepared q),vp,sp,by simpa using rp,?_⟩
  let h := (prepared q).length+1
  let b := h+1
  let j := (run q (prepared q) 0).length+1
  refine ⟨ribbon q h b j,?_,ribbon_len lo,rfl⟩
  have m : ribbon q h b j∈pair q h b j := by simp [pair]
  exact List.mem_append_left _ (by
    rw [full_eq a 0]
    exact List.mem_append_right _ m)

theorem unbounded_nonnative_double_overlap (q : ℕ) (lo : 3≤q) :
    ∃ P, Valid P ∧ Stable P ∧ HasRankRaw P (ω*ω) ∧
      (∃ r∈P,r.1.length=2*q+2 ∧ r.2=q) ∧
      ∀ k, ¬ RawRelativeClosure.Under (LogicUnity.Lanes.AstraA7.Stages.startTape k) P := by
  obtain ⟨P,v,s,r,⟨x,xP,len,step⟩⟩ := unbounded_double_overlap q lo
  refine ⟨P,v,s,r,⟨x,xP,len,step⟩,?_⟩
  intro k u
  open LogicUnity.Lanes.AstraA8.Wide.Excess RawNativeFamilyBoundary in
  have pref := (trace_under (every_starter_valid k) u).2
  have entry : (2*q+2,q)∈LogicUnity.Lanes.AstraA8.Wide.Excess.trace P := by
    apply List.mem_filterMap.mpr
    refine ⟨x,xP,?_⟩
    unfold LogicUnity.Lanes.AstraA8.Wide.Excess.mark
    rw [if_pos (by rw [len,step];omega),len,step]
  have e := RawNativeFamilyBoundary.starter_excess k (pref entry)
  simp at e
  omega

#print axioms boundary_rank
#print axioms unbounded_double_overlap

end LogicUnity.CrossRepo.RawParametricOverlap
