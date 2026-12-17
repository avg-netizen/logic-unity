import LogicUnity.CrossRepo.ParamChildBlock
import LogicUnity.CrossRepo.DeepItemsPair

/-! Exact two-M lowering of a compact donor block, with a variable
number of earlier sibling pairs. The copy retains the whole old forest. -/
namespace LogicUnity.CrossRepo.DotConeDonorStep

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA3
open RawBLPWellFormed RawStableCopy RawOrderedCopy RawFrozenSuffixCopy
open RawStableFrontier RawAncestrySignatures
open scoped Ordinal
set_option maxRecDepth 2000

def unitR (p q c : ℕ) : Row×ℕ := ([p,q,c,c+1],1)
def markR (p q c j : ℕ) : Row×ℕ := ([p,q,c,j,j+1],2)
def shortR (c j : ℕ) : Row×ℕ := ([c,j,j+1,j+2],1)
def oddR (p q j : ℕ) : Row×ℕ := ([p,q,j,j+1,j+2],2)
def copyR (p q c j : ℕ) : Row×ℕ := ([p,q,c,j,j+1,j+2],3)
def longR (p q c j : ℕ) : Row×ℕ := ([p,q,c,j,j+1,j+2,j+3],3)

def donorPairs (p q c j : ℕ) : ℕ → Pat
  | 0 => []
  | n+1 => donorPairs p q c j n ++ [markR p q c (j+2*n),shortR c (j+2*n)]

theorem donorPairs_length (p q c j : ℕ) : ∀ n, (donorPairs p q c j n).length=2*n
  | 0 => rfl
  | n+1 => by simp [donorPairs,donorPairs_length p q c j n];omega

def input (P : Pat) (p q c n : ℕ) : Pat := P++[unitR p q c]++donorPairs p q c (c+1) n
def closeR (P : Pat) (p q c n : ℕ) : Pat :=
  input P p q c n ++ [markR p q c (c+1+2*n)]
def head (P : Pat) (p q c n : ℕ) : Pat :=
  closeR P p q c n ++ [copyR p q c (c+1+2*n)]

theorem inputLen {P : Pat} {p q c n : ℕ} (h : P.length+1=c) :
    (input P p q c n).length=c+2*n := by simp [input,donorPairs_length,←h]; omega

theorem input_succ (P : Pat) (p q c n : ℕ) :
    input P p q c (n+1)=closeR P p q c n++[shortR c (c+1+2*n)] := by
  simp [input,closeR,donorPairs,List.append_assoc]

private theorem ap_mark {p q c j : ℕ} (hpc : p<q) (hqc : q<c) (hcj : c<j) :
    ap (markR p q c j).1 (shortR c j).1 1 = some (oddR p q j).1 := by
  simp (disch := omega) [markR,shortR,oddR,ap,fromEnd,apEntry,optMap,List.idxOf,
    List.findIdx,List.findIdx.go,List.getElem?_cons_zero,List.getElem?_cons_succ,List.getD,Nat.add_assoc,
    show ¬j+1<p by omega,show ¬j+1<q by omega,
    show p<c by omega,show q<c by omega]
  simp [show j≠0 by omega,show ¬j+1<c by omega,show ¬j<c by omega,hcj,Nat.add_comm]
  omega

private theorem completion {P : Pat} {p q c n : ℕ} (h : P.length+1=c) (hq : q<c) :
    let s := closeR P p q c n
    let j := c+1+2*n
    fullcomp (s++[oddR p q j]) (s.length+1)=s++[copyR p q c j,longR p q c j] := by
  let j := c+1+2*n
  let s := closeR P p q c n
  let Q := s++[oddR p q j]
  have len : (input P p q c n).length+1=j := by rw [inputLen h];dsimp [j];omega
  have sl : s.length=j := by simp only [s,closeR,List.length_append,List.length_singleton,len]
  have gt : Q.getD (j-1) ([],0)=markR p q c j := by
    change (input P p q c n++[markR p q c j]++[oddR p q j]).getD (j-1) ([],0)=_
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      getD_len (input P p q c n) (markR p q c j) [oddR p q j] ([],0) (n:=j-1) (by omega)
  have gu : Q.getD (c-1) ([],0)=unitR p q c := by
    change (P++[unitR p q c]++donorPairs p q c (c+1) n++[markR p q c j]++
      [oddR p q j]).getD (c-1) ([],0)=_
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      getD_len P (unitR p q c) (donorPairs p q c (c+1) n++[markR p q c j]++
        [oddR p q j]) ([],0) (by omega : c-1=P.length)
  have step (f x : ℕ) (hf : 0<f) (hx : q<x) :
      chainXs Q q f x = x::chainXs Q q (f-1) (fromEnd (Q.getD (x-1) ([],0)).1 3) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    simp [chainXs,hx]
  have chain : chainXs Q q j j=[j,c,q] := by
    rw [step _ _ (by dsimp [j];omega) (by dsimp [j];omega),gt]
    change j::chainXs Q q (j-1) c=_
    rw [step _ _ (by dsimp [j];omega) hq,gu]
    change j::c::chainXs Q q (j-1-1) q=_
    rw [chainXs_stop _ (lt_irrefl _)]
  have last : Q[s.length]?=some (oddR p q j) := by simp [Q]
  change fullcomp Q (s.length+1)=_
  simp only [fullcomp,Nat.add_sub_cancel,last]
  change comp Q (s.length+1) ((chainXs Q q j j).drop 1).dropLast=_
  rw [chain]
  change comp Q (s.length+1) [c]=_
  simp only [comp,Nat.add_sub_cancel,List.insertionSort,last]
  have tk : Q.take s.length=s := by simp [Q]
  have dr : Q.drop (s.length+1)=[] := by simp [Q]
  change Q.take s.length++_++_++(Q.drop (s.length+1)).map _=_
  rw [tk,dr,sl]
  simp [s,copyR,longR,oddR,List.range',Nat.add_assoc,List.append_assoc,j]

private theorem stableAppend {P : Pat} {r : Row×ℕ} (h : Stable P)
    (t : ∀ D, suitable r.1=true → Triv (P++[r]++D) r) : Stable (P++[r]) := by
  intro D u hu hs
  rcases List.mem_append.1 hu with m | m
  · simpa only [List.append_assoc] using h ([r]++D) u m hs
  · obtain rfl := List.mem_singleton.1 m
    exact t D hs

private theorem fold_triv {q : Pat} (ks : List ℕ)
    (h : ∀ k∈ks,∃ r,q[k]?=some r ∧ Triv q r) :
    ks.foldl (fun acc k => fullcomp acc (k+1)) q=q := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨r,hr,ht⟩ := h k (by simp)
    simp only [List.foldl_cons,fullcomp_triv hr ht]
    exact ih (fun j hj => h j (by simp [hj]))

private theorem complete_last {p P out : Pat} {r : Row × ℕ}
    (cp : copied p=some (P++[r])) (s : suitable r.1=true)
    (hc : fullcomp (P++[r]) (P.length+1)=P++out) (hs : Stable P) :
    M p=some (P++out) := by
  unfold M
  rw [cp]
  change some (((List.range (P++[r]).length).reverse.filter _).foldl _ _)=_
  rw [List.length_append,List.length_singleton,List.range_succ,List.reverse_append]
  change some ((((P.length::(List.range P.length).reverse).filter _).foldl _ _))=_
  have last : suitable (((P++[r]).getD P.length ([],0)).1)=true := by simpa using s
  simp only [List.filter_cons,last,if_true,List.foldl_cons,hc]
  congr 1
  apply fold_triv
  intro k hk
  rw [List.mem_filter,List.mem_reverse,List.mem_range] at hk
  have lt := hk.1
  let z := P[k]
  have mem : z∈P := List.getElem_mem ..
  have he : (P++[r]).getD k ([],0)=z := by
    simp [z,List.getD_eq_getElem?_getD,List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
  exact ⟨z,by simp [z,List.getElem?_append_left lt,List.getElem?_eq_getElem lt],
    hs out z mem (he ▸ hk.2)⟩


private def rebase (p q c j x : ℕ) :=
  if x=p then j else if x=q then j+1 else j+2+x-c

private theorem ap_long_entries {p q c j x : ℕ} (hpq : p<q) (hqc : q<c) (hcj : c<j)
    (hx : x=p ∨ x=q ∨ c≤x ∧ x≤j) :
    apEntry (longR p q c j).1 3 x = some (rebase p q c j x) := by
  rcases hx with hx | hx | ⟨hlo,hhi⟩
  · subst x
    simp [apEntry,longR,rebase,fromEnd,List.getD,List.idxOf,List.findIdx,List.findIdx.go,
      show ¬j<p by omega,show p<c by omega]
  · subst x
    have ne : (p==q)=false := beq_eq_false_iff_ne.2 hpq.ne
    simp [apEntry,longR,rebase,fromEnd,List.getD,List.idxOf,List.findIdx,List.findIdx.go,
      show q≠p by omega,show ¬j<q by omega,show ¬q<p by omega,hqc,ne]
  · simp [apEntry,longR,rebase,fromEnd,List.getD,show x≠p by omega,show x≠q by omega,
      show ¬j<x by omega,show ¬x<p by omega,show ¬x<c by omega]

private theorem ap_long_row {p q c j : ℕ} (hpq : p<q) (hqc : q<c) (hcj : c<j)
    {r : Row×ℕ} (h : ∀ x∈r.1, x=p ∨ x=q ∨ c≤x ∧ x≤j) :
    (ap r.1 (longR p q c j).1 3).map (fun s => (s,r.2)) = some (mapRow (rebase p q c j) r) := by
  have a := ap_of_entries (l:=3) (s:=r.1) (t:=(longR p q c j).1)
    (g:=rebase p q c j) (by simp [longR,fromEnd,List.getD,show c≠0 by omega])
    (fun x hx => ap_long_entries hpq hqc hcj (h x hx))
  rw [a]
  rfl

private theorem opt_append {α β : Type} {f : α→Option β} {P Q : List α} {P' Q' : List β}
    (a : optMap f P=some P') (b : optMap f Q=some Q') :
    optMap f (P++Q)=some (P'++Q') := by
  induction P generalizing P' with
  | nil =>
    have e : P'=[] := (Option.some.inj a).symm
    subst P';exact b
  | cons x xs ih =>
    cases c : f x <;> cases d : optMap f xs <;> simp [optMap,c,d] at a
    subst P'
    simp [optMap,c,ih d]

private theorem copy_unit {p q c j : ℕ} (hpq : p<q) (hqc : q<c) (hcj : c<j) :
    (ap (unitR p q c).1 (longR p q c j).1 3).map (fun s => (s,(1:ℕ))) =
      some (unitR j (j+1) (j+2)) := by
  have e := ap_long_row hpq hqc hcj (r:=unitR p q c)
    (by intro x hx; simp only [unitR,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> omega)
  simpa [unitR,mapRow,rebase,show p≠q by omega,show q≠p by omega,
    show c≠p by omega,show c≠q by omega,show c+1≠p by omega,show c+1≠q by omega,
    show j+2+(c+1)-c=j+2+1 by omega] using e

private theorem copy_pairs {p q c j : ℕ} (hpq : p<q) (hqc : q<c) (hcj : c<j) :
    ∀ n, c+1+2*n ≤ j →
    optMap (fun r : Row×ℕ => (ap r.1 (longR p q c j).1 3).map (fun s => (s,r.2)))
      (donorPairs p q c (c+1) n) = some (donorPairs j (j+1) (j+2) (j+3) n) := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro h
    let t := c+1+2*n
    have ht0 : c<t := by dsimp [t];omega
    have ht2 : t+2≤j := by dsimp [t];omega
    have H₁ := ap_long_row hpq hqc hcj (r:=markR p q c t) (by
      intro x hx
      simp only [markR,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega)
    have H₂ := ap_long_row hpq hqc hcj (r:=shortR c t) (by
      intro x hx
      simp only [shortR,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega)
    have tp : j+2+t-c=j+3+2*n := by dsimp [t];omega
    have tp1 : j+2+(t+1)-c=j+3+2*n+1 := by dsimp [t];omega
    have tp2 : j+2+(t+2)-c=j+3+2*n+2 := by dsimp [t];omega
    have cp : j+2+c-c=j+2 := by omega
    have M₁ : mapRow (rebase p q c j) (markR p q c t) =
        markR j (j+1) (j+2) (j+3+2*n) := by
      simp [mapRow,markR,rebase,cp,tp,tp1,show q≠p by omega,show c≠p by omega,show c≠q by omega,
        show t≠p by omega,show t≠q by omega,show t+1≠p by omega,show t+1≠q by omega]
    have M₂ : mapRow (rebase p q c j) (shortR c t) =
        shortR (j+2) (j+3+2*n) := by
      simp [mapRow,shortR,rebase,cp,tp,tp1,tp2,show c≠p by omega,show c≠q by omega,
        show t≠p by omega,show t≠q by omega,show t+1≠p by omega,show t+1≠q by omega,
        show t+2≠p by omega,show t+2≠q by omega]
    rw [donorPairs,donorPairs]
    exact opt_append (ih (by omega)) (by simp [optMap,H₁,H₂,M₁,M₂,t])

theorem m_open {P : Pat} {p q c n : ℕ} (hpq : p<q) (hqc : q<c) (h : P.length+1=c)
    (s : Stable (closeR P p q c n)) :
    M (input P p q c (n+1)) =
      some (head P p q c n ++ [longR p q c (c+1+2*n)]) := by
  let j := c+1+2*n
  have hcj : c<j := by dsimp [j];omega
  have len : (input P p q c n).length+1=j := by rw [inputLen h];dsimp [j];omega
  have a := ap_mark hpq hqc hcj
  have cp : copied (input P p q c (n+1)) = some (closeR P p q c n++[oddR p q j]) := by
    have mp : optMap (fun r : Row×ℕ => (ap r.1 (shortR c j).1 1).map (fun s => (s,r.2)))
        [markR p q c j] = some [oddR p q j] := by
      simp only [optMap,a,Option.map_some]
      rfl
    have e := copied_block (pre:=input P p q c n) (blk:=[markR p q c j]) (mid:=[])
      (t:=(shortR c j).1) (l:=1) (blk':=[oddR p q j]) (by simp [shortR])
      (show (input P p q c n).length+1=j from len)
      (show [markR p q c j].length=j+1-j by simp)
      (by simp only [List.length_singleton,List.length_nil,Nat.add_zero];rw [len];dsimp [j];omega)
      mp
    simpa only [input_succ,closeR,shortR,List.append_nil,List.append_assoc] using e
  have suit : suitable (oddR p q j).1 = true := by simp [oddR,suitable]
  have L := completion (p:=p) (q:=q) (n:=n) h hqc
  have z := complete_last cp suit L s
  simpa only [head,List.append_assoc,List.cons_append,List.nil_append] using z

theorem second_copied {P : Pat} {p q c n : ℕ} (hpq : p<q) (hqc : q<c) (h : P.length+1=c) :
    let j := c+1+2*n
    copied (head P p q c n ++ [longR p q c j]) =
      some (input (head P p q c n) j (j+1) (j+2) n) := by
  let j := c+1+2*n
  have hcj : c<j := by dsimp [j];omega
  let block := [unitR p q c]++donorPairs p q c (c+1) n
  let suffix := [markR p q c j,copyR p q c j]
  have orig : head P p q c n = P++block++suffix := by
    simp [head,closeR,input,block,suffix,j,List.append_assoc]
  have bl : block.length=1+2*n := by simp [block,donorPairs_length];omega
  have hu := copy_unit hpq hqc hcj
  change (ap (unitR p q c).1 (longR p q c j).1 3).map (fun s => (s,(unitR p q c).2)) = _ at hu
  have m₁ : optMap (fun r : Row×ℕ => (ap r.1 (longR p q c j).1 3).map (fun s => (s,r.2)))
      [unitR p q c] = some [unitR j (j+1) (j+2)] := by simp only [optMap,hu]
  have mp : optMap (fun r : Row×ℕ => (ap r.1 (longR p q c j).1 3).map (fun s => (s,r.2))) block =
      some ([unitR j (j+1) (j+2)]++donorPairs j (j+1) (j+2) (j+3) n) :=
    opt_append m₁ (copy_pairs hpq hqc hcj n le_rfl)
  change copied (head P p q c n ++ [longR p q c j]) =
    some (input (head P p q c n) j (j+1) (j+2) n)
  simp only [input,orig,show j+2+1=j+3 by omega,List.append_assoc]
  have cp := copied_block (pre:=P) (blk:=block) (mid:=suffix)
    (t:=(longR p q c j).1) (l:=3) (by simp [longR])
    (show P.length+1=c from h)
    (show block.length=j-c by rw [bl];dsimp [j];omega)
    (by rw [bl];simp [suffix]) mp
  simpa only [longR,block,List.append_assoc] using cp

private theorem donor_is_mark {p q c j n : ℕ} {r : Row×ℕ}
    (hr : r∈donorPairs p q c j n) (hs : suitable r.1=true) :
    ∃ i, r=markR p q c i := by
  induction n with
  | zero => simp only [donorPairs,List.not_mem_nil] at hr
  | succ n ih =>
    rw [donorPairs,List.mem_append] at hr
    rcases hr with h | h
    · exact ih h
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl
      · exact ⟨_,rfl⟩
      · simp [shortR,suitable] at hs

private theorem stable_append_donor {P : Pat} {p q c j n : ℕ} (hqc : q<c)
    (s : Stable P) (prior : ∀ D, predecessor (P++D) c ≤ q) :
    Stable (P++donorPairs p q c j n) := by
  intro D r hr hs
  rcases List.mem_append.1 hr with left | right
  · simpa only [List.append_assoc] using s (donorPairs p q c j n++D) r left hs
  · obtain ⟨i,rfl⟩ := donor_is_mark right hs
    exact triv_of_predecessor (r:=markR p q c i) hqc
      (by
        change predecessor ((P++donorPairs p q c j n)++D) c ≤ q
        simpa only [List.append_assoc] using prior (donorPairs p q c j n++D))

theorem stable_second {P : Pat} {p q c n : ℕ} (h : P.length+1=c)
    (ss : Stable (closeR P p q c n)) :
    let j := c+1+2*n
    Stable (input (head P p q c n) j (j+1) (j+2) n) := by
  let j := c+1+2*n
  have H : Stable (head P p q c n) :=
    stable_append_unsuitable ss (by simp [copyR,suitable])
  have U : Stable (head P p q c n++[unitR j (j+1) (j+2)]) :=
    stable_append_unsuitable H (by simp [unitR,suitable])
  change Stable ((head P p q c n++[unitR j (j+1) (j+2)])++donorPairs j (j+1) (j+2) (j+3) n)
  apply stable_append_donor (by omega : j+1<j+2) U
  intro D
  have hl : (closeR P p q c n).length=j := by
    simp only [closeR,List.length_append,List.length_singleton,inputLen h,j]
    omega
  have HH : (head P p q c n).length=j+1 := by
    simp only [head,List.length_append,List.length_singleton,hl]
  unfold predecessor
  have get : (head P p q c n++[unitR j (j+1) (j+2)]++D).getD (j+2-1) ([],0) =
      unitR j (j+1) (j+2) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      getD_len (head P p q c n) (unitR j (j+1) (j+2)) D ([],0) (n:=j+2-1) (by omega)
  rw [get]
  simp [unitR,fromEnd,List.getD]

private theorem mode_of_step {P Q : Pat} {r : Row×ℕ}
    (h : 2≤P.length) (step : M (P++[r])=some Q) (first : r.1.take 3≠[0,1,2]) :
    Raw.case (P++[r])=.M := by
  have hc : copied (P++[r])≠none := by intro z;rw [M,z] at step;contradiction
  rw [Raw.case,if_neg (by simp;omega),if_neg hc,kind_concat (by omega)]
  simp [first]

theorem two_steps {P : Pat} {p q c n : ℕ} (hp : 3≤p) (hpq : p<q) (hqc : q<c)
    (h : P.length+1=c) (V : Valid (input P p q c (n+1))) (S : Stable (input P p q c (n+1))) :
    let j := c+1+2*n
    let Q := input (head P p q c n) j (j+1) (j+2) n
    moves 2 (input P p q c (n+1))=some Q ∧ Valid Q ∧ Stable Q := by
  let j := c+1+2*n
  have pre : closeR P p q c n <+: input P p q c (n+1) := by rw [input_succ];exact List.prefix_append ..
  have sc := stable_prefix V S pre
  have S2 := stable_second h sc
  have m1 := m_open hpq hqc h sc
  have m2 : M (head P p q c n++[longR p q c j]) = some (input (head P p q c n) j (j+1) (j+2) n) :=
    M_of_triv (second_copied hpq hqc h) (by simpa only [List.append_nil] using S2 [])
  have hclose : 2≤(closeR P p q c n).length := by
    simp only [closeR,List.length_append,List.length_singleton,inputLen h]
    omega
  have hhead : 2≤(head P p q c n).length := by
    simp only [head,List.length_append,List.length_singleton];omega
  have k1 : Raw.case (input P p q c (n+1))=.M := by
    rw [input_succ] at m1 ⊢
    exact mode_of_step hclose m1 (by simp [shortR];omega)
  have k2 : Raw.case (head P p q c n ++ [longR p q c j])=.M := by
    exact mode_of_step hhead m2 (by simp [longR];omega)
  refine ⟨?_,M_valid (M_valid V (m_open hpq hqc h sc)) m2,S2⟩
  rw [moves,if_pos k1,m_open hpq hqc h sc,Option.bind_some,moves,if_pos k2,m2,Option.bind_some,moves]

/-- Read the active spine by replacing one marked donor at a time by
a fresh copy head and relocating the entire older donor subforest. -/
def opened (P : Pat) (p q c : ℕ) : ℕ → Pat
  | 0 => P++[unitR p q c]
  | n+1 =>
    let j := c+1+2*n
    opened (head P p q c n) j (j+1) (j+2) n

theorem opened_length {P : Pat} {p q c n : ℕ} (h : P.length+1=c) :
    (opened P p q c n).length = c+n*(n+2) := by
  induction n generalizing P p q c with
  | zero => simp [opened,h]
  | succ n ih =>
    let j := c+1+2*n
    have H : (head P p q c n).length+1=j+2 := by
      simp only [head,closeR,List.length_append,List.length_singleton,inputLen h,j]
      omega
    rw [opened,ih H]
    dsimp [j]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem opened_moves {P : Pat} {p q c n : ℕ} (hp : 3≤p) (hpq : p<q) (hqc : q<c)
    (h : P.length+1=c) (V : Valid (input P p q c n)) (S : Stable (input P p q c n)) :
    moves (2*n) (input P p q c n)=some (opened P p q c n) ∧
      Valid (opened P p q c n) ∧ Stable (opened P p q c n) := by
  induction n generalizing P p q c with
  | zero => simpa [input,opened,donorPairs,moves] using And.intro V S
  | succ n ih =>
    let j := c+1+2*n
    let Q := input (head P p q c n) j (j+1) (j+2) n
    obtain ⟨m,V',S'⟩ := two_steps hp hpq hqc h V S
    have hj : 3≤j := by dsimp [j];omega
    have H : (head P p q c n).length+1=j+2 := by
      simp only [head,closeR,List.length_append,List.length_singleton,inputLen h,j]
      omega
    obtain ⟨R,V'',S''⟩ := ih hj (by omega : j<j+1) (by omega : j+1<j+2) H V' S'
    refine ⟨?_,V'',S''⟩
    have addMoves (n m : ℕ) (P : Pat) : moves (n+m) P=(moves n P).bind (moves m) := by
      induction n generalizing P with
      | zero => simp [moves]
      | succ n ih =>
        rw [show n+1+m=(n+m)+1 by omega,moves,moves]
        split_ifs with hv
        · rw [Option.bind_assoc]
          congr 1
          funext x; exact ih x
        · rfl
    rw [show 2*(n+1)=2+2*n by omega,addMoves]
    change moves 2 (input P p q c (n+1)) >>= moves (2*n) = _
    rw [m]
    exact R

def stem : Pat := base++[LogicUnity.Lanes.AstraA7.Resumption.rt 3,LogicUnity.Lanes.AstraA7.Resumption.pt 3 4]

theorem donorPairs_standard : ∀ n, donorPairs 3 4 5 6 n = BOGainLimit.pairs 6 n
  | 0 => rfl
  | n+1 => by
    simp only [donorPairs,BOGainLimit.pairs,donorPairs_standard n]
    rfl

theorem compact_eq_input (n : ℕ) : BOGainLimit.compact n = input stem 3 4 5 n := by
  simp only [input,show 5+1=6 by decide,donorPairs_standard,BOGainLimit.compact,BOGainLimit.seed,stem,unitR,List.append_assoc]
  rfl

def compactOpened (n : ℕ) : Pat := opened stem 3 4 5 n

theorem compact_opening (n : ℕ) : moves (2*n) (BOGainLimit.compact n) = some (compactOpened n) := by
  have h := opened_moves (P:=stem) (p:=3) (q:=4) (c:=5) (n:=n)
    (by decide) (by decide) (by decide) (by decide)
  rw [←compact_eq_input] at h
  exact (h (BOGainLimit.compact_valid n) (BOGainLimit.compact_stable n)).1

theorem compactOpened_length (n : ℕ) : (compactOpened n).length=5+n*(n+2) :=
  opened_length (by decide)

theorem compactOpened_rank (n : ℕ) :
    HasRankRaw (compactOpened (n+1)) (BOCutSeries.gain (n+1)) := by
  have r := BOGainLimit.compact_rank n
  have m := compact_opening (n+1)
  obtain ⟨a,_,ra⟩ := below_moves m r
  have back := rank_of_moves m ra
  exact hasRankRaw_unique back r ▸ ra

#print axioms two_steps
#print axioms opened_moves
#print axioms compact_opening
#print axioms compactOpened_rank
end LogicUnity.CrossRepo.DotConeDonorStep
