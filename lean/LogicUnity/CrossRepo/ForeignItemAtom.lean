import LogicUnity.Lanes.AstraA3.Foreign

/-!
A three-row foreign Items atom under an arbitrary ordinary owner. Its
four actual M calls expose a limit whose children are ordinary Items
with any dyadic number of copy markers. Every call retains the complete
incoming prefix; the only nontrivial completion inserts the unit address.
-/
namespace LogicUnity.CrossRepo.ForeignItemAtom

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA3

/-- The third head is a unit-shaped row in a marker body. The existing
    Word interface already supplies its shift and entry-cover proofs. -/
def word : Word := .headed .unit (.headed .mark (.headed .unit .empty))

theorem word_size : word.size=3 := rfl

theorem word_emit (e : Regs) (k : ℕ) :
    word.emit e k =
      [([e.q,e.p,k,k+1],1),([e.q,e.p,k,k+1,k+2],2),([k,k+1,k+2,k+3],1)] := by
  simp [word,Word.headed,Word.empty,Tag.row,Tag.down,Nat.add_assoc]

def approx (d : ℕ) : Items := .unit .nil (.mark .nil (bare d))

def unitRow (p j : ℕ) : Row × ℕ := ([p,j,j+1,j+2],1)
def markerRow (p j : ℕ) : Row × ℕ := ([p,j,j+1,j+2,j+3],2)
def shortOne (j : ℕ) : Row × ℕ := ([j+1,j+2,j+3,j+4],1)
def oddRow (p j : ℕ) : Row × ℕ := ([p,j,j+2,j+3,j+4],2)
def copyRow (p j : ℕ) : Row × ℕ := ([p,j,j+1,j+2,j+3,j+4],3)
def longRow (p j : ℕ) : Row × ℕ := ([p,j,j+1,j+2,j+3,j+4,j+5],3)
def shortTwo (j : ℕ) : Row × ℕ := ([j+2,j+3,j+4,j+5],1)
def outerRow (p j : ℕ) : Row × ℕ := ([p,j,j+1,j+3,j+4,j+5],3)

def stem (o : Owner) : Pat := o.cursor.front++[unitRow o.parent o.idx,markerRow o.parent o.idx]
def rows (o : Owner) : Pat := o.cursor.front++word.emit o.cursor.e o.cursor.start
def limit (o : Owner) : Pat := stem o++[copyRow o.parent o.idx,nodeRow (o.idx+3) (o.idx+4)]

theorem rows_eq (o : Owner) : rows o=stem o++[shortOne o.idx] := by
  rw [rows,word_emit,o.start]
  simp [stem,Owner.cursor,unitRow,markerRow,shortOne,List.append_assoc,Nat.add_assoc]

theorem front_length (o : Owner) : o.cursor.front.length=o.idx := by
  simp [Owner.cursor,Cursor.front,Owner.idx,List.length_append,Nat.add_assoc]

theorem placed (o : Owner) : Placed .items .nil o.cursor := by
  have hp := o.ge
  have lt : o.parent<o.idx := o.lt
  refine ⟨?_,?_,fun _ => ⟨o,rfl⟩,by simp,by simp⟩
  · change o.idx<o.cursor.start ∧ o.parent<o.cursor.start ∧ 0<o.cursor.start ∧ 0<o.cursor.start
    rw [o.start]
    exact ⟨by omega,by omega,by omega,by omega⟩
  · intro _
    change 3≤o.idx
    omega

theorem approx_emit (o : Owner) (d : ℕ) :
    o.cursor.read (approx d) = stem o++CopyChild.heads
      [o.parent,o.idx,o.idx+1,o.idx+2] 3 (o.idx+3) d := by
  rw [Cursor.read_eq,o.start]
  simp [approx,Term.word,Word.join,Word.headed,Word.empty,Tag.row,Tag.down,
    bare_rows,Owner.cursor,stem,unitRow,markerRow,List.append_assoc,Nat.add_assoc]

theorem stem_stable (o : Owner) (hs : Stable o.cursor.front) : Stable (stem o) := by
  have h := (approx 0).stable (placed o) hs
  simpa only [approx_emit,CopyChild.heads,List.append_nil] using h

theorem stable (o : Owner) (hs : Stable o.cursor.front) : Stable (rows o) := by
  rw [rows_eq]
  exact stable_append_unsuitable (stem_stable o hs) (by simp [shortOne,suitable])

private theorem single {pre mid : Pat} {src req out : Row × ℕ}
    (hmin : 2≤pre.length)
    (lo : fromEnd req.1 (req.2+2)=pre.length+1)
    (hi : fromEnd req.1 (req.2+1)=pre.length+2)
    (hl : req.2+2≤req.1.length)
    (h : ap src.1 req.1 req.2=some out.1) (hs : out.2=src.2) :
    copied (pre++[src]++mid++[req])=some (pre++[src]++mid++[out]) := by
  apply copied_block hl lo.symm (by rw [hi,lo];simp) (by simp;omega)
  simp [optMap,h,←hs]

theorem ap_one {p j : ℕ} (pj : p<j) :
    ap (markerRow p j).1 (shortOne j).1 1=some (oddRow p j).1 := by
  simp (disch := omega) [markerRow,shortOne,oddRow,ap,fromEnd,apEntry,optMap,
    List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Nat.add_assoc,
    show ¬j+3<p by omega,show p≤j by omega]
  omega

theorem ap_two {p j : ℕ} (pj : p<j) :
    ap (unitRow p j).1 (longRow p j).1 3=some (shortTwo j).1 := by
  have hb : (p==j)=false := beq_eq_false_iff_ne.2 (by omega)
  simp (disch := omega) [hb,unitRow,longRow,shortTwo,ap,fromEnd,apEntry,optMap,
    List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Nat.add_assoc,
    show ¬j+2<p by omega,show p≤j by omega,show ¬j<p by omega,show ¬j+1<p by omega]
  omega

theorem ap_three {p j : ℕ} (pj : p<j) :
    ap (copyRow p j).1 (shortTwo j).1 1=some (outerRow p j).1 := by
  simp (disch := omega) [copyRow,shortTwo,outerRow,ap,fromEnd,apEntry,optMap,
    List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Nat.add_assoc,
    show ¬j+4<p by omega,show p<j+2 by omega]
  omega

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

/-- The copied odd row follows j+2, j+1, j; exactly j+1 is inserted. -/
theorem odd_completion {P : Pat} {p j : ℕ} (hlen : P.length=j) :
    let S := P++[unitRow p j,markerRow p j]
    fullcomp (S++[oddRow p j]) (S.length+1)=S++[copyRow p j,longRow p j] := by
  let S := P++[unitRow p j,markerRow p j]
  let q := S++[oddRow p j]
  have gt : q.getD (j+2-1) ([],0)=markerRow p j := by
    have h := getD_len (P++[unitRow p j]) (markerRow p j) [oddRow p j]
      ([],0) (n:=j+2-1) (by simp;omega)
    simpa [q,S,List.append_assoc] using h
  have gu : q.getD (j+1-1) ([],0)=unitRow p j := by
    have h := getD_len P (unitRow p j) [markerRow p j,oddRow p j]
      ([],0) (n:=j+1-1) (by omega)
    simpa [q,S,List.append_assoc] using h
  have chain : chainXs q j (j+2) (j+2)=[j+2,j+1,j] := by
    rw [chainXs,if_pos (by omega),gt]
    change (j+2)::chainXs q j (j+1) (j+1)=_
    rw [chainXs,if_pos (by omega),gu]
    change (j+2)::(j+1)::chainXs q j j j=_
    rw [chainXs_stop _ (lt_irrefl _)]
  have last : q[S.length]?=some (oddRow p j) := by simp [q]
  change fullcomp q (S.length+1)=_
  simp only [fullcomp,Nat.add_sub_cancel,last]
  change comp q (S.length+1) ((chainXs q j (j+2) (j+2)).drop 1).dropLast=_
  rw [chain]
  change comp q (S.length+1) [j+1]=_
  simp only [comp,Nat.add_sub_cancel,List.insertionSort,last]
  have tk : q.take S.length=S := by simp [q]
  have dr : q.drop (S.length+1)=[] := by simp [q]
  have len : S.length=j+2 := by simp [S,hlen]
  change q.take S.length++_++_++(q.drop (S.length+1)).map _=_
  rw [tk,dr,len]
  simp [S,copyRow,longRow,oddRow,List.range',Nat.add_assoc,List.append_assoc]

private theorem case_request {P : Pat} {r : Row × ℕ} {q : Pat} (hlen : 2≤P.length)
    (hm : M (P++[r])=some q) (hk : r.1.take 3≠[0,1,2]) : Raw.case (P++[r])=.M := by
  have hc : copied (P++[r])≠none := by intro h;rw [M,h] at hm;contradiction
  rw [Raw.case,if_neg (by simp;omega),if_neg hc,kind_concat (by omega)]
  simp [hk]

private theorem no_completion {P Q : Pat} (cp : copied P=some Q) (st : Stable Q) :
    M P=some Q := M_of_triv cp (fun r hr hs => by simpa using st [] r hr hs)

theorem four_moves (o : Owner) (hs : Stable o.cursor.front) :
    moves 4 (rows o)=some (limit o) := by
  let p := o.parent
  let j := o.idx
  let P := o.cursor.front
  let S := stem o
  have hp : 3≤p := o.ge
  have pj : p<j := o.lt
  have plen : P.length=j := front_length o
  have smin : 2≤S.length := by simp [S,stem]
  have st : Stable S := stem_stable o hs
  have sk : Stable (S++[copyRow p j]) := stable_append_unsuitable st (by simp [copyRow,suitable])
  have c₀ : copied (S++[shortOne j])=some (S++[oddRow p j]) := by
    have h := @single (P++[unitRow p j]) [] (markerRow p j) (shortOne j) (oddRow p j)
      (by simp;omega) (by change j+2=_;simp;omega) (by change j+3=_;simp;omega)
      (by change 3≤4;decide) (ap_one pj) rfl
    simpa [S,stem,P,p,j,List.append_assoc] using h
  have m₀ := complete_last c₀ (by simp [oddRow,suitable]) (odd_completion plen) st
  have c₁ : copied ((S++[copyRow p j])++[longRow p j]) =
      some ((S++[copyRow p j])++[shortTwo j]) := by
    have h := @single P [markerRow p j,copyRow p j] (unitRow p j) (longRow p j) (shortTwo j)
      (by omega) (by change j+1=_;omega) (by change j+2=_;omega)
      (by change 5≤7;decide) (ap_two pj) rfl
    simpa [S,stem,P,p,j,List.append_assoc] using h
  have m₁ := no_completion c₁ (stable_append_unsuitable sk (by simp [shortTwo,suitable]))
  have c₂ : copied ((S++[copyRow p j])++[shortTwo j]) =
      some ((S++[copyRow p j])++[outerRow p j]) := by
    have slen : S.length=j+2 := by simp [S,stem,front_length];rfl
    have h := @single S [] (copyRow p j) (shortTwo j) (outerRow p j) smin
      (by change j+3=_;omega) (by change j+4=_;omega)
      (by change 3≤4;decide) (ap_three pj) rfl
    simpa only [List.append_nil] using h
  have m₂ := no_completion c₂ (stable_append_unsuitable sk (by simp [outerRow,suitable]))
  have c₃ : copied ((S++[copyRow p j])++[outerRow p j]) =
      some ((S++[copyRow p j])++[nodeRow (j+3) (j+4)]) := by
    let r : o.Request (.nil : Items) := .copy (j+3) (j+4)
      (by rw [o.cut_eq];change o.idx+1+0<j+3;dsimp [j];omega) (by omega)
    have h := r.raw (P:=S++[copyRow p j])
      [unitRow p j,markerRow p j,copyRow p j] (by
        simp [S,stem,Owner.cursor,Cursor.front,material,Term.word,Word.empty,List.append_assoc,p,j])
    simpa [r,Owner.Request.row,Owner.Request.dst,Owner.Request.index,o.cut_eq,
      Term.word,Word.empty,material,outerRow,p,j] using h.2
  have m₃ := no_completion c₃ (stable_append_unsuitable sk (by simp [nodeRow,suitable]))
  have kmin : 2≤(S++[copyRow p j]).length := by simp;omega
  have e₀ := case_request smin m₀ (by simp [shortOne])
  have e₁ := case_request kmin m₁ (by simp [longRow,show p≠0 by omega])
  have e₂ := case_request kmin m₂ (by simp [shortTwo])
  have e₃ := case_request kmin m₃ (by simp [outerRow,show p≠0 by omega])
  have m₀' : M (S++[shortOne j])=some ((S++[copyRow p j])++[longRow p j]) := by
    simpa only [List.append_assoc,List.singleton_append] using m₀
  rw [rows_eq]
  change moves 4 (S++[shortOne j])=_
  simp only [moves,e₀,m₀',e₁,m₁,e₂,m₂,e₃,m₃,if_true,Option.bind_some]
  simp only [limit,S,p,j,List.append_assoc,List.singleton_append]

theorem limit_eq (o : Owner) :
    limit o=(stem o++[copyRow o.parent o.idx])++[nodeRow (o.idx+3) (o.idx+4)] := by
  simp [limit,List.append_assoc]

theorem limit_case (o : Owner) : Raw.case (limit o)=.limit := by
  have e : stem o++[copyRow o.parent o.idx] =
      base++(o.before++[nodeRow o.parent o.idx,unitRow o.parent o.idx,
        markerRow o.parent o.idx,copyRow o.parent o.idx]) := by
    simp [stem,Owner.cursor,Cursor.front,List.append_assoc]
  rw [limit_eq,e,case_node,if_neg (by omega)]

theorem limit_E (o : Owner) (m : ℕ) : E (limit o) m=some (o.cursor.read (approx (2^m))) := by
  have hp := o.ge
  have pj : o.parent<o.idx := o.lt
  rw [approx_emit,limit_eq]
  change E ((stem o++CopyChild.heads [o.parent,o.idx,o.idx+1,o.idx+2] 3 (o.idx+3) 1)++
    [nodeRow (o.idx+3) (o.idx+4)]) m=_
  rw [E_concat,fromEnd_nodeRow (by omega)]
  rw [CopyChild.iter_heads (pre:=stem o)
    (by simp [stem,front_length,Nat.add_assoc]) (by omega)
    (by intro x hx;simp at hx;omega) m 1,one_mul]

theorem runs (o : Owner) (hs : Stable o.cursor.front) :
    ∃ Q,moves 4 (o.cursor.front++word.emit o.cursor.e o.cursor.start)=some Q ∧
      Raw.case Q=.limit ∧ ∀ m,E Q m=some (o.cursor.read (approx (2^m))) :=
  ⟨limit o,four_moves o hs,limit_case o,limit_E o⟩

#print axioms stable
#print axioms odd_completion
#print axioms four_moves
#print axioms limit_E
#print axioms runs
end LogicUnity.CrossRepo.ForeignItemAtom
