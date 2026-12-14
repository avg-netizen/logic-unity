import LogicUnity.CrossRepo.DeepItemsCapture
import LogicUnity.CrossRepo.DeepItemsStability

/-! The pair placed after an Items list: four M calls (note A-R982).

Under an ordinary owner with parent `p` and index `j`, after a list `i` whose next free
index is `a`, the rows `[p,j,a,a+1]/1, [p,j,a,a+1,a+2]/2, [a,a+1,a+2,a+3]/1` are
turned by four M calls into the row word of

    unit i (mark nil (copy nil (node nil i))).

This generalizes `ForeignItemAtom.four_moves` (the case of the empty list, `a = j+1`).
The first three calls are local to the three rows; the fourth is the copy request of
`DeepItemsCapture`, whose destination is the new copy head. -/
namespace LogicUnity.CrossRepo.DeepItems.Pair

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs Tag Word emptyRegs)

def unitRow (p j a : ℕ) : Row × ℕ := ([p,j,a,a+1],1)
def markerRow (p j a : ℕ) : Row × ℕ := ([p,j,a,a+1,a+2],2)
def shortOne (a : ℕ) : Row × ℕ := ([a,a+1,a+2,a+3],1)
def oddRow (p j a : ℕ) : Row × ℕ := ([p,j,a+1,a+2,a+3],2)
def copyRow (p j a : ℕ) : Row × ℕ := ([p,j,a,a+1,a+2,a+3],3)
def longRow (p j a : ℕ) : Row × ℕ := ([p,j,a,a+1,a+2,a+3,a+4],3)
def shortTwo (a : ℕ) : Row × ℕ := ([a+1,a+2,a+3,a+4],1)
def outerRow (p j a : ℕ) : Row × ℕ := ([p,j,a,a+2,a+3,a+4],3)

private theorem single {pre mid : Pat} {src req out : Row × ℕ}
    (hmin : 2≤pre.length)
    (lo : fromEnd req.1 (req.2+2)=pre.length+1)
    (hi : fromEnd req.1 (req.2+1)=pre.length+2)
    (hl : req.2+2≤req.1.length)
    (h : ap src.1 req.1 req.2=some out.1) (hs : out.2=src.2) :
    copied (pre++[src]++mid++[req])=some (pre++[src]++mid++[out]) := by
  apply copied_block hl lo.symm (by rw [hi,lo];simp) (by simp;omega)
  simp [optMap,h,←hs]

theorem ap_one {p j a : ℕ} (pj : p<j) (ja : j<a) :
    ap (markerRow p j a).1 (shortOne a).1 1=some (oddRow p j a).1 := by
  simp (disch := omega) [markerRow,shortOne,oddRow,ap,fromEnd,apEntry,optMap,
    List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Nat.add_assoc,
    show ¬a+2<p by omega,show p≤a by omega,show ¬a+2<j by omega,show j≤a by omega,
    show p<a by omega,show j<a by omega]
  omega

theorem ap_two {p j a : ℕ} (pj : p<j) (ja : j<a) :
    ap (unitRow p j a).1 (longRow p j a).1 3=some (shortTwo a).1 := by
  have hb : (p==j)=false := beq_eq_false_iff_ne.2 (by omega)
  simp (disch := omega) [hb,unitRow,longRow,shortTwo,ap,fromEnd,apEntry,optMap,
    List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Nat.add_assoc,
    show ¬a+1<p by omega,show ¬j<p by omega,show ¬a<p by omega,
    show ¬a+1<j by omega,show p<a by omega,show j<a by omega]
  omega

theorem ap_three {p j a : ℕ} (pj : p<j) (ja : j<a) :
    ap (copyRow p j a).1 (shortTwo a).1 1=some (outerRow p j a).1 := by
  simp (disch := omega) [copyRow,shortTwo,outerRow,ap,fromEnd,apEntry,optMap,
    List.idxOf,List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Nat.add_assoc,
    show ¬a+3<p by omega,show p<a+1 by omega,show ¬a+3<j by omega,show j<a+1 by omega]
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

/-- The copied odd row follows a+1, a, j; exactly a is inserted. -/
theorem odd_completion {P : Pat} {p j a : ℕ} (hlen : P.length+1=a) (ja : j<a) :
    let S := P++[unitRow p j a,markerRow p j a]
    fullcomp (S++[oddRow p j a]) (S.length+1)=S++[copyRow p j a,longRow p j a] := by
  obtain ⟨b,rfl⟩ : ∃ b,a=b+1 := ⟨a-1,by omega⟩
  let S := P++[unitRow p j (b+1),markerRow p j (b+1)]
  let q := S++[oddRow p j (b+1)]
  have gt : q.getD (b+1+1-1) ([],0)=markerRow p j (b+1) := by
    have h := getD_len (P++[unitRow p j (b+1)]) (markerRow p j (b+1)) [oddRow p j (b+1)]
      ([],0) (n:=b+1+1-1) (by simp;omega)
    simpa [q,S,List.append_assoc] using h
  have gu : q.getD (b+1-1) ([],0)=unitRow p j (b+1) := by
    have h := getD_len P (unitRow p j (b+1)) [markerRow p j (b+1),oddRow p j (b+1)]
      ([],0) (n:=b+1-1) (by omega)
    simpa [q,S,List.append_assoc] using h
  have chain : chainXs q j (b+1+1) (b+1+1)=[b+1+1,b+1,j] := by
    rw [chainXs,if_pos (by omega),gt]
    change (b+1+1)::chainXs q j (b+1) (b+1)=_
    rw [chainXs,if_pos (by omega),gu]
    change (b+1+1)::(b+1)::chainXs q j b j=_
    rw [chainXs_stop _ (lt_irrefl _)]
  have last : q[S.length]?=some (oddRow p j (b+1)) := by simp [q]
  change fullcomp q (S.length+1)=_
  simp only [fullcomp,Nat.add_sub_cancel,last]
  change comp q (S.length+1) ((chainXs q j (b+1+1) (b+1+1)).drop 1).dropLast=_
  rw [chain]
  change comp q (S.length+1) [b+1]=_
  simp only [comp,Nat.add_sub_cancel,List.insertionSort,last]
  have tk : q.take S.length=S := by simp [q]
  have dr : q.drop (S.length+1)=[] := by simp [q]
  have len : S.length=b+1+1 := by simp [S]; omega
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

theorem stem_eq (o : Owner) (i : Items) :
    o.cursor.read (.unit i (.mark .nil .nil)) =
      o.cursor.read i++[unitRow o.parent o.idx (o.cut i),markerRow o.parent o.idx (o.cut i)] := by
  simp [Cursor.read_eq,Term.word,Word.join,Word.headed,Word.empty,Tag.row,Tag.down,
    Owner.cut,Cursor.addr,Owner.cursor,unitRow,markerRow,List.append_assoc,Nat.add_assoc]

theorem target_eq (o : Owner) (i : Items) :
    o.cursor.read (.unit i (.mark .nil (.copy .nil (.node .nil i)))) =
      (o.cursor.read i++[unitRow o.parent o.idx (o.cut i),markerRow o.parent o.idx (o.cut i)]
        ++[copyRow o.parent o.idx (o.cut i)])++material i (o.cut i+2) (o.cut i+3) := by
  simp [Cursor.read_eq,Term.word,Word.join,Word.headed,Word.empty,Tag.row,Tag.down,
    Owner.cut,Cursor.addr,Owner.cursor,unitRow,markerRow,copyRow,material,
    List.append_assoc,Nat.add_assoc]
  rfl

/-- The four M calls of a pair placed after the list `i`, from stability of the tape up
to the unit row of the pair. -/
theorem four_moves_forest (o : Owner) (i : Items)
    (hU : Stable (o.cursor.enter .unit i.word).front) :
    moves 4 (o.cursor.read (.om i)) =
      some (o.cursor.read (.unit i (.mark .nil (.copy .nil (.node .nil i))))) := by
  let p := o.parent
  let j := o.idx
  let a := o.cut i
  let P := o.cursor.read i
  let S := P++[unitRow p j a,markerRow p j a]
  have hp : 3≤p := o.ge
  have pj : p<j := o.lt
  have ja : j<a := o.lt_cut i
  have plen : P.length+1=a := o.cursor.length_extra i.word
  have pmin : 2≤P.length := by
    have : P=base++o.cursor.extra i.word := rfl
    rw [this]; simp [base]
  have slen : S.length=a+1 := by simp [S]; omega
  have smin : 2≤S.length := by omega
  have st : Stable S := by
    have h : Stable (o.cursor.read (.unit i (.mark .nil .nil))) := by
      rw [Cursor.read_unit,Cursor.read_mark,Cursor.read_nil]
      exact stable_enter_mark ((placed o).unit i) (by rw [Cursor.read_nil]; exact hU)
    rwa [stem_eq] at h
  have sk : Stable (S++[copyRow p j a]) :=
    stable_append_unsuitable st (by simp [copyRow,suitable])
  have c₀ : copied (S++[shortOne a])=some (S++[oddRow p j a]) := by
    have h := @single (P++[unitRow p j a]) [] (markerRow p j a) (shortOne a) (oddRow p j a)
      (by simp;omega) (by change a+1=_;simp;omega) (by change a+2=_;simp;omega)
      (by change 3≤4;decide) (ap_one pj ja) rfl
    simpa [S,List.append_assoc] using h
  have m₀ := complete_last c₀ (by simp [oddRow,suitable]) (odd_completion plen ja) st
  have c₁ : copied ((S++[copyRow p j a])++[longRow p j a]) =
      some ((S++[copyRow p j a])++[shortTwo a]) := by
    have h := @single P [markerRow p j a,copyRow p j a] (unitRow p j a) (longRow p j a)
      (shortTwo a) pmin (by change a=_;omega) (by change a+1=_;omega)
      (by change 5≤7;decide) (ap_two pj ja) rfl
    simpa [S,List.append_assoc] using h
  have m₁ := no_completion c₁ (stable_append_unsuitable sk (by simp [shortTwo,suitable]))
  have c₂ : copied ((S++[copyRow p j a])++[shortTwo a]) =
      some ((S++[copyRow p j a])++[outerRow p j a]) := by
    have h := @single S [] (copyRow p j a) (shortTwo a) (outerRow p j a) smin
      (by change a+2=_;omega) (by change a+3=_;omega)
      (by change 3≤4;decide) (ap_three pj ja) rfl
    simpa only [List.append_nil] using h
  have m₂ := no_completion c₂ (stable_append_unsuitable sk (by simp [outerRow,suitable]))
  let r : o.Request i := .copy (a+2) (a+3) (by omega) (by omega)
  have h₃ := r.raw (P:=S++[copyRow p j a])
    [unitRow p j a,markerRow p j a,copyRow p j a] (by
      have e := o.read_source i
      simp only [S,P,e,List.append_assoc]
      rfl)
  have tgt : (S++[copyRow p j a])++material i (a+2) (a+3) =
      o.cursor.read (.unit i (.mark .nil (.copy .nil (.node .nil i)))) := (target_eq o i).symm
  have c₃ : copied ((S++[copyRow p j a])++[outerRow p j a]) =
      some ((S++[copyRow p j a])++material i (a+2) (a+3)) := h₃.2
  have st₃ : Stable ((S++[copyRow p j a])++material i (a+2) (a+3)) := by
    rw [tgt,Cursor.read_unit]
    exact Term.stable _ ((placed o).unit i) hU
  have m₃ := no_completion c₃ st₃
  have kmin : 2≤(S++[copyRow p j a]).length := by simp;omega
  have e₀ := case_request smin m₀ (by simp [shortOne]; omega)
  have e₁ := case_request kmin m₁ (by simp [longRow,show p≠0 by omega])
  have e₂ := case_request kmin m₂ (by simp [shortTwo])
  have e₃ : Raw.case ((S++[copyRow p j a])++[outerRow p j a])=.M := h₃.1
  have m₀' : M (S++[shortOne a])=some ((S++[copyRow p j a])++[longRow p j a]) := by
    simpa only [List.append_assoc,List.singleton_append] using m₀
  have start : o.cursor.read (.om i)=S++[shortOne a] := by
    rw [Cursor.read_om,stem_eq]
    rfl
  rw [start,← tgt]
  simp only [moves,e₀,m₀',e₁,m₁,e₂,m₂,e₃,m₃,if_true,Option.bind_some]

/-- The four M calls of a pair placed after the list `i`. -/
theorem four_moves (o : Owner) (i : Items) (hs : Stable o.cursor.front) :
    moves 4 (o.cursor.read (.om i)) =
      some (o.cursor.read (.unit i (.mark .nil (.copy .nil (.node .nil i))))) :=
  four_moves_forest o i (stable_enter_unit (i.stable (placed o) hs))

#print axioms odd_completion
#print axioms four_moves
end LogicUnity.CrossRepo.DeepItems.Pair
