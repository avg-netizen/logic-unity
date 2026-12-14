import LogicUnity.CrossRepo.DeepRequestsCapture
import LogicUnity.CrossRepo.DeepRequestsStability
import LogicUnity.CrossRepo.DeepItemsPair

/-! The pair placed after an Items list: four M calls (generated from `DeepItemsPair`),
now under an owner in either form. The fourth call is the copy request of the owner,
whose material is hung under the new copy head with the list lifted by one level. -/
namespace LogicUnity.CrossRepo.DeepRequests.Pair

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs)
open LogicUnity.CrossRepo.DeepItems.Pair (unitRow markerRow shortOne oddRow copyRow longRow
  shortTwo outerRow ap_one ap_two ap_three odd_completion)

private theorem single {pre mid : Pat} {src req out : Row × ℕ}
    (hmin : 2≤pre.length)
    (lo : fromEnd req.1 (req.2+2)=pre.length+1)
    (hi : fromEnd req.1 (req.2+1)=pre.length+2)
    (hl : req.2+2≤req.1.length)
    (h : ap src.1 req.1 req.2=some out.1) (hs : out.2=src.2) :
    copied (pre++[src]++mid++[req])=some (pre++[src]++mid++[out]) := by
  apply copied_block hl lo.symm (by rw [hi,lo];simp) (by simp;omega)
  simp [optMap,h,←hs]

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

private theorem case_request {P : Pat} {r : Row × ℕ} {q : Pat} (hlen : 2≤P.length)
    (hm : M (P++[r])=some q) (hk : r.1.take 3≠[0,1,2]) : Raw.case (P++[r])=.M := by
  have hc : copied (P++[r])≠none := by intro h;rw [M,h] at hm;contradiction
  rw [Raw.case,if_neg (by simp;omega),if_neg hc,kind_concat (by omega)]
  simp [hk]

private theorem no_completion {P Q : Pat} (cp : copied P=some Q) (st : Stable Q) :
    M P=some Q := M_of_triv cp (fun r hr hs => by simpa using st [] r hr hs)

theorem _root_.LogicUnity.CrossRepo.DeepRequests.Owner.bounded (o : Owner) : o.cursor.Bounded := by
  have hpi : o.parent < o.idx := o.lt
  refine ⟨?_,fun f hf => ?_⟩
  · change o.idx < o.cursor.start ∧ o.parent < o.cursor.start ∧ 0 < o.cursor.start ∧ 0 < o.cursor.start
    rw [o.start]; omega
  · obtain ⟨x,y,z⟩ := o.below f hf
    change _ < o.cursor.start ∧ _ < o.cursor.start ∧ _ < o.cursor.start
    rw [o.start]; omega

theorem stem_eq (o : Owner) (i : Items) :
    o.cursor.read (.unit i (.mark .nil .nil)) =
      o.cursor.read i++[unitRow o.parent o.idx (o.cut i),markerRow o.parent o.idx (o.cut i)] := by
  simp [Cursor.read_eq,Term.word,FWord.join,FWord.headed,FWord.empty,Head.row,Head.down,
    Owner.cut,Cursor.addr,Owner.cursor,unitRow,markerRow,List.append_assoc,Nat.add_assoc]

/-- The term reached by the pair: a unit over the list whose marker body is a copy head
with the material of the list under it. -/
def target (o : Owner) (i : Items) : Items :=
  .unit i (.mark .nil (.copy .nil (Term.X o.form .nil (i.lift o.st.length 1))))

theorem target_eq (o : Owner) (i : Items) {B : ℕ → Prop} (hc : o.Capt i B) :
    o.cursor.read (target o i) =
      (o.cursor.read i++[unitRow o.parent o.idx (o.cut i),markerRow o.parent o.idx (o.cut i)]
        ++[copyRow o.parent o.idx (o.cut i)])++o.material i (o.cut i+2) (o.cut i+3) := by
  let c1 := o.cursor.enter .unit i.word
  let c2 := c1.enter .mark FWord.empty
  let c3 := c2.enter .copy FWord.empty
  have s1 : c1.start = o.cut i+1 := Cursor.enter_start ..
  have s2 : c2.start = o.cut i+2 := by rw [Cursor.enter_start,Cursor.addr,s1]; rfl
  have f1 : c1.front = o.cursor.read i ++ [unitRow o.parent o.idx (o.cut i)] := by
    rw [Cursor.enter_front]; rfl
  have f2 : c2.front = c1.front ++ [markerRow o.parent o.idx (o.cut i)] := by
    rw [Cursor.enter_front,Cursor.addr,s1]
    simp [Cursor.extra,Cursor.front,FWord.empty,Head.row,c1,Owner.enter_unit_e,markerRow]
  have e2 : c2.e = ⟨o.cut i+1,o.cut i,o.idx,o.parent⟩ := by
    show Head.mark.down c1.e (c1.addr FWord.empty) = _
    rw [Cursor.addr,s1]; rfl
  have f3 : c3.front = c2.front ++ [copyRow o.parent o.idx (o.cut i)] := by
    rw [Cursor.enter_front,Cursor.addr,s2,e2]
    simp [Cursor.extra,Cursor.front,FWord.empty,Head.row,copyRow]
  have ep : c3.e.p = o.cut i+2 := by
    show c2.addr FWord.empty = _; rw [Cursor.addr,s2]; rfl
  have ad : c3.addr (Term.nil : Items).word = o.cut i+3 := by
    rw [Cursor.addr,Cursor.enter_start,Cursor.addr,s2]; rfl
  have h := o.material_at i hc c3 [o.frame i] rfl (Term.nil : Items) (.inl rfl)
  simp only [List.length_singleton] at h
  unfold target
  rw [Cursor.read_unit,Cursor.read_mark,Cursor.read_copy]
  change c3.read _ = _
  rw [h,Cursor.read_nil,ep,ad,f3,f2,f1]
  simp [List.append_assoc]

/-- The four M calls of a pair placed after the list `i`. -/
theorem four_moves_forest (o : Owner) (i : Items) {B : ℕ → Prop} (hc : o.Capt i B)
    (hU : Stable (o.cursor.enter .unit i.word).front) :
    moves 4 (o.cursor.read (.om i)) = some (o.cursor.read (target o i)) := by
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
      exact stable_enter_mark (Shaped.unit o.bounded i.word) (by rw [Cursor.read_nil]; exact hU)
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
  have h₃ := r.raw hc (P:=S++[copyRow p j a])
    [unitRow p j a,markerRow p j a,copyRow p j a] (by
      have e := o.read_source i
      simp only [S,P,e,List.append_assoc]
      rfl)
  have tgt : (S++[copyRow p j a])++o.material i (a+2) (a+3) = o.cursor.read (target o i) :=
    (target_eq o i hc).symm
  have c₃ : copied ((S++[copyRow p j a])++[outerRow p j a]) =
      some ((S++[copyRow p j a])++o.material i (a+2) (a+3)) := h₃.2
  have st₃ : Stable ((S++[copyRow p j a])++o.material i (a+2) (a+3)) := by
    rw [tgt,target,Cursor.read_unit]
    exact Term.stable _ (Shaped.unit o.bounded _) hU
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

end LogicUnity.CrossRepo.DeepRequests.Pair

#print axioms LogicUnity.CrossRepo.DeepRequests.Pair.four_moves_forest
