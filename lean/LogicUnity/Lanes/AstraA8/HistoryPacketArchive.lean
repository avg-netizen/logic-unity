import LogicUnity.Lanes.AstraA8.HistoryProfileWriteTrace
import LogicUnity.Lanes.AstraA8.HistoryProfileInputGuard
import LogicUnity.CrossRepo.RawCompletionLocality

/-! Completion inserts consecutive predecessor edges within its packet.
These edges supply the archive for the already inserted gap names;
only the entrances into the packet need an independent certificate. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCompletionLocality LogicUnity.Lanes.AstraA8.Wide

private theorem third_of_owned_range {L : Row} {i j : ℕ} (pos : 0<j) :
    fromEnd ((L++[i])++List.range' (i+1) (j+1)) 3=i+j-1 := by
  cases j with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      simp only [List.range',Nat.zero_add,List.append_assoc]
      unfold fromEnd
      simp only [List.length_append,List.length_cons,List.length_nil]
      rw [show L.length+(1+(1+1)) - 3=L.length by omega,
        List.getD_append_right _ _ _ _ (by omega),Nat.sub_self]
      rfl
    | succ k =>
      unfold fromEnd
      rw [List.length_append,List.length_range']
      rw [List.getD_append_right _ _ _ _ (by omega),
        show (L++[i]).length+(k+1+1+1)-3-(L++[i]).length=k by omega,
        List.getD_eq_getElem _ _ (by simp;omega),List.getElem_range']
      omega

theorem packet_sibling_edge {r : R} {T : Row} {i j : ℕ}
    (v : RowAt i r) (s : suitable r.1=true) (pos : 0<j) (le : j≤T.length) :
    fromEnd ((compBlock r i T).getD j ([],0)).1 3=i+j-1 := by
  rw [comp_faces]
  by_cases h : j<T.length
  · rw [List.getD_append _ _ _ _ (by simpa using h),
      List.getD_eq_getElem _ _ (by simpa using h),List.getElem_map,List.getElem_range]
    change fromEnd (completedCore r (T.take (j+1))++List.range' (i+1) (j+1)) 3=_
    obtain ⟨L,c⟩ := core_owned v s (T.take (j+1))
    rw [c]
    exact third_of_owned_range pos
  have same : j=T.length := by omega
  subst j
  have e : ((List.range T.length).map (evenFace r i T)).length = T.length := by simp
  rw [List.getD_append_right _ _ _ _ (by rw [e]),e,Nat.sub_self,List.getD_cons_zero]
  change fromEnd (completedCore r T++List.range' (i+1) (T.length+1)) 3=_
  obtain ⟨L,c⟩ := core_owned v s T
  rw [c]
  exact third_of_owned_range pos

theorem predecessor_splice_sibling {P : Pat} (v : Valid P) {i j : ℕ} (h : i<P.length)
    (awake : suitable P[i].1=true) {T : Row} (pos : 0<j) (le : j≤T.length) :
    predecessor (splice P i P[i] T) (i+1+j)=i+j := by
  unfold predecessor
  rw [show i+1+j-1=i+j by omega,get_splice_body h P[i] T (by omega)]
  have e := packet_sibling_edge (v.rows i h) awake pos le
  omega

private theorem chain_edges (P : Pat) (lo : ℕ) :
    ∀ n x, (chainXs P lo n x).IsChain (fun a b=>predecessor P a=b) := by
  intro n
  induction n with
  | zero => intro x; exact .singleton _
  | succ n ih =>
    intro x
    by_cases h : lo<x
    · rw [chainXs,if_pos h]
      change (x::chainXs P lo n (predecessor P x)).IsChain _
      have next := ih (predecessor P x)
      have shape : ∃ D, chainXs P lo n (predecessor P x)=predecessor P x::D := by
        cases n with
        | zero => exact ⟨[],rfl⟩
        | succ n =>
          by_cases above : lo<predecessor P x
          · exact ⟨_,by rw [chainXs,if_pos above]⟩
          · exact ⟨[],by rw [chainXs,if_neg above]⟩
      obtain ⟨D,shape⟩ := shape
      rw [shape] at next ⊢
      exact List.isChain_cons_cons.mpr ⟨rfl,next⟩
    simp [chainXs,h]

/-- Neighboring inserted names are actual predecessor edges,
not just comparable in the predecessor order. -/
theorem names_edges (P : Pat) (r : R) :
    (names P r).IsChain (fun a b=>predecessor P b=a) := by
  rw [names,List.isChain_reverse]
  exact ((chain_edges P (gapLo r) (gapHi r) (gapHi r)).drop 1).dropLast

theorem names_predecessor {P : Pat} {r : R} {k : ℕ} (h : k+1<(names P r).length) :
    predecessor P (names P r)[k+1]=(names P r)[k]'(by omega) :=
  (List.isChain_iff_getElem.mp (names_edges P r)) k h

private theorem copy_entry_at {r : R} {i k : ℕ} (row : RowAt i r)
    (l : k<r.1.length-(r.2+2)) (j : k+r.2<r.1.length)
    (a : hd r≤r.1[k]'(by omega)) :
    act r (r.1[k]'(by omega))=r.1[k+r.2] := by
  have bound := cuts row
  have lt : r.1[k]'(by omega)<cutLo r := by
    unfold cutLo fromEnd
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (List.pairwise_iff_getElem.mp row.increasing) _ _ (by omega) (by omega) l
  have nodup : r.1.Nodup := List.Pairwise.imp (fun {x y} (h : x<y)=>Nat.ne_of_lt h) row.increasing
  unfold act
  rw [if_pos lt]
  unfold apEntry
  have first : ¬cutHi r < r.1[k]'(by omega) := by omega
  erw [if_neg first,if_neg (not_lt.mpr a),
    if_pos lt,if_pos (List.getElem_mem (by exact Nat.lt_of_le_of_lt (Nat.le_add_right k r.2) j : k<r.1.length)),
    nodup.idxOf_getElem k,
    List.getD_eq_getElem _ _ j]
  rfl

private theorem copy_getD {F : R} {i k : ℕ} (row : RowAt i F) (pos : 0<k)
    (fit : k<F.1.length-(F.2+2)) :
    act F (F.1.getD k 0)=F.1.getD (k+F.2) 0 := by
  have f := row.step_fits
  have inRow : k<F.1.length := by omega
  have outRow : k+F.2<F.1.length := by omega
  have non : 0<F.1.length := by omega
  rw [List.getD_eq_getElem _ _ inRow,List.getD_eq_getElem _ _ outRow]
  apply copy_entry_at row fit outRow
  change F.1.headD 0≤_
  rw [head_getD,List.getD_eq_getElem _ _ non]
  exact ((List.pairwise_iff_getElem.mp row.increasing) _ _ non inRow pos).le

private theorem image_parts {F : R} {i k : ℕ} {L T R U : Row}
    (row : RowAt i F) (shape : F.1=(L++T)++(R++U)) (fstep : F.2=(L++T).length)
    (same : R.length=L.length) (pos : 0<L.length) (haveName : k<T.length)
    (named : L.length+k<F.1.length-(F.2+2)) :
    T.getD k 0∈inputs F ∧ act F (T.getD k 0)=U.getD k 0 := by
  have low : F.1.getD (L.length+k) 0=T.getD k 0 := by
    rw [shape,List.getD_append _ _ _ _ (by rw [List.length_append];omega),
      List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]
  have high : F.1.getD (L.length+k+F.2) 0=U.getD k 0 := by
    rw [shape,List.getD_append_right _ _ _ _ (by omega),
      show L.length+k+F.2-(L++T).length=L.length+k by omega,
      List.getD_append_right _ _ _ _ (by omega),same,Nat.add_sub_cancel_left]
  rw [←low]
  refine ⟨?_,by rw [copy_getD row (by omega) named,high]⟩
  have h : L.length+k<(inputs F).length := ((lengths row).1).symm ▸ named
  have hi : L.length+k<F.1.length := by omega
  rw [List.getD_eq_getElem _ _ hi]
  exact (show (inputs F)[L.length+k]=F.1[L.length+k] from List.getElem_take).symm ▸ List.getElem_mem h

private theorem getD_packet_range (i k n : ℕ) (h : k<n) :
    (List.range' (i+1) n).getD k 0=i+1+k := by
  rw [List.getD_eq_getElem _ _ (by simp;omega),List.getElem_range',Nat.one_mul]

/-- Only names earlier than both cut endpoints are moved inputs.
Their images are consecutive addresses in the previously written part
of this same packet. -/
theorem even_image {r : R} {T : Row} {i j k : ℕ} (row : RowAt i r)
    (suit : suitable r.1=true) (ord : Increasing T)
    (fit : ∀ x∈T,gapLo r<x ∧ x<gapHi r)
    (jT : j<T.length) (kj : k+1<j) :
    T.getD k 0∈inputs (evenFace r i T j) ∧ act (evenFace r i T j) (T.getD k 0)=i+1+k := by
  obtain ⟨sz,step⟩ := suitable_size row suit
  have Frow : RowAt (i+j) (evenFace r i T j) := by
    have e := completed_even row suit ord fit (j+1) (by omega) (by omega)
    simpa only [evenFace,completedCore,Nat.add_assoc,show i+(j+1)-1=i+j by omega] using e
  let L := r.1.take r.2
  let S := T.take (j+1)
  let R := (r.1.drop r.2).dropLast
  let U := List.range' (i+1) (j+1)
  have lL : L.length=r.2 := by simp [L,Nat.min_eq_left (by omega : r.2≤r.1.length)]
  have lS : S.length=j+1 := by simp [S,Nat.min_eq_left (by omega : j+1≤T.length)]
  have lR : R.length=r.2 := by simp only [R,List.length_dropLast,List.length_drop];omega
  have lU : U.length=j+1 := by simp [U]
  have shape : (evenFace r i T j).1=(L++S)++(R++U) := List.append_assoc _ _ _
  have st : (evenFace r i T j).2=r.2+j+1 := rfl
  have len : (evenFace r i T j).1.length=2*(r.2+j+1) := by
    rw [shape];simp only [List.length_append,lL,lS,lR,lU];omega
  have fl : (evenFace r i T j).2=(L++S).length := by
    rw [List.length_append,lL,lS,st];omega
  have eq := image_parts Frow shape fl (by omega) (by omega) (by omega : k<S.length) (by omega)
  have kept : S.getD k 0=T.getD k 0 := by
    rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_take
  rw [kept,show U.getD k 0=i+1+k from getD_packet_range _ _ _ (by omega)] at eq
  exact eq

theorem last_image {r : R} {T : Row} {i k : ℕ} (row : RowAt i r)
    (suit : suitable r.1=true) (ord : Increasing T)
    (fit : ∀ x∈T,gapLo r<x ∧ x<gapHi r) (kT : k+1<T.length) :
    T.getD k 0∈inputs (lastFace r i T) ∧ act (lastFace r i T) (T.getD k 0)=i+1+k := by
  obtain ⟨sz,step⟩ := suitable_size row suit
  have Frow : RowAt (i+T.length) (lastFace r i T) := completed_odd row suit ord fit
  let L := r.1.take r.2
  let R := (r.1.drop r.2).dropLast
  let U := List.range' (i+1) (T.length+1)
  have lL : L.length=r.2 := by simp [L,Nat.min_eq_left (by omega : r.2≤r.1.length)]
  have lR : R.length=r.2 := by simp only [R,List.length_dropLast,List.length_drop];omega
  have lU : U.length=T.length+1 := by simp [U]
  have shape : (lastFace r i T).1=(L++T)++(R++U) := List.append_assoc _ _ _
  have st : (lastFace r i T).2=r.2+T.length := rfl
  have len : (lastFace r i T).1.length=2*(r.2+T.length)+1 := by
    rw [shape];simp only [List.length_append,lL,lR,lU];omega
  have fl : (lastFace r i T).2=(L++T).length := by rw [List.length_append,lL,st]
  obtain ⟨m,e⟩ := image_parts (k:=k) Frow shape fl (by omega) (by omega) (by omega) (by omega)
  exact ⟨m,e.trans (getD_packet_range _ _ _ (by omega))⟩

theorem packet_input_image {r : R} {T : Row} {i j k : ℕ} (row : RowAt i r)
    (suit : suitable r.1=true) (ord : Increasing T)
    (fit : ∀ x∈T,gapLo r<x ∧ x<gapHi r) (jT : j≤T.length) (kj : k+1<j) :
    let q := (compBlock r i T).getD j ([],0)
    T.getD k 0∈inputs q ∧ act q (T.getD k 0)=i+1+k := by
  intro q
  unfold q
  rw [comp_faces]
  have len : ((List.range T.length).map (evenFace r i T)).length=T.length := by simp
  rcases jT.eq_or_lt with e|l
  · subst j
    rw [List.getD_append_right _ _ _ _ (by rw [len]),len,Nat.sub_self,List.getD_cons_zero]
    exact last_image row suit ord fit kj
  rw [List.getD_append _ _ _ _ (by rwa [len]),List.getD_eq_getElem _ _ (by rwa [len]),
    List.getElem_map,List.getElem_range]
  exact even_image row suit ord fit l kj

/-- Beyond the initial even face, the inputs are the original
first half and the inserted names strictly before the lower cut. -/
theorem packet_input_list {r : R} {T : Row} {i j : ℕ} (row : RowAt i r)
    (suit : suitable r.1=true) (jpos : 0<j) (jT : j≤T.length) :
    inputs ((compBlock r i T).getD j ([],0))=r.1.take r.2++T.take (j-1) := by
  obtain ⟨sz,step⟩ := suitable_size row suit
  let L := r.1.take r.2
  let R := (r.1.drop r.2).dropLast
  have lL : L.length=r.2 := by simp [L,Nat.min_eq_left (by omega : r.2≤r.1.length)]
  have lR : R.length=r.2 := by simp only [R,List.length_dropLast,List.length_drop];omega
  rw [comp_faces]
  have len : ((List.range T.length).map (evenFace r i T)).length=T.length := by simp
  rcases jT.eq_or_lt with e|l
  · subst j
    rw [List.getD_append_right _ _ _ _ (by rw [len]),len,Nat.sub_self,List.getD_cons_zero]
    let U := List.range' (i+1) (T.length+1)
    have lU : U.length=T.length+1 := by simp [U]
    have e : arity (lastFace r i T)=r.2+T.length-1 := by
      unfold arity
      change (L++T++R++U).length-(r.2+T.length+2)=_
      simp only [List.length_append,lL,lR,lU]
      omega
    unfold inputs
    rw [e]
    change (L++T++R++U).take (r.2+T.length-1)=L++T.take (T.length-1)
    rw [List.append_assoc (L++T),List.take_append_of_le_length
      (by rw [List.length_append,lL];omega),List.take_append,
      List.take_of_length_le (by omega : L.length≤r.2+T.length-1),lL,
      show r.2+T.length-1-r.2=T.length-1 by omega]
  rw [List.getD_append _ _ _ _ (by rwa [len]),List.getD_eq_getElem _ _ (by rwa [len]),
    List.getElem_map,List.getElem_range]
  let S := T.take (j+1)
  let U := List.range' (i+1) (j+1)
  have lS : S.length=j+1 := by simp [S,Nat.min_eq_left (by omega : j+1≤T.length)]
  have lU : U.length=j+1 := by simp [U]
  have a : arity (evenFace r i T j)=r.2+j-1 := by
    unfold arity
    change (L++S++R++U).length-(r.2+j+1+2)=_
    simp only [List.length_append,lL,lS,lR,lU]
    omega
  unfold inputs
  rw [a]
  change (L++S++R++U).take (r.2+j-1)=L++T.take (j-1)
  rw [List.append_assoc (L++S),List.take_append_of_le_length
    (by rw [List.length_append,lL,lS];omega),List.take_append,
    List.take_of_length_le (by omega : L.length≤r.2+j-1),lL,show r.2+j-1-r.2=j-1 by omega]
  simp [S,List.take_take,Nat.min_eq_left (by omega : j-1≤j+1)]

/-- A named input is read by row index. Consequently any increasing
placement of the entire face conjugates its named-input action, even
when it is not an affine substitution on the old context. -/
theorem map_named_action {r : R} {i j x : ℕ} {f : ℕ→ℕ}
    (row : RowAt i r) (out : RowAt j (mapRow f r)) (mono : StrictMono f) (named : x∈inputs r) :
    act (mapRow f r) (f x)=f (act r x) := by
  obtain ⟨k,hk,e⟩ := List.getElem_of_mem named
  have ha : k<arity r := by rwa [(lengths row).1] at hk
  have kr : k<r.1.length := by unfold arity at ha;omega
  have eq : r.1[k]=x := (List.getElem_take (h:=hk)).symm.trans e
  have fit := row.step_fits
  have shape : k<(mapRow f r).1.length-((mapRow f r).2+2) := by simpa [mapRow,arity] using ha
  have kr' : k+r.2<r.1.length := by unfold arity at ha;omega
  have above := (inputs_between row named).1
  have non : 0<r.1.length := by omega
  have hdmap : hd (mapRow f r)=f (hd r) := by
    change (r.1.map f).headD 0=f (r.1.headD 0)
    rw [head_getD,head_getD,List.getD_eq_getElem _ _ (by simp only [List.length_map];omega),
      List.getD_eq_getElem _ _ non,List.getElem_map]
  have inMap : (mapRow f r).1[k]'(by simp only [mapRow,List.length_map];omega)=f x := by
    change (r.1.map f)[k]'(by simpa only [List.length_map] using kr)=f x
    rw [List.getElem_map,eq]
  have a := copy_entry_at row ha kr' (eq.symm ▸ above)
  rw [eq] at a
  rw [←inMap,copy_entry_at out shape (by simpa [mapRow] using kr')
    (by rw [inMap,hdmap];exact mono.monotone above),a]
  exact List.getElem_map f

/-- A moved inserted name other than the least one carries a
predecessor certificate for free. No relation between the surrounding
contexts is assumed here. Only the edge out through the seam is not
certified by the packet itself. -/
theorem preserved_inserted_edge {C Z : Pat} {r f : R} {s i k : ℕ}
    (input : k+1<s) (support : s≤(names C r).length)
    (image : ∀ j<s, act f ((names C r).getD j 0)=i+1+j)
    (siblings : ∀ j, 0<j → j≤s → predecessor Z (i+j)=i+j-1) :
    let T := names C r
    predecessor Z (act f (T.getD (k+1) 0)) =
      act f (predecessor C (T.getD (k+1) 0)) := by
  intro T
  have h : k+1<T.length := by change s≤T.length at support;omega
  have pred : predecessor C (T.getD (k+1) 0)=T.getD k 0 := by
    rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
    exact names_predecessor h
  rw [pred,image _ input,image _ (by omega : k<s),
    show i+1+(k+1)=i+(k+2) by omega,siblings (k+2) (by omega) (by omega)]
  omega

theorem packet_archive_one_seam {C Z : Pat} {r f : R} {s i : ℕ}
    (pos : 0<s) (support : s≤(names C r).length)
    (image : ∀ j<s, act f ((names C r).getD j 0)=i+1+j)
    (siblings : ∀ j, 0<j → j≤s → predecessor Z (i+j)=i+j-1) :
    let T := names C r
    (∀ j<s, predecessor Z (act f (T.getD j 0))=
      act f (predecessor C (T.getD j 0))) ↔
        act f (predecessor C (T.getD 0 0))=i := by
  intro T
  have e : predecessor Z (act f (T.getD 0 0))=i := by
    rw [image _ pos,Nat.add_zero,siblings 1 (by omega) pos]
    omega
  constructor
  · intro all
    exact (all 0 pos).symm.trans e
  intro seam j h
  cases j with
  | zero => exact e.trans seam.symm
  | succ k => exact preserved_inserted_edge h support image siblings

#print axioms packet_input_list
#print axioms packet_input_image
#print axioms map_named_action
#print axioms preserved_inserted_edge
#print axioms packet_archive_one_seam
#print axioms names_predecessor
#print axioms even_image
#print axioms last_image
#print axioms packet_sibling_edge
#print axioms predecessor_splice_sibling
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
