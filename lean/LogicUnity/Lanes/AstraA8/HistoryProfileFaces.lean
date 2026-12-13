import LogicUnity.Lanes.AstraA8.HistoryProfileTrim
import Mathlib.Data.List.Chain

/-! The generated completion faces partition the original gap into
its consecutive predecessor intervals. In a literal stable-source M
these faces read only old-tape intervals, even after later address
shifts from the completion sweep. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
variable {P B D : Pat} {r : R} {i j n : ℕ} {T : Row}

def evenFace (r : R) (i : ℕ) (T : Row) (j : ℕ) : R :=
  (r.1.take r.2++T.take (j+1)++(r.1.drop r.2).dropLast++List.range' (i+1) (j+1),
    r.2+j+1)

def lastFace (r : R) (i : ℕ) (T : Row) : R :=
  (completedCore r T++List.range' (i+1) (T.length+1),r.2+T.length)

theorem comp_faces : compBlock r i T =
    (List.range T.length).map (evenFace r i T)++[lastFace r i T] := by
  rw [faces]
  simp only [lastFace,completedCore,List.take_length]
  congr 1

theorem even_cuts (row : RowAt i r) (awake : suitable r.1=true) (hj : j<T.length) :
    cutLo (evenFace r i T j)=(gapLo r::T).getD j 0 ∧
      cutHi (evenFace r i T j)=T.getD j 0 := by
  let L := r.1.take r.2
  let R := (r.1.drop r.2).dropLast
  let Q := T.take (j+1)
  let I := List.range' (i+1) (j+1)
  obtain ⟨sz,step⟩ := suitable_size row awake
  have a : L.length=r.2 := by simp [L,Nat.min_eq_left (by omega : r.2≤r.1.length)]
  have b : Q.length=j+1 := by simp [Q,Nat.min_eq_left (by omega : j+1≤T.length)]
  have c : R.length=r.2 := by simp only [R,List.length_dropLast,List.length_drop];omega
  have d : I.length=j+1 := by simp [I]
  have len : (L++Q++R++I).length=2*(r.2+j+1) := by
    simp only [List.length_append,a,b,c,d]
    omega
  change fromEnd (L++Q++R++I) (r.2+j+1+2)=(gapLo r::T).getD j 0 ∧
    fromEnd (L++Q++R++I) (r.2+j+1+1)=T.getD j 0
  have getRight {k : ℕ} (h : k<j+1) :
      (L++Q++R++I).getD (r.2+k) 0=T.getD k 0 := by
    rw [List.append_assoc (L++Q),List.getD_append _ _ _ _ (by simp only [List.length_append,a,b];omega),
      List.getD_append_right _ _ _ _ (by rw [a];omega),a,Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem _ _ (by omega : k<Q.length),List.getD_eq_getElem _ _ (by omega : k<T.length)]
    exact List.getElem_take
  unfold fromEnd
  rw [len,show 2*(r.2+j+1)-(r.2+j+1+1)=r.2+j by omega,getRight (by omega : j<j+1)]
  refine ⟨?_,rfl⟩
  cases j with
  | zero =>
    rw [show 2*(r.2+0+1)-(r.2+0+1+2)=r.2-1 by omega]
    rw [List.append_assoc (L++Q),List.append_assoc L,
      List.getD_append _ _ _ _ (by rw [a];omega),List.getD_cons_zero]
    unfold gapLo
    rw [List.getD_eq_getElem _ _ (by omega : r.2-1<L.length),
      List.getD_eq_getElem _ _ (by omega : r.2-1<r.1.length)]
    exact List.getElem_take
  | succ k =>
    rw [show 2*(r.2+(k+1)+1)-(r.2+(k+1)+1+2)=r.2+k by omega,
      getRight (by omega : k<k+1+1),List.getD_cons_succ]

theorem Path.profile_edges (p : Wide.Path P lo x T) :
    (lo::(T.reverse++[x])).IsChain (fun a b=>predecessor P b≤a) := by
  induction T generalizing x with
  | nil => simpa [Wide.Path] using p
  | cons y ys ih =>
    have e := ih p.2.2
    have h : (lo::(ys.reverse++[y])++[x]).IsChain (fun a b=>predecessor P b≤a) := by
      apply e.append (.singleton _)
      intro a ma b mb
      rw [←List.cons_append,List.getLast?_append,List.getLast?_singleton] at ma
      simp at ma mb
      subst a b
      exact p.1.le
    simpa only [List.reverse_cons,List.cons_append,List.append_assoc] using h

theorem last_cuts (row : RowAt i r) (awake : suitable r.1=true) (ne : 0<T.length) :
    cutLo (lastFace r i T)=T.getLastD 0 ∧ cutHi (lastFace r i T)=gapHi r := by
  obtain ⟨sz,step⟩ := suitable_size row awake
  have len : (lastFace r i T).1.length=2*(lastFace r i T).2+1 := by
    unfold lastFace completedCore
    simp only [List.length_append,List.length_take,List.length_drop,List.length_dropLast,List.length_range']
    rw [Nat.min_eq_left (by omega : r.2≤r.1.length)]
    omega
  have lo : cutLo (lastFace r i T)=gapLo (lastFace r i T) := by
    unfold cutLo fromEnd gapLo
    rw [len,show 2*(lastFace r i T).2+1-((lastFace r i T).2+2)=(lastFace r i T).2-1 by omega]
  have hi : cutHi (lastFace r i T)=gapHi (lastFace r i T) := by
    unfold cutHi fromEnd gapHi
    rw [len,show 2*(lastFace r i T).2+1-((lastFace r i T).2+1)=(lastFace r i T).2 by omega]
  rw [lo,hi]
  exact RawCompletionNormal.final_gaps row awake ne

theorem packet_cuts_bound (row : RowAt i r) (awake : suitable r.1=true) (ne : 0<T.length)
    (older : gapHi r≤n) (namesOlder : ∀ x∈T,x≤n) {f : R}
    (mf : f∈compBlock r i T) : cutLo f≤n ∧ cutHi f≤n := by
  rw [comp_faces] at mf
  rcases List.mem_append.mp mf with ev|last
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ev
    have h := List.mem_range.mp hj
    obtain ⟨a,b⟩ := even_cuts row awake h
    rw [a,b]
    have jl : j<(gapLo r::T).length := by simp;omega
    rw [List.getD_eq_getElem _ _ jl,List.getD_eq_getElem _ _ h]
    refine ⟨?_,namesOlder _ (List.getElem_mem _)⟩
    have m := List.mem_cons.mp (List.getElem_mem jl)
    rcases m with eq|m
    · rw [eq];exact (gap_bounds row awake).1.le.trans older
    exact namesOlder _ m
  obtain rfl := List.mem_singleton.mp last
  obtain ⟨a,b⟩ := last_cuts row awake ne
  rw [a,b]
  rcases List.mem_cons.mp (List.getLastD_mem_cons (l:=T) (a:=0)) with e|m
  · exact ⟨by rw [e];omega,older⟩
  exact ⟨namesOlder _ m,older⟩

theorem shifted_old_cuts {f : R} (pos : 3 ≤ i) (low : cutLo f < i) (high : cutHi f < i) :
    cutLo (mapRow (sh i j) f)=cutLo f ∧ cutHi (mapRow (sh i j) f)=cutHi f := by
  have ren := (Move.shift pos j).total pos (le_rfl (a:=i))
  change fromEnd (f.1.map (sh i j)) (f.2+2)=cutLo f ∧
    fromEnd (f.1.map (sh i j)) (f.2+1)=cutHi f
  rw [ren.last,ren.last]
  exact ⟨if_pos low,if_pos high⟩

theorem sweep_old_face {C : Pat} (lo : 2≤n) (start : n < i)
    (jB : j<B.length) (awake : suitable B[j].1=true)
    {f : R} (mf : f∈compBlock B[j] (i+j) (names C B[j])) (fl : cutLo f≤n) (fh : cutHi f≤n) :
    ∃ t∈sweep C i B D, cutLo t=cutLo f ∧ cutHi t=cutHi f ∧
      t.1.length=f.1.length ∧ t.2=f.2 := by
  induction B generalizing i j with
  | nil => simp at jB
  | cons r B ih =>
    cases j with
    | zero =>
      have live : suitable r.1=true := awake
      simp only [Nat.add_zero] at mf
      refine ⟨f,?_,rfl,rfl,rfl,rfl⟩
      rw [sweep,place,if_pos live,put]
      exact List.mem_append_left _ mf
    | succ j =>
      have jb : j<B.length := by simpa using jB
      have act : suitable B[j].1=true := awake
      have mm : f∈compBlock B[j] (i+1+j) (names C B[j]) := by
        simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using mf
      obtain ⟨t,mt,tl,th,tw,ts⟩ := ih (by omega) jb act mm
      rw [sweep,place]
      by_cases live : suitable r.1=true
      · rw [if_pos live,put]
        have s := shifted_old_cuts (f:=t) (j:=(names C r).length) (i:=i+1)
          (by omega) (by omega) (by omega)
        refine ⟨mapRow (sh (i+1) (names C r).length) t,?_,s.1.trans tl,s.2.trans th,?_,ts⟩
        · exact List.mem_append_right _ (List.mem_map_of_mem mt)
        simpa [mapRow] using tw
      rw [if_neg live]
      exact ⟨t,List.mem_cons_of_mem _ mt,tl,th,tw,ts⟩

theorem span_old_prefix {W Z : Pat} {t : R} (pre : W<+:Z)
    (a : cutLo t≤W.length) (b : cutHi t≤W.length) :
    spanRows Z t=spanRows W t := by
  obtain ⟨U,rfl⟩ := pre
  unfold spanRows
  rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length
    (by rw [List.length_drop];omega)]

/-- Every face actually generated by an opening profile has both cut
endpoints in the old tape. Later completion shifts leave those endpoints
unchanged. Its future literal read uses only the old tape, regardless
of what has since been appended. -/
theorem literal_old_face {W : Pat} {q r g : R} {j : ℕ}
    (v : Valid (W++[q])) (st : Stable W) (hi : 3≤hd q) (fit : Fits q (spanRows W q))
    (jB : j<(spanRows W q).length) (eq : (spanRows W q)[j]=r)
    (suit : suitable r.1=true)
    (opened : names (W++(spanRows W q).map (mapRow (act q))) (mapRow (act q) r)≠[])
    (mf : g∈compBlock (mapRow (act q) r) (W.length+1+j)
      (names (W++(spanRows W q).map (mapRow (act q))) (mapRow (act q) r))) :
    ∃ Y t, M (W++[q])=some Y ∧ t∈Y ∧ cutLo t=cutLo g ∧ cutHi t=cutHi g ∧
      cutHi t≤W.length ∧ t.1.length=g.1.length ∧ t.2=g.2 ∧
      ∀ Z, W<+:Z → spanRows Z t=spanRows W t := by
  let B := spanRows W q
  let C := W++B.map (mapRow (act q))
  let u := mapRow (act q) r
  have old : r∈B := eq ▸ List.getElem_mem _
  have cp := copied_of_fits v hi fit
  have cv : Valid C := copied_valid v cp
  have row := rowAt_last v
  have ren := act_ren row hi
  have member : gapHi r∈inputs q := by
    by_contra notIn
    exact opened ((literal_profile v st hi fit old suit).trans (if_neg notIn))
  have h := (inputs_between row member).2
  have nativeLength : j<B.length := jB
  have min2 : 2≤W.length := by
    have cap := cuts row
    have top : 3≤cutLo q := hi.trans (head_le_cut row.increasing row.step_fits)
    omega
  have inB : (B.map (mapRow (act q)))[j]'(by simp only [List.length_map];exact jB)=u := by
    rw [List.getElem_map,eq]
  have urow : RowAt (W.length+1+j) u := by
    have hj : W.length+j<C.length := by
      change W.length+j<(W++B.map (mapRow (act q))).length
      simp only [List.length_append,List.length_map]
      omega
    have k := cv.rows _ hj
    change RowAt (W.length+j+1) (W++B.map (mapRow (act q)))[W.length+j] at k
    rw [List.getElem_append_right (by omega)] at k
    have suffixIdx : W.length+j-W.length<(B.map (mapRow (act q))).length := by
      simpa only [Nat.add_sub_cancel_left,List.length_map] using nativeLength
    have same : (B.map (mapRow (act q)))[W.length+j-W.length] = u := by
      simpa only [Nat.add_sub_cancel_left] using inB
    rw [same] at k
    simpa only [Nat.add_right_comm] using k
  have us : suitable u.1=true := by simpa [u,mapRow,suitable] using suit
  have su := suitable_size urow us
  have qh : gapHi u≤W.length := by
    rw [show gapHi u=act q (gapHi r) by simp only [u,gapHi,mapRow,ren.get]]
    have mx : gapHi r∈r.1 := by
      have eqLen : r.1.length=u.1.length := (List.length_map _).symm
      have ss : r.2=u.2 := rfl
      unfold gapHi
      rw [List.getD_eq_getElem _ _ (by omega : r.2<r.1.length)]
      exact List.getElem_mem _
    exact ren.low (fit.dom _ old _ mx) (by omega)
  have known : ∀ x∈names C u,x≤W.length := by
    intro x mx
    exact ((inserted_desc cv (lo:=gapLo u) (qh.trans (List.prefix_append W _).length_le)).2 _
      (List.mem_reverse.mp mx)).2.le.trans qh
  have more : 0<(names C u).length := List.length_pos_of_ne_nil opened
  obtain ⟨lg,hg⟩ := packet_cuts_bound urow us more qh known mf
  have occ := sweep_old_face (C:=C) (D:=[]) (n:=W.length) (i:=W.length+1)
    (B:=B.map (mapRow (act q))) (j:=j) min2 (by omega) (by simp only [List.length_map];exact nativeLength)
    (by rwa [inB]) (by rwa [inB]) lg hg
  obtain ⟨t,mt,a,b,tw,ts⟩ := occ
  have run : M (W++[q])=some (finish C) := (finish_copy v cp).1
  refine ⟨finish C,t,run,?_,a,b,b.symm ▸ hg,tw,ts,?_⟩
  · rw [finish_block cv st]
    exact List.mem_append_right _ mt
  exact fun _ pre=>span_old_prefix pre (a.symm ▸ lg) (b.symm ▸ hg)

/-- An old-area read of an actual generated face has a donor strictly
below the ranked old tape in the literal raw call order. This decreases
the native donor, not the possibly much larger test context. -/
theorem strict_old_donor {W Z : Pat} {t : R} (v : Valid W) (st : Stable W)
    (rank : Ranked W) (pre : W<+:Z) (lo : 1≤cutLo t) (ordered : cutLo t≤cutHi t)
    (baseRoom : 3≤cutHi t) (high : cutHi t≤W.length) :
    let H := W.take (cutLo t-1)
    Relation.TransGen (RawCallOrder.StepR RawCallOrder.rawStep) (H++spanRows Z t) W := by
  intro H
  have e : H++spanRows Z t=W.take (cutHi t-1) := by
    rw [span_old_prefix pre (ordered.trans high) high]
    unfold H spanRows
    rw [←List.take_add,show cutLo t-1+(cutHi t-cutLo t)=cutHi t-1 by omega]
  rw [e]
  exact RawStablePrefixAccess.complete_proper_prefix_strict v st rank (by omega) (by omega)

#print axioms comp_faces
#print axioms even_cuts
#print axioms Path.profile_edges
#print axioms packet_cuts_bound
#print axioms sweep_old_face
#print axioms literal_old_face
#print axioms strict_old_donor
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
