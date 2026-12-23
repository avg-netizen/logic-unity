import LogicUnity.CrossRepo.DotCrossRootWideSeamRows
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootWideSeam
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal
open scoped Ordinal

/- The following affine identities are the physical identities used
by RawFrozenSuffixCompletion, whose helpers were private. They make
the scope of the generalization explicit: only the closure invariant
changes, not the completion or its address map. -/
private theorem range_lift (d a n : ℕ) (hi : 3  ≤  a) :
    (List.range' a n).map (sh 3 d)=List.range' (a+d) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.range'_succ,List.map_cons,sh,if_neg (by omega)]
    rw [ih _ (by omega),show a+1+d=a+d+1 by omega]

private theorem core_lift (d : ℕ) (r : Row×ℕ) (S : Row) :
    (completedCore r S).map (sh 3 d)=completedCore (mapRow (sh 3 d) r) (S.map (sh 3 d)) := by
  simp [completedCore,mapRow,List.map_take,List.map_drop,List.map_dropLast,List.map_append]

private theorem compBlock_lift (d i : ℕ) (r : Row×ℕ) (S : Row) (hi : 3  ≤  i) :
    Lift d (compBlock r i S)=compBlock (mapRow (sh 3 d) r) (i+d) (S.map (sh 3 d)) := by
  simp only [Lift,compBlock,List.map_append,List.map_cons,List.map_nil,List.length_map,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply,mapRow,List.map_append]
    rw [range_lift _ _ _ (by omega),show i+1+d=i+d+1 by omega,
      core_lift, List.map_take]
    rfl
  · congr 1
    simp only [mapRow,List.map_append]
    rw [range_lift _ _ _ (by omega),show i+1+d=i+d+1 by omega,core_lift]
    rfl

private theorem bump_lift (d i n : ℕ) (hi : 3  ≤  i) (x : ℕ) :
    sh 3 d (bump i n x)=bump (i+d) n (sh 3 d x) := by
  unfold bump sh
  split_ifs <;> omega

private theorem later_lift (d i n : ℕ) (hi : 3  ≤  i) (r : Row×ℕ) :
    mapRow (sh 3 d) (laterRow i n r)=laterRow (i+d) n (mapRow (sh 3 d) r) := by
  simp only [laterRow,mapRow,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact bump_lift d i n hi x

private def suffixSplice (D : Pat) (k : ℕ) (r : Row×ℕ) (S : Row) :=
  D.take k++compBlock r (k+3) S++(D.drop (k+1)).map (laterRow (k+3) S.length)

private theorem splice_inflate {U D : Pat} {k : ℕ} (u : Valid U)
    (r : Row×ℕ) (S : Row) :
    let d := U.length-2
    let f := sh 3 d
    splice (inflate U D) (U.length+k) (mapRow f r) (S.map f)=
      inflate U (suffixSplice D k r S) := by
  intro d f
  let j := k+3
  have n := u.base_len
  have jd : U.length+k+1=j+d := by dsimp [j,d];omega
  have take : (inflate U D).take (U.length+k)=U++Lift d (D.take k) := by
    simp only [inflate,List.take_append,List.take_of_length_le (Nat.le_add_right ..),
      Nat.add_sub_cancel_left,Lift,List.map_take,d]
  have drop : (inflate U D).drop (U.length+k+1)=Lift d (D.drop (k+1)) := by
    simp only [inflate,List.drop_append,List.drop_of_length_le (by omega : U.length  ≤  U.length+k+1),
      List.nil_append,show U.length+k+1-U.length=k+1 by omega,Lift,List.map_drop,d]
  have after : (Lift d (D.drop (k+1))).map (laterRow (j+d) S.length)=
      Lift d ((D.drop (k+1)).map (laterRow j S.length)) := by
    simp only [Lift,List.map_map]
    apply List.map_congr_left
    intro t _
    exact (later_lift d j S.length (by dsimp [j];omega) t).symm
  unfold splice
  rw [take,drop,jd,←compBlock_lift d j r S (by dsimp [j];omega),
    List.length_map,after]
  simp only [inflate,Lift,suffixSplice,List.map_append,List.append_assoc,j,d]

private theorem splice_at_base {D : Pat} {k : ℕ} (r : Row×ℕ) (S : Row) :
    splice (base++D) (2+k) r S=base++suffixSplice D k r S := by
  have u : Valid base := valid_iff_syntax.mpr (by decide)
  have e := splice_inflate (D:=D) (k:=k) u r S
  have f : sh 3 (base.length-2)=id := by funext x;unfold sh;change (if x<3 then x else x+0)=x;split <;> simp
  simpa only [inflate_base,show base.length=2 from rfl,show 2-2=0 by decide,
    show sh 3 0=id from f,List.map_id,
    show mapRow id r=r by cases r; simp [mapRow]] using e

private theorem fullcomp_at {k : ℕ} {r : Row×ℕ} {P : Pat}
    (e : P[k]?=some r) :
    fullcomp P (k+1)=comp P (k+1) (inserted P (gapLo r) (gapHi r)) := by
  unfold fullcomp
  rw [Nat.add_sub_cancel,e]
  rfl

private theorem root_gap_of_base {P : Pat} (v : Valid P) (z : Row) :
    inserted P (gapLo ([0,1,2]++z,2)) (gapHi ([0,1,2]++z,2))=[] := by
  have e := v.starts.getElem (i:=1) (show 1<base.length by decide)
  have pred : predecessor P 2=1 := by
    unfold predecessor
    rw [show 2-1=1 by decide,List.getD_eq_getElem _ _ (by have := v.base_len;omega)]
    exact congrArg (fun t : Row×ℕ=>fromEnd t.1 3) e.symm
  exact triv_of_predecessor (r:=([0,1,2]++z,2)) (show 1<2 by decide) (show predecessor P 2 ≤ 1 by omega)

private theorem high_app {s t : Row} (hs : High s) (ht : High t) : High (s++t) :=
  fun x h=>(List.mem_append.mp h).elim (hs x) (ht x)

/-- An active suitable row has all entries from its old cut index
onwards high. The completion's new cut and first image lie inside
this high tail. -/
theorem compFace_wide {r : Row×ℕ} {i m k : ℕ} (v : RowAt i r) (h : WideActive r)
    (suit : suitable r.1=true) {T : Row} (hi : High T) (tm : T.length=m)
    (mp : 0<m) (km : k=m∨k=m+1) :
    WideActive (completedCore r T++List.range' (i+1) k,r.2+m) := by
  have len := (suitable_size v suit).1
  have lpos := v.step_pos
  have fit := v.step_fits
  have idx : r.2-1<r.1.length := by omega
  have cut : r.1.getD (r.2-1) 0≥3 := by
    have a := h.cut
    unfold cutLo fromEnd at a
    rw [len,show 2*r.2+1-(r.2+2)=r.2-1 by omega] at a
    exact a
  have tail_hi : ∀ j, r.2-1≤j→j<r.1.length→3≤r.1.getD j 0 :=
    fun j lo fit=>cut.trans (ordered_getD v.increasing lo fit)
  have hd : High (r.1.drop r.2) := by
    intro x hit
    obtain ⟨j,jf,eq⟩ := List.getElem_of_mem hit
    have jf' : r.2+j<r.1.length := by simp only [List.length_drop] at jf;omega
    have e : r.1.getD (r.2+j) 0=x := by
      rw [List.getD_eq_getElem _ _ jf']
      simpa only [List.getElem_drop] using eq
    exact e ▸ tail_hi _ (by omega) jf'
  have hl : High [r.1.getD (r.2-1) 0] := by
    intro x h;obtain rfl:=List.mem_singleton.mp h;exact cut
  have pre : r.1.take r.2=r.1.take (r.2-1)++[r.1.getD (r.2-1) 0] := by
    have q := List.take_succ_eq_append_getElem idx
    rw [show r.2-1+1=r.2 by omega] at q
    rw [List.getD_eq_getElem _ _ idx]
    exact q
  let W := completedCore r T++List.range' (i+1) k
  let H := r.1.take (r.2-1)
  let L := [r.1.getD (r.2-1) 0]++T++(r.1.drop r.2).dropLast++List.range' (i+1) k
  have eq : W=H++L := by simp only [W,H,L,completedCore,pre,List.append_assoc]
  have high_range : High (List.range' (i+1) k) := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_range'.mp hx
    have cs:=cuts v
    have := h.cut
    omega
  have hL : High L := high_app (high_app (high_app hl hi) (fun x m=>hd x (List.mem_of_mem_dropLast m))) high_range
  have hlen : H.length=r.2-1 := by simp [H,Nat.min_eq_left idx.le]
  have wlen : W.length=2*r.2+m+k := by
    simp only [W,completedCore,List.length_append,List.length_take,Nat.min_eq_left (by omega : r.2≤r.1.length),
      List.length_dropLast,List.length_drop,List.length_range',tm]
    omega
  have get_high (j : ℕ) (lo : r.2-1≤j) (jh : j<W.length) : 3≤W.getD j 0 := by
    rw [eq,List.getD_append_right _ _ _ _ (hlen ▸ lo)]
    exact high_getD_zero hL (by rw [←hlen] at lo;rw [eq,List.length_append] at jh;omega)
  refine ⟨?_,?_,?_⟩
  · change 3≤W.getD (W.length-(r.2+m+2)) 0
    rw [wlen]
    apply get_high
    · rcases km with rfl|rfl <;> omega
    · rw [wlen];omega
  · exact get_high _ (by omega) (by rw [wlen];omega)
  · change W.headD 0≠2
    have e : W.headD 0=r.1.headD 0 := by
      obtain ⟨a,as,ra⟩ := List.exists_cons_of_ne_nil (show r.1≠[] from by
        intro q;rw [q,List.length_nil] at len;omega)
      simp only [W,completedCore,ra]
      obtain ⟨l,el⟩ := Nat.exists_eq_succ_of_ne_zero lpos.ne'
      rw [el]
      rfl
    rw [e]
    exact h.head

theorem compBlock_wide {r : Row×ℕ} {i : ℕ} (v : RowAt i r) (h : WideActive r)
    (suit : suitable r.1=true) {S : Row} (hi : High S) (p : 0<S.length) :
    WideBody (compBlock r i S) := by
  intro t ht
  unfold compBlock at ht
  rcases List.mem_append.mp ht with draw|last
  · obtain ⟨j,m,rfl⟩ := List.mem_map.mp draw
    have fit := List.mem_range.mp m
    have len : (S.take (j+1)).length=j+1 := by rw [List.length_take,Nat.min_eq_left (Nat.succ_le_iff.mpr fit)]
    exact .active (compFace_wide v h suit (fun x p=>hi x (List.mem_of_mem_take p)) len (by omega) (.inl rfl))
  · obtain rfl := List.mem_singleton.mp last
    exact .active (compFace_wide v h suit hi rfl p (.inr rfl))

theorem later_wide {r : Row×ℕ} {i j k : ℕ} (v : RowAt j r) (h : WideRow r) (lo : 3 ≤ i) :
    WideRow (laterRow i k r) := by
  have eq : laterRow i k r=mapRow (sh (i+1) k) r := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    simp [laterRow,mapRow,bump_eq]
  rw [eq]
  exact wide_shift v (by omega) h

theorem splice_wide {D : Pat} {k : ℕ} (v : Valid (base++D)) (w : WideBody D)
    (fit : k<D.length) (a : WideActive D[k]) (suit : suitable D[k].1=true)
    {S : Row} (hi : High S) (pos : 0<S.length) :
    WideBody (suffixSplice D k D[k] S) := by
  have ri : RowAt (k+3) D[k] := by
    have row := v.rows (base.length+k) (by simp [fit])
    simp only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] at row
    simpa only [show base.length=2 by decide,Nat.add_comm 2 k,Nat.add_assoc] using row
  apply wide_append
  · apply wide_append
    · exact fun r m=>w r (List.mem_of_mem_take m)
    · exact compBlock_wide ri a suit hi pos
  · intro r m
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
    have mm := List.mem_of_mem_drop ms
    obtain ⟨j,jf,eq⟩ := List.getElem_of_mem mm
    have rr := v.rows (base.length+j) (by simp [jf])
    simp only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,eq] at rr
    exact later_wide (i:=k+3) rr (w s mm) (by omega)

theorem completion_wide {U D : Pat} {k : ℕ} (u : Valid U) (v : Valid (base++D))
    (iso : WideBody D) (hk : k<D.length) (good : suitable D[k].1=true) :
    ∃ Y, fullcomp (base++D) (k+3)=base++Y ∧
      fullcomp (inflate U D) (U.length+k+1)=inflate U Y ∧ WideBody Y := by
  let r := D[k]
  let d := U.length-2
  let f := sh 3 d
  have rr : RowAt (k+3) r := by
    have h := v.rows (base.length+k) (by simp only [List.length_append];omega)
    simp only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] at h
    have hh : base.length+k+1=k+3 := by simp [base];omega
    rw [hh] at h
    exact h
  have rr₁ : (base++D)[k+2]?=some r := by
    rw [List.getElem?_append_right (by change 2 ≤ k+2;omega),show k+2-base.length=k by simp [base]]
    exact List.getElem?_eq_getElem hk
  have rr₂ : (inflate U D)[U.length+k]?=some (mapRow f r) := by
    simp only [inflate,Lift,List.getElem?_append_right (Nat.le_add_right ..),
      Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem hk,Option.map_some,f,d,r]
  have vu := inflate_valid u v
  have view {r : Row×ℕ} (h : WideRow r) :
      WideActive r ∨ (∃ z : Row,z.length=2 ∧ r=([0,1,2]++z,2)) ∨
        (∃ z : Row,z.length=3 ∧ r=([0,1,2]++z,3)) := by
    cases h with
    | active hi => exact .inl hi
    | root len _ => exact .inr (.inl ⟨_,len,rfl⟩)
    | node len _ => exact .inr (.inr ⟨_,len,rfl⟩)
  change suitable r.1=true at good
  rcases view (iso r (by exact List.getElem_mem ..)) with rh|⟨z,l,eq⟩|⟨z,l,eq⟩
  · let T := inserted (base++D) (gapLo r) (gapHi r)
    have bounds := gap_bounds rr good
    have fit : gapHi r ≤ (base++D).length := by simp [base];omega
    have plan := copied_insertions (U:=base) (B:=D) (X:=U) v u.starts
      (l:=gapLo r) (h:=gapHi r) fit
    have lo : gapLo (mapRow f r)=f (gapLo r) := by
      change (r.1.map f).getD (r.2-1) 0=f (r.1.getD (r.2-1) 0)
      exact map_getD _ _ (by have := rr.step_fits;omega)
    have hi : gapHi (mapRow f r)=f (gapHi r) := by
      change (r.1.map f).getD r.2 0=f (r.1.getD r.2 0)
      exact map_getD _ _ (by have := rr.step_fits;omega)
    have te : inserted (inflate U D) (gapLo (mapRow f r)) (gapHi (mapRow f r))=T.map f := by
      rw [lo,hi]
      exact plan.symm
    by_cases emp : T=[]
    · exact ⟨D,insertion_empty rr₁ emp,insertion_empty rr₂ (by simp [te,emp]),iso⟩
    let S := T.insertionSort (· ≤ ·)
    have sort : (T.map f).insertionSort (· ≤ ·)=S.map f := by
      symm
      apply List.map_insertionSort
      exact fun x _ y _=>(shift_mono _ _).le_iff_le.symm
    have live : T.map f ≠ [] := by simpa using emp
    have g1 := splice_relation (k+2) rr₁ emp
    have g2 := splice_relation (U.length+k) rr₂ live
    rw [sort] at g2
    have highS : High S := by
      intro x hx
      have g : gapLo r=cutLo r := by
        obtain ⟨len,_⟩ := suitable_size rr good
        unfold gapLo cutLo fromEnd
        rw [len,show 2*r.2+1-(r.2+2)=r.2-1 by omega]
      have lb : 3 ≤ gapLo r := g ▸ rh.cut
      exact lb.trans ((inserted_sort v (lo:=gapLo r) fit).2 x hx).1.le
    refine ⟨suffixSplice D k r S,?_,?_,splice_wide v iso hk rh good highS (by rw [show S.length=T.length from (List.perm_insertionSort ..).length_eq]; exact List.length_pos_iff.mpr emp)⟩
    · rw [fullcomp_at rr₁]
      exact g1.trans (by simpa only [Nat.add_comm] using (splice_at_base (D:=D) (k:=k) r S))
    · rw [fullcomp_at rr₂,te]
      exact g2.trans (splice_inflate u r S)
  · have froot : mapRow f ([0,1,2]++z,2)=([0,1,2]++List.map f z,2) := by
      simp [mapRow,f,sh]
    rw [eq] at rr₁ rr₂
    refine ⟨D,?_,?_,iso⟩
    · exact insertion_empty rr₁ (root_gap_of_base v z)
    · rw [froot] at rr₂
      exact insertion_empty rr₂ (root_gap_of_base vu _)
  · rw [eq] at good
    simp [suitable,l] at good


#print axioms compFace_wide
#print axioms compBlock_wide
#print axioms completion_wide
end LogicUnity.CrossRepo.DotCrossRootWideSeam
