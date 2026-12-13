import LogicUnity.Lanes.AstraA8.HistoryPacketArchive

/-! Positions, not just row membership, are necessary to use packet
predecessor certificates in a subsequent literal read. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
variable {C B D : Pat} {n i j : ℕ}

/-- All earlier completions translate a later packet as a unit. Its
old input names stay fixed even when intermediate names are shifted. -/
theorem sweep_packet_position (before : n < i) (jB : j<B.length)
    (su : suitable B[j].1=true) :
    ∃ (L U : Pat) (f : ℕ→ℕ) (d : ℕ),
      sweep C i B D=L++(compBlock B[j] (i+j) (names C B[j])).map (mapRow f)++U ∧
      L.length=j+d ∧ StrictMono f ∧ (∀ x≤n,f x=x) ∧ (∀ x≥i+j,f x=x+d) := by
  induction B generalizing i j with
  | nil => simp at jB
  | cons r B ih =>
    cases j with
    | zero =>
      have on : suitable r.1=true := su
      refine ⟨[],(sweep C (i+1) B D).map (mapRow (sh (i+1) (names C r).length)),id,0,?_,by simp,strictMono_id,fun _ _=>rfl,by simp⟩
      rw [sweep,place,if_pos on,put]
      have idmap : mapRow id=id := by funext q; simp [mapRow]
      simp [idmap]
    | succ j =>
      have fit : j<B.length := by simpa using jB
      have sb : suitable B[j].1=true := su
      obtain ⟨L,U,f,d,e,len,mono,fix,top⟩ := ih (i:=i+1) (by omega) fit sb
      have loc : i+1+j=i+(j+1) := by omega
      rw [loc] at e top
      rw [sweep,place,e]
      by_cases on : suitable r.1=true
      · rw [if_pos on,put]
        let h := sh (i+1) (names C r).length
        refine ⟨compBlock r i (names C r)++L.map (mapRow h),U.map (mapRow h),h∘f,
          d+(names C r).length,?_,?_,(RawStableCopy.shift_mono ..).comp mono,?_,?_⟩
        · have comp : mapRow h ∘ mapRow f=mapRow (h∘f) := by
            funext t
            simp only [Function.comp_apply,mapRow,List.map_map]
          simp only [List.getElem_cons_succ,List.map_append,List.append_assoc,List.map_map,
            show sh (i+1) (names C r).length=h from rfl,comp]
        · simp only [List.length_append,comp_block_length,List.length_map,len];omega
        · intro x hx
          simp only [Function.comp_apply,fix _ hx,h]
          exact if_pos (by omega)
        intro x hx
        simp only [Function.comp_apply,top _ hx,h]
        rw [sh,if_neg (not_lt_of_ge (show i+1≤x+d by omega))]
        exact Nat.add_assoc ..
      rw [if_neg on]
      exact ⟨r::L,U,f,d,by simp only [List.getElem_cons_succ,List.cons_append],
        by simp only [List.length_cons,len];omega,mono,fix,top⟩

/-- In a valid finished tape the position witness determines actual
predecessor edges throughout the packet. This allows arbitrary
shifts made by other completions earlier in the same write. -/
theorem placed_packet_siblings {Z L U : Pat} {r : R} {T : Row} {f : ℕ→ℕ}
    {i d j : ℕ} (row : RowAt i r) (su : suitable r.1=true)
    (loc : L.length+1=i+d) (pos : 0<j) (fit : j≤T.length)
    (fix : f 0=0) (top : ∀ x≥i,f x=x+d)
    (form : Z=L++(compBlock r i T).map (mapRow f)++U) :
    predecessor Z (i+d+j)=i+d+j-1 := by
  let K := compBlock r i T
  have len := comp_block_length r i T
  have h : j<(K.map (mapRow f)).length := by simp only [List.length_map,K,len];omega
  have posK : j<K.length := by simp only [K,len];omega
  unfold predecessor
  rw [form,List.append_assoc,List.getD_append_right _ _ _ _ (by omega),
    show i+d+j-1-L.length=j by omega,List.getD_append _ _ _ _ h,
    List.getD_eq_getElem _ _ h,List.getElem_map]
  have third : fromEnd K[j].1 3=i+j-1 := by
    have e := packet_sibling_edge row su pos fit
    rwa [List.getD_eq_getElem _ _ posK] at e
  change fromEnd (K[j].1.map f) 3=_
  unfold fromEnd at third ⊢
  rw [List.length_map,←fix,List.getD_map,third,top _ (by omega)]
  omega

/-- The one-seam guard holds at the actual receiving prefix of a
placed packet, not only in the unshifted symbolic family. -/
theorem placed_packet_checks {C Z L U : Pat} {r : R} {f : ℕ→ℕ}
    {i d n j : ℕ} (row : RowAt i r) (su : suitable r.1=true)
    (v : Valid Z) (loc : L.length+1=i+d)
    (jpos : 2≤j) (jfit : j≤(names C r).length) (oldNames : ∀ x∈names C r,x≤n)
    (ord : Increasing (names C r)) (fit : ∀ x∈names C r,gapLo r<x ∧ x<gapHi r)
    (fix : ∀ x≤n,f x=x) (top : ∀ x≥i,f x=x+d) (mono : StrictMono f)
    (form : Z=L++(compBlock r i (names C r)).map (mapRow f)++U) :
    let T := names C r
    let S := (compBlock r i T).map (mapRow f)
    let K := L++S.take j
    let q := S.getD j ([],0)
    (∀ k, k+1<j → T.getD k 0∈inputs q ∧ act q (T.getD k 0)=i+d+1+k) ∧
    (∀ k, 0<k → k+1<j → predecessor K (act q (T.getD k 0))=
      act q (predecessor C (T.getD k 0))) ∧
    ((∀ k, k+1<j → predecessor K (act q (T.getD k 0))=
        act q (predecessor C (T.getD k 0))) ↔ act q (predecessor C (T.getD 0 0))=i+d) := by
  intro T S K q
  have ll : S.length=T.length+1 := by simp [S,comp_block_length]
  have jT : j≤T.length := jfit
  have jS : j<S.length := by omega
  have validLen : L.length+j<Z.length := by
    rw [form]; simp only [List.length_append]; change L.length+j<L.length+S.length+U.length;omega
  have tag := v.rows _ validLen
  have tagEq : q=Z[L.length+j] := by
    have same := congrArg (fun X : Pat=>X.getD (L.length+j) ([],0)) form
    change Z.getD (L.length+j) ([],0)=(L++S++U).getD (L.length+j) ([],0) at same
    rw [List.append_assoc,List.getD_append_right _ _ _ _ (by omega),
      Nat.add_sub_cancel_left,List.getD_append _ _ _ _ jS,List.getD_eq_getElem _ _ validLen] at same
    exact same.symm
  have tagZ : RowAt (i+d+j) q := by
    rw [tagEq]
    exact (show L.length+j+1=i+d+j by omega) ▸ tag
  have jP : j<(compBlock r i T).length := by rw [comp_block_length];omega
  have orig := comp_block_at row su ord fit j jP
  have tagQ : q=mapRow f (compBlock r i T)[j] := by
    unfold q S
    rw [List.getD_eq_getElem _ _ jS]
    exact List.getElem_map _
  have image (k : ℕ) (hk : k+1<j) :
      T.getD k 0∈inputs q ∧ act q (T.getD k 0)=i+d+1+k := by
    obtain ⟨named,action⟩ := packet_input_image (k:=k) row su ord fit jT hk
    rw [List.getD_eq_getElem _ _ jP] at named action
    have nf : f (T.getD k 0)=T.getD k 0 := by
      apply fix
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact oldNames _ (List.getElem_mem _)
    have transported := map_named_action orig (tagQ ▸ tagZ) mono named
    rw [←tagQ,nf,action,top _ (by omega)] at transported
    have mapped : inputs q=(inputs (compBlock r i T)[j]).map f := by
      rw [tagQ]
      simp only [inputs,arity,mapRow,List.length_map,List.map_take]
    exact ⟨by rw [mapped,←nf];exact List.mem_map_of_mem named,transported.trans (by omega)⟩
  have klen : K.length=L.length+j := by
    simp [K,List.length_take,Nat.min_eq_left jS.le]
  have kpre : K<+:Z := by
    rw [form]
    unfold K
    obtain ⟨V,e⟩ := List.take_prefix j S
    refine ⟨V++U,?_⟩
    change (L++S.take j)++(V++U)=(L++S)++U
    calc
      _ = (L++(S.take j++V))++U := by simp only [List.append_assoc]
      _ = _ := by rw [e]
  have siblings (a : ℕ) (pos : 0<a) (bound : a≤j-1) :
      predecessor K (i+d+a)=i+d+a-1 := by
    have old : i+d+a≤K.length := by omega
    have same : K.take K.length=Z.take K.length := by
      rw [List.take_length]
      exact List.prefix_iff_eq_take.mp kpre
    rw [RawSpineCompletion.preceding_same same (by omega) old]
    exact placed_packet_siblings row su loc pos (by omega : a≤T.length) (fix 0 (by omega)) top form
  have e := packet_archive_one_seam (C:=C) (Z:=K) (r:=r) (f:=q) (s:=j-1) (i:=i+d) (by omega)
    (by omega : j-1≤(names C r).length) (fun a h=>(image a (by omega)).2) siblings
  refine ⟨image,?_,?_⟩
  · intro k pos hk
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    exact preserved_inserted_edge (by omega : b+1<j-1)
      (by omega : j-1≤(names C r).length) (fun a h=>(image a (by omega)).2) siblings
  exact (show (∀ k, k+1<j → _) ↔ (∀ k<j-1, _) from
    ⟨fun h k ks=>h k (by omega),fun h k ks=>h k (by omega)⟩).trans e

theorem placed_packet_archive {C Z L U : Pat} {r : R} {f : ℕ→ℕ}
    {i d n j : ℕ} (row : RowAt i r) (su : suitable r.1=true)
    (v : Valid Z) (loc : L.length+1=i+d)
    (jpos : 2≤j) (jfit : j≤(names C r).length) (oldNames : ∀ x∈names C r,x≤n)
    (ord : Increasing (names C r)) (fit : ∀ x∈names C r,gapLo r<x ∧ x<gapHi r)
    (fix : ∀ x≤n,f x=x) (top : ∀ x≥i,f x=x+d) (mono : StrictMono f)
    (form : Z=L++(compBlock r i (names C r)).map (mapRow f)++U) :
    let T := names C r
    let S := (compBlock r i T).map (mapRow f)
    let K := L++S.take j
    let q := S.getD j ([],0)
    (∀ k, k+1<j → predecessor K (act q (T.getD k 0))=
        act q (predecessor C (T.getD k 0))) ↔ act q (predecessor C (T.getD 0 0))=i+d :=
  (placed_packet_checks row su v loc jpos jfit oldNames ord fit fix top mono form).2.2

#print axioms placed_packet_checks
#print axioms placed_packet_archive
#print axioms sweep_packet_position
#print axioms placed_packet_siblings
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
