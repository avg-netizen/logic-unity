import LogicUnity.Lanes.AstraA6.OlderReturnExpansion

/-! Following the older suffix copy into the next normalization. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification

private theorem chain_ne_nil (P : Pat) (u k x : ℕ) : chainXs P u k x≠[] := by
  cases k with
  | zero=>simp [chainXs]
  | succ k=>simp only [chainXs]; split <;> simp

private theorem triv_next_le {P : Pat} {u v : ℕ} (hv : 2≤v) (hu : u<v)
    (h : ((chainXs P u v v).drop 1).dropLast=[]) :
    fromEnd (P.getD (v-1) ([],0)).1 3≤u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hv
  have H : 2+k=k+1+1 := by omega
  rw [H]
  rw [H,chainXs,if_pos (by omega : u<k+1+1),List.drop_succ_cons,List.drop_zero] at h
  by_contra z
  rw [chainXs,if_pos (by omega)] at h
  generalize q : chainXs P u k _ = xs at h
  cases xs with
  | nil=>exact chain_ne_nil _ _ _ _ q
  | cons z zs=>simp at h

/-- Extension-stability, together with the literal first row, already
implies that every applicable predecessor is witnessed inside the prefix. -/
theorem locally_of_stable_first {P : Pat} (S : Stable P)
    (start : ∃ R, P=([0,1,2],1)::R) : LocallyStable P := by
  intro r hr hs
  let v := r.1.getD r.2 0
  let u := r.1.getD (r.2-1) 0
  change v≤u ∨ (v-1<P.length ∧ fromEnd (P.getD (v-1) ([],0)).1 3≤u)
  by_cases hu : v≤u
  · exact Or.inl hu
  have nonempty : 0<P.length := by obtain ⟨R,e⟩ := start; simp [e]
  have hi : v≤P.length := by
    by_contra big
    let D := List.replicate v ([v,v+1,v+2],1)
    have E : (P++D).getD (v-1) ([],0)=([v,v+1,v+2],1) := by
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [List.getD_eq_getElem _ _ (by simp [D]; omega),List.getElem_replicate]
    have T := S D r hr hs
    change ((chainXs (P++D) u v v).drop 1).dropLast=[] at T
    have W := triv_next_le (by omega) (by omega) T
    rw [E] at W
    change v≤u at W
    contradiction
  refine Or.inr ⟨by omega,?_⟩
  by_cases v1 : v=1
  · obtain ⟨R,e⟩ := start
    simp only [v1,Nat.sub_self,e,List.getD_cons_zero]
    change 0≤u
    omega
  · have T := S [] r hr hs
    simp only [List.append_nil] at T
    exact triv_next_le (by omega) (by omega) T

private theorem positive_blocks_local {U B : Pat} {h : ℕ} (hu : U.length+1=h)
    (pos : 0<B.length) (bound : ∀ r∈B, ∀ x∈r.1, x≤h+B.length)
    (stable : LocallyStable (U++B)) (k : ℕ) :
    LocallyStable (U++(suffixLayout h B pos bound).blocks h (k+1)) := by
  let L := suffixLayout h B pos bound
  change LocallyStable (U++L.blocks h (k+1))
  induction k with
  | zero=>
    have e : sh h 0=id := by funext x; simp [sh]
    have f : mapRow (sh h 0)=id := by funext r; simp [mapRow,e]
    simpa [L,Layout.blocks,suffixLayout,f] using stable
  | succ k ih=>
    have len : (L.blocks h (k+1)).length=B.length*(k+1) := L.blocks_len le_rfl (k+1)
    have W := certify_shift_append hu ih stable
    rw [len] at W
    rw [Layout.blocks,←List.append_assoc]
    change LocallyStable ((U++L.blocks h (k+1))++B.map (mapRow (sh h (h+B.length*(k+1)-h))))
    simpa only [Nat.add_sub_cancel_left] using W

private theorem copied_stem_first_block {U B : Pat} {h : ℕ}
    (pos : 0<B.length) (bound : ∀ r∈B, ∀ x∈r.1, x≤h+B.length) (k : ℕ) :
    U++B<+:U++(suffixLayout h B pos bound).blocks h (k+1) := by
  let L := suffixLayout h B pos bound
  change U++B<+:U++L.blocks h (k+1)
  induction k with
  | zero=>
    have e : sh h 0=id := by funext x; simp [sh]
    have f : mapRow (sh h 0)=id := by funext r; simp [mapRow,e]
    simp [L,Layout.blocks,suffixLayout,f]
  | succ k ih=>
    rw [Layout.blocks,←List.append_assoc]
    exact ih.trans (List.prefix_append ..)

private theorem entries_shift_append {U D B : Pat} {h : ℕ}
    (front : EntriesBounded (U++D)) (old : EntriesBounded (U++B)) :
    EntriesBounded ((U++D)++B.map (mapRow (sh h D.length))) := by
  intro z hz x hx
  simp only [List.length_append,List.length_map]
  rcases List.mem_append.mp hz with here|moved
  · have H := front z here x hx
    simp only [List.length_append] at H
    omega
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp moved
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have H := old r (List.mem_append_right _ hr) y hy
    simp only [List.length_append] at H
    unfold sh
    split <;> omega

private theorem positive_blocks_entries {U B : Pat} {h : ℕ}
    (pos : 0<B.length) (bound : ∀ z∈B, ∀ x∈z.1, x≤h+B.length)
    (old : EntriesBounded (U++B)) (k : ℕ) :
    EntriesBounded (U++(suffixLayout h B pos bound).blocks h (k+1)) := by
  let L := suffixLayout h B pos bound
  change EntriesBounded (U++L.blocks h (k+1))
  induction k with
  | zero=>
    have e : sh h 0=id := by funext x; simp [sh]
    have f : mapRow (sh h 0)=id := by funext r; simp [mapRow,e]
    simpa [L,Layout.blocks,suffixLayout,f] using old
  | succ k ih=>
    have len : (L.blocks h (k+1)).length=B.length*(k+1) := L.blocks_len le_rfl (k+1)
    have W := entries_shift_append (h:=h) ih old
    rw [len] at W
    rw [Layout.blocks,←List.append_assoc]
    change EntriesBounded ((U++L.blocks h (k+1))++B.map (mapRow (sh h (h+B.length*(k+1)-h))))
    simpa only [Nat.add_sub_cancel_left] using W

private theorem shifted_older_stems {d h v : ℕ} (dh : d+2<h) (hv : h<v) (offset k : ℕ) :
    (fixedStemRows [d,d+1,d+2,h] 3 v k).map (mapRow (sh h offset))=
      fixedStemRows [d,d+1,d+2,h+offset] 3 (v+offset) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    simp only [fixedStemRows,List.map_append,List.map_singleton,ih,mapRow,List.map_cons,List.map_nil,
      sh,if_pos (by omega : d<h),if_pos (by omega : d+1<h),if_pos (by omega : d+2<h),
      lt_irrefl,if_false,if_neg (by omega : ¬v+k<h),if_neg (by omega : ¬v+k+1<h),
      show v+k+offset=v+offset+k by omega,show v+k+1+offset=v+offset+k+1 by omega]

def EscapeSite.olderStems {d n : ℕ} (s : EscapeSite d n) (k : ℕ) : Pat :=
  s.pre++fixedStemRows [d,d+1,d+2,s.h] 3 s.v k

theorem EscapeSite.olderStems_len {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    (s.olderStems k).length+1=s.v+k := by
  have sz := s.size
  simp only [EscapeSite.olderStems,List.length_append,fixedStemRows_length]
  omega

theorem EscapeSite.olderStems_succ {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    s.olderStems (k+1)=s.olderStems k++[([d,d+1,d+2,s.h,s.v+k,s.v+k+1],3)] := by
  simp only [EscapeSite.olderStems,fixedStemRows,List.append_assoc]
  rfl

theorem EscapeSite.olderStems_stable {d n : ℕ} (s : EscapeSite d n) (k : ℕ) :
    Stable (s.olderStems k) := by
  induction k with
  | zero=>simpa [EscapeSite.olderStems,fixedStemRows] using s.stable
  | succ k ih =>
    rw [s.olderStems_succ]
    intro tail r hr hs
    rcases List.mem_append.mp hr with hr|hr
    · simpa only [List.append_assoc] using ih (_++tail) r hr hs
    · obtain rfl := List.mem_singleton.mp hr
      simp [suitable] at hs

theorem EscapeSite.olderStems_entries {d n : ℕ} (s : EscapeSite d n)
    (b : EntriesBounded s.pre) (k : ℕ) : EntriesBounded (s.olderStems k) := by
  induction k with
  | zero=>simpa [EscapeSite.olderStems,fixedStemRows] using b
  | succ k ih =>
    intro z hz x hx
    rw [s.olderStems_len]
    rw [s.olderStems_succ] at hz
    rcases List.mem_append.mp hz with hz|hz
    · have I := ih z hz x hx
      rw [s.olderStems_len] at I
      omega
    · obtain rfl := List.mem_singleton.mp hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      have dh := s.dh
      have hv := s.hv
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- At an older link return, copy the whole suffix. The final copy then
traverses the old owner chain without changing its shifted fourth address.
The next genuine limit sits at the first position of that final copy. -/
theorem EscapeSite.normalized_older_stem_child_recursive {d n : ℕ} (s : EscapeSite d n)
    (b : EntriesBounded s.pre) (k m : ℕ) :
    let P := s.olderStems (k+1)
    let U := P.take (s.h-1)
    let B := P.drop (s.h-1)
    let W := B.length
    let p := P++[nodeRow s.h (P.length+1)]
    let offset := W*(2^(m+1)-1)
    ∃ Q : Pat, Stable Q ∧ Q.length+1=s.v+k+offset ∧
      Q.length-(s.h+offset-1)=W-1 ∧
      (∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.h=s.h+offset ∧ t.v=s.v+offset ∧
        Q=t.olderStems k) ∧
      ∃ q : Pat, E p (m+1)=some q ∧
        moves n q=some (Q++[nodeRow (s.h+offset) (Q.length+1)]) ∧
        Raw.case (Q++[nodeRow (s.h+offset) (Q.length+1)])=.limit := by
  dsimp only
  let S := s.olderStems k
  let P := s.olderStems (k+1)
  let U := P.take (s.h-1)
  let B := P.drop (s.h-1)
  let C := S.drop (s.h-1)
  let W := B.length
  let last : Row × ℕ := ([d,d+1,d+2,s.h,s.v+k,s.v+k+1],3)
  let r := (2:ℕ)^(m+1)-1
  let offset := W*r
  have dh := s.dh
  have hv := s.hv
  have sz := s.olderStems_len k
  have sz' := s.olderStems_len (k+1)
  change S.length+1=s.v+k at sz
  change P.length+1=s.v+(k+1) at sz'
  have low : 2≤(2:ℕ)^(m+1) := by
    rw [pow_succ]
    have : 0<(2:ℕ)^m := by positivity
    omega
  have rp : 0<r := by dsimp [r]; omega
  have rn : r+1=2^(m+1) := by dsimp [r]; omega
  have pS : P=S++[last] := s.olderStems_succ k
  have ub : U++B=P := List.take_append_drop _ _
  have us : U++C=S := by
    have e : U=S.take (s.h-1) := by
      dsimp [U]
      rw [pS,List.take_append_of_le_length (by change s.h-1≤S.length; omega)]
    rw [e]
    exact List.take_append_drop _ _
  have bc : B=C++[last] := by
    change P.drop (s.h-1)=_
    rw [pS,List.drop_append_of_le_length (by change s.h-1≤S.length; omega)]
  have ulen : U.length+1=s.h := by
    simp only [U,List.length_take,min_eq_left (by change s.h-1≤P.length; omega)]
    omega
  have nB : 0<W := by simp [W,bc]
  have bP : EntriesBounded P := s.olderStems_entries b (k+1)
  have bd : ∀ z∈B, ∀ x∈z.1, x≤s.h+B.length := by
    intro z hz x hx
    have bound := bP z (List.mem_of_mem_drop hz) x hx
    change x≤P.length+1 at bound
    have e := congrArg List.length ub
    simp only [List.length_append] at e
    omega
  let L := suffixLayout s.h B nB bd
  let D := L.blocks s.h r
  let Q := (U++D)++C.map (mapRow (sh s.h offset))
  have dLen : D.length=offset := L.blocks_len le_rfl r
  have P0 : ∃ R, P=([0,1,2],1)::R := by
    obtain ⟨R,e⟩ := s.starts
    refine ⟨R++fixedStemRows [d,d+1,d+2,s.h] 3 s.v (k+1),?_⟩
    simp only [P,EscapeSite.olderStems,e,List.cons_append]
  have S0 : ∃ R, S=([0,1,2],1)::R := by
    obtain ⟨R,e⟩ := s.starts
    refine ⟨R++fixedStemRows [d,d+1,d+2,s.h] 3 s.v k,?_⟩
    simp only [S,EscapeSite.olderStems,e,List.cons_append]
  have st : LocallyStable (U++D) := by
    obtain ⟨i,hi⟩ : ∃ i, r=i+1 := ⟨r-1,by omega⟩
    change LocallyStable (U++L.blocks s.h r)
    rw [hi]
    exact positive_blocks_local ulen nB bd (ub.symm ▸ locally_of_stable_first (s.olderStems_stable _) P0) _
  have QS : Stable Q := by
    apply stable_of_local
    change LocallyStable ((U++D)++C.map (mapRow (sh s.h offset)))
    rw [←dLen]
    exact certify_shift_append ulen st (us.symm ▸ locally_of_stable_first (s.olderStems_stable _) S0)
  have preP : P<+:U++D := by
    obtain ⟨i,hi⟩ : ∃ i, r=i+1 := ⟨r-1,by omega⟩
    change P<+:U++L.blocks s.h r
    rw [hi,←ub]
    exact copied_stem_first_block nB bd _
  let old := s.pre.drop (s.h-1)
  let pre := (U++D)++old.map (mapRow (sh s.h offset))
  have uold : U++old=s.pre := by
    have e : U=s.pre.take (s.h-1) := by
      dsimp only [U,P,EscapeSite.olderStems]
      rw [List.take_append_of_le_length (by have := s.size; omega)]
    rw [e]
    exact List.take_append_drop _ _
  have Ssplit : C=old++fixedStemRows [d,d+1,d+2,s.h] 3 s.v k := by
    change (s.pre++fixedStemRows [d,d+1,d+2,s.h] 3 s.v k).drop (s.h-1)=_
    rw [List.drop_append_of_le_length (by have := s.size; omega)]
  have preStable : Stable pre := by
    apply stable_of_local
    change LocallyStable ((U++D)++old.map (mapRow (sh s.h offset)))
    rw [←dLen]
    exact certify_shift_append ulen st (uold.symm ▸ locally_of_stable_first s.stable s.starts)
  have preLen : pre.length+1=s.v+offset := by
    have W := congrArg List.length uold
    simp only [List.length_append] at W
    simp only [pre,List.length_append,List.length_map,dLen]
    have H := s.size
    omega
  have firstCopy : s.pre<+:pre :=
    ((List.prefix_append s.pre _ : s.pre<+:P).trans preP).trans (List.prefix_append ..)
  have preChain : TerminalOwnerChain pre d n := by
    obtain ⟨T,e⟩ := firstCopy
    exact e.symm ▸ s.chain.append T
  have preStart : ∃ R, pre=([0,1,2],1)::R := by
    obtain ⟨T,e⟩ := firstCopy
    obtain ⟨R,h⟩ := s.starts
    exact ⟨R++T,by rw [←e,h]; rfl⟩
  let t : EscapeSite d n :=
    ⟨pre,s.h+offset,s.v+offset,by omega,by omega,preLen,preStable,preChain,preStart⟩
  have boundedCopies : EntriesBounded (U++D) := by
    obtain ⟨i,hi⟩ : ∃ i, r=i+1 := ⟨r-1,by omega⟩
    change EntriesBounded (U++L.blocks s.h r)
    rw [hi]
    exact positive_blocks_entries nB bd (ub.symm ▸ bP) _
  have bt : EntriesBounded t.pre := by
    change EntriesBounded ((U++D)++old.map (mapRow (sh s.h offset)))
    rw [←dLen]
    exact entries_shift_append boundedCopies (uold.symm ▸ b)
  have Qt : Q=t.olderStems k := by
    simp only [Q,Ssplit,List.map_append,shifted_older_stems dh hv,←List.append_assoc]
    rfl
  have PQ : s.pre<+:Q :=
    ((List.prefix_append s.pre _ : s.pre<+:P).trans preP).trans (List.prefix_append ..)
  obtain ⟨tail,hQ⟩ := PQ
  have chain : TerminalOwnerChain Q d n := hQ.symm ▸ s.chain.append tail
  have start : ∃ R, Q=([0,1,2],1)::R := by
    obtain ⟨R,e⟩ := s.starts
    exact ⟨R++tail,by rw [←hQ,e]; rfl⟩
  have qLen : Q.length+1=s.v+k+offset := by
    have e := congrArg List.length us
    simp only [List.length_append] at e
    simp only [Q,List.length_append,List.length_map,dLen]
    omega
  have width : Q.length-(s.h+offset-1)=W-1 := by
    have bcL := congrArg List.length bc
    simp only [W,List.length_append,List.length_singleton] at *
    simp only [Q,List.length_append,List.length_map,dLen]
    omega
  let j := s.v+k+offset
  let h' := s.h+offset
  let q := Q++[([d,d+1,d+2,h',j,j+1],3)]
  have map_last : mapRow (sh s.h offset) last=([d,d+1,d+2,h',j,j+1],3) := by
    simp only [last,mapRow,List.map_cons,List.map_nil,h',j,sh,if_pos (by omega : d<s.h),
      if_pos (by omega : d+1<s.h),if_pos (by omega : d+2<s.h),lt_irrefl,if_false,
      if_neg (by omega : ¬s.v+k<s.h),if_neg (by omega : ¬s.v+k+1<s.h),
      show s.v+k+1+offset=s.v+k+offset+1 by omega]
  have copies : U++L.blocks s.h (2^(m+1))=q := by
    rw [←rn,Layout.blocks,←List.append_assoc]
    change (U++D)++B.map (mapRow (sh s.h (s.h+B.length*r-s.h)))=q
    rw [Nat.add_sub_cancel_left]
    change (U++D)++B.map (mapRow (sh s.h offset))=q
    rw [bc,List.map_append,List.map_singleton,map_last,←List.append_assoc]
  have e := E_suffix ulen (by omega : 3≤s.h) nB bd (P.length+1) (m+1)
  rw [ub] at e
  refine ⟨Q,QS,qLen,width,⟨t,bt,rfl,rfl,Qt⟩,q,e.trans (congrArg some copies),?_,?_⟩
  · change moves n q=some (Q++[nodeRow h' (Q.length+1)])
    simpa only [q,nodeRow,if_neg (by dsimp [h']; omega : h'≠0),qLen,j] using
      chain.normalize (a:=h') (j:=j) QS
  · obtain ⟨R,eQ⟩ := start
    have lenR : 0<R.length := by
      have H := congrArg List.length eQ
      simp only [List.length_cons] at H
      omega
    have C := shifted_successor_output_case (c:=h'-2) (j:=Q.length+1) lenR
    change Raw.case (([([0,1,2],1)] : Pat)++R++
      [([0,1,2,h'-2+2,Q.length+1,Q.length+1+1],3)])=.limit at C
    have eq : h'-2+2=h' := by dsimp [h']; omega
    change Raw.case (Q++[nodeRow h' (Q.length+1)])=.limit
    simpa only [eq,List.singleton_append,←eQ,nodeRow,
      if_neg (by dsimp [h']; omega : h'≠0)] using C

theorem EscapeSite.normalized_older_stem_child {d n : ℕ} (s : EscapeSite d n)
    (b : EntriesBounded s.pre) (k m : ℕ) :
    let P := s.olderStems (k+1)
    let W := (P.drop (s.h-1)).length
    let p := P++[nodeRow s.h (P.length+1)]
    let offset := W*(2^(m+1)-1)
    ∃ Q : Pat, Stable Q ∧ Q.length+1=s.v+k+offset ∧
      Q.length-(s.h+offset-1)=W-1 ∧
      ∃ q : Pat, E p (m+1)=some q ∧
        moves n q=some (Q++[nodeRow (s.h+offset) (Q.length+1)]) ∧
        Raw.case (Q++[nodeRow (s.h+offset) (Q.length+1)])=.limit := by
  obtain ⟨Q,S,L,W,_,rest⟩ := s.normalized_older_stem_child_recursive b k m
  exact ⟨Q,S,L,W,rest⟩

theorem EscapeSite.pairLinkReturn_normalized_older_child {d n : ℕ} (s : EscapeSite d n)
    (b : EntriesBounded s.pre) (z m : ℕ) {p : Pat} (hp : p∈s.pairLinkReturns z) :
    ∃ P : Pat, p=P++[nodeRow s.h (P.length+1)] ∧
      let W := P.length-(s.h-1)
      let offset := W*(2^(m+1)-1)
      ∃ Q : Pat, Stable Q ∧ Q.length+1=P.length+offset ∧
        Q.length-(s.h+offset-1)=W-1 ∧
        ∃ q : Pat, E p (m+1)=some q ∧
          moves n q=some (Q++[nodeRow (s.h+offset) (Q.length+1)]) ∧
          Raw.case (Q++[nodeRow (s.h+offset) (Q.length+1)])=.limit := by
  induction z generalizing s p with
  | zero=>
    obtain ⟨i,j,rfl⟩ := hp
    let t := s.pairLinkAdvance 0 (2^(i+1)-1)
    let k := (2:ℕ)^(j+1)-2
    have pos : 2≤(2:ℕ)^(j+1) := by
      rw [pow_succ]
      have : 0<(2:ℕ)^j := by positivity
      omega
    have eq : k+1=2^(j+1)-1 := by dsimp [k]; omega
    let P := t.olderStems (k+1)
    have lp : P.length+1=t.v+(2^(j+1)-1) := by rw [t.olderStems_len,eq]
    have e : t.linkReturn (j+1)=P++[nodeRow s.h (P.length+1)] := by
      rw [lp]
      change t.linkReturn (j+1)=t.olderStems (k+1)++[nodeRow t.h (t.v+(2^(j+1)-1))]
      rw [eq]
      rfl
    refine ⟨P,e,?_⟩
    have B : EntriesBounded t.pre := s.pairLinkAdvance_entry_ceiling _ _ b
    have L : P.length=t.v+k := by
      have := t.olderStems_len (k+1)
      change P.length+1=t.v+(k+1) at this
      omega
    have H := t.normalized_older_stem_child B k m
    dsimp only at H ⊢
    -- Keep P folded when moving from the stem counter to literal lengths.
    change ∃ Q : Pat, Stable Q ∧ Q.length+1=t.v+k+(P.drop (s.h-1)).length*(2^(m+1)-1) ∧
      Q.length-(s.h+(P.drop (s.h-1)).length*(2^(m+1)-1)-1)=(P.drop (s.h-1)).length-1 ∧
      ∃ q : Pat, E (P++[nodeRow s.h (P.length+1)]) (m+1)=some q ∧
        moves n q=some (Q++[nodeRow (s.h+(P.drop (s.h-1)).length*(2^(m+1)-1)) (Q.length+1)]) ∧
        Raw.case (Q++[nodeRow (s.h+(P.drop (s.h-1)).length*(2^(m+1)-1)) (Q.length+1)])=.limit at H
    rwa [←e,List.length_drop,←L] at H
  | succ z ih=>
    obtain ⟨i,hi⟩ := hp
    exact ih _ (s.pairLinkAdvance_entry_ceiling _ _ b) hi

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.locally_of_stable_first
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.normalized_older_stem_child_recursive
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.normalized_older_stem_child
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.pairLinkReturn_normalized_older_child
