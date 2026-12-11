import LogicUnity.Lanes.AstraA6.BOEarlierBareRank

/-! A bare chart can still contain a literal group of anchors at the
older pivot. Its positive copy is another anchor input, translated
to the final copy, not an opaque residual of the full chart. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def anchorOnlyBlock (d h v k : ℕ) : Pat :=
  [escapeLink d h v]++templateBlocks h v (v+1) [] k

@[simp] theorem anchorOnlyBlock_length (d h v k : ℕ) :
    (anchorOnlyBlock d h v k).length=k+1 := by
  simp [anchorOnlyBlock]

theorem anchorOnlyBlock_shift {d h v : ℕ} (dh : d+2<h) (hv : h<v) (off k : ℕ) :
    (anchorOnlyBlock d h v k).map (mapRow (sh v off))=anchorOnlyBlock d h (v+off) k := by
  have hs : sh v off h=h := by simp [sh,hv]
  have S (i : ℕ) : sh v off (v+i)=v+off+i := by simp [sh,show ¬v+i<v by omega]; omega
  have B : (templateBlocks h v (v+1) [] k).map (mapRow (sh v off))=
      templateBlocks h (v+off) (v+off+1) [] k := by
    induction k with
    | zero=>rfl
    | succ k ih=>
      simp only [templateBlocks, List.length_nil,Nat.zero_add,Nat.one_mul,List.map_append,ih,
        templateBlock,templateRows,List.map_cons,List.map_nil,mapRow,hs,
        show sh v off v=v+off from if_neg (lt_irrefl _),
        show v+1+k=v+(1+k) by omega,show v+1+k+1=v+(1+k+1) by omega,S,
        show v+off+(1+k)=v+off+1+k by omega,
        show v+off+(1+k+1)=v+off+1+k+1 by omega]
      rw [show v+(1+k)+1=v+(1+k+1) by omega,S]
      simp only [hs,show v+off+(1+k+1)=v+off+1+k+1 by omega]
  simp only [anchorOnlyBlock,List.map_append,List.map_singleton,B,escapeLink,mapRow,List.map_cons,List.map_nil,
    sh,if_pos (by omega : d<v),if_pos (by omega : d+1<v),if_pos (by omega : d+2<v),if_pos hv,
    lt_irrefl,if_false,if_neg (by omega : ¬v+1<v),show v+1+off=v+off+1 by omega]

theorem EscapeSite.advanceAnchor_zero_bare {d n : ℕ} (s : EscapeSite d n) :
    (s.advanceAnchor 0).olderStemCut 0=s.anchorTerminal := by
  simp [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,
    EscapeSite.advanceAnchor,EscapeSite.anchorPrefix,EscapeSite.anchorTerminal,templateBlocks,s.size]

theorem EscapeSite.older_bare_anchor_child {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (k m : ℕ) :
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.h=s.h ∧
      t.v=s.v+(k+2)*(2^(m+1)-1) ∧
      E ((s.advanceAnchor (k+1)).olderStemCut 0) (m+1)=some (t.anchorInput k) := by
  let A := anchorOnlyBlock d s.h s.v (k+1)
  let W := k+2
  let r := (2:ℕ)^(m+1)-1
  have L : A.length=W := by simp [A,W]
  have P : s.pre++A=(s.advanceAnchor (k+1)).pre := by
    simp only [A,EscapeSite.advanceAnchor,EscapeSite.anchorPrefix,anchorOnlyBlock,List.append_assoc]
  have bdP := s.advanceAnchor_endBound (k+1) B
  have bd : ∀ z∈A, ∀ x∈z.1, x≤s.v+A.length := by
    intro z hz x hx
    have H := bdP z (P ▸ List.mem_append_right s.pre hz) x hx
    rw [←P,List.length_append]
      at H
    have := s.size
    omega
  let layout := suffixLayout s.v A (by rw [L]; dsimp [W]; omega) bd
  have sz := s.size
  have hp : 2≤(2:ℕ)^(m+1) := by
    rw [pow_succ]
    have : 0<(2:ℕ)^m := by positivity
    omega
  have rp : 0<r := by dsimp [r]; omega
  have rn : r+1=2^(m+1) := by dsimp [r]; omega
  let D := layout.blocks s.v r
  let Q := s.pre++D
  have DL : D.length=W*r := by
    change (layout.blocks s.v r).length=W*r
    rw [layout.blocks_len (a:=s.v) le_rfl]
    exact congrArg (fun x=>x*r) L
  have QL : Q.length+1=s.v+W*r := by simp only [Q,List.length_append,DL]; omega
  have pa : ∃ R, s.pre++A=([0,1,2],1)::R := by
    obtain ⟨R,e⟩ := s.starts
    exact ⟨R++A,by rw [e]; rfl⟩
  have lc : LocallyStable (s.pre++A) :=
    locally_of_stable_first (P.symm ▸ (s.advanceAnchor (k+1)).stable) pa
  obtain ⟨i,ri⟩ : ∃ i, r=i+1 := ⟨r-1,by omega⟩
  have QS : Stable Q := by
    apply stable_of_local
    change LocallyStable (s.pre++layout.blocks s.v r)
    rw [ri]
    exact positive_blocks_local sz _ bd lc _
  have QB : EntriesBounded Q := by
    change EntriesBounded (s.pre++layout.blocks s.v r)
    rw [ri]
    exact positive_blocks_entries _ bd (P.symm ▸ bdP) _
  have R : s.pre<+:Q := List.prefix_append ..
  obtain ⟨rest,qr⟩ := R
  have ch : TerminalOwnerChain Q d n := qr.symm ▸ s.chain.append rest
  have start : ∃ S, Q=([0,1,2],1)::S := by
    obtain ⟨S,eq⟩ := s.starts
    exact ⟨S++rest,by rw [←qr,eq]; rfl⟩
  have dh := s.dh
  have hv := s.hv
  let t : EscapeSite d n := ⟨Q,s.h,s.v+W*r,dh,by omega,QL,QS,ch,start⟩
  have copy : s.pre++layout.blocks s.v (2^(m+1))=t.anchorInput k := by
    rw [←rn,Layout.blocks,←List.append_assoc]
    change Q++A.map (mapRow (sh s.v (s.v+A.length*r-s.v)))=_
    rw [Nat.add_sub_cancel_left,L]
    have R := anchorOnlyBlock_shift dh hv (W*r) (k+1)
    rw [show A.map (mapRow (sh s.v (W*r)))=anchorOnlyBlock d s.h (s.v+W*r) (k+1) from R]
    simp only [t,EscapeSite.anchorInput,EscapeSite.anchorPrefix,anchorOnlyBlock,List.append_assoc]
  have F := E_suffix sz (by omega : 3≤s.v) layout.pos bd ((s.pre++A).length+1) (m+1)
  change E (s.pre++A++[nodeRow s.v ((s.pre++A).length+1)]) (m+1)=
    some (s.pre++layout.blocks s.v (2^(m+1))) at F
  rw [P,copy] at F
  exact ⟨t,QB,rfl,rfl,by simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,
    List.append_nil,show (s.advanceAnchor (k+1)).h=s.v by rfl] using F⟩

theorem EscapeSite.older_bare_anchor_rank_iff {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (k : ℕ) :
    (∃ α, HasRankRaw ((s.advanceAnchor (k+1)).olderStemCut 0) α) ↔
      ∀ m : ℕ, ∃ t : EscapeSite d n, EntriesBounded t.pre ∧
        E ((s.advanceAnchor (k+1)).olderStemCut 0) (m+1)=some (t.anchorInput k) ∧
        ∃ α, HasRankRaw (t.afterAnchor k).anchorTerminal α := by
  classical
  have C := (s.advanceAnchor (k+1)).olderStemCut_case 0
  constructor
  · rintro ⟨a,r⟩ m
    obtain ⟨t,bt,_,_,cp⟩ := s.older_bare_anchor_child B k m
    obtain ⟨β,_,h⟩ := below_E m C cp r
    exact ⟨t,bt,cp,β,(moves_rank_iff (t.moves_anchor_normalized k)).mp h⟩
  · intro all
    have H (m : ℕ) : ∃ t : EscapeSite d n, ∃ α,
        E ((s.advanceAnchor (k+1)).olderStemCut 0) (m+1)=some (t.anchorInput k) ∧
          HasRankRaw (t.anchorInput k) α := by
      obtain ⟨t,_,cp,a,r⟩ := all m
      exact ⟨t,a,cp,(moves_rank_iff (t.moves_anchor_normalized k)).mpr r⟩
    choose t a H using H
    exact ⟨_,HasRankRaw.lim a _ C (fun m=>(H m).1) (fun m=>(H m).2)⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.older_bare_anchor_child
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.older_bare_anchor_rank_iff
