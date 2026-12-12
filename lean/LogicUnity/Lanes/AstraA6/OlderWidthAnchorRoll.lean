import LogicUnity.Lanes.AstraA6.OlderControlledCopy
import LogicUnity.Lanes.AstraA6.OlderWidthExitAnchor

/-! Retain the sole five-row of the old final width block together
with its even, address-admissible tail. If the terminal anchor is
exposed, its next raw M copies precisely that whole older suffix. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def WidthAnchorEven (h v : ℕ) (P : Pat) : Prop :=
  ∀ z∈P, suitable z.1=false ∧ ∀ x∈z.1,x≤h ∨ v≤x

theorem WidthAnchorEven.append {h v : ℕ} {U V : Pat}
    (a : WidthAnchorEven h v U) (b : WidthAnchorEven h v V) : WidthAnchorEven h v (U++V) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (a z) (b z)

theorem WidthAnchorEven.shift {h v cut : ℕ} {P : Pat}
    (A : WidthAnchorEven h v P) (bound : h<cut) (off : ℕ) :
    WidthAnchorEven h v (P.map (mapRow (sh cut off))) := by
  intro z hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  obtain ⟨par,window⟩ := A r hr
  refine ⟨by simpa only [mapRow,suitable,List.length_map] using par,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  rcases window y hy with lo|hi
  · left
    rwa [sh,if_pos (by omega)]
  · right
    unfold sh
    split <;> omega

private theorem stable_append_widthEven {U V : Pat} (s : Stable U)
    {h v : ℕ} (b : WidthAnchorEven h v V) : Stable (U++V) := by
  intro tail z hz safe
  rcases List.mem_append.mp hz with l|r
  · simpa only [List.append_assoc] using s (V++tail) z l safe
  · exact Bool.noConfusion (safe.symm.trans (b z r).1)

def EscapeSite.widthAnchorBody {d n : ℕ} (u : EscapeSite d n) (T : Pat) : Pat :=
  [escapeLink d u.h u.v]++templateBlock u.h u.v (u.v+1) [none]++T

theorem EscapeSite.widthAnchorBody_length {d n : ℕ} (u : EscapeSite d n) (T : Pat) :
    (u.widthAnchorBody T).length=T.length+3 := by
  simp [EscapeSite.widthAnchorBody]
  omega

def EscapeSite.FinalWidthAnchor {d n : ℕ} (s : EscapeSite d n) : Prop :=
  ∃ (u : EscapeSite d n) (T : Pat), s.h=u.v+T.length+3 ∧
    s.pre=u.pre++u.widthAnchorBody T++[escapeAnchor u.h u.v s.h] ∧
    WidthAnchorEven u.h u.v T ∧ EscapeAdmissible u.h u.v s.h (u.widthAnchorBody T)

theorem EscapeSite.advance_empty_one_finalWidthAnchor {d n : ℕ} (s : EscapeSite d n) :
    (s.advance [] 1).FinalWidthAnchor := by
  have H : (s.advance [] 1).h=s.v+3 := by simp [EscapeSite.advance]
  have hv := s.hv
  have dh := s.dh
  refine ⟨s,[],by simpa only [List.length_nil,Nat.add_zero] using H,?_,by simp [WidthAnchorEven],?_⟩
  · simp only [EscapeSite.advance,escapePrefix,EscapeSite.widthAnchorBody,templateBlocks,
      List.length_nil,Nat.zero_add,Nat.mul_one,templateBlock,templateRows,escapeAnchor,
      List.append_nil,List.append_assoc]
    rfl
  · intro z hz x hx
    unfold EscapeSite.widthAnchorBody at hz
    rw [List.append_nil] at hz
    rcases List.mem_append.mp hz with old|block
    · obtain rfl := List.mem_singleton.mp old
      simp only [escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · have Q := templateBlock_bound s.hv (by omega : s.v≤s.v+1)
        (show TemplateFits 1 [none] from trivial) z block x hx
      simpa only [H,templateBlock_length,List.length_singleton,show s.v+1+(1+1)=s.v+3 by omega] using Q

def EscapeSite.FinalWidthAnchorLinked {d n : ℕ} (s : EscapeSite d n) : Prop :=
  ∃ (u : EscapeSite d n) (T : Pat), s.h=u.v+T.length+3 ∧
    s.pre=u.pre++u.widthAnchorBody T++[escapeAnchor u.h u.v s.h] ∧
    WidthAnchorEven u.h u.v T ∧ EscapeAdmissible u.h u.v s.h (u.widthAnchorBody T) ∧
    ∃ V a, T=V++[escapeLink d a (s.h-1)] ∧ u.v≤a ∧ a<s.h-1

def EscapeSite.CopySourceEndsOwnerLink {d n : ℕ} (s : EscapeSite d n) (T : Pat) : Prop :=
  ∃ R, T=R++[escapeLink d s.h ((s.pre++T).length)]

/-- The earlier archived prefix and its last whole block are both literal. -/
def EscapeSite.FinalWidthArchive {d n : ℕ} (s t : EscapeSite d n) (T : Pat) : Prop :=
  ∃ (u : EscapeSite d n) (V : Pat) (e : ℕ),
    let a := s.h+e
    let W := V++[escapeAnchor u.h u.v a]++T.map (mapRow (sh s.h e))
    a=u.v+V.length+3 ∧ t.h=u.v+W.length+3 ∧
    t.pre=u.pre++u.widthAnchorBody W++[escapeAnchor u.h u.v t.h] ∧
    WidthAnchorEven u.h u.v V ∧ EscapeAdmissible u.h u.v a (u.widthAnchorBody V) ∧
    WidthAnchorEven u.h u.v W ∧ EscapeAdmissible u.h u.v t.h (u.widthAnchorBody W)

theorem finalWidthAnchor_controlledCopy_archive {d n : ℕ}
    (s : EscapeSite d n) (A : s.FinalWidthAnchor) (B : EntriesBounded s.pre) (T : Pat)
    (good : TerminalTail d s.h T) (St : Stable (s.pre++T)) (Bd : EntriesBounded (s.pre++T)) (m : ℕ) :
    let off := ((s.pre++T).length-(s.h-1))*(2^(m+1)-1)
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.FinalWidthAnchor ∧
      (s.CopySourceEndsOwnerLink T → t.FinalWidthAnchorLinked) ∧
      s.FinalWidthArchive t T ∧ t.h=s.h+off ∧ t.v=s.v+off ∧
      E ((s.pre++T)++[nodeRow s.h ((s.pre++T).length+1)]) (m+1)=
        some (t.pre++T.map (mapRow (sh s.h off))) := by
  obtain ⟨u,T0,hh,pre,v0,legal⟩ := A
  let U := u.pre++u.widthAnchorBody T0
  have hv := u.hv
  have dh := u.dh
  have vh : u.v<s.h := by omega
  have len : U.length+1=s.h := by
    have L := u.size
    simp only [U,List.length_append,u.widthAnchorBody_length]
    omega
  let A := escapeAnchor u.h u.v s.h
  let S := [A]++T
  let P := U++S
  let r := (2:ℕ)^(m+1)-1
  let off := S.length*r
  have pEq : s.pre++T=P := by rw [pre]; simp only [P,S,A,U,List.append_assoc]
  have Lw : P.length-(s.h-1)=S.length := by simp only [P,List.length_append]; omega
  have st : Stable P := pEq ▸ St
  have bd : EntriesBounded P := pEq ▸ Bd
  have pn : 0<S.length := by simp [S]
  have BF : ∀ z∈S, ∀ x∈z.1, x≤s.h+S.length := by
    intro z hz x hx
    have B := bd z (List.mem_append_right _ hz) x hx
    simp only [P,List.length_append] at B
    omega
  let L := suffixLayout s.h S pn BF
  let D := L.blocks s.h r
  let Q := U++D
  have DL : D.length=off := L.blocks_len le_rfl _
  have qLen : Q.length+1=s.h+off := by simp only [Q,List.length_append,DL]; omega
  have pStart : ∃ R, P=([0,1,2],1)::R := by
    obtain ⟨R,e⟩ := s.starts
    exact ⟨R++T,by rw [←pEq,e]; rfl⟩
  have pow : 2≤(2:ℕ)^(m+1) := by
    rw [pow_succ]
    have : 0<(2:ℕ)^m := by positivity
    omega
  have re : r+1=2^(m+1) := by dsimp [r]; omega
  obtain ⟨j,rj⟩ : ∃ j, r=j+1 := ⟨r-1,by dsimp [r]; omega⟩
  have qStable : LocallyStable Q := by
    change LocallyStable (U++L.blocks s.h r)
    rw [rj]
    exact positive_blocks_local len pn BF (locally_of_stable_first st pStart) _
  have qBound : EntriesBounded Q := by
    change EntriesBounded (U++L.blocks s.h r)
    rw [rj]
    exact positive_blocks_entries pn BF bd _
  let H := s.h+off
  let Aq := escapeAnchor u.h u.v H
  let W := Q++[Aq]
  have wLen : W.length+1=H+1 := by simp only [W,List.length_append,List.length_singleton,H]; omega
  have wStable : Stable W := by
    intro tail z hz good
    rcases List.mem_append.mp hz with old|last
    · simpa only [W,List.append_assoc] using (stable_of_local qStable) ([Aq]++tail) z old good
    · obtain rfl := List.mem_singleton.mp last
      simp [Aq,escapeAnchor,suitable] at good
  have wBound : EntriesBounded W := by
    intro z hz x hx
    rw [wLen]
    rcases List.mem_append.mp hz with a|b
    · have R := qBound z a x hx
      rw [qLen] at R
      exact R.trans (by simp [H])
    · obtain rfl := List.mem_singleton.mp b
      simp only [Aq,escapeAnchor,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> dsimp [H] <;> omega
  have preQ : P<+:Q := by
    change (U++S)<+:U++L.blocks s.h r
    rw [rj]
    exact copied_stem_first_block _ _ _
  have preW : s.pre<+:W :=
    ((List.prefix_append s.pre T).trans (pEq.symm ▸ preQ)).trans (List.prefix_append ..)
  obtain ⟨tail,te⟩ := preW
  have wChain : TerminalOwnerChain W d n := te.symm ▸ s.chain.append _
  have wStart : ∃ R, W=([0,1,2],1)::R := by
    obtain ⟨R,e⟩ := s.starts
    exact ⟨R++tail,by rw [←te,e]; rfl⟩
  let t : EscapeSite d n := ⟨W,H,H+1,by dsimp [H]; omega,by omega,wLen,wStable,wChain,wStart⟩
  have map : mapRow (sh s.h off) A=Aq := by
    simp only [A,Aq,H,escapeAnchor,mapRow,List.map_cons,List.map_nil,sh,
      if_pos (by omega : u.h<s.h),if_pos vh,lt_irrefl,if_false,if_neg (by omega : ¬s.h+1<s.h),
      show s.h+1+off=s.h+off+1 by omega]
  have C := E_suffix len (by omega : 3≤s.h) pn BF (P.length+1) (m+1)
  change E (P++[nodeRow s.h (P.length+1)]) (m+1)=some (U++L.blocks s.h (2^(m+1))) at C
  rw [←re,Layout.blocks,←List.append_assoc] at C
  change E (P++[nodeRow s.h (P.length+1)]) (m+1)=
    some (Q++S.map (mapRow (sh s.h (s.h+S.length*r-s.h)))) at C
  rw [Nat.add_sub_cancel_left,show S.length*r=off from rfl] at C
  simp only [S,List.map_append,List.map_singleton,map,←List.append_assoc] at C
  have sv : s.v=s.h+1 := by
    have S := s.size
    rw [pre,List.length_append,List.length_singleton,len] at S
    omega
  dsimp only
  rw [pEq,Lw]
  have SA : WidthAnchorEven u.h u.v S := by
    apply WidthAnchorEven.append _ _
    · intro z hz
      obtain rfl := List.mem_singleton.mp hz
      refine ⟨by simp [A,escapeAnchor,suitable],?_⟩
      intro x hx
      simp only [A,escapeAnchor,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
    · intro z hz
      obtain ⟨par,win⟩ := good z hz
      exact ⟨par,fun x hx=>(win x hx).elim (fun small=>Or.inl (by omega)) (fun big=>Or.inr (by omega))⟩
  have BD (k : ℕ) : WidthAnchorEven u.h u.v (L.blocks s.h k) := by
    induction k with
    | zero=>simp [Layout.blocks,WidthAnchorEven]
    | succ k ih=>
      rw [Layout.blocks]
      exact ih.append (SA.shift (by omega) _)
  have qe : Q=u.pre++u.widthAnchorBody (T0++D) := by
    simp only [Q,U,EscapeSite.widthAnchorBody,List.append_assoc]
  have th : t.h=u.v+(T0++D).length+3 := by
    change s.h+off=u.v+(T0++D).length+3
    simp only [List.length_append,DL]
    omega
  have tpre : t.pre=u.pre++u.widthAnchorBody (T0++D)++[escapeAnchor u.h u.v t.h] := by
    change Q++[Aq]=u.pre++u.widthAnchorBody (T0++D)++[Aq]
    rw [qe]
  have teven : WidthAnchorEven u.h u.v (T0++D) := v0.append (BD r)
  have tlegal : EscapeAdmissible u.h u.v t.h (u.widthAnchorBody (T0++D)) := by
    intro z hz x hx
    have Z := qBound z (qe.symm ▸ List.mem_append_right _ hz) x hx
    rw [qLen] at Z
    have split : u.widthAnchorBody (T0++D)=u.widthAnchorBody T0++D := by
      simp only [EscapeSite.widthAnchorBody,List.append_assoc]
    rw [split] at hz
    rcases List.mem_append.mp hz with h|h
    · obtain lo|⟨hi,_⟩ := legal z h x hx
      · exact Or.inl lo
      · exact Or.inr ⟨hi,Z⟩
    · obtain lo|hi := (BD r z h).2 x hx
      · exact Or.inl lo
      · exact Or.inr ⟨hi,Z⟩
  have linked : s.CopySourceEndsOwnerLink T → t.FinalWidthAnchorLinked := by
    rintro ⟨R,re⟩
    have ts : T=R++[escapeLink d s.h P.length] := by simpa only [pEq] using re
    let e := S.length*j
    let a := s.h+e
    have tail : S=([A]++R)++[escapeLink d s.h P.length] := by
      rw [show S=[A]++T from rfl,ts,List.append_assoc]
    have wide : 1<S.length := by
      rw [tail]
      simp
    have offe : off=e+S.length := by
      simp only [off,e,rj,Nat.mul_add,Nat.mul_one]
    have pl : P.length+1=s.h+S.length := by
      simp only [P,List.length_append]
      omega
    have head : P.length+e=H-1 := by dsimp only [H]; omega
    have a0 : u.v≤a := by dsimp only [a]; omega
    have a1 : a<H-1 := by dsimp only [a,H]; omega
    have dlast : D=(L.blocks s.h j++([A]++R).map (mapRow (sh s.h e)))++
        [escapeLink d a (H-1)] := by
      change L.blocks s.h r=_
      rw [rj,Layout.blocks]
      change L.blocks s.h j++S.map (mapRow (sh s.h (s.h+S.length*j-s.h)))=_
      rw [Nat.add_sub_cancel_left,show S.length*j=e from rfl,tail,List.map_append,
        List.map_singleton,←List.append_assoc]
      congr 2
      simp only [mapRow,escapeLink,List.map_cons,List.map_nil,sh,lt_irrefl,if_false,
        if_pos (by omega : d<s.h),if_pos (by omega : d+1<s.h),if_pos (by omega : d+2<s.h),
        if_neg (by omega : ¬P.length<s.h),if_neg (by omega : ¬P.length+1<s.h),
        a,head,show P.length+1+e=(H-1)+1 by omega]
    refine ⟨u,T0++D,th,tpre,teven,tlegal,T0++(L.blocks s.h j++([A]++R).map (mapRow (sh s.h e))),a,?_,a0,a1⟩
    simp only [dlast,List.append_assoc,show t.h=H from rfl]
  have archive : s.FinalWidthArchive t T := by
    let Dj := L.blocks s.h j
    let V := T0++Dj
    let e := S.length*j
    let a := s.h+e
    have DJ : Dj.length=e := L.blocks_len le_rfl _
    have acut : a=u.v+V.length+3 := by
      simp only [a,V,List.length_append,DJ]
      omega
    have aFix : mapRow (sh s.h e) A=escapeAnchor u.h u.v a := by
      simp only [A,a,escapeAnchor,mapRow,List.map_cons,List.map_nil,sh,
        if_pos (by omega : u.h<s.h),if_pos vh,lt_irrefl,if_false,
        if_neg (by omega : ¬s.h+1<s.h)]
      rw [show s.h+1+e=s.h+e+1 by omega]
    have W : T0++D=V++[escapeAnchor u.h u.v a]++T.map (mapRow (sh s.h e)) := by
      change T0++L.blocks s.h r=_
      rw [rj,Layout.blocks]
      change T0++(Dj++S.map (mapRow (sh s.h (s.h+S.length*j-s.h))))=_
      rw [Nat.add_sub_cancel_left,show S.length*j=e from rfl]
      simp only [S,List.map_append,List.map_singleton,aFix,V,List.append_assoc]
    have VL : EscapeAdmissible u.h u.v a (u.widthAnchorBody V) := by
      have split : u.widthAnchorBody V=u.widthAnchorBody T0++Dj := by
        simp only [V,EscapeSite.widthAnchorBody,List.append_assoc]
      cases j with
      | zero=>
        have ve : V=T0 := by simp [V,Dj,Layout.blocks]
        have ae : a=s.h := by simp [a,e]
        rw [ve,ae]
        exact legal
      | succ k=>
        intro z hz x hx
        have eQ : U++Dj=u.pre++u.widthAnchorBody V := by
          simp only [U,split,List.append_assoc]
        have Z : EntriesBounded (U++Dj) := positive_blocks_entries pn BF bd _
        have LQ : (U++Dj).length+1=a := by
          simp only [List.length_append,DJ,a]
          omega
        have bound := Z z (eQ.symm ▸ List.mem_append_right _ hz) x hx
        rw [LQ] at bound
        rw [split] at hz
        rcases List.mem_append.mp hz with live|old
        · rcases legal z live x hx with low|⟨hi,_⟩
          · exact Or.inl low
          · exact Or.inr ⟨hi,bound⟩
        · rcases (BD _ z old).2 x hx with low|hi
          · exact Or.inl low
          · exact Or.inr ⟨hi,bound⟩
    exact ⟨u,V,e,acut,W ▸ th,W ▸ tpre,v0.append (BD j),VL,W ▸ teven,W ▸ tlegal⟩
  refine ⟨t,wBound,⟨u,T0++D,th,tpre,teven,tlegal⟩,linked,archive,rfl,?_,C⟩
  change s.h+off+1=s.v+off
  omega

theorem finalWidthAnchor_controlledCopy_last {d n : ℕ}
    (s : EscapeSite d n) (A : s.FinalWidthAnchor) (B : EntriesBounded s.pre) (T : Pat)
    (good : TerminalTail d s.h T) (St : Stable (s.pre++T)) (Bd : EntriesBounded (s.pre++T)) (m : ℕ) :
    let off := ((s.pre++T).length-(s.h-1))*(2^(m+1)-1)
    ∃ t : EscapeSite d n, EntriesBounded t.pre ∧ t.FinalWidthAnchor ∧
      (s.CopySourceEndsOwnerLink T → t.FinalWidthAnchorLinked) ∧
      t.h=s.h+off ∧ t.v=s.v+off ∧
      E ((s.pre++T)++[nodeRow s.h ((s.pre++T).length+1)]) (m+1)=
        some (t.pre++T.map (mapRow (sh s.h off))) := by
  obtain ⟨t,Bt,At,L,_,h,v,E⟩ := finalWidthAnchor_controlledCopy_archive s A B T good St Bd m
  exact ⟨t,Bt,At,L,h,v,E⟩

theorem finalWidthAnchor_controlledCopyInvariant {d n : ℕ} :
    ControlledCopyInvariant (fun s : EscapeSite d n=>s.FinalWidthAnchor) := by
  intro s A B T good S D m
  obtain ⟨t,b,a,_,h,v,e⟩ := finalWidthAnchor_controlledCopy_last s A B T good S D m
  exact ⟨t,b,a,h,v,e⟩

theorem EscapeSite.finalWidthAnchor_roll {d n : ℕ} (s : EscapeSite d n) (A : s.FinalWidthAnchor) :
    ∃ (u : EscapeSite d n) (T : Pat),
      s.h=u.v+T.length+3 ∧ s.pre=u.pre++u.widthAnchorBody T++[escapeAnchor u.h u.v s.h] ∧
      Raw.case s.pre=.M ∧
      M s.pre=some (u.pre++u.widthAnchorBody T++
        ([escapeLink d u.v s.h]++templateBlock u.v s.h (s.h+1) [none]++
          T.map (escapeRollRow u.h u.v u.v s.h))) := by
  obtain ⟨u,T,hh,shape,even,legal⟩ := A
  let B := u.widthAnchorBody T
  let Q := u.pre++B
  have h := u.hv
  have dh := u.dh
  have sz := u.size
  have L := u.widthAnchorBody_length T
  have qLen : Q.length+1=s.h := by simp only [Q,B,List.length_append,L]; omega
  have pre : (u.pre++[escapeLink d u.h u.v]).length+1=u.v+1 := by simp; omega
  have bs : Stable Q := by
    change Stable (u.pre++([escapeLink d u.h u.v]++templateBlock u.h u.v (u.v+1) [none]++T))
    rw [←List.append_assoc,←List.append_assoc]
    exact stable_append_widthEven
      (templateBlock_stable pre (by omega) (stable_append_escapeLink u.stable _ _ _) _) even
  let V := T.map (escapeRollRow u.h u.v u.v s.h)
  let W := Q++[escapeLink d u.v s.h]
  have wLen : W.length+1=s.h+1 := by simp [W]; omega
  have map : B.map (escapeRollRow u.h u.v u.v s.h)=
      [escapeLink d u.v s.h]++templateBlock u.v s.h (s.h+1) [none]++V := by
    simp only [B,EscapeSite.widthAnchorBody,List.map_append,List.map_singleton,
      escapeLink_roll dh h,templateBlock_escapeRoll h (by omega : u.v≤u.v+1),V,
      show s.h+(u.v+1)-u.v=s.h+1 by omega]
  have out : Stable (Q++[escapeLink d u.v s.h]++templateBlock u.v s.h (s.h+1) [none]++V) := by
    intro tail z hz good
    rcases List.mem_append.mp hz with before|after
    · simpa only [List.append_assoc,W] using
        (templateBlock_stable wLen (by omega) (stable_append_escapeLink bs _ _ _) [none])
          (V++tail) z before good
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp after
      have par := (even a ha).1
      have ns : suitable (escapeRollRow u.h u.v u.v s.h a).1=false := by
        simpa only [escapeRollRow,suitable,List.length_map] using par
      exact Bool.noConfusion (good.symm.trans ns)
  have H := M_escapeAnchor u.hv (by omega : u.v<s.h) u.size
    (by rw [L]; omega : B.length=s.h-u.v) (by omega : u.pre.length+B.length≠1) legal
    (by rw [map]; simpa only [Q,List.append_assoc] using out)
  dsimp only at H
  rw [map] at H
  refine ⟨u,T,hh,shape,?_⟩
  rw [shape]
  exact H

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.finalWidthAnchor_roll

#print axioms LogicUnity.Lanes.AstraA6.finalWidthAnchor_controlledCopy_last

#print axioms LogicUnity.Lanes.AstraA6.finalWidthAnchor_controlledCopy_archive
