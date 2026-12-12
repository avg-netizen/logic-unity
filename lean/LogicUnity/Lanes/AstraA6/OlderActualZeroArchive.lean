import LogicUnity.Lanes.AstraA6.OlderZeroArchive
import LogicUnity.Lanes.AstraA6.OlderWidthArchiveTransfer

/-! The stack-free base of the actual final stem phase still has an
archived zero pair. It was written by the outer copy of the last
mixed zero, before the positive stem choices that follow it. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem EscapeSite.finalWidthArchive_zero {d n : ℕ} {s t : EscapeSite d n}
    (A : s.FinalWidthAnchor)
    (H : s.FinalWidthArchive t (mixedPairRows d s.h s.v [0])) :
    ∃ C : WidthAnchorRun d n, C.HasZeroArchive ∧ t=C.anchorSite := by
  obtain ⟨u,V,e,ha,ht,pre,ev,bv,et,bt⟩ := H
  let a := s.h+e
  let T := mixedPairRows d s.h s.v [0]
  let W := V++[escapeAnchor u.h u.v a]++T.map (mapRow (sh s.h e))
  have sv := EscapeSite.FinalWidthAnchor.v_succ A
  have shift : T.map (mapRow (sh s.h e))=pairLinkRows d a (a+1) 0 := by
    rw [show T=mixedPairRows d s.h s.v [0] from rfl,mixedPairRows_shift_at_owner,sv]
    simp only [mixedPairRows,List.append_nil,a,show s.h+1+e=s.h+e+1 by omega]
  let C : WidthAnchorRun d n := ⟨u,W,et,ht ▸ bt⟩
  let D : WidthAnchorRun d n := ⟨u,V,ev,ha ▸ bv⟩
  have he : t.h=C.cut := ht
  have hD : a=D.cut := ha
  refine ⟨C,⟨D,rfl,?_⟩,EscapeSite.ext_pre_h (s:=t) (t:=C.anchorSite) ?_ he⟩
  · change W=D.zeroArchiveTail
    rw [WidthAnchorRun.zeroArchiveTail,zeroArchiveBlock,←hD]
    simp only [W,D,shift,List.append_assoc]
  · change t.pre=C.input (0+1)
    rw [C.input_succ,pre,he]
    simp [C,W,a,T,WidthAnchorRun.input,WidthAnchorRun.body,WidthAnchorRun.anchors,templateBlocks,List.append_assoc]

theorem EscapeSite.zero_outer_archives {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (A : s.FinalWidthAnchor) (m : ℕ) :
    ∃ C : WidthAnchorRun d n, C.HasZeroArchive ∧ ∃ q,
      E ((s.walkPairWord [0]).olderStemCut 0) (m+1)=some q ∧
      moves (n+1) q=some C.anchorSite.anchorTerminal := by
  let T := mixedPairRows d s.h s.v [0]
  have P : (s.walkPairWord [0]).pre=s.pre++T := s.walkPairWord_rows [0]
  have S : Stable (s.pre++T) := P ▸ (s.walkPairWord [0]).stable
  have H : EntriesBounded (s.pre++T) := P ▸ s.walkPairWord_bound B [0]
  obtain ⟨v,bv,vc,_,arch,hv,vv,copy⟩ := finalWidthAnchor_controlledCopy_archive s A B T
    (TerminalTail.mixedPair d s.h s.v s.hv.le [0]) S H m
  obtain ⟨C,cz,eq⟩ := s.finalWidthArchive_zero A arch
  let off := ((s.pre++T).length-(s.h-1))*(2^(m+1)-1)
  change v.h=s.h+off at hv
  change v.v=s.v+off at vv
  change E ((s.pre++T)++[nodeRow s.h ((s.pre++T).length+1)]) (m+1)=
    some (v.pre++T.map (mapRow (sh s.h off))) at copy
  have map : T.map (mapRow (sh s.h off))=mixedPairRows d v.h v.v [0] := by
    rw [hv,vv]
    exact mixedPairRows_shift_at_owner s off [0]
  have E : E ((s.walkPairWord [0]).olderStemCut 0) (m+1)=
      some (v.walkPairWord [0]).pre := by
    rw [←P,map,←v.walkPairWord_rows] at copy
    simpa only [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,
      EscapeSite.walkPairWord_owner, ←EscapeSite.size] using copy
  have pren : (v.walkPairWord [0]).pre=v.anchorInput 0 := by
    rw [v.walkPairWord_rows,v.anchorInput_split]
    simp [mixedPairRows,pairLinkRows_zero_explicit,EscapeSite.anchorPrefix,templateBlocks,templateBlock,List.append_assoc]
  refine ⟨C,cz,_,E,?_⟩
  rw [pren,eq]
  simpa only [Nat.zero_add,EscapeSite.afterAnchor] using C.anchorSite.moves_anchor_normalized 0

theorem EscapeSite.mixedCoreStep_final_zero_base {d n : ℕ} {s x : EscapeSite d n}
    (B : EntriesBounded s.pre) (A : s.FinalWidthAnchor) (H : s.MixedCoreStep [] 0 x []) :
    ∃ (C : WidthAnchorRun d n) (w : List ℕ), C.HasZeroArchive ∧ w≠[] ∧
      (∀ r∈w,0<r) ∧ x=(C.appendStemArchive w).anchorSite := by
  obtain ⟨m,v,q,tail,k,p,bv,bx,e,mv,branch,he,leaf⟩ := H
  have empty : tail=[] := by simpa using he.symm
  subst tail
  have pk := EscapeSite.outerBranches_stems_pos branch
  obtain ⟨C,cz,q',eq,mv'⟩ := s.zero_outer_archives B A m
  have qe : q'=q := Option.some.inj (eq.symm.trans e)
  have uv : C.anchorSite=v := EscapeSite.outerPost_injective 0 (Option.some.inj ((qe ▸ mv').symm.trans mv))
  simp only [EscapeSite.walkPairWord_nil] at leaf
  rw [←uv] at leaf
  obtain ⟨w,h,wne,form⟩ := C.olderStemLeaves_stemArchive k leaf
  exact ⟨C,w,cz,wne pk,h,form⟩

theorem StemArchiveState.Reach.base_orbit {d n : ℕ} {X Y : StemArchiveState d n}
    (h : X.Reach Y) : X.base.StemBaseOrbit Y.base := by
  induction h with
  | refl=>exact .refl
  | tail _ step ih=>
    obtain ⟨_,e⟩ := step
    exact ih.trans e.orbit

theorem StemArchiveState.reachable_empty_zero_child {d n : ℕ} {X Y : StemArchiveState d n}
    (h : X.Reach Y) (empty : Y.Empty) (S : X.base.HasZeroArchive) (m : ℕ) :
    ∃ D : WidthAnchorRun d n,
      (E Y.pattern (m+1)).bind (moves (2^(m+1)+(n+1)))=some D.anchorSite.anchorTerminal := by
  obtain ⟨B,bs,bt⟩ := S
  obtain ⟨C,_,cs,ct⟩ := WidthAnchorRun.orbit_zeroArchive h.base_orbit bs bt
  obtain ⟨D,_,e⟩ := Y.base.zeroArchive_child C cs ct m
  rw [Y.empty_pattern empty]
  exact ⟨D,e⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.mixedCoreStep_final_zero_base
#print axioms LogicUnity.Lanes.AstraA6.StemArchiveState.reachable_empty_zero_child
