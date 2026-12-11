import LogicUnity.Lanes.AstraA6.OlderZeroStemFrames

/-! Keep all the final zero-pair copies, not merely the last one.
They form a literal consecutive run of width-three blocks. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem zeroArchiveBlock_shift {d h v a : ℕ} (dh : d+2<h) (hv : h<v) (av : v<a) (off : ℕ) :
    (zeroArchiveBlock d h v a).map (mapRow (sh a off))=zeroArchiveBlock d h v (a+off) := by
  have E (i : ℕ) (ai : a ≤ i) : sh a off i=i+off := if_neg (by omega)
  have low (i : ℕ) (ia : i<a) : sh a off i=i := if_pos ia
  simp only [zeroArchiveBlock,pairLinkRows_zero_explicit,escapeAnchor,escapeLink,
    List.singleton_append,List.map_cons,List.map_nil,mapRow,
    low d (by omega),low (d+1) (by omega),low (d+2) (by omega),low h (by omega),low v av,
    E a le_rfl,E (a+1) (by omega),E (a+1+1) (by omega),E (a+1+1+1) (by omega),
    show a+1+off=a+off+1 by omega,
    show a+1+1+off=a+off+1+1 by omega,
    show a+1+1+1+off=a+off+1+1+1 by omega]

namespace WidthAnchorRun
variable {d n : ℕ}

abbrev appendZeroArchives (C : WidthAnchorRun d n) (q : ℕ) : WidthAnchorRun d n :=
  C.appendZeroStemWord (List.replicate q .zeroPair)

theorem appendZeroArchives_succ (C : WidthAnchorRun d n) (q : ℕ) :
    C.appendZeroArchives (q+1)=(C.appendZeroArchives q).appendZeroArchive := by
  rw [appendZeroArchives,List.replicate_succ',appendZeroStemWord_snoc]
  rfl

theorem appendZeroArchives_site (C : WidthAnchorRun d n) (q : ℕ) : (C.appendZeroArchives q).site=C.site := by
  induction q with
  | zero=>rfl
  | succ q ih=>rw [C.appendZeroArchives_succ]; exact ih

theorem appendZeroArchives_cut (C : WidthAnchorRun d n) (q : ℕ) :
    (C.appendZeroArchives q).cut=C.cut+3*q := by
  induction q with
  | zero=>simp [appendZeroArchives,appendZeroStemWord]
  | succ q ih=>rw [C.appendZeroArchives_succ,appendZeroArchive_cut,ih,Nat.mul_succ,Nat.add_assoc]

theorem appendZeroArchive_input_zero (C : WidthAnchorRun d n) :
    C.appendZeroArchive.input 0=C.input 0++zeroArchiveBlock d C.site.h C.site.v C.cut := by
  simp only [appendZeroArchive,zeroArchiveTail,input,body,anchors,templateBlocks,
    EscapeSite.widthAnchorBody,List.append_nil,List.append_assoc]

theorem appendZeroArchives_input_zero (C : WidthAnchorRun d n) (q : ℕ) :
    let P := zeroArchiveBlock d C.site.h C.site.v C.cut
    let L := suffixLayout C.cut P (by simp [P]) (by
      intro z hz i hi
      simpa [P] using zeroArchiveBlock_bound C.site.dh C.site.hv (by unfold cut; omega) z hz i hi)
    (C.appendZeroArchives q).input 0=C.input 0++L.blocks C.cut q := by
  let P := zeroArchiveBlock d C.site.h C.site.v C.cut
  let b := zeroArchiveBlock_bound C.site.dh C.site.hv (show C.site.v<C.cut by unfold cut; omega)
  let L := suffixLayout C.cut P (show 0<P.length by simp [P])
    (by intro z hz i hi; simpa [P] using b z hz i hi)
  change (C.appendZeroArchives q).input 0=C.input 0++L.blocks C.cut q
  induction q with
  | zero=>simp [appendZeroArchives,appendZeroStemWord,Layout.blocks]
  | succ q ih=>
    rw [C.appendZeroArchives_succ,appendZeroArchive_input_zero,ih,Layout.blocks,List.append_assoc,
      C.appendZeroArchives_site,C.appendZeroArchives_cut]
    change C.input 0++(L.blocks C.cut q++zeroArchiveBlock d C.site.h C.site.v (C.cut+3*q))=
      C.input 0++(L.blocks C.cut q++P.map (mapRow (sh C.cut (C.cut+P.length*q-C.cut))))
    rw [show P.length=3 by simp [P],Nat.add_sub_cancel_left,show P.map (mapRow (sh C.cut (3*q)))=_
      from zeroArchiveBlock_shift C.site.dh C.site.hv (by unfold cut; omega) (3*q)]

theorem zeroOuter_copy_normalizes (C : WidthAnchorRun d n) (m : ℕ) :
    let r := 2^(m+1)-1
    (E ((C.anchorSite.walkPairWord [0]).olderStemCut 0) (m+1)).bind (moves (n+1))=
      some (C.appendZeroArchives r).anchorSite.anchorTerminal := by
  let P := zeroArchiveBlock d C.site.h C.site.v C.cut
  let U := C.input 0
  let r := (2:ℕ)^(m+1)-1
  have r1 : r+1=2^(m+1) := by
    dsimp [r]
    have H : 0<(2:ℕ)^(m+1) := by positivity
    omega
  have pre : (C.anchorSite.walkPairWord [0]).pre=U++P := by
    rw [C.anchorSite.walkPairWord_rows]
    change C.input (0+1)++mixedPairRows d C.cut (C.cut+1) [0]=_
    rw [C.input_succ]
    simp only [mixedPairRows,zeroArchiveBlock,U,P,List.append_nil,List.append_assoc,Nat.add_zero]
  have h : (C.anchorSite.walkPairWord [0]).h=C.cut := by rw [EscapeSite.walkPairWord_owner]; rfl
  have pos : 0<P.length := by simp [P]
  have cap : ∀ z∈P, ∀ i∈z.1,i≤C.cut+P.length := by
    intro z hz i hi
    simpa [P] using zeroArchiveBlock_bound C.site.dh C.site.hv (by unfold cut; omega) z hz i hi
  have F := E_suffix (U:=U) (B:=P) (C.input_length 0) (by unfold cut; omega) pos cap ((U++P).length+1) (m+1)
  change E (U++P++[nodeRow C.cut ((U++P).length+1)]) (m+1)=
    some (U++(suffixLayout C.cut P pos cap).blocks C.cut (2^(m+1))) at F
  have eq : (C.anchorSite.walkPairWord [0]).olderStemCut 0=
      U++P++[nodeRow C.cut ((U++P).length+1)] := by
    rw [EscapeSite.olderStemCut,EscapeSite.olderStems,fixedStemRows,List.append_nil,h,pre]
  rw [eq,F,Option.bind_some,←r1,←C.appendZeroArchives_input_zero]
  rw [C.appendZeroArchives_succ]
  exact ((C.appendZeroArchives r).appendZeroArchive).zeroArchive_normalizes (C.appendZeroArchives r) rfl rfl

end WidthAnchorRun
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.zeroOuter_copy_normalizes
