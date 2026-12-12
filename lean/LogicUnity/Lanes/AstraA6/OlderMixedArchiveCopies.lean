import LogicUnity.Lanes.AstraA6.OlderMixedArchiveRoll
import LogicUnity.Lanes.AstraA6.OlderMixedArchiveIndex

/-! Every raw positive copy installs the entire labelled mixed and
stem block, not just a witness to the last copy. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification
namespace WidthAnchorRun
variable {d n : ℕ}

def appendMixedTape (C : WidthAnchorRun d n) (w : List ArchiveMark) : WidthAnchorRun d n :=
  w.foldl appendMixedArchive C

theorem appendMixedTape_append (C : WidthAnchorRun d n) (w z : List ArchiveMark) :
    C.appendMixedTape (w++z)=(C.appendMixedTape w).appendMixedTape z := by
  simp only [appendMixedTape,List.foldl_append]

theorem appendMixedTape_snoc (C : WidthAnchorRun d n) (w : List ArchiveMark) (m : ArchiveMark) :
    C.appendMixedTape (w++[m])=(C.appendMixedTape w).appendMixedArchive m := by
  rw [appendMixedTape_append]
  rfl

theorem mixedTape_shift_lift {C D : WidthAnchorRun d n} {w : List ArchiveMark}
    (H : (C.appendMixedTape w).StemBaseShift D) :
    ∃ C' : WidthAnchorRun d n, C.StemBaseShift C' ∧ D=C'.appendMixedTape w := by
  induction w generalizing C D with
  | nil=>exact ⟨D,H,rfl⟩
  | cons a w ih=>
    obtain ⟨P,shift,p⟩ := ih (C:=C.appendMixedArchive a) (D:=D) H
    obtain ⟨Q,qs,q⟩ := mixedArchive_shift_lift shift
    refine ⟨Q,qs,?_⟩
    rw [p,q]
    rfl

theorem after_appendMixedTape (C : WidthAnchorRun d n) (w : List ArchiveMark) (k : ℕ) :
    ∃ C' : WidthAnchorRun d n, C.StemBaseOrbit C' ∧ (C.appendMixedTape w).after k=C'.appendMixedTape w := by
  induction k generalizing C with
  | zero=>exact ⟨C,.refl,rfl⟩
  | succ k ih=>
    let X := C.appendMixedTape w
    have H : X.StemBaseShift (X.advance k) := ⟨rfl,X.cut+k,le_self_add,rfl,rfl⟩
    obtain ⟨D,S,eq⟩ := mixedTape_shift_lift H
    obtain ⟨C',orbit,rest⟩ := ih D
    refine ⟨C',(Relation.ReflTransGen.single S).trans orbit,?_⟩
    change (X.advance k).after k=_
    rw [eq]
    exact rest

abbrev appendMixedCopies (C : WidthAnchorRun d n) (m : ArchiveMark) (q : ℕ) : WidthAnchorRun d n :=
  C.appendMixedTape (List.replicate q m)

theorem appendMixedCopies_succ (C : WidthAnchorRun d n) (m : ArchiveMark) (q : ℕ) :
    C.appendMixedCopies m (q+1)=(C.appendMixedCopies m q).appendMixedArchive m := by
  change C.appendMixedTape (List.replicate (q+1) m)=_
  rw [List.replicate_succ',C.appendMixedTape_snoc]

theorem appendMixedCopies_site (C : WidthAnchorRun d n) (m : ArchiveMark) (q : ℕ) :
    (C.appendMixedCopies m q).site=C.site := by
  induction q with
  | zero=>rfl
  | succ q ih=>rw [C.appendMixedCopies_succ]; exact ih

theorem appendMixedCopies_cut (C : WidthAnchorRun d n) (m : ArchiveMark) (q : ℕ) :
    (C.appendMixedCopies m q).cut=C.cut+(1+pairWordWidth m.word+m.stems)*q := by
  induction q with
  | zero=>simp [appendMixedCopies,appendMixedTape]
  | succ q ih=>rw [C.appendMixedCopies_succ,appendMixedArchive_cut,ih,Nat.mul_succ,Nat.add_assoc]

theorem appendMixedArchive_input_block (C : WidthAnchorRun d n) (m : ArchiveMark) :
    (C.appendMixedArchive m).input 0=C.input 0++
      mixedArchiveBlock d C.site.h C.site.v C.cut m.word m.stems := by
  simp only [appendMixedArchive,input,body,anchors,templateBlocks,EscapeSite.widthAnchorBody,
    List.append_nil,List.append_assoc]

theorem appendMixedCopies_input_block (C : WidthAnchorRun d n) (m : ArchiveMark) (q : ℕ) :
    let P := mixedArchiveBlock d C.site.h C.site.v C.cut m.word m.stems
    let L := suffixLayout C.cut P (by simp [P]) (by
      intro z hz i hi
      simpa [P] using mixedArchiveBlock_bound C.site.dh C.site.hv (by unfold cut; omega)
        m.word m.stems z hz i hi)
    (C.appendMixedCopies m q).input 0=C.input 0++L.blocks C.cut q := by
  let P := mixedArchiveBlock d C.site.h C.site.v C.cut m.word m.stems
  let b := mixedArchiveBlock_bound C.site.dh C.site.hv (show C.site.v<C.cut by unfold cut; omega)
    m.word m.stems
  let L := suffixLayout C.cut P (show 0<P.length by simp [P])
    (by intro z hz i hi; simpa [P] using b z hz i hi)
  change (C.appendMixedCopies m q).input 0=C.input 0++L.blocks C.cut q
  induction q with
  | zero=>simp [appendMixedCopies,appendMixedTape,Layout.blocks]
  | succ q ih=>
    rw [C.appendMixedCopies_succ,appendMixedArchive_input_block,ih,Layout.blocks,List.append_assoc,
      C.appendMixedCopies_site,C.appendMixedCopies_cut]
    let off := (1+pairWordWidth m.word+m.stems)*q
    change C.input 0++(L.blocks C.cut q++mixedArchiveBlock d C.site.h C.site.v (C.cut+off) m.word m.stems)=
      C.input 0++(L.blocks C.cut q++P.map (mapRow (sh C.cut (C.cut+P.length*q-C.cut))))
    rw [show P.length=1+pairWordWidth m.word+m.stems by simp [P],Nat.add_sub_cancel_left]
    rw [show P.map (mapRow (sh C.cut off))=_ from C.mixedArchiveBlock_shift off m]

theorem mixedTape_exact_copy (C : WidthAnchorRun d n) (w : List ℕ) (k m : ℕ) :
    let r := (2:ℕ)^(m+1)-1
    E ((C.anchorSite.walkPairWord w).olderStemCut k) (m+1)=
      some (((C.appendMixedCopies ⟨w,k⟩ r).anchorSite.walkPairWord w).olderStems k) := by
  let t : ArchiveMark := ⟨w,k⟩
  let P := mixedArchiveBlock d C.site.h C.site.v C.cut w k
  let U := C.input 0
  let r := (2:ℕ)^(m+1)-1
  have r1 : r+1=2^(m+1) := by
    dsimp [r]
    have H : 0<(2:ℕ)^(m+1) := by positivity
    omega
  have pre : (C.anchorSite.walkPairWord w).olderStems k=U++P := by
    rw [←C.appendMixedArchive_input_zero,appendMixedArchive_input_block]
  have h : (C.anchorSite.walkPairWord w).h=C.cut := by rw [EscapeSite.walkPairWord_owner]; rfl
  have pos : 0<P.length := by simp [P]
  have cap : ∀ z∈P, ∀ i∈z.1,i≤C.cut+P.length := by
    intro z hz i hi
    simpa [P] using mixedArchiveBlock_bound C.site.dh C.site.hv (by unfold cut; omega) w k z hz i hi
  have F := E_suffix (U:=U) (B:=P) (C.input_length 0) (by unfold cut; omega) pos cap ((U++P).length+1) (m+1)
  change E (U++P++[nodeRow C.cut ((U++P).length+1)]) (m+1)=
    some (U++(suffixLayout C.cut P pos cap).blocks C.cut (2^(m+1))) at F
  have L : (C.anchorSite.walkPairWord w).olderStemCut k=
      U++P++[nodeRow C.cut ((U++P).length+1)] := by
    rw [EscapeSite.olderStemCut,h,pre]
  change E ((C.anchorSite.walkPairWord w).olderStemCut k) (m+1)=
    some (((C.appendMixedCopies t r).anchorSite.walkPairWord w).olderStems k)
  have W := C.appendMixedCopies_input_block t (r+1)
  change (C.appendMixedCopies t (r+1)).input 0=
    U++(suffixLayout C.cut P pos cap).blocks C.cut (r+1) at W
  rw [L,F,←r1,←W,C.appendMixedCopies_succ]
  rw [show t=⟨w,k⟩ from rfl,appendMixedArchive_input_zero]

end WidthAnchorRun
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.mixedTape_exact_copy
