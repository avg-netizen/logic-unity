import LogicUnity.Lanes.AstraA6.OlderZeroArchiveAppend
import LogicUnity.Lanes.AstraA6.OlderZeroStemMeasure

/-! Literal width tapes with interleaved zero-pair and pure-stem
instructions. Rolls relocate the tape and its base together. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification
namespace WidthAnchorRun
variable {d n : ℕ}

def appendZeroStemEntry (C : WidthAnchorRun d n) : ZeroStemEntry→WidthAnchorRun d n
  | .zeroPair => C.appendZeroArchive
  | .stems k => C.appendStemArchive [k+1]

def appendZeroStemWord (C : WidthAnchorRun d n) (w : List ZeroStemEntry) : WidthAnchorRun d n :=
  w.foldl appendZeroStemEntry C

theorem appendZeroStemWord_append (C : WidthAnchorRun d n) (w z : List ZeroStemEntry) :
    C.appendZeroStemWord (w++z)=(C.appendZeroStemWord w).appendZeroStemWord z := by
  simp only [appendZeroStemWord,List.foldl_append]

theorem appendZeroStemWord_snoc (C : WidthAnchorRun d n) (w : List ZeroStemEntry) (e : ZeroStemEntry) :
    C.appendZeroStemWord (w++[e])=(C.appendZeroStemWord w).appendZeroStemEntry e := by
  rw [appendZeroStemWord_append]
  rfl

theorem appendZeroStemWord_replicate (C : WidthAnchorRun d n) (k q : ℕ) :
    C.appendZeroStemWord (List.replicate q (.stems k))=C.appendStemArchive (List.replicate q (k+1)) := by
  induction q generalizing C with
  | zero=>
    apply same_site_tail (A:=C) (B:=C.appendStemArchive []) rfl
    simp [appendStemArchive,stemArchiveRows]
  | succ q ih=>
    rw [List.replicate_succ',appendZeroStemWord_snoc,ih,appendZeroStemEntry,appendStemArchive_append]
    rw [List.replicate_succ']

theorem stemArchive_shift_lift {C D : WidthAnchorRun d n} {w : List ℕ}
    (H : (C.appendStemArchive w).StemBaseShift D) :
    ∃ C' : WidthAnchorRun d n, C.StemBaseShift C' ∧ D=C'.appendStemArchive w := by
  obtain ⟨hh,W,lo,hv,map⟩ := H
  have hcut : C.cut≤W := (le_self_add (a:=C.cut) (b:=stemArchiveWidth w)).trans
    ((C.appendStemArchive_cut w) ▸ lo)
  have sc : C.site.v≤C.cut := by unfold cut; omega
  let j := W-C.cut
  have wj : C.cut+j=W := by dsimp [j]; omega
  let V := C.advance j
  have h : D.site.h=V.site.h := hh
  have v : D.site.v=V.site.v := hv.trans wj.symm
  let C' := V.rebaseSameWindow D.site h v
  let f := escapeRollRow C.site.h C.site.v C.site.v W
  have Ct : C'.tail=C.tail.map f := by
    change C.tail.map (escapeRollRow C.site.h C.site.v C.site.v (C.cut+j))=_
    rw [wj]
  have Ccut : C'.cut=C.cut+(W-C.site.v) := by
    change D.site.v+C'.tail.length+3=_
    rw [hv,Ct,List.length_map]
    have ec : C.cut=C.site.v+C.tail.length+3 := rfl
    have wc := sc.trans hcut
    omega
  refine ⟨C',⟨h,W,hcut,hv,Ct⟩,same_site_tail (A:=D) (B:=C'.appendStemArchive w) rfl ?_⟩
  change D.tail=C'.tail++stemArchiveRows d D.site.h D.site.v C'.cut w
  change D.tail=(C.tail++stemArchiveRows d C.site.h C.site.v C.cut w).map f at map
  rw [map,Ct,hh,hv,Ccut,List.map_append]
  rw [stemArchiveRows_roll C.site.dh C.site.hv sc (sc.trans hcut)]
  rfl

theorem zeroStemEntry_shift_lift {C D : WidthAnchorRun d n} {e : ZeroStemEntry}
    (H : (C.appendZeroStemEntry e).StemBaseShift D) :
    ∃ C' : WidthAnchorRun d n, C.StemBaseShift C' ∧ D=C'.appendZeroStemEntry e := by
  cases e with
  | stems k=>exact stemArchive_shift_lift (w:=[k+1]) H
  | zeroPair=>
    obtain ⟨C',shift,site,tail⟩ := shift_zeroArchive (C:=C.appendZeroArchive) (D:=C) H rfl rfl
    refine ⟨C',shift,same_site_tail (A:=D) (B:=C'.appendZeroArchive) site.symm tail⟩

theorem zeroStemWord_shift_lift {C D : WidthAnchorRun d n} {w : List ZeroStemEntry}
    (H : (C.appendZeroStemWord w).StemBaseShift D) :
    ∃ C' : WidthAnchorRun d n, C.StemBaseShift C' ∧ D=C'.appendZeroStemWord w := by
  induction w generalizing C D with
  | nil=>exact ⟨D,H,rfl⟩
  | cons a w ih=>
    obtain ⟨P,shift,p⟩ := ih (C:=C.appendZeroStemEntry a) (D:=D) H
    obtain ⟨Q,qs,q⟩ := zeroStemEntry_shift_lift shift
    refine ⟨Q,qs,?_⟩
    rw [p,q]
    rfl

theorem after_appendZeroStemWord (C : WidthAnchorRun d n) (w : List ZeroStemEntry) (k : ℕ) :
    ∃ C' : WidthAnchorRun d n, C.StemBaseOrbit C' ∧
      (C.appendZeroStemWord w).after k=C'.appendZeroStemWord w := by
  induction k generalizing C with
  | zero=>exact ⟨C,.refl,rfl⟩
  | succ k ih=>
    let X := C.appendZeroStemWord w
    have H : X.StemBaseShift (X.advance k) := ⟨rfl,X.cut+k,le_self_add,rfl,rfl⟩
    obtain ⟨D,S,eq⟩ := zeroStemWord_shift_lift H
    obtain ⟨C',orbit,rest⟩ := ih D
    refine ⟨C',(Relation.ReflTransGen.single S).trans orbit,?_⟩
    change (X.advance k).after k=_
    rw [eq]
    exact rest

end WidthAnchorRun
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.after_appendZeroStemWord
