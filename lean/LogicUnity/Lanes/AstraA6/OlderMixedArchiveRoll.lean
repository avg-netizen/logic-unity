import LogicUnity.Lanes.AstraA6.OlderMixedArchiveFrames

/-! Arbitrary mixed/stem labels survive literal changes of the
external width window. The relative addresses may increase;
the archived label does not change. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification
namespace WidthAnchorRun
variable {d n : ℕ}

private theorem payload_shift (C : WidthAnchorRun d n) (off : ℕ) (m : ArchiveMark) :
    ((mixedPairRows d C.cut (C.cut+1) m.word)++
      fixedStemRows [d,d+1,d+2,C.cut] 3 (C.cut+1+pairWordWidth m.word) m.stems).map
      (mapRow (sh C.cut off))=
    mixedPairRows d (C.cut+off) (C.cut+off+1) m.word++
      fixedStemRows [d,d+1,d+2,C.cut+off] 3 (C.cut+off+1+pairWordWidth m.word) m.stems := by
  have dh := C.anchorSite.dh
  change d+2<C.cut at dh
  rw [List.map_append,show (mixedPairRows d C.cut (C.cut+1) m.word).map (mapRow (sh C.cut off))=
      mixedPairRows d (C.cut+off) (C.cut+1+off) m.word from
    mixedPairRows_shift_at_owner C.anchorSite off m.word,
    shifted_older_stems dh (by omega : C.cut<C.cut+1+pairWordWidth m.word)]
  simp only [show C.cut+1+off=C.cut+off+1 by omega,
    show C.cut+1+pairWordWidth m.word+off=C.cut+off+1+pairWordWidth m.word by omega]

theorem mixedArchiveBlock_shift (C : WidthAnchorRun d n) (off : ℕ) (m : ArchiveMark) :
    (mixedArchiveBlock d C.site.h C.site.v C.cut m.word m.stems).map (mapRow (sh C.cut off))=
      mixedArchiveBlock d C.site.h C.site.v (C.cut+off) m.word m.stems := by
  have cv : C.site.v<C.cut := by unfold cut; omega
  have hv := C.site.hv
  have move : mapRow (sh C.cut off) (escapeAnchor C.site.h C.site.v C.cut)=
      escapeAnchor C.site.h C.site.v (C.cut+off) := by
    simp only [mapRow,escapeAnchor,sh,List.map_cons,List.map_nil,
      if_pos (hv.trans cv),if_pos cv,if_neg (lt_irrefl _),if_neg (by omega : ¬C.cut+1<C.cut),
      show C.cut+1+off=C.cut+off+1 by omega]
  rw [mixedArchiveBlock,mixedArchiveBlock,List.append_assoc,List.map_append,List.map_singleton,move,C.payload_shift]
  simp only [List.append_assoc]

theorem mixedArchiveBlock_roll (C : WidthAnchorRun d n) {W : ℕ} (vW : C.site.v≤W) (m : ArchiveMark) :
    (mixedArchiveBlock d C.site.h C.site.v C.cut m.word m.stems).map
      (escapeRollRow C.site.h C.site.v C.site.v W)=
      mixedArchiveBlock d C.site.v W (C.cut+(W-C.site.v)) m.word m.stems := by
  let h := C.site.h
  let v := C.site.v
  let a := C.cut
  let offset := W-v
  let f := escapeRollAddress h v v W
  let P := mixedPairRows d a (a+1) m.word++
    fixedStemRows [d,d+1,d+2,a] 3 (a+1+pairWordWidth m.word) m.stems
  have ha : d+2<h := C.site.dh
  have hv : h<v := C.site.hv
  have va : v<a := by dsimp [v,a,cut]; omega
  have E (i : ℕ) (vi : v ≤ i) : f i=i+offset := by
    simp [f,offset,escapeRollAddress,show ¬i<h by omega,show i≠h by omega]
    omega
  have eh : f h=v := by simp [f,escapeRollAddress]
  have ev : f v=W := by rw [E v le_rfl]; dsimp [offset]; omega
  have anc : escapeRollRow h v v W (escapeAnchor h v a)=escapeAnchor v W (a+offset) := by
    change ([f h,f v,f a,f (a+1)],1)=_
    rw [eh,ev,E a va.le,E (a+1) (by omega),show a+1+offset=a+offset+1 by omega]
    rfl
  have good : TerminalTail d a P :=
    (TerminalTail.mixedPair d a (a+1) (by omega) m.word).append
      (TerminalTail.stems d a a (a+1+pairWordWidth m.word) m.stems le_rfl (by omega))
  have body : P.map (escapeRollRow h v v W)=P.map (mapRow (sh a offset)) := by
    apply List.map_congr_left
    intro z hz
    change (z.1.map f,z.2)=(z.1.map (sh a offset),z.2)
    congr 1
    apply List.map_congr_left
    intro i hi
    rcases (good z hz).2 i hi with lo|up
    · simp [f,escapeRollAddress,sh,show i<h by omega,show i<a by omega]
    · rw [E i (by omega),sh,if_neg (by omega)]
  change (([escapeAnchor h v a]++P).map (escapeRollRow h v v W))=_
  rw [List.map_append,List.map_singleton,anc,body]
  have pay := C.payload_shift offset m
  rw [show P.map (mapRow (sh a offset))=_ from pay]
  simp only [mixedArchiveBlock,List.append_assoc,offset,a,v]

theorem mixedArchive_shift_lift {C D : WidthAnchorRun d n} {m : ArchiveMark}
    (H : (C.appendMixedArchive m).StemBaseShift D) :
    ∃ C' : WidthAnchorRun d n, C.StemBaseShift C' ∧ D=C'.appendMixedArchive m := by
  obtain ⟨hh,W,lo,hv,map⟩ := H
  have hcut : C.cut≤W := (le_self_add (a:=C.cut) (b:=1+pairWordWidth m.word+m.stems)).trans
    ((C.appendMixedArchive_cut m) ▸ lo)
  have C0 : C.site.v≤C.cut := by unfold cut; omega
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
    have wc := C0.trans hcut
    omega
  refine ⟨C',⟨h,W,hcut,hv,Ct⟩,same_site_tail (A:=D) (B:=C'.appendMixedArchive m) rfl ?_⟩
  change D.tail=C'.tail++mixedArchiveBlock d D.site.h D.site.v C'.cut m.word m.stems
  change D.tail=(C.tail++mixedArchiveBlock d C.site.h C.site.v C.cut m.word m.stems).map f at map
  rw [map,Ct,hh,hv,Ccut,List.map_append,C.mixedArchiveBlock_roll (C0.trans hcut)]
  rfl

end WidthAnchorRun
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.mixedArchive_shift_lift
