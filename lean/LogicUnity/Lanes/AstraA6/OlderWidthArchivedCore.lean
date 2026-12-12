import LogicUnity.Lanes.AstraA6.OlderWidthAnchorTerminal

/-! A linked tail can retain more than its last link: it may expose
an earlier width anchor followed by a whole mixed word and a positive
final stem run. The resulting limit is then one of the exact older
mixed/stem charts, not an opaque pattern. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

namespace WidthAnchorRun
variable {d n : ℕ}

def archivedCoreTail (D : WidthAnchorRun d n) (w : List ℕ) (k : ℕ) : Pat :=
  D.tail++[escapeAnchor D.site.h D.site.v D.cut]++
    mixedPairRows d D.cut (D.cut+1) w++
    fixedStemRows [d,d+1,d+2,D.cut] 3 (D.cut+1+pairWordWidth w) (k+1)

def HasArchivedCore (C : WidthAnchorRun d n) : Prop :=
  ∃ (D : WidthAnchorRun d n) (w : List ℕ) (k : ℕ), D.site=C.site ∧
    C.tail=D.archivedCoreTail w k

theorem archived_core_stems (C D : WidthAnchorRun d n) (site : D.site=C.site)
    (w : List ℕ) (k : ℕ) (tail : C.tail=D.archivedCoreTail w k) :
    C.input 0=(D.anchorSite.walkPairWord w).olderStems (k+1) := by
  rw [EscapeSite.olderStems,EscapeSite.walkPairWord_rows,EscapeSite.walkPairWord_owner,
    EscapeSite.walkPairWord_span]
  change C.site.pre++(C.site.widthAnchorBody C.tail++C.anchors 0)=_
  have pre : D.anchorSite.pre=D.site.pre++D.site.widthAnchorBody D.tail++
      [escapeAnchor D.site.h D.site.v D.cut] := by
    change D.input (0+1)=_
    rw [D.input_succ]
    simp only [input,body,anchors,templateBlocks,List.append_nil,Nat.add_zero]
  change D.input 1=D.site.pre++D.site.widthAnchorBody D.tail++
    [escapeAnchor D.site.h D.site.v D.cut] at pre
  simp only [anchors,templateBlocks,List.append_nil,tail,archivedCoreTail,
    anchorSite,pre,EscapeSite.widthAnchorBody,List.append_assoc]
  rw [site]

theorem archived_core_normalizes (C D : WidthAnchorRun d n) (site : D.site=C.site)
    (w : List ℕ) (k : ℕ) (tail : C.tail=D.archivedCoreTail w k) :
    moves n (C.input 0)=some ((D.anchorSite.walkPairWord w).olderStemCut k) := by
  have eq := C.archived_core_stems D site w k tail
  rw [eq]
  exact (D.anchorSite.walkPairWord w).older_stems_moves k

theorem archived_core_width (C D : WidthAnchorRun d n) (site : D.site=C.site)
    (w : List ℕ) (k : ℕ) (tail : C.tail=D.archivedCoreTail w k) :
    (C.input 0).length-D.cut=pairWordWidth w+k+1 := by
  have F := congrArg List.length (C.archived_core_stems D site w k tail)
  have A := C.input_length 0
  have B := (D.anchorSite.walkPairWord w).olderStems_len (k+1)
  have V := D.anchorSite.walkPairWord_span w
  change (D.anchorSite.walkPairWord w).v=D.cut+1+pairWordWidth w at V
  omega

theorem archived_owner_earlier (C D : WidthAnchorRun d n) (site : D.site=C.site)
    (w : List ℕ) (k : ℕ) (tail : C.tail=D.archivedCoreTail w k) :
    D.cut<C.cut := by
  have H := C.archived_core_width D site w k tail
  have L := C.input_length 0
  omega

private theorem anchor_payload_roll {s : EscapeSite d n} {a W : ℕ}
    (asite : EscapeSite d n) (ah : asite.h=a) (av : asite.v=a+1)
    (wa : s.v≤W) (sa : s.v≤a) (w : List ℕ) (k : ℕ) :
    let off := W-s.v
    let F := escapeRollRow s.h s.v s.v W
    (mixedPairRows d a (a+1) w++
      fixedStemRows [d,d+1,d+2,a] 3 (a+1+pairWordWidth w) (k+1)).map F=
    mixedPairRows d (a+off) (a+off+1) w++
      fixedStemRows [d,d+1,d+2,a+off] 3 (a+off+1+pairWordWidth w) (k+1) := by
  dsimp only
  let off := W-s.v
  let U := mixedPairRows d a (a+1) w++
    fixedStemRows [d,d+1,d+2,a] 3 (a+1+pairWordWidth w) (k+1)
  have allowed : TerminalTail d a U :=
    (TerminalTail.mixedPair d a (a+1) (by omega) w).append
      (TerminalTail.stems d a a (a+1+pairWordWidth w) (k+1) le_rfl (by omega))
  have same (x : ℕ) (q : x≤d+2 ∨ a≤x) :
      escapeRollAddress s.h s.v s.v W x=sh a off x := by
    have dh := s.dh
    have hv := s.hv
    rcases q with lo|hi
    · simp [escapeRollAddress,sh,show x<s.h by omega,show x<a by omega]
    · simp [escapeRollAddress,sh,show ¬x<s.h by omega,show x≠s.h by omega,show ¬x<a by omega,off]
      omega
  have mapped : U.map (escapeRollRow s.h s.v s.v W)=U.map (mapRow (sh a off)) := by
    apply List.map_congr_left
    intro z hz
    change (z.1.map (escapeRollAddress s.h s.v s.v W),z.2)=(z.1.map (sh a off),z.2)
    congr 1
    exact List.map_congr_left (fun x hx=>same x ((allowed z hz).2 x hx))
  change U.map (escapeRollRow s.h s.v s.v W)=_
  rw [mapped]
  change (mixedPairRows d a (a+1) w++fixedStemRows [d,d+1,d+2,a] 3
    (a+1+pairWordWidth w) (k+1)).map (mapRow (sh a off))=_
  have dh := asite.dh
  rw [ah] at dh
  rw [List.map_append,←av,←ah,mixedPairRows_shift_at_owner,ah,av,
    shifted_older_stems dh (by omega : a<a+1+pairWordWidth w)]
  simp only [show a+1+off=a+off+1 by omega,show a+1+pairWordWidth w+off=a+off+1+pairWordWidth w by omega,off]

theorem advance_archived_core (C : WidthAnchorRun d n) (i : ℕ) (A : C.HasArchivedCore) :
    (C.advance i).HasArchivedCore := by
  obtain ⟨D,w,k,site,tail⟩ := A
  let W := C.cut+i
  let f := escapeRollRow C.site.h C.site.v C.site.v W
  let j := W-D.cut
  have V : C.site.v≤D.cut := by dsimp [cut]; rw [site]; omega
  have len : D.tail.length≤C.tail.length := by
    rw [tail,archivedCoreTail]
    simp only [List.length_append,List.length_singleton]
    omega
  have cut : D.cut≤W := by dsimp [W,WidthAnchorRun.cut]; rw [site]; omega
  have wv : C.site.v≤W := by dsimp [W,WidthAnchorRun.cut]; omega
  have jw : D.cut+j=W := by dsimp [j]; omega
  let R := D.advance j
  have rh : R.site.h=C.site.v := by change D.site.v=_; rw [site]
  have rv : R.site.v=W := jw
  have rt : R.tail=D.tail.map f := by
    change D.tail.map (escapeRollRow D.site.h D.site.v D.site.v (D.cut+j))=_
    rw [site,jw]
  let D' : WidthAnchorRun d n := ⟨(C.advance i).site,D.tail.map f,
    by rw [←rt]; change WidthAnchorEven C.site.v W R.tail; rw [←rh,←rv]; exact R.even,
    by rw [←rt]; change EscapeAdmissible C.site.v W (W+R.tail.length+3)
          ([escapeLink d C.site.v W]++templateBlock C.site.v W (W+1) [none]++R.tail);
       rw [←rh,←rv]; exact R.legal⟩
  have da : D'.cut=D.cut+(W-C.site.v) := by
    change W+(D.tail.map f).length+3=_
    rw [List.length_map]
    have D0 : D.cut=D.site.v+D.tail.length+3 := rfl
    rw [site] at D0
    omega
  have da0 : D'.site.h=C.site.v := rfl
  have da1 : D'.site.v=W := rfl
  have fa : f (escapeAnchor D.site.h D.site.v D.cut)=
      escapeAnchor D'.site.h D'.site.v D'.cut := by
    rw [site,da0,da1,da]
    have hi := C.site.hv
    have E (x : ℕ) (xv : C.site.v≤x) :
        escapeRollAddress C.site.h C.site.v C.site.v W x=x+(W-C.site.v) := by
      simp [escapeRollAddress,show ¬x<C.site.h by omega,show x≠C.site.h by omega]
      omega
    have eh : escapeRollAddress C.site.h C.site.v C.site.v W C.site.h=C.site.v := by
      simp [escapeRollAddress]
    have ev : escapeRollAddress C.site.h C.site.v C.site.v W C.site.v=W := by
      rw [E _ le_rfl]
      omega
    simp only [f,escapeRollRow,escapeAnchor,List.map_cons,List.map_nil,eh,ev,E D.cut V,
      E (D.cut+1) (by omega),show D.cut+1+(W-C.site.v)=D.cut+(W-C.site.v)+1 by omega]
  have fm := anchor_payload_roll D.anchorSite (a:=D.cut) (W:=W) (s:=C.site)
    rfl rfl wv V w k
  refine ⟨D',w,k,rfl,?_⟩
  change C.tail.map f=D'.archivedCoreTail w k
  rw [tail]
  simp only [archivedCoreTail,List.append_assoc,List.map_append,List.map_singleton,fa]
  change (mixedPairRows d D.cut (D.cut+1) w++
      fixedStemRows [d,d+1,d+2,D.cut] 3 (D.cut+1+pairWordWidth w) (k+1)).map f=_ at fm
  rw [List.map_append] at fm
  rw [fm,←da]

theorem after_archived_core (C : WidthAnchorRun d n) (j : ℕ) (A : C.HasArchivedCore) :
    (C.after j).HasArchivedCore := by
  induction j generalizing C with
  | zero=>exact A
  | succ j ih=>exact ih (C.advance j) (C.advance_archived_core j A)

end WidthAnchorRun
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.archived_core_normalizes

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.after_archived_core
