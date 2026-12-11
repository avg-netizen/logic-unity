import LogicUnity.Lanes.AstraA6.OlderActualStemResidual

/-! The last zero pair archived immediately before the final
pure-stem phase is a complete earlier anchor input. In particular
unstacking the stem word does not leave a wholly opaque chart. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem pairLinkRows_zero_explicit (d h v : ℕ) :
    pairLinkRows d h v 0=[escapeLink d h v,escapeAnchor h v (v+1)] := by
  simp [pairLinkRows,fixedStemRows]

def zeroArchiveBlock (d h v a : ℕ) : Pat :=
  [escapeAnchor h v a]++pairLinkRows d a (a+1) 0

@[simp] theorem zeroArchiveBlock_length (d h v a : ℕ) :
    (zeroArchiveBlock d h v a).length=3 := by
  simp [zeroArchiveBlock,pairLinkRows_zero_explicit]

theorem zeroArchiveBlock_roll {d h v W a : ℕ} (dh : d+2<h)
    (hv : h<v) (av : v≤a) (Wv : v≤W) :
    (zeroArchiveBlock d h v a).map (escapeRollRow h v v W)=
      zeroArchiveBlock d v W (a+(W-v)) := by
  let f := escapeRollAddress h v v W
  let t := W-v
  have E (i : ℕ) (iv : v ≤ i) : f i=i+t := by
    simp [f,t,escapeRollAddress,show ¬i<h by omega,show i≠h by omega]
    omega
  have eh : f h=v := by simp [f,escapeRollAddress]
  have ev : f v=W := by rw [E v le_rfl]; dsimp [t]; omega
  have lo (i : ℕ) (id : i≤d+2) : f i=i := by
    simp [f,escapeRollAddress,show i<h by omega]
  simp only [zeroArchiveBlock,pairLinkRows_zero_explicit,escapeAnchor,escapeLink,
    List.singleton_append,List.map_cons,List.map_nil,escapeRollRow]
  change [([f h,f v,f a,f (a+1)],1),([f d,f (d+1),f (d+2),f a,f (a+1),f (a+1+1)],3),
    ([f a,f (a+1),f (a+1+1),f (a+1+1+1)],1)]=_
  rw [eh,ev,lo d (by omega),lo (d+1) (by omega),lo (d+2) (by omega),E a av,
    E (a+1) (by omega),E (a+1+1) (by omega),E (a+1+1+1) (by omega)]
  simp only [t,show a+1+(W-v)=a+(W-v)+1 by omega,
    show a+1+1+(W-v)=a+(W-v)+1+1 by omega,
    show a+1+1+1+(W-v)=a+(W-v)+1+1+1 by omega]

namespace WidthAnchorRun
variable {d n : ℕ}

def zeroArchiveTail (D : WidthAnchorRun d n) : Pat :=
  D.tail++zeroArchiveBlock d D.site.h D.site.v D.cut

def HasZeroArchive (C : WidthAnchorRun d n) : Prop :=
  ∃ D : WidthAnchorRun d n, D.site=C.site ∧ C.tail=D.zeroArchiveTail

theorem zeroArchive_input (C D : WidthAnchorRun d n)
    (site : D.site=C.site) (tail : C.tail=D.zeroArchiveTail) :
    C.input 0=D.anchorSite.anchorInput 0 := by
  have H : (D.anchorSite.walkPairWord [0]).pre=D.anchorSite.anchorInput 0 := by
    rw [EscapeSite.walkPairWord_cons,EscapeSite.walkPairWord_nil,EscapeSite.pairLinkAdvance_snoc_zero]
    have eq : D.anchorSite.pairLinkAdvance 0 0=D.anchorSite := by
      rw [←D.anchorSite.walkPairWord_replicate 0 0]
      rfl
    rw [eq]
  rw [←H,D.anchorSite.walkPairWord_rows]
  change C.input 0=D.input (0+1)++mixedPairRows d D.cut (D.cut+1) [0]
  rw [D.input_succ]
  simp only [input,body,anchors,templateBlocks,EscapeSite.widthAnchorBody,List.append_nil,
    Nat.add_zero,mixedPairRows,zeroArchiveTail,zeroArchiveBlock,List.append_assoc,tail,site]

theorem zeroArchive_normalizes (C D : WidthAnchorRun d n)
    (site : D.site=C.site) (tail : C.tail=D.zeroArchiveTail) :
    moves (n+1) (C.input 0)=some D.anchorSite.anchorTerminal := by
  rw [C.zeroArchive_input D site tail]
  simpa only [Nat.zero_add,EscapeSite.afterAnchor] using D.anchorSite.moves_anchor_normalized 0

theorem shift_zeroArchive {C C' D : WidthAnchorRun d n} (move : C.StemBaseShift C')
    (site : D.site=C.site) (tail : C.tail=D.zeroArchiveTail) :
    ∃ D' : WidthAnchorRun d n, D.StemBaseShift D' ∧
      D'.site=C'.site ∧ C'.tail=D'.zeroArchiveTail := by
  obtain ⟨hh,W,lo,hv,map⟩ := move
  have sz : C.tail.length=D.tail.length+3 := by simp [tail,zeroArchiveTail]
  have cut : D.cut+3=C.cut := by
    change D.site.v+D.tail.length+3+3=C.site.v+C.tail.length+3
    rw [site,sz]
    omega
  let j := W-D.cut
  have wj : D.cut+j=W := by dsimp [j]; omega
  let R := D.advance j
  have hh' : C'.site.h=R.site.h := hh.trans (congrArg EscapeSite.v site).symm
  have hv' : C'.site.v=R.site.v := hv.trans wj.symm
  let D' := R.rebaseSameWindow C'.site hh' hv'
  let f := escapeRollRow C.site.h C.site.v C.site.v W
  have rr : D'.tail=D.tail.map f := by
    change D.tail.map (escapeRollRow D.site.h D.site.v D.site.v (D.cut+j))=_
    rw [site,wj]
  have dc : D'.cut=D.cut+(W-C.site.v) := by
    change C'.site.v+D'.tail.length+3=_
    rw [hv,rr,List.length_map]
    have H : D.cut=C.site.v+D.tail.length+3 := by change D.site.v+D.tail.length+3=_; rw [site]
    omega
  have sc : C.site.v≤D.cut := by
    change C.site.v≤D.site.v+D.tail.length+3
    rw [site]
    omega
  have mapped := zeroArchiveBlock_roll C.site.dh C.site.hv sc (show C.site.v≤W by omega)
  refine ⟨D',⟨hh',W,by omega,hv,?_⟩,rfl,?_⟩
  · rw [site]
    exact rr
  · rw [map,tail,zeroArchiveTail,List.map_append]
    change D.tail.map f++(zeroArchiveBlock d D.site.h D.site.v D.cut).map f=
      D'.tail++zeroArchiveBlock d C'.site.h C'.site.v D'.cut
    rw [rr,hh,hv,dc]
    rw [site]
    exact congrArg (D.tail.map f ++ ·) mapped

theorem orbit_zeroArchive {C C' D : WidthAnchorRun d n} (move : C.StemBaseOrbit C')
    (site : D.site=C.site) (tail : C.tail=D.zeroArchiveTail) :
    ∃ D' : WidthAnchorRun d n, D.StemBaseOrbit D' ∧
      D'.site=C'.site ∧ C'.tail=D'.zeroArchiveTail := by
  induction move with
  | refl=>exact ⟨D,.refl,site,tail⟩
  | tail _ step ih=>
    obtain ⟨R,reach,site,tail⟩ := ih
    obtain ⟨S,shift,same,endTail⟩ := shift_zeroArchive step site tail
    exact ⟨S,reach.tail shift,same,endTail⟩

theorem after_stemBaseOrbit (C : WidthAnchorRun d n) (j : ℕ) : C.StemBaseOrbit (C.after j) := by
  induction j generalizing C with
  | zero=>exact .refl
  | succ k ih=>
    exact (Relation.ReflTransGen.single ⟨rfl,C.cut+k,le_self_add,rfl,rfl⟩).trans (ih (C.advance k))

theorem zeroArchive_child (C D : WidthAnchorRun d n) (site : D.site=C.site)
    (tail : C.tail=D.zeroArchiveTail) (m : ℕ) :
    ∃ D' : WidthAnchorRun d n, D.StemBaseOrbit D' ∧
      (E (C.anchorSite.olderStemCut 0) (m+1)).bind (moves (2^(m+1)+(n+1)))=
        some D'.anchorSite.anchorTerminal := by
  let k := (2:ℕ)^(m+1)
  obtain ⟨D',orbit,same,tail'⟩ := orbit_zeroArchive (C.after_stemBaseOrbit k) site tail
  refine ⟨D',orbit,?_⟩
  rw [C.copy_factor C.anchorSite rfl rfl,Option.bind_some]
  exact moves_append_checked (C.moves_after k) ((C.after k).zeroArchive_normalizes D' same tail')

end WidthAnchorRun
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.zeroArchive_child
