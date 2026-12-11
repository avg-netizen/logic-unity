import LogicUnity.Lanes.AstraA6.OlderZeroStemFrames

/-! Positive returns of the combined zero-pair and stem tape. A
zero pair uses a second actual limit choice through its anchor
terminal; it is not simulated by a length-preserving M step. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification
namespace WidthAnchorRun
variable {d n : ℕ}

theorem zeroStem_push (C : WidthAnchorRun d n) (w : List ZeroStemEntry) (k m : ℕ) :
    let q := 2^(m+1)-1
    (E ((C.appendZeroStemWord w).anchorSite.olderStemCut (k+1)) (m+1)).bind (moves n)=
      some ((C.appendZeroStemWord (w++List.replicate q (.stems k))).anchorSite.olderStemCut k) := by
  dsimp only
  rw [C.appendZeroStemWord_append,(C.appendZeroStemWord w).appendZeroStemWord_replicate]
  exact (C.appendZeroStemWord w).stemArchive_push_normalizes k m

theorem zeroStem_popStem (C : WidthAnchorRun d n) (w : List ZeroStemEntry) (k m : ℕ) :
    ∃ B : WidthAnchorRun d n, C.StemBaseOrbit B ∧
      (E ((C.appendZeroStemWord (w++[.stems k])).anchorSite.olderStemCut 0) (m+1)).bind
        (moves (2^(m+1)+n))=some ((B.appendZeroStemWord w).anchorSite.olderStemCut k) := by
  let X := C.appendZeroStemWord (w++[.stems k])
  let l := (2:ℕ)^(m+1)
  obtain ⟨B,orbit,roll⟩ := C.after_appendZeroStemWord (w++[.stems k]) l
  let V := B.appendZeroStemWord w
  have r : X.after l=V.appendStemArchive [k+1] := by
    rw [show X.after l=B.appendZeroStemWord (w++[.stems k]) from roll,B.appendZeroStemWord_snoc]
    rfl
  have site : V.site=(X.after l).site := by rw [r]; rfl
  have tail : (X.after l).tail=V.archivedCoreTail [] k := by
    rw [r,V.appendStemArchive_singleton_core]
  have N := (X.after l).archived_core_normalizes V site [] k tail
  rw [EscapeSite.walkPairWord_nil] at N
  refine ⟨B,orbit,?_⟩
  change (E (X.anchorSite.olderStemCut 0) (m+1)).bind (moves (l+n))=_
  rw [X.copy_factor X.anchorSite rfl rfl,Option.bind_some]
  exact moves_append_checked (X.moves_after l) N

theorem zeroStem_popZero (C : WidthAnchorRun d n) (w : List ZeroStemEntry) (m : ℕ) :
    ∃ B : WidthAnchorRun d n, C.StemBaseOrbit B ∧
      ((E ((C.appendZeroStemWord (w++[.zeroPair])).anchorSite.olderStemCut 0) (m+1)).bind
        (moves (2^(m+1)+(n+1)))=some (B.appendZeroStemWord w).anchorSite.anchorTerminal) ∧
      ∀ j, (E (B.appendZeroStemWord w).anchorSite.anchorTerminal (j+1)).bind (moves n)=
        some ((B.appendZeroStemWord w).anchorSite.olderStemCut (2^(j+1)-1)) := by
  let X := C.appendZeroStemWord (w++[.zeroPair])
  let l := (2:ℕ)^(m+1)
  obtain ⟨B,orbit,roll⟩ := C.after_appendZeroStemWord (w++[.zeroPair]) l
  let V := B.appendZeroStemWord w
  have r : X.after l=V.appendZeroArchive := by
    rw [show X.after l=B.appendZeroStemWord (w++[.zeroPair]) from roll,B.appendZeroStemWord_snoc]
    rfl
  have site : V.site=(X.after l).site := by rw [r]; rfl
  have tail : (X.after l).tail=V.zeroArchiveTail := by rw [r]; rfl
  refine ⟨B,orbit,?_,?_⟩
  · change (E (X.anchorSite.olderStemCut 0) (m+1)).bind (moves (l+(n+1)))=_
    rw [X.copy_factor X.anchorSite rfl rfl,Option.bind_some]
    exact moves_append_checked (X.moves_after l) ((X.after l).zeroArchive_normalizes V site tail)
  · intro j
    rw [V.anchorSite.E_anchorTerminal,Option.bind_some,←V.anchorSite.linkReturn_eq_stemCut]
    exact V.anchorSite.moves_linkReturn (j+1)

end WidthAnchorRun
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.zeroStem_popZero
