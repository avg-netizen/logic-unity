import LogicUnity.Lanes.AstraA6.OlderMixedArchiveCopies

/-! Four actual instruction forms of the general mixed archive:
copy a stem or a mixed word; pop a stem or a mixed word. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
namespace WidthAnchorRun
variable {d n : ℕ}

theorem olderStems_zero_outer_normalizes (s : EscapeSite d n) (w : List ℕ) (r : ℕ) :
    moves (olderWordFuel n r) ((s.walkPairWord (w++[r])).olderStems 0)=
      some ((s.walkPairWord w).outerPost r) := by
  simp only [EscapeSite.olderStems,fixedStemRows,List.append_nil]
  rw [s.walkPairWord_append,EscapeSite.walkPairWord_cons,EscapeSite.walkPairWord_nil]
  let u := s.walkPairWord w
  cases r with
  | zero=>
    have eq : u.pairLinkAdvance 0 0=u := by
      rw [←u.walkPairWord_replicate 0 0]
      rfl
    rw [u.pairLinkAdvance_snoc_zero,eq]
    simpa only [olderWordFuel,EscapeSite.outerPost,Nat.zero_add,EscapeSite.afterAnchor] using
      u.moves_anchor_normalized 0
  | succ r=>
    change moves n (u.pairLinkAdvance (r+1) 1).pre=some (u.pairLinkCut r)
    rw [u.single_pairLinkAdvance_pre]
    exact u.mixed_pair_stem_moves r

theorem mixedTape_pushStem (C : WidthAnchorRun d n) (w : List ArchiveMark)
    (u : List ℕ) (k m : ℕ) :
    let r := (2:ℕ)^(m+1)-1
    (E (((C.appendMixedTape w).anchorSite.walkPairWord u).olderStemCut (k+1)) (m+1)).bind
      (moves n)=some (((C.appendMixedTape (w++List.replicate r ⟨u,k+1⟩)).anchorSite.walkPairWord u).olderStemCut k) := by
  dsimp only
  rw [(C.appendMixedTape w).mixedTape_exact_copy u (k+1) m,Option.bind_some,C.appendMixedTape_append]
  exact EscapeSite.older_stems_moves _ _

theorem mixedTape_pushOuter (C : WidthAnchorRun d n) (w : List ArchiveMark)
    (u : List ℕ) (r m : ℕ) :
    let q := (2:ℕ)^(m+1)-1
    (E (((C.appendMixedTape w).anchorSite.walkPairWord (u++[r])).olderStemCut 0) (m+1)).bind
      (moves (olderWordFuel n r))=
        some (((C.appendMixedTape (w++List.replicate q ⟨u++[r],0⟩)).anchorSite.walkPairWord u).outerPost r) := by
  dsimp only
  rw [(C.appendMixedTape w).mixedTape_exact_copy (u++[r]) 0 m,Option.bind_some,C.appendMixedTape_append]
  exact olderStems_zero_outer_normalizes _ u r

theorem appendMixedTape_site (C : WidthAnchorRun d n) (w : List ArchiveMark) :
    (C.appendMixedTape w).site = C.site := by
  induction w generalizing C with
  | nil => rfl
  | cons a w ih => exact ih (C.appendMixedArchive a)

theorem mixedTape_popStem_origin (C : WidthAnchorRun d n) (w : List ArchiveMark)
    (u : List ℕ) (k m : ℕ) :
    ∃ B : WidthAnchorRun d n, C.StemBaseOrbit B ∧
      ((C.appendMixedTape (w++[⟨u,k+1⟩])).after (2^(m+1))).site = B.site ∧
      (E ((C.appendMixedTape (w++[⟨u,k+1⟩])).anchorSite.olderStemCut 0) (m+1)).bind
        (moves (2^(m+1)+n))=some (((B.appendMixedTape w).anchorSite.walkPairWord u).olderStemCut k) := by
  let X := C.appendMixedTape (w++[⟨u,k+1⟩])
  let l := (2:ℕ)^(m+1)
  obtain ⟨B,orbit,roll⟩ := C.after_appendMixedTape (w++[⟨u,k+1⟩]) l
  let V := B.appendMixedTape w
  have r : X.after l=V.appendMixedArchive ⟨u,k+1⟩ := by
    rw [show X.after l=B.appendMixedTape (w++[⟨u,k+1⟩]) from roll,B.appendMixedTape_snoc]
  have N : moves n ((X.after l).input 0)=some ((V.anchorSite.walkPairWord u).olderStemCut k) := by
    rw [r,V.appendMixedArchive_input_zero]
    exact EscapeSite.older_stems_moves _ _
  refine ⟨B,orbit,?_,?_⟩
  · rw [roll,appendMixedTape_site]
  change (E (X.anchorSite.olderStemCut 0) (m+1)).bind (moves (l+n))=_
  rw [X.copy_factor X.anchorSite rfl rfl,Option.bind_some]
  exact moves_append_checked (X.moves_after l) N

theorem mixedTape_popStem (C : WidthAnchorRun d n) (w : List ArchiveMark)
    (u : List ℕ) (k m : ℕ) :
    ∃ B : WidthAnchorRun d n, C.StemBaseOrbit B ∧
      (E ((C.appendMixedTape (w++[⟨u,k+1⟩])).anchorSite.olderStemCut 0) (m+1)).bind
        (moves (2^(m+1)+n))=some (((B.appendMixedTape w).anchorSite.walkPairWord u).olderStemCut k) := by
  obtain ⟨B,h,_,mv⟩ := C.mixedTape_popStem_origin w u k m
  exact ⟨B,h,mv⟩

theorem mixedTape_popOuter_origin (C : WidthAnchorRun d n) (w : List ArchiveMark)
    (u : List ℕ) (r m : ℕ) :
    ∃ B : WidthAnchorRun d n, C.StemBaseOrbit B ∧
      ((C.appendMixedTape (w++[⟨u++[r],0⟩])).after (2^(m+1))).site = B.site ∧
      (E ((C.appendMixedTape (w++[⟨u++[r],0⟩])).anchorSite.olderStemCut 0) (m+1)).bind
        (moves (2^(m+1)+olderWordFuel n r))=
          some (((B.appendMixedTape w).anchorSite.walkPairWord u).outerPost r) := by
  let X := C.appendMixedTape (w++[⟨u++[r],0⟩])
  let l := (2:ℕ)^(m+1)
  obtain ⟨B,orbit,roll⟩ := C.after_appendMixedTape (w++[⟨u++[r],0⟩]) l
  let V := B.appendMixedTape w
  have r0 : X.after l=V.appendMixedArchive ⟨u++[r],0⟩ := by
    rw [show X.after l=B.appendMixedTape (w++[⟨u++[r],0⟩]) from roll,B.appendMixedTape_snoc]
  have N : moves (olderWordFuel n r) ((X.after l).input 0)=some ((V.anchorSite.walkPairWord u).outerPost r) := by
    rw [r0,V.appendMixedArchive_input_zero]
    exact olderStems_zero_outer_normalizes V.anchorSite u r
  refine ⟨B,orbit,?_,?_⟩
  · rw [roll,appendMixedTape_site]
  change (E (X.anchorSite.olderStemCut 0) (m+1)).bind (moves (l+olderWordFuel n r))=_
  rw [X.copy_factor X.anchorSite rfl rfl,Option.bind_some]
  exact moves_append_checked (X.moves_after l) N

theorem mixedTape_popOuter (C : WidthAnchorRun d n) (w : List ArchiveMark)
    (u : List ℕ) (r m : ℕ) :
    ∃ B : WidthAnchorRun d n, C.StemBaseOrbit B ∧
      (E ((C.appendMixedTape (w++[⟨u++[r],0⟩])).anchorSite.olderStemCut 0) (m+1)).bind
        (moves (2^(m+1)+olderWordFuel n r))=
          some (((B.appendMixedTape w).anchorSite.walkPairWord u).outerPost r) := by
  obtain ⟨B,h,_,mv⟩ := C.mixedTape_popOuter_origin w u r m
  exact ⟨B,h,mv⟩

end WidthAnchorRun
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.mixedTape_pushOuter
#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.mixedTape_popOuter
