import LogicUnity.Lanes.AstraA7.OrbitThreePairRank

/-! Reusable reflected end programs. The final panel,
the older mark that consumes it, and the preceding
single-cap bridge do not depend on the absolute row
numbers of the original three-pair tape. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

noncomputable def markDeck (x : Mark) (h b : ℕ) (hh : x.aim < h) (hb : h < b) : Deck :=
  ⟨sample anchorMarked_per x,[],h,b,b+1,hh,hb,by omega⟩

theorem group_after_anchor {d : Deck} {r : R} (seed : AnchorRich (.up d) [r]) (n : ℕ) :
    Ready (.up d) ([r]++groupRows d.h d.b d.c n) := by
  intro D eq u
  let l : Level d.M.world := ⟨d.x,d.h,d.b,d.c,d.hh,d.hb,d.bc⟩
  have p := (panel_group (show Persistent d.M.world from d.M.per) l n).get seed.stem rfl
  exact ((p.get u eq).get d.hh d.hb).2

/-- Any closing program of the new face can be
consumed by the older mark. This does not fix the
number of reads taken inside that program. -/
theorem consume_mark_face {x : Mark} {h b : ℕ} (hh : x.aim < h) (hb : h < b) {T : Pat}
    (ready : Ready (.up (markDeck x h b hh hb)) ([faceRow x.site x.aim h b (b+1)]++T)) :
    Red anchorMarked x h b ([rowNode x.site h b]++([faceRow x.site x.aim h b (b+1)]++T)) := by
  exact reflect_red anchorMarked_per x
    (ready _ rfl (sampled_marked_node x h b))

theorem terminal_panel {x : Mark} {h b : ℕ} (hh : x.aim < h) (hb : h < b) (n : ℕ) :
    Red anchorMarked x h b
      ([rowNode x.site h b]++([faceRow x.site x.aim h b (b+1)]++groupRows h b (b+1) n)) := by
  have a : AnchorRich (.up (markDeck x h b hh hb)) [faceRow x.site x.aim h b (b+1)] :=
    anchor_rich_from_mark_face x hh hb (by omega)
  exact consume_mark_face hh hb (group_after_anchor a n)

/-- The native two-layer ending, expressed at a chosen
site, not a fixed numerical part of spine25. -/
def twoEnding (l : Site) (n : ℕ) : Pat :=
  let i := l.c+1
  let h := l.c+3
  let b := l.c+5
  duo l i ++ Stages.block [l.h,l.b,l.c] i h 1 0 ++
    ([rowNode l h b]++([faceRow l i h b (b+1)]++groupRows h b (b+1) n))

theorem two_ending_ready {l : Site} {r : R} (a : AnchorRich l [r]) (n : ℕ) :
    Ready l ([r]++twoEnding l n) := by
  let i := l.c+1
  let h := l.c+3
  let b := l.c+5
  let x : Mark := ⟨l,i,by dsimp [i];omega⟩
  have seed : levels 0 l [] [r] := ⟨rfl,a⟩
  have stage : levels 1 l [i] ([r]++duo l i) :=
    ⟨x.lt,by simp,_,_,rfl,rfl,seed,pair l 0 [] i⟩
  have cap := read_cap l 1 i h []
  have closed := terminal_panel (x:=x) (h:=h) (b:=b)
    (by change i < h;dsimp [i,h];omega) (by dsimp [h,b];omega) n
  have y := closed _ mark_rules ([r]++duo l i) (Stages.block [l.h,l.b,l.c] i h 1 0)
    (by change i < h;dsimp [i,h];omega)
    (by change l.c+([r]++duo l i).length=h; simp [duo,h])
    (by rw [Stages.size]) stage cap
  simpa only [twoEnding,List.append_assoc] using y

/-- The middle bridge saves a site after a caller-provided
allowed cap. Its returning suffix can be a complete
two-layer, three-layer, or other reflected program. -/
noncomputable def middleDeck (l : Site) : Deck :=
  markDeck ⟨l,l.c+1,by omega⟩ (l.c+2) (l.c+4)
    (by change l.c+1<l.c+2; omega) (by omega)

def middleFace (l : Site) : R :=
  faceRow l (l.c+1) (l.c+2) (l.c+4) (l.c+5)

def middleFeed (l : Site) (t : R) (T : Pat) : Pat :=
  [t]++Stages.block [l.h,l.b,l.c] (l.c+1) (l.c+2) 1 0 ++
    ([rowNode l (l.c+2) (l.c+4)]++([middleFace l]++T))

theorem middle_feed_ready {l : Site} {r t : R} {T : Pat}
    (a : AnchorRich l [r])
    (cap : Allows (levels 0) l [] (l.c+1) [t])
    (tail : Ready (.up (middleDeck l)) ([middleFace l]++T)) :
    Ready l ([r]++middleFeed l t T) := by
  let x : Mark := ⟨l,l.c+1,by omega⟩
  have lead : levels 1 l [l.c+1] [r,t] :=
    ⟨x.lt,by simp,_,_,rfl,rfl,⟨rfl,a⟩,cap⟩
  have c := read_cap l 1 (l.c+1) (l.c+2) []
  have red : Red anchorMarked x (l.c+2) (l.c+4)
      ([rowNode l (l.c+2) (l.c+4)]++([middleFace l]++T)) :=
    consume_mark_face (x:=x) (h:=l.c+2) (b:=l.c+4) (by change l.c+1 < l.c+2;omega) (by omega) tail
  have z := red _ mark_rules [r,t] (Stages.block [l.h,l.b,l.c] (l.c+1) (l.c+2) 1 0)
    (by change l.c+1 < l.c+2;omega) (by change l.c+[r,t].length=l.c+2; rfl) (by rw [Stages.size]) lead c
  simpa only [middleFeed,List.append_assoc,List.cons_append,List.nil_append] using z

theorem middle_feed_face_anchor (l : Site) :
    AnchorRich (.up (middleDeck l)) [middleFace l] :=
  anchor_rich_from_mark_face ⟨l,l.c+1,by omega⟩
    (i:=l.c+2) (j:=l.c+4) (k:=l.c+5) (by change l.c+1 < l.c+2;omega) (by omega) (by omega)

theorem middle_two_ending {l : Site} {r t : R}
    (a : AnchorRich l [r]) (cap : Allows (levels 0) l [] (l.c+1) [t]) (n : ℕ) :
    Ready l ([r]++middleFeed l t (twoEnding (.up (middleDeck l)) n)) :=
  middle_feed_ready a cap (two_ending_ready (middle_feed_face_anchor l) n)

#print axioms middle_feed_ready
#print axioms middle_two_ending
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
