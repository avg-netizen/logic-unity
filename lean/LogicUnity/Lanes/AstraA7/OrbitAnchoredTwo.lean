import LogicUnity.Lanes.AstraA7.OrbitAnchoredLayer

/-! The W9 return reads a root/pair capsule, then
starts a site whose first row is the preceding
W8. Use the new reflected seed and the one-pair
action, rather than requiring that W8 to be a
literal W4. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy
open LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7)
variable {i j k : ℕ} {l : Site} {S V P : Pat}

def duoAt (h b c p : ℕ) : Pat := [w5 h b c p,Stages.pair c p (p+1)]

theorem duo_eq (l : Site) (i : ℕ) : duo l i=duoAt l.h l.b l.c i := rfl

def twoRibbon (x : Mark) (j k : ℕ) : Pat :=
  [faceRow x.site x.aim j k (k+1)]++duoAt j k (k+1) (k+2)

/-- The actual W8 header of the second site is
reflected through every later saved context. Its
following root/pair packet is interpreted by the
one-pair global action over that new anchor. -/
theorem two_ribbon_stem (x : Mark) (j k : ℕ) :
    Stem anchorMarked x j k (k+1) (twoRibbon x j k) := by
  refine ⟨by simp [twoRibbon,duoAt],fun y f a D cut z=>?_⟩
  change Mark at y
  have across : Across x.site y.site f := a.rel.1
  have aim : f x.aim=y.aim := a.rel.2
  let e : Deck := ⟨sample anchorMarked_per y,[],f j,f k,f (k+1),a.pos,a.lt,a.bc⟩
  let l := Site.up e
  have face := anchor_rich_from_mark_face y (i:=f j) (j:=f k) (k:=f (k+1)) a.pos a.lt a.bc
  have seed : levels 0 l [] [faceRow y.site y.aim (f j) (f k) (f (k+1))] := ⟨rfl,face⟩
  have rich := ((pair l 0 [] (f (k+1)+1)).more rfl seed).rich
  have shape : tr f (twoRibbon x j k)=
      [faceRow y.site y.aim (f j) (f k) (f (k+1))]++duo l (f (k+1)+1) := by
    have two : f (k+2)=f (k+1)+1 := by
      have e := a.add 1
      simpa only [Nat.add_assoc] using e
    have three : f (k+2+1)=f (k+1)+2 := by
      have e := a.add 2
      simpa only [Nat.add_assoc] using e
    have four : f (k+2+1+1)=f (k+1)+3 := by
      have e := a.add 3
      simpa only [Nat.add_assoc] using e
    rw [twoRibbon,tr_add,duo_eq]
    have lh : l.h=f j := rfl
    have lb : l.b=f k := rfl
    have lc : l.c=f (k+1) := rfl
    simp [tr,faceRow,duoAt,mapRow,w5,Stages.pair,across.h,across.b,across.c,aim,lh,lb,lc,two,three,four,Nat.add_assoc]
  rw [shape]
  constructor
  · intro r mr
    exact (List.mem_append.mp mr).elim ((z.get a.pos a.lt).1 r) (rich.get.safe r)
  apply reflect_red anchorMarked_per y
  exact rich.get.ready D cut ((visit_view anchorMarked_per y []).block z)

theorem two_ribbon_block (x : Mark) (j k : ℕ) :
    Block anchorMarked x j k ([rowNode x.site j k]++twoRibbon x j k) :=
  (two_ribbon_stem x j k).get ((anchor_mark_view x).block (site_node x.site j k)) rfl

#print axioms two_ribbon_stem
#print axioms two_ribbon_block
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
