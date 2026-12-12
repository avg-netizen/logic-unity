import LogicUnity.CrossRepo.WideRibbonPrefix
import LogicUnity.CrossRepo.WidePackedLocal

/-! A read ending in an archived X collar reactivates the
packed frame and then executes the last X as a literal M.
The collar's reader is strictly older than the copied head. -/
namespace LogicUnity.CrossRepo.WideRereadCollar

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareExit WideBareRibbon WideWarmReread WideRibbonPrefix
open LogicUnity.CrossRepo.WideArchiveMap WideWarmRibbon WideWarmExit WideMixedLimit WideHeadHistory
open LogicUnity.CrossRepo.WideXDrain WideCompletionWord WidePackedWord WidePackedLocal
open LogicUnity.CrossRepo.WideBareBandBuild WideNormalizationTrace

theorem map_older_X {P : Pat} (H : HeadExit P) {s t q a n : ℕ}
    (st : s<t) (old : t+1<H.u) (lo : H.v+2≤q) (qa : q≤a) :
    (xRows s t q a n).map (mapRow (ribbonMap H.u H.v H.parent H.anchor H.site))=
      xRows s t (translatedOwner H q) (translatedOwner H q+(a-q)) n := by
  let f := ribbonMap H.u H.v H.parent H.anchor H.site
  let p := translatedOwner H q
  have F : HeadMap f H.u H.v q H.anchor H.site p :=
    ribbon_map H.order H.parentAbove H.beforeAnchor H.beforeSite lo
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xRows,xRows,List.map_append,ih,List.map_singleton]
    congr 2
    have hi (x : ℕ) (ge : q≤x) : f x=p+(x-q) := by simpa using F.affine x ge 0
    have fq : f q=p := by simpa using F.band 0
    simp only [firstRow,X_head,mapRow,List.map_cons,List.map_nil,Prod.mk.injEq,and_true]
    change [f s,f t,f (t+1),f q,f (a+n),f (a+n+1)]=
      [s,t,t+1,p,p+(a-q)+n,p+(a-q)+n+1]
    rw [F.fixed _ (by omega : s<H.u),F.fixed _ (by omega : t<H.u),F.fixed _ old,fq,
      hi (a+n) (by omega),hi (a+n+1) (by omega)]
    rw [show p+(a+n-q)=p+(a-q)+n by omega,
      show p+(a+n+1-q)=p+(a-q)+n+1 by omega]

structure Collar {P : Pat} (H : HeadExit P) (k d n : ℕ) where
  s : ℕ
  t : ℕ
  prior : t+1<H.u
  frame : XFrame s t (n+1)
  packing : Packed frame.older frame.window H.u H.v frame.owner k d
  band : Band frame.older H.u H.v frame.owner
  split : H.earlier=frame.older++frame.band

structure Woken {P : Pat} {H : HeadExit P} {k d n : ℕ} (A : Collar H k d n) where
  frame : XFrame A.s A.t n
  packing : Packed frame.older frame.window H.anchor H.site frame.owner k (d+1)
  band : Band frame.older H.anchor H.site frame.owner
  first : packing.word=A.packing.word
  priorDepth : frame.headDepth=A.frame.headDepth
  shorter : band.rows.length<H.band.rows.length
  shape : H.read=frame.prefixRows++xRows A.s A.t frame.owner frame.start (n+1)

def wake {P : Pat} {H : HeadExit P} {k d n : ℕ} (A : Collar H k d n) : Woken A := by
  let F := A.frame
  let f := ribbonMap H.u H.v H.parent H.anchor H.site
  let R := copyBand H A.band
  let q := translatedOwner H F.owner
  have old : H.v+2<F.owner := A.packing.before
  have pre0 : F.older<+:H.earlier := ⟨F.band,A.split.symm⟩
  have pre := pre0.trans H.retained
  have sub := compare_bands H.band A.band A.split
  have less : F.owner<H.parent := by
    have left : H.v+2+A.band.rows.length=F.owner := A.band.endAt
    have right := H.band.endAt
    rw [sub,List.length_append] at right
    have pos : 0<A.frame.band.length := A.frame.bandPositive
    omega
  have top : F.owner<H.anchor := less.trans H.beforeAnchor
  let K := copyPacked H A.band pre A.packing
  let G : XFrame A.s A.t n := {
    older := R
    window := F.window.map (mapRow f)
    owner := q
    start := q+F.window.length
    head_lo := F.head_lo
    head_order := F.head_order
    owner_lo := by
      have h₁ := A.prior
      have h₂ := H.order
      have h₃ := H.parentAbove
      have h₄ := H.beforeAnchor
      have h₅ := H.beforeSite
      dsimp [q,translatedOwner]
      omega
    owner_at := prefix_copy_at H A.band
    start_at := by simp
    nonempty := by have z := F.nonempty; rw [←F.start_at] at z; dsimp [q]; omega
    bounded := by
      intro r hr z hz
      have h := (Packed.guard K).names r hr z hz
      have len := K.length_eq
      change (F.window.map (mapRow f)).length=1+WidePacketWord.span k K.word at len
      rw [List.length_map] at len
      rw [len,←Nat.add_assoc]
      exact h.2
    stableOlder := copy_stable H A.band old top
    localWindow := packed_local K (prefix_copy_at H A.band)
    headDepth := F.headDepth
    history := F.history.extend (prefix_retained H A.band pre)
    base_in_older := F.base_in_older.trans (prefix_retained H A.band pre)
  }
  refine ⟨G,K,copy_cert H A.band old top,rfl,rfl,?_,?_⟩
  · have b := (copy_cert H A.band old top).endAt
    change H.site+2+(copy_cert H A.band old top).rows.length=q at b
    have left : H.v+2+A.band.rows.length=F.owner := A.band.endAt
    have right := H.band.endAt
    dsimp [q,translatedOwner] at b
    omega
  · have eq := copy_split H H.band A.band A.split
    change H.read=G.prefixRows++xRows A.s A.t q (q+F.window.length) (n+1)
    change H.read=R++F.band.map (mapRow f) at eq
    rw [eq,XFrame.band,List.map_append,←List.append_assoc]
    have e := map_older_X H F.head_order A.prior old.le (F.nonempty.le) (n:=n+1)
    change (xRows A.s A.t F.owner F.start (n+1)).map (mapRow f)=_ at e
    have start : F.start-F.owner=F.window.length := by rw [←F.start_at,Nat.add_sub_cancel_left]
    rw [start] at e
    rw [e]
    rfl

theorem Woken.replay {P : Pat} {H : HeadExit P} {k d n : ℕ} {A : Collar H k d n}
    (W : Woken A) : Replay (W.frame.headDepth+1) H.read W.frame.pattern := by
  let G := W.frame
  have keep : G.older<+:G.prefixRows := List.prefix_append ..
  have r := (G.history.extend keep).mixed_child G.owner G.start n
    (by have := G.owner_lo; omega) (G.base_in_older.trans keep) G.stablePrefix
  rw [W.shape]
  exact r

theorem Woken.rank_iff {P : Pat} {H : HeadExit P} {k d n : ℕ} {A : Collar H k d n}
    (W : Woken A) {α : Ordinal.{0}} :
    HasRankRaw P α ↔ HasRankRaw W.frame.pattern α := H.rank_iff.trans W.replay.rank_iff

end LogicUnity.CrossRepo.WideRereadCollar

#print axioms LogicUnity.CrossRepo.WideRereadCollar.map_older_X
#print axioms LogicUnity.CrossRepo.WideRereadCollar.wake
#print axioms LogicUnity.CrossRepo.WideRereadCollar.Woken.rank_iff
