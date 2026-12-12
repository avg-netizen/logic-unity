import LogicUnity.CrossRepo.WideReadChart
import LogicUnity.CrossRepo.WideArchiveFrame
import LogicUnity.CrossRepo.WidePackedLocal

/-! Clip and translate a certified archive frame under
an arbitrary actual read context. Older X readers
survive; a zero-collar cell may use the current head. -/
namespace LogicUnity.CrossRepo.WideReadChart

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideReadChart WideBareRibbon WideWarmReread WideBareBandBuild
open LogicUnity.CrossRepo.WideWarmRibbon WideHeadCompletion WideArchiveMap WideBandOrigin
open LogicUnity.CrossRepo.WideHeadHistory WidePackedWord WidePackedLocal WideArchiveFrame
open LogicUnity.CrossRepo.WideXDrain WideMixedLimit WideWarmExit

def Chart.offset {P : Pat} (C : Chart P) (q : ℕ) := C.site+2+(q-(C.v+2))

def Chart.rename {P : Pat} (C : Chart P) := ribbonMap C.u C.v C.parent C.anchor C.site

def Chart.cut {P U : Pat} (C : Chart P) {q : ℕ} (B : Band U C.u C.v q) : Pat :=
  C.fixed++B.rows.map (mapRow C.rename)

theorem Chart.cut_eq {P U V W : Pat} (C : Chart P) {q j : ℕ}
    (B : Band U C.u C.v q) (D : Band V C.u C.v j) (e : U=V++W) :
    C.cut B=C.cut D++W.map (mapRow C.rename) := by
  unfold Chart.cut
  rw [compare_bands B D e,List.map_append,List.append_assoc]

theorem Chart.cut_at {P U : Pat} (C : Chart P) {q : ℕ} (B : Band U C.u C.v q) :
    (C.cut B).length+1=C.offset q := by
  have a := C.fixedAt
  have b := B.endAt
  simp only [Chart.cut,Chart.offset,List.length_append,List.length_map]
  omega

theorem cut_map {P U : Pat} (C : Chart P) {q : ℕ} (B : Band U C.u C.v q)
    (lo : C.v+2<q) (hi : q<C.anchor) :
    B.rows.map (mapRow C.rename)=B.rows.map (mapRow (ribbonMap C.u C.v q C.anchor C.site)) := by
  apply List.map_congr_left
  intro r hr
  change (r.1.map _,r.2)=(r.1.map _,r.2)
  congr 1
  apply List.map_congr_left
  intro x hx
  exact ribbon_agree C.order C.above lo C.gap hi C.siteAbove (B.entries r hr x hx).1

def Chart.cutBand {P U : Pat} (C : Chart P) {q : ℕ} (B : Band U C.u C.v q)
    (lo : C.v+2<q) (hi : q<C.anchor) :
    Band (C.cut B) C.anchor C.site (C.offset q) := by
  unfold Chart.cut
  rw [cut_map C B lo hi]
  exact Band.relocated B C.pos C.order lo hi C.siteAbove C.fixedAt

theorem Chart.cutStable {P U : Pat} (C : Chart P) {q : ℕ} (B : Band U C.u C.v q)
    (lo : C.v+2<q) (hi : q<C.anchor) : Stable (C.cut B) := by
  unfold Chart.cut
  rw [cut_map C B lo hi]
  exact WideCleanupPair.stable_append_local C.stable (B.local_map C.pos C.order lo hi C.siteAbove C.fixedAt)

def Chart.cutPacked {P U W : Pat} (C : Chart P) {q k d : ℕ} (B : Band U C.u C.v q)
    (pre : U<+:C.source) (K : Packed U W C.u C.v q k d) :
    Packed (C.cut B) (W.map (mapRow C.rename)) C.anchor C.site (C.offset q) k C.depth := by
  have incl : C.fixed<+:C.cut B := List.prefix_append ..
  have low := K.before
  have gap : C.site+2<C.offset q := by unfold Chart.offset; omega
  have newer : C.u<C.anchor := by have := C.order; have := C.above; have := C.gap; omega
  exact K.remap (pre.trans (C.kept.trans incl))
    (ribbon_map C.order C.above C.gap C.siteAbove low.le) newer gap (C.history.extend incl)

theorem Chart.cutPayload {P U : Pat} (C : Chart P) {q : ℕ} (B : Band U C.u C.v q)
    (lo : C.v+2<q) (hi : q<C.anchor) :
    (C.cutBand B lo hi).earlier=C.fixed ∧ (C.cutBand B lo hi).rows=B.rows.map (mapRow C.rename) :=
  payload_of_shape (C.cutBand B lo hi) C.fixedAt rfl

def Chart.cutOrigin {P U : Pat} (C : Chart P) {q : ℕ} {B : Band U C.u C.v q}
    (O : Origin B) (pre : U<+:C.source) (lo : C.v+2<q) (hi : q<C.anchor) :
    Origin (C.cutBand B lo hi) := by
  let old := O.extend C.band pre
  have payload := C.cutPayload B lo hi
  have sub : B.earlier<+:U := ⟨B.rows,B.shape.symm⟩
  have next : O.oldParent<C.anchor := O.gap.trans (by
    have := C.order; have := C.above; have := C.gap; omega)
  refine ⟨O.source,O.oldU,O.oldV,O.oldParent,O.positive,O.order,O.oldAbove,next,O.earlierBand,?_,?_⟩
  · rw [payload.1]
    exact O.present.trans (sub.trans (pre.trans C.kept))
  · rw [payload.2,List.head?_map,O.seed,Option.map_some]
    exact congrArg some (by simpa only [old,Origin.extend,Chart.rename] using C.seed_map old)

theorem Chart.copy_older_X {P : Pat} (C : Chart P) {s t q b n : ℕ}
    (st : s<t) (old : t+1<C.u) (lo : C.v+2≤q) (qb : q≤b) :
    (xRows s t q b n).map (mapRow C.rename)=
      xRows s t (C.offset q) (C.offset q+(b-q)) n := by
  let f := C.rename
  let p := C.offset q
  have F : HeadMap f C.u C.v q C.anchor C.site p :=
    ribbon_map C.order C.above C.gap C.siteAbove lo
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xRows,xRows,List.map_append,ih,List.map_singleton]
    congr 2
    have hi (x : ℕ) (ge : q≤x) : f x=p+(x-q) := by simpa using F.affine x ge 0
    have fq : f q=p := by simpa using F.band 0
    simp only [firstRow,X_head,mapRow,List.map_cons,List.map_nil,Prod.mk.injEq,and_true]
    change [f s,f t,f (t+1),f q,f (b+n),f (b+n+1)]=
      [s,t,t+1,p,p+(b-q)+n,p+(b-q)+n+1]
    rw [F.fixed _ (by omega : s<C.u),F.fixed _ (by omega : t<C.u),F.fixed _ old,fq,
      hi (b+n) (by omega),hi (b+n+1) (by omega),
      show p+(b+n-q)=p+(b-q)+n by omega,show p+(b+n+1-q)=p+(b-q)+n+1 by omega]

structure FrameImage {P U : Pat} {q k d : ℕ} (C : Chart P) (T : WideArchiveFrame.Cell U C.u C.v q k d) where
  s : ℕ
  t : ℕ
  frame : XFrame s t T.n
  atPrefix : frame.older=C.cut T.priorBand
  atOwner : frame.owner=C.offset T.frame.owner
  prior : T.n=0 ∨ t+1<C.anchor
  packing : Packed frame.older frame.window C.anchor C.site frame.owner k C.depth
  sameWord : packing.word=T.packed.word
  shape : frame.band=T.frame.band.map (mapRow C.rename)

def Chart.mapFrame {P U : Pat} (C : Chart P) {q k d : ℕ} (T : WideArchiveFrame.Cell U C.u C.v q k d)
    (pre : U<+:C.source) (hi : q<C.anchor) : FrameImage C T := by
  let F := T.frame
  let R := C.cut T.priorBand
  let p := C.offset F.owner
  have old : F.older<+:C.source := (show F.older<+:U from ⟨F.band,T.split.symm⟩).trans pre
  have attach : F.older<+:R := old.trans (C.kept.trans (List.prefix_append ..))
  let K := C.cutPacked T.priorBand old T.packed
  have before := T.earlierOwner.trans hi
  have bound : ∀ r∈F.window.map (mapRow C.rename),∀ z∈r.1,z≤p+F.window.length := by
    intro r hr z hz
    have h := (Packed.guard K).names r hr z hz
    have ln := K.length_eq
    rw [List.length_map] at ln
    rw [ln,←Nat.add_assoc]
    exact h.2
  have nonempty : p<p+F.window.length := by
    have len : 0<F.window.length := List.length_pos_of_ne_nil T.packed.nonempty
    omega
  have stable := C.cutStable T.priorBand T.packed.before before
  let X (s t : ℕ) (lo : 3<s) (st : s<t) (below : t+1<p) (dep : ℕ)
      (hist : History R s t dep) : XFrame s t T.n := {
    older := R
    window := F.window.map (mapRow C.rename)
    owner := p
    start := p+F.window.length
    head_lo := lo
    head_order := st
    owner_lo := below
    owner_at := C.cut_at T.priorBand
    start_at := by simp
    nonempty := nonempty
    bounded := bound
    stableOlder := stable
    localWindow := packed_local K (C.cut_at T.priorBand)
    headDepth := dep
    history := hist
    base_in_older := F.base_in_older.trans attach
  }
  by_cases empty : T.n=0
  · have lower : C.site+1<p := by dsimp [p,Chart.offset]; omega
    have preQ : C.fixed<+:R := List.prefix_append ..
    let G := X C.anchor C.site C.history.addresses.1 C.siteAbove lower C.depth (C.history.extend preQ)
    refine ⟨C.anchor,C.site,G,rfl,rfl,Or.inl empty,K,rfl,?_⟩
    simp [XFrame.band,G,X,F,empty,xRows]
  · have reader := T.reader.resolve_left empty
    have lower : T.t+1<p := by
      have := C.order; have := C.above; have := C.gap; have := C.siteAbove
      dsimp [p,Chart.offset]; omega
    let G := X T.s T.t F.head_lo F.head_order lower F.headDepth (F.history.extend attach)
    refine ⟨T.s,T.t,G,rfl,rfl,Or.inr (reader.trans (by
      have := C.order; have := C.above; have := C.gap; omega)),K,rfl,?_⟩
    change F.window.map (mapRow C.rename)++xRows T.s T.t p (p+F.window.length) T.n=
      (F.window++xRows T.s T.t F.owner F.start T.n).map (mapRow C.rename)
    rw [List.map_append,C.copy_older_X F.head_order reader T.packed.before.le F.nonempty.le]
    have start : F.start-F.owner=F.window.length := by rw [←F.start_at,Nat.add_sub_cancel_left]
    rw [start]

end LogicUnity.CrossRepo.WideReadChart

#print axioms LogicUnity.CrossRepo.WideReadChart.Chart.cutOrigin
#print axioms LogicUnity.CrossRepo.WideReadChart.Chart.mapFrame
