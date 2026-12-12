import LogicUnity.CrossRepo.WideBareWarmTile

/-! The next limit has the same tile type. Its old atom
continues to name the original bad interval, while its
new first-row history points to the immediately previous head. -/
namespace LogicUnity.CrossRepo.WideBareWarmTileReturn

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmRead WideBareWarmReadMap
open LogicUnity.CrossRepo.WideBareWarmSource WideBareWarmAtom WideBareWarmFan
open LogicUnity.CrossRepo.WideWarmRibbon WideHeadCompletion WideWarmExit WideWarmSweep
open LogicUnity.CrossRepo.WideCompletionWord WideNormalizationTrace WideFirstHistory
open LogicUnity.CrossRepo.WideArchive (Slice)

theorem retained_older {k : ℕ} (C : Chart k) (q : ℕ) {P : Pat}
    (keep : (C.copy q).site.preRows<+:P) : C.older<+:P :=
  ((List.prefix_append C.older _).trans (List.prefix_append _ _)).trans keep

theorem newPrefix_at {k : ℕ} (C : Chart k) {P : Pat} {a c : ℕ} (len : P.length+1=c) :
    (newPrefix C P a c).length+1=c+2 := by
  simp only [newPrefix,List.length_append,evens_length,List.length_cons,List.length_nil]
  omega

theorem newPrefix_first {k : ℕ} (C : Chart k) {P : Pat} {a c : ℕ} (len : P.length+1=c) :
    (⟨c,[firstRow C.u C.v a c]⟩ : Slice).Present (newPrefix C P a c) := by
  refine ⟨P,[evenHead [C.u,C.v,C.v+1] [C.parent] a c 1],len,?_⟩
  simp [newPrefix,evens,evenHead,firstRow,X_head,List.range_succ,List.range']

def returnedChart {k : ℕ} (T : Tile k) (P : Pat) (a c : ℕ)
    (ready : Stable P) (len : P.length+1=c) (ac : a<c)
    (retain : T.chart.older<+:P) : Chart k where
  older := newPrefix T.chart P a c++[atom T.stamp.s T.stamp.t T.stamp.p T.stamp.h a c]
  u := a
  v := c
  parent := c+2
  owner := c+3
  head_order := ac
  parent_gap := by omega
  owner_gap := by omega
  owner_at := by
    have := newPrefix_at T.chart (a:=a) len
    simp only [List.length_append,List.length_singleton]
    omega
  stable := stable_even_suffix
    (stable_even_suffix ready (evens_unsuitable _ _ _ _ rfl))
    (by simp [atom,atomAt,suitable])
  predecessor := by
    simpa only [atom,List.append_nil] using atom_pred (D:=[])
      (s:=T.stamp.s) (t:=T.stamp.t) (p:=T.stamp.p) (H:=T.stamp.h)
      (u:=a) (v:=c) (newPrefix_at T.chart len)
  base_in_older := T.chart.base_in_older.trans
    (retain.trans ((List.prefix_append ..).trans (List.prefix_append ..)))

def returned {k : ℕ} (T : Tile k) (P : Pat) (a c : ℕ)
    (ready : Stable P) (len : P.length+1=c) (ac : a<c)
    (retain : T.chart.older<+:P) (above : T.chart.v+2<a) : Tile k where
  chart := returnedChart T P a c ready len ac retain
  stamp := {
    atomPrefix := newPrefix T.chart P a c
    s := T.stamp.s
    t := T.stamp.t
    p := T.stamp.p
    h := T.stamp.h
    d := T.stamp.d+1
    head_older := by
      change T.stamp.t+2<a
      have h := T.stamp.head_older
      have uv := T.chart.head_order
      omega
    anchors := by
      refine ⟨T.stamp.anchors.1,?_⟩
      have h := T.stamp.anchors.2
      have uv := T.chart.head_order
      change T.stamp.h<a
      omega
    atom_order := T.stamp.atom_order
    firstHistory := by
      have old : T.chart.older<+:(returnedChart T P a c ready len ac retain).older :=
        retain.trans ((List.prefix_append ..).trans (List.prefix_append ..))
      exact .shifted (T.stamp.firstHistory.extend old) above ac
        ((newPrefix_first T.chart len).extend (List.prefix_append ..))
    addr := newPrefix_at T.chart len
    shape := rfl
    base_owner := rfl
  }
  stableBefore := stable_even_suffix ready (evens_unsuitable _ _ _ _ rfl)
  baseBefore := T.chart.base_in_older.trans (retain.trans (List.prefix_append ..))
  fault := T.fault.extend (by
    apply List.IsPrefix.trans _ (retain.trans (List.prefix_append ..))
    rw [T.stamp.shape]
    exact List.prefix_append ..)

theorem returned_pattern {k : ℕ} (T : Tile k) (P : Pat) (q a c : ℕ)
    (ready : Stable P) (len : P.length+1=c) (ac : a<c)
    (retain : T.chart.older<+:P) (above : T.chart.v+2<a) :
    (returned T P a c ready len ac retain above).pattern q=nextLimit T.stamp P q a c := by
  unfold Tile.pattern Tile.band Tile.atom returned returnedChart nextLimit result destination width
  have e : c+2+(1+(3*k+5)*q)=c+3+(3*k+5)*q := by omega
  simp only [e,atom]

theorem Tile.child {r : ℕ} (T : Tile (2*r)) (q m : ℕ) :
    ∃ (U : Tile (2*r)) (B : Pat) (n : ℕ), E (T.pattern (q+1)) (m+1)=some B ∧ Replay n B (U.pattern q) := by
  let R := T.atCopy (q+1) (Chart.extra m)
  let C := R.chart.copy q
  obtain ⟨e,P,a,c,early,late,ready,len,ac,keep,run⟩ := C.sweep
  have ea : C.owner+1≤a := by
    cases e
    · exact (early rfl).ge
    · exact (late rfl).le
  have above : R.chart.v+2<a := by
    have g : R.chart.parent<C.owner := C.owner_gap
    have p := R.chart.parent_gap
    omega
  let U := returned R P a c ready len ac (retained_older R.chart q keep) above
  obtain ⟨fin,_⟩ := return_limit R.stamp q e P a c early late ready len ac keep
  have both := run.append fin
  refine ⟨U,C.older++C.window,7*r+1+(R.stamp.d+3),T.open_last q m,?_⟩
  change Replay _ _ ((returned R P a c ready len ac (retained_older R.chart q keep) above).pattern q)
  rw [returned_pattern]
  exact both

end LogicUnity.CrossRepo.WideBareWarmTileReturn

#print axioms LogicUnity.CrossRepo.WideBareWarmTileReturn.Tile.child
