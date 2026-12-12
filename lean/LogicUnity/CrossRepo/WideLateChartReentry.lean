import LogicUnity.CrossRepo.WideLateProducerRead
import LogicUnity.CrossRepo.WideBareWarmTile

/-! Restoring the producer even row reaches the original
chart's atom and wide warm word. This read no longer assumes
that the destination prefix was made by a native bottom. -/
namespace LogicUnity.CrossRepo.WideLateChartReentry

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmFan WideBareWarmTile WideBareWarmSource WideBareWarmReadMap WideBareWarmRead
open LogicUnity.CrossRepo.WideWarmRun WideWarmSweep WideWarmRibbon WideWarmEven WideWarmTall
open LogicUnity.CrossRepo.WideWarmExit WideNormalizationTrace
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)

theorem result_local_at {k : ℕ} {C : Chart k} (S : Stamp C) (Q D : Pat) (n a c : ℕ)
    (addr : Q.length+1=c+2) :
    ∀ r∈result S n a c,suitable r.1=true→Local ((Q++result S n a c)++D) r := by
  intro r hr fit
  simp only [result,List.mem_append,List.mem_singleton] at hr
  rcases hr with rfl|archive
  · simp [atom,atomAt,suitable] at fit
  · obtain ⟨i,_,rfl⟩ := blocks_odd _ _ _ _ _ _ r archive fit
    have pred : completionPredecessor ((Q++result S n a c)++D) (c+2)=c+1 := by
      simpa only [result,atom,List.append_assoc] using
        (atom_pred (P:=Q) (D:=blocks a c (c+2) (c+3) k n++D)
          (s:=S.s) (t:=S.t) (p:=S.p) (H:=S.h) (u:=a) (v:=c) addr)
    change c+2≤c+1 ∨ (c+2-1<((Q++result S n a c)++D).length ∧
      completionPredecessor ((Q++result S n a c)++D) (c+2)≤c+1)
    rw [pred]
    exact Or.inr ⟨by simp only [List.length_append,result_length]; omega,le_rfl⟩

theorem bare_carried {k : ℕ} {C : Chart k} (S : Stamp C) (n : ℕ)
    (e : Bool) (Q : Pat) (a c : ℕ) (early : e=false→a=(C.copy n).owner+1)
    (late : e=true→(C.copy n).owner+1<a) (ac : a<c)
    (st : Stable Q) (addr : Q.length+1=c+2) (kept : (C.copy n).site.preRows<+:Q) :
    let w := spine C.parent (C.copy n).owner e
    let Z := Q++result S n a c
    Replay 1 (Q++[tallRequest C.u C.v w a c (parityPad e)])
      (Z++[firstRow a c (c+2) (destination c k n)]) ∧ Stable Z := by
  let b := (C.copy n).owner
  let w := spine C.parent b e
  let pad := parityPad e
  let P := result S n a c
  let f := relocate C.u C.v w a c pad
  let X := firstRow a c (c+2) (destination c k n)
  have ph := C.parent_gap
  have sub := (C.copy n).owner_gap
  have al : b+1≤a := by cases e; exact (early rfl).ge; exact (late rfl).le
  have hLen := kept.length_le
  have qLen := (C.copy n).site.start_at
  change (C.copy n).site.preRows.length+1=b+1 at qLen
  have size : Q.length≠1 := by omega
  have small : pad≤1 := by cases e <;> decide
  have ord := ordered e C.head_order C.parent_gap (C.copy n).owner_gap early late ac
  obtain ⟨lo,hi,own⟩ := WideBareWarmSource.cuts C.u C.v C.parent b a c e early
  have src : (carried S n).Present Q := (carried_present S n).extend kept
  have names : ∀ r∈(carried S n).rows,∀ x∈r.1,
      x≤(carried S n).stop ∧ (C.u≤x→x<(carried S n).start→x∈tall C.u C.v w a c pad) := by
    intro r hr x hx
    obtain ⟨high,ns⟩ := carried_entries S n r hr x hx
    refine ⟨high,fun low bnd=>?_⟩
    rcases ns low bnd with rfl|rfl|rfl <;> simp [tall,head]
  have cp := tall_slice_copied Q (carried S n) C.u C.v w a c pad small ord src
    lo.symm ((carried_stop S n).trans hi.symm) size names
  have img : (carried S n).rows.map (mapRow f)=P++[X] := carried_image S n a c e early late ac
  rw [img,←List.append_assoc] at cp
  have stable : Stable (Q++P) := stable_append_local st (by
    simpa only [List.append_nil] using result_local_at S Q [] n a c addr)
  have mv := M_of_triv cp (by
    intro r hr fit
    rcases List.mem_append.mp hr with old|new
    · exact stable [X] r old fit
    · obtain rfl := List.mem_singleton.mp new
      simp [X,firstRow,X_head,suitable] at fit)
  have sz : (tall C.u C.v w a c pad).length≠6 ∧ (tall C.u C.v w a c pad).length≠5 := by
    cases e <;> simp [tall_length,w,spine,pad,parityPad,step]
  exact ⟨.transient (case_of_copy size cp (fun h=>sz.1 h.2.1) sz.2) mv (.done _),stable⟩

theorem chart_even_eq {r : ℕ} (C : Chart (2*(r+1))) (n a c : ℕ) :
    let S := (C.copy n).site.next
    evenHead [S.u,S.v,S.v+1] (selectedSpine S false) a c 2 =
      tallRequest C.u C.v [C.parent,(C.copy n).owner+1] a c 1 := by
  simp [HeadSite.next,HeadSite.middleSpine,Chart.site,Chart.copy,evenHead,
    selectedSpine,tallRequest,tall,head,step,List.append_assoc]

theorem producer_reenters_chart {r : ℕ} {C : Chart (2*(r+1))} (S : Stamp C) (n : ℕ)
    (Q : Pat) (a c : ℕ) (above : (C.copy n).owner+1<a) (ac : a<c)
    (st : Stable Q) (addr : Q.length+1=c+2) (kept : (C.copy n).site.preRows<+:Q) :
    let D := (C.copy n).site.next
    let K := Q++result S n a c
    Replay 1 (Q++[evenHead [D.u,D.v,D.v+1] (selectedSpine D false) a c 2])
      (K++[firstRow a c (c+2) (destination c (2*(r+1)) n)]) ∧ Stable K := by
  dsimp only
  rw [chart_even_eq C n a c]
  exact bare_carried S n true Q a c (fun h=>by cases h) (fun _=>above) ac st addr kept

end LogicUnity.CrossRepo.WideLateChartReentry
