import LogicUnity.CrossRepo.WideLateNames
import LogicUnity.CrossRepo.WideLateChartReentry
import LogicUnity.CrossRepo.WideWarmReentryFrontier
import LogicUnity.CrossRepo.WideProducerStage

/-! Every actual positive-word bare leaf returns to the typed
producer's original atom. Its old stem labels stay below
the late head, so the potential missing-name alternative
does not occur in the actual source family. -/
namespace LogicUnity.CrossRepo.WideActualLateReentry

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideWarmRun WideWarmRibbon WideWarmSweep WideWarmEven WideWarmPair
open LogicUnity.CrossRepo.WideWarmBareLate WideWarmSweepSource WideWarmSourceCopies
open LogicUnity.CrossRepo.WideOuterHeadBody WideOuterHeadTail WideLateCanonicalBand WideLateProducerRead WideLateNames
open LogicUnity.CrossRepo.WideLateTransfer WidePackedBottom WideLateArchiveBand WidePackedEvenRead
open LogicUnity.CrossRepo.WideBareWarmFan WideBareWarmTile WideBareWarmSource WideBareWarmReadMap
open LogicUnity.CrossRepo.WideLateChartReentry WideHeadCompletion WideWarmExit WideNormalizationTrace
open LogicUnity.CrossRepo.WideWarmSourceSup WideWarmReentryFrontier WideEarlyBodyOrigin
open LogicUnity.CrossRepo.WideHeaderRequest (hook)
open LogicUnity.CrossRepo.WideProducerStage WideLateTileReturn WideLateProducerRoom
open LogicUnity.CrossRepo.WideHeaderTicket (Provenance Tag)
open LogicUnity.CrossRepo.WideNativeRootSource
open LogicUnity.CrossRepo.WideHeadRowTrace (heads_eq)
open LogicUnity.CrossRepo.WideStemCarrierPrint (Printed)
open LogicUnity.CrossRepo.RawBLPWellFormed RawLiteralReach
open LogicUnity.CrossRepo.WideWarmYShift (pattern_tail)
open LogicUnity.CrossRepo.WideCroppedHeadHistory (shorter_prefix)
open LogicUnity.CrossRepo.WideWarmPop (tall_reads_odd_delete)
open LogicUnity.CrossRepo.WideWarmArchive (oddSlice evenSlice archive_append)
open LogicUnity.CrossRepo.WideWarmTall (tallRequest tall head step)
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)

inductive Exit (P : Pat) : Pat→Prop
  | returned {r : ℕ} (G : Stage r) (one : G.q=1) (history : Provenance G.base)
      (cold : G.t=0) (dry : history.book.Dry)
      (native : Source r history.tag) (empty : native.word=[]) (kept : native.prefix<+:history.entryPrefix)
      (R : ProducerRoom G.tile) (n : ℕ) :
      Replay n P ((returnedTile R.room).pattern 0)→Exit P ((returnedTile R.room).pattern 0)

theorem Exit.replay {P Q : Pat} (E : Exit P Q) : ∃ n,Replay n P Q := by
  cases E with
  | returned _ _ _ _ _ _ _ _ _ _ h => exact ⟨_,h⟩

theorem two_even_rows {k : ℕ} (T : HeadSite k) (pack : Packed T) (len : T.spine.length=3) (a c : ℕ) :
    (List.range 2).map (evenHead [T.u,T.v,T.v+1] T.spine a c)=
      [firstRow T.u T.v a c,hook T.u T.v (T.v+2) a c] := by
  rw [pack.1,len]
  rfl

theorem producer_three_row {r : ℕ} (C : Chart (2*(r+1))) (w a c : ℕ) :
    let Root := (C.copy w).site
    let S := Root.next
    evenHead [S.u,S.v,S.v+1] (selectedSpine S false) a c 3 =
      tallRequest Root.u Root.v (selectedSpine Root false) a c 1 := by
  simp [HeadSite.next,HeadSite.middleSpine,Chart.site,Chart.copy,evenHead,
    selectedSpine,tallRequest,tall,head,step,List.append_assoc]

theorem copied_chart_exit {h d r : ℕ} {B D : Body h d} (G₀ : Stage (r+1)) (one : G₀.q=1) (history : Provenance G₀.base)
    (cold : G₀.t=0) (dry : history.book.Dry)
    (native : Source (r+1) history.tag) (empty : native.word=[]) (keptRoot : native.prefix<+:history.entryPrefix)
    (fixed : ∀ x∈B.H.fixed,x≤G₀.original.chart.v+1)
    (src : SiteBody B.prefix B.H.a (r+1) (G₀.tile.chart.copy 0).site) (copy : B.reads D) :
    ∃ Q,Exit D.prefix Q := by
  let w : ℕ := 0
  let C := G₀.tile.chart
  let stamp := G₀.tile.stamp
  change SiteBody B.prefix B.H.a (r+1) (C.copy w).site at src
  cases src with
  | late Root ready parity J ok sourceKept eq a0 =>
    let S := (C.copy w).site.next
    change S.preRows<+:J.preRows at sourceKept
    change B.prefix=(advance S ready parity J ok).preRows at eq
    change B.H.a=(advance S ready parity J ok).anchor at a0
    obtain ⟨T,shape,order,above,pack,adj,nonempty,preEq,source,tu,tv,ww⟩ :=
      late_copied_exact S parity J ready ok eq a0 copy
    have sLen : S.spine.length=2 := by simp [S,HeadSite.next,HeadSite.middleSpine,Chart.site]
    have len : T.spine.length=3 := by omega
    have bPrefix : T.preRows<+:D.prefix := by
      rw [shape,pattern_tail]
      exact (List.prefix_append ..).trans (List.prefix_append ..)
    have oldBase : base<+:T.preRows := by
      apply shorter_prefix D.valid.starts bPrefix
      have qp := T.parent_before.trans T.seam_before
      have pg := T.parent_large
      have s := T.start_at
      change 2≤T.preRows.length
      omega
    have oldValid := D.valid.prefix oldBase bPrefix
    let A := currentRows S J.preRows J.anchor J.start
    have sourceCopy := source
    obtain ⟨G,g⟩ := sourceCopy
    have gEq : D.pre=A++G := g.symm
    let r0 := lastEven S J
    let H := J.preRows++evens [S.u,S.v,S.v+1] (S.spine++[S.parent,S.start]) J.anchor J.start
    have p : T.parent=J.start+S.spine.length+3 := by
      have d := pack.2
      omega
    have atP : H.length+1=T.parent := by
      simp only [H,evens_length,List.length_append,List.length_cons,List.length_nil]
      have q := J.start_at
      omega
    have oldRows : T.preRows=H++([r0]++G)++[leadX T] := by
      rw [preEq,gEq]
      dsimp only [A,H,r0]
      rw [current_snoc S J]
      simp only [List.append_assoc]
    have span : T.parent+([r0]++G).length=T.seam := by
      have start := T.start_at
      rw [oldRows] at start
      simp only [List.length_append,List.length_singleton] at start ⊢
      omega
    let W : Slice := ⟨T.parent,([r0]++G)++[leadX T]⟩
    have here : W.Present T.preRows :=
      ⟨H,[],atP,by simpa only [W,List.append_assoc,List.append_nil] using oldRows⟩
    have stop : W.stop=T.start := by
      change T.parent+(([r0]++G)++[leadX T]).length=T.start
      rw [List.length_append,List.length_singleton,←Nat.add_assoc,span,adj]
    obtain ⟨b,U,a,c,anchor,st,addr,ac,kept,run⟩ := even_sweep_to_bottom r T order above
    have normalize := (T.run (2*r)).append run
    rw [show 2*(2*r)+1+3*r=7*r+1 by omega,←shape] at normalize
    have size : U.length≠1 := by have n := (oldBase.trans kept).length_le; change 2≤U.length at n; omega
    have names : ∀ row∈([r0]++G),∀ x∈row.1,bottomNames T.u T.v x := by
      intro row hr x hx
      rw [tu,tv]
      rcases List.mem_append.mp hr with first|extra
      · obtain rfl := List.mem_singleton.mp first
        exact (last_names S parity J ready ok x hx).2
      · by_contra miss
        unfold bottomNames at miss
        have u : J.anchor<x := by omega
        have v : x<J.start := by omega
        have mark := missing_from_fixed S parity J ready ok eq a0 copy gEq row extra x hx u v
        have bound := fixed x mark
        have lt := anchor_above S parity J.anchor ok
        have eqV : S.v=G₀.original.chart.v := G₀.v_eq
        omega
    let KBand : Band T := ⟨[r0]++G,span,here,fun y hy x hx=>⟨by
          have inW : y∈W.rows := List.mem_append_left _ hy
          have rAt : y∈T.preRows := by
            rw [oldRows]
            exact List.mem_append_left _ (List.mem_append_right _ hy)
          rw [←T.start_at]
          exact row_bound oldValid _ rAt _ hx,names y hy x hx⟩⟩
    have floor : fromEnd r0.1 3=T.spine.getLastD 0 := by
      rw [packed_last T pack nonempty]
      change fromEnd (evenHead _ _ J.anchor J.start (S.spine.length+3)).1 3=_
      rw [even_row_predecessor _ _ _ _ _ (by omega)]
      omega
    have even0 : suitable r0.1=false := by simpa only [mapRow,List.map_id] using canonical_even S J id
    let L := lateSite S parity J ready ok
    have rt : L.spine.getLastD 0=T.spine.getLastD 0 := by
      have pL := late_packed S parity J ready ok
      have nL : L.spine≠[] := by
        change S.middleSpine.map (rename S parity J)≠[]
        simp [HeadSite.middleSpine]
      rw [packed_last L pL nL,packed_last T pack nonempty,tv]
      change J.start+(S.middleSpine.map (rename S parity J)).length+1=_
      simp [HeadSite.middleSpine,ww]
    have pEq : L.parent=T.parent := by rw [p]; exact (images S parity J ready ok).start
    have fields : ∀ r∈G,suitable r.1=true→Anchored r T.parent (T.spine.getLastD 0) := by
      rw [←pEq,←rt]
      exact extra_anchors S parity J ready ok eq a0 copy gEq
    have qKeep : A<+:T.preRows := source.trans (preEq.symm ▸ List.prefix_append ..)
    let finish := local_from_archive T pack nonempty (by rw [tu]; exact (by decide : 0<2).trans J.anchor_large)
      U a c addr ac r0 G floor even0 fields
    have more := transfer_back_full S parity J ok T pack tu tv ww qKeep adj KBand b U a c anchor ac
      addr st kept finish
    let LQ := U++evens [T.u,T.v,T.v+1] (bottomSpine T false) a c
    let LK := LQ++KBand.rows.map (mapRow (bottomMap T.u T.v a c))
    let a' := LQ.length+1
    let c' := LK.length+1
    let E := LK++(List.range T.spine.length).map (evenHead [T.u,T.v,T.v+1] T.spine a' c')
    let E₂ := LK++(List.range 2).map (evenHead [T.u,T.v,T.v+1] T.spine a' c')
    obtain ⟨trail,stable,endAt,retain,ac',caa⟩ := more
    change Replay 3 _ (E++[evenHead [S.u,S.v,S.v+1] (selectedSpine S false) a' c' T.spine.length]) at trail
    change a'<c' at ac'
    change c<a' at caa
    let Root := (C.copy w).site
    have larger : Root.middleSeam<a' := by
      have later := S.parent_before.trans S.seam_before
      have x := S.parent_before'
      have y : S.middleSeam<S.next.start := S.next.parent_before.trans S.next.seam_before
      have j : S.next.start≤J.anchor := by cases parity; exact (ok.1 rfl).ge; exact (ok.2 rfl).le
      have tip := T.parent_before.trans T.seam_before
      have cap : T.start≤a := by cases b; exact (anchor.1 rfl).ge; exact (anchor.2 rfl).le
      have uv := T.head_increases
      have pg := T.parent_large
      have eq : S.parent=Root.middleSeam := rfl
      omega
    have oldRowsKept : currentRows S J.preRows J.anchor J.start<+:LK :=
      qKeep.trans (kept.trans ((List.prefix_append ..).trans (List.prefix_append ..)))
    have sourceS : S.preRows<+:LK :=
      sourceKept.trans ((List.prefix_append ..).trans oldRowsKept)
    have oldOdd : (oddSlice Root).Present S.preRows :=
      ⟨Root.preRows,(evenSlice Root).rows,Root.start_at,archive_append Root⟩
    have Epre : LK<+:E := List.prefix_append ..
    have E₂pre : LK<+:E₂ := List.prefix_append ..
    have cap := tall_reads_odd_delete Root E a' c' larger.le ac' (oldOdd.extend (sourceS.trans Epre))
    rw [len,producer_three_row C w a' c'] at trail
    have pop : Replay 1
        (E++[tallRequest Root.u Root.v (selectedSpine Root false) a' c' 1]) E :=
      .remove cap (by simpa only [List.dropLast_concat] using Replay.done E)
    have snoc : E=E₂++[form T.u T.v a' c' 2] := by
      unfold E E₂
      rw [len,show (3 : ℕ)=2+1 from rfl,List.range_succ,List.map_append,List.map_singleton,←List.append_assoc]
      have eqTake : T.spine.take 2=List.range' (T.v+2) 2 := by
        rw [pack.1,len]
        rfl
      simp [form,evenHead,eqTake]
    have stQ : Stable LQ := stable_even_suffix st (evens_unsuitable _ _ _ _ rfl)
    have stK : Stable LK := WideCleanupPair.stable_append_local stQ finish
    have st₂ : Stable E₂ := stable_even_suffix stK (by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      have bot := List.mem_range.mp hi
      exact evens_unsuitable _ _ _ _ rfl _ (List.mem_map.mpr
        ⟨i,List.mem_range.mpr (by omega),rfl⟩))
    have e₂at : E₂.length+1=c'+2 := by simp [E₂,c',Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have tq : T.v+3<a' := by
      have p := pack.2
      have s := T.parent_before.trans T.seam_before
      have b' : T.start≤a := by cases b; exact (anchor.1 rfl).ge; exact (anchor.2 rfl).le
      omega
    have sk := even_slice J.preRows [S.u,S.v,S.v+1] (selectedSpine S false)
      J.anchor J.start 2 J.start_at (by simp [selectedSpine])
    have kept₂ : currentRows S J.preRows J.anchor J.start<+:E₂ :=
      qKeep.trans (kept.trans ((List.prefix_append ..).trans ((List.prefix_append ..).trans E₂pre)))
    have slot := sk.extend kept₂
    rw [←tu,←tv] at slot
    have oldHeads := selected_below S parity J ok
    have move₂ := earlier_even [S.u,S.v,S.v+1] (selectedSpine S false) (by decide : 0<2)
      T.head_increases tq ac' (by omega : E₂.length≠1) st₂
      (by rw [tu]; exact oldHeads.1) (by rw [tu]; exact fun x hx=>oldHeads.2 x (List.mem_of_mem_take hx))
      slot rfl (by simp [selectedSpine])
    have earlier : (C.copy w).site.preRows<+:E₂ := by
      have start : Root.preRows<+:S.preRows := by rw [show S.preRows=Root.preRows++(oddSlice Root).rows++
        (evenSlice Root).rows from archive_append Root]; exact (List.prefix_append ..).trans (List.prefix_append ..)
      exact start.trans (sourceS.trans E₂pre)
    have rootSmall : Root.start<a' := Root.parent_before'.trans larger
    have moved := producer_reenters_chart stamp w E₂ a' c' rootSmall ac' st₂ e₂at earlier
    have pop' : Replay 1
        (E++[tallRequest Root.u Root.v (selectedSpine Root false) a' c' 1])
        (E₂++[form T.u T.v a' c' 2]) := by rw [←snoc]; exact pop
    have finalRun := (((normalize.append trail).append pop').append move₂).append moved.1
    have mapEq : E₂=LK++[firstRow T.u T.v a' c',hook T.u T.v (T.v+2) a' c'] := by
      unfold E₂
      rw [two_even_rows T pack len]
    let R := ofProducer G₀.tile w parity J ok LK a' c' rfl stK ac'
      (by rw [←tv]; omega) sourceKept oldRowsKept
    have same : rest R.room=E₂ := by rw [mapEq,tu,tv]; rfl
    have stand : Stable (rest R.room++result G₀.tile.stamp w R.room.a R.room.c) := by
      change Stable (rest R.room++result stamp w a' c')
      rw [same]
      exact moved.2
    have announce := peel_returned R.room w stand
    change Replay _ ((rest R.room++result stamp w a' c')++
      [firstRow a' c' (c'+2) (destination c' (2*(r+1)) w)]) _ at announce
    rw [same] at announce
    exact ⟨_,.returned G₀ one history cold dry native empty keptRoot R _ (finalRun.append announce)⟩

theorem source_positive_exit {r h d s t : ℕ} {tag : Tag} {imm : Pat} {B D : Body h d}
    (source : ColdOrigin r B.prefix B.H.a s t tag imm)
    (native : Source r tag) (empty : native.word=[]) (kept : native.prefix<+:imm)
    (pos : r≠0) (copy : B.reads D)
    (firstS : B.H.s=s) (firstT : B.H.t=t) (leadStop : B.H.p<tag.stop) : ∃ Q,Exit D.prefix Q := by
  cases r with
  | zero => contradiction
  | succ r =>
    cases source with
    | archived T base prior dry e =>
      have fixed : ∀ x∈B.H.fixed,x≤T.chart.v+1 := by
        intro x hx
        have earlier := prior.stop_before
        have u := T.chart.head_order
        have lead := B.H.leadOrder
        have cut := B.H.leadCut
        simp [Head.fixed] at hx
        omega
      exact copied_chart_exit (.archive T base 1 0) rfl prior rfl dry native empty kept fixed e copy

theorem actual_positive_exit (L : WarmBareLeaf) (pos : L.r≠0) : ∃ Q,Exit L.code Q := by
  obtain ⟨s,t,tag,imm,source,row,lead,native,word,kept⟩ := L.source.tile
  rw [←L.prefix_eq,←L.owner_eq] at source
  have same := congrArg List.getLast? (L.printed.first_prefix.symm.trans row)
  have first : firstRow L.body.H.s L.body.H.t L.carrier.u L.carrier.v=
      firstRow s t L.carrier.u L.carrier.v := by
    simpa only [List.getLast?_concat,Option.some.injEq] using same
  obtain ⟨hs,ht⟩ := heads_eq first
  have cap : L.body.H.p<tag.stop := L.printed.leadP ▸ lead
  exact source_positive_exit source native (word.trans L.blank) kept pos L.copy hs ht cap

end LogicUnity.CrossRepo.WideActualLateReentry
