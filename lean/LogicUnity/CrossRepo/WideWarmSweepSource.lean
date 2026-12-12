import LogicUnity.CrossRepo.WideBareWarmFan

/-! A warm sweep remembers the source interval between
its new anchor and its new first row. The zero-word
case is a last cut; the positive case is exactly the
last copied even window, before its caller is appended. -/
namespace LogicUnity.CrossRepo.WideWarmSweepSource

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideCleanupRun (stop_bound)
open LogicUnity.CrossRepo.WideAlternatingSeam WideWarmRun WideWarmArchive WideHeadEven
open LogicUnity.CrossRepo.WideCompletionWord WideHeadOdd WideHeadCompletion WideWarmTall WideWarmEven
open LogicUnity.CrossRepo.WideWarmPop
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmPair WideWarmSweep WideNormalizationTrace
open LogicUnity.CrossRepo.WideBareWarmFan

inductive BodySource (P : Pat) (a : ℕ) : Prop
  | early (S : HeadSite 0) : P=S.cut→a=S.start→BodySource P a
  | late {F : Pat} {r : ℕ} (S : HeadSite (2*r+1)) (ready : Ready F S)
      (even : Bool) (J : Frame F) (ok : AnchorOK S even J.anchor) :
      P=(advance S ready even J ok).preRows→a=(advance S ready even J ok).anchor→BodySource P a

theorem even_with_source :
    ∀ (r : ℕ) (C : HeadSite (2*r)), C.spine.Pairwise (·<·) →
      (∀ x∈C.spine,C.v+1<x) →
      ∃ e P a c, AnchorBottom C e a ∧ Stable P ∧ P.length+1=c ∧ a<c ∧
        C.preRows<+:P ∧ Replay (3*r) (C.final (2*r)) (bottom C e P a c) ∧ BodySource P a
  | 0,C,_,_ => by
    obtain ⟨st,len,lt⟩ := last_cut_ready C
    have pref : C.preRows<+:C.cut := (List.prefix_append ..).trans (List.prefix_append ..)
    refine ⟨false,C.cut,C.start,C.endY,⟨fun _=>rfl,by simp⟩,st,len,lt,pref,?_,.early C rfl rfl⟩
    have eq : C.final 0=bottom C false C.cut C.start C.endY := by
      simp [HeadSite.final,bottom,bottomSpine,ribbonHead,last_tall,parityPad,List.append_assoc]
    exact eq.symm ▸ Replay.done _
  | r+1,C,ordered,above => by
    let D := lastSelected r C.next
    let S := D.next
    let F := S.preRows
    have se : C.last (2*(r+1))=S := lastSelected_next r C.next
    have R : Ready F C := by
      refine ⟨ordered,above,?_⟩
      intro T ht
      change T.Present S.preRows
      rw [←se]
      exact archive_in_final_prefix _ C T ht
    obtain ⟨st,len,lt⟩ := last_cut_ready S
    have prefS : F<+:S.cut := (List.prefix_append ..).trans (List.prefix_append ..)
    let J : Frame F := ⟨S.cut,S.start,S.endY,prefS,st,len,by
      have h := S.parent_large'; have := S.head_increases; omega,lt⟩
    have hA : AnchorOK D false J.anchor := ⟨fun _=>rfl,by simp⟩
    have start : C.final (2*(r+1))=entry D false J := by
      rw [HeadSite.final_eq_last,se]
      have w : S.spine++[S.parent]=selectedSpine D false := by
        simp [S,HeadSite.next,HeadSite.middleSpine,selectedSpine,List.append_assoc]
      rw [w,ribbonHead,last_tall]
      simp [entry,current,currentRows,parityPad,J,S,HeadSite.next,List.append_assoc]
    obtain ⟨K,late,run,_,⟨e,J',ok,src⟩⟩ := sweep_detailed r C.next R.next false J hA
    have H := stop_bound R.odd
    rw [odd_stop] at H
    have pop : Replay 1 (exit C.next K) (bottom C true K.preRows K.anchor K.start) :=
      return_to_bottom C K.preRows K.anchor K.start (R.odd.extend K.retained)
        (H.trans late.le) K.before
    have E := stop_bound R.even
    rw [even_stop] at E
    have p : C.preRows<+:F := by
      change C.preRows<+:S.preRows
      rw [←se,final_preRows]
      exact List.prefix_append ..
    have origin : BodySource K.preRows K.anchor := .late (r:=r) C.next R.next e J' ok
      (congrArg Frame.preRows src) (congrArg Frame.anchor src)
    refine ⟨true,K.preRows,K.anchor,K.start,⟨by simp,fun _=>?_⟩,
      K.stable,K.start_at,K.before,p.trans K.retained,?_,origin⟩
    · have := C.parent_before'
      have hb := C.next.parent_before.trans C.next.seam_before
      change C.middleSeam<C.next.start at hb
      omega
    · rw [start,show 3*(r+1)=3*r+2+1 by omega]
      exact run.append pop

theorem sweep_source {r : ℕ} (C : Chart (2*r)) :
    ∃ e P a c, (e=false → a=C.owner+1) ∧ (e=true → C.owner+1<a) ∧
      Stable P ∧ P.length+1=c ∧ a<c ∧ C.site.preRows<+:P ∧
      Replay (7*r+1) (C.older++C.window) (bottom C.site e P a c) ∧ BodySource P a := by
  obtain ⟨e,P,a,c,h,st,len,ac,keep,sweep,src⟩ :=
    even_with_source r C.site (by simp [Chart.site]) (by simp [Chart.site])
  have initial := HeadSite.run (2*r) C.site
  rw [C.site_pattern] at initial
  have all := initial.append sweep
  rw [show 2*(2*r)+1+3*r=7*r+1 by omega] at all
  exact ⟨e,P,a,c,h.1,h.2,st,len,ac,keep,all,src⟩

theorem open_sweep_source {r : ℕ} (C : Chart (2*r)) (m : ℕ) :
    let S := C.copy (Chart.extra m)
    ∃ B e P a c, E C.pattern (m+1)=some B ∧
      (e=false → a=S.owner+1) ∧ (e=true → S.owner+1<a) ∧
      Stable P ∧ P.length+1=c ∧ a<c ∧ S.site.preRows<+:P ∧
      Replay (7*r+1) B (bottom S.site e P a c) ∧ BodySource P a := by
  let S := C.copy (Chart.extra m)
  obtain ⟨e,P,a,c,early,late,st,len,ac,keep,run,src⟩ := sweep_source S
  exact ⟨S.older++S.window,e,P,a,c,C.opens m,early,late,st,len,ac,keep,run,src⟩

end LogicUnity.CrossRepo.WideWarmSweepSource
