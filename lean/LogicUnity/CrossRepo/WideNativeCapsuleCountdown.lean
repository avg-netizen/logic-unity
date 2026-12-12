import LogicUnity.CrossRepo.WideNativeCapsuleCopies

/-! All positive children of a capsule word remove one
trailing first row. At zero, the retained lead and first-row
history leave a head limit at the older pair's active copy. -/
namespace LogicUnity.CrossRepo.WideNativeCapsuleCountdown

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeCapsulePhase WideNativeCapsuleCopies WideHeadRowTrace
open LogicUnity.CrossRepo.WideNativeEmptyLead
open LogicUnity.CrossRepo.WideNativeEmptyDescent (short_finish)
open LogicUnity.CrossRepo.WideNativeHeadFan (replicas replica_even)
open LogicUnity.CrossRepo.WideWarmExit WideWarmRibbon WideNormalizationTrace WideFirstHistory
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.WideNativePortReduction (replay_ranked ranked_openings)
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves
open LogicUnity.CrossRepo.WideArchive (Slice)

def headTarget {h d : ℕ} (F : Phase h d) : Pat :=
  F.firstPrefix++[nodeRow F.j (F.j+1)]

theorem _root_.LogicUnity.CrossRepo.WideNativeCapsulePhase.Phase.first_present {h d : ℕ} (F : Phase h d) :
    (⟨F.j,[firstRow F.s F.t F.a F.j]⟩ : Slice).Present F.firstPrefix :=
  ⟨F.prefixRows,[],F.addr,by simp [Phase.firstPrefix,Phase.first]⟩

theorem _root_.LogicUnity.CrossRepo.WideNativeCapsulePhase.Phase.history {h d : ℕ} (F : Phase h d) : FirstHistory F.firstPrefix F.a F.j d :=
  F.firstTrace.row_history F.firstBelow F.ordered F.first_present

theorem _root_.LogicUnity.CrossRepo.WideNativeCapsulePhase.Phase.first_kept {h d : ℕ} (F : Phase h d) (q : ℕ) :
    F.firstPrefix<+:(F.prefixRows++F.band q) := by
  refine ⟨[F.stem]++replicas F.s F.t F.j (F.j+2) q,?_⟩
  simp [Phase.firstPrefix,Phase.band,List.append_assoc]

theorem _root_.LogicUnity.CrossRepo.WideNativeCapsulePhase.Phase.band_stable {h d : ℕ} (F : Phase h d) (q : ℕ) :
    Stable (F.prefixRows++F.band q) := by
  have st := stable_even_suffix F.stable (D:=[F.stem]++replicas F.s F.t F.j (F.j+2) q)
    (by intro r hr; rcases List.mem_append.mp hr with rfl'|later
        · obtain rfl := List.mem_singleton.mp rfl'
          simp [Phase.stem,LogicUnity.CrossRepo.WideNativeArchiveCarrier.lead,suitable]
        · exact replica_even _ _ _ _ _ _ later)
  simpa only [Phase.band,Phase.firstPrefix,Phase.first,List.append_assoc,List.cons_append,List.nil_append] using st

theorem _root_.LogicUnity.CrossRepo.WideNativeCapsulePhase.Phase.is_limit {h d : ℕ} (F : Phase h d) (q : ℕ) : case (F.pattern q)=.limit := by
  obtain ⟨D,e⟩ := F.baseFirst.trans (F.first_kept q)
  have nz : F.j≠0 := by have := F.ordered; omega
  unfold Phase.pattern
  rw [←e,case_node]
  simp [nz]

theorem positive_child {h d : ℕ} (F : Phase h d) (q m : ℕ) :
    let b := WideNativePortWarmLanding.copies m
    let C := F.copy (q+1) b
    ∃ A,E (F.pattern (q+1)) (m+1)=some A ∧ Replay d A (C.pattern q) := by
  let b := WideNativePortWarmLanding.copies m
  let C := F.copy (q+1) b
  have pre := C.first_kept q
  have row := (C.firstTrace.extend pre).peel C.j (C.j+2+q)
    (by have := C.ordered; omega) (C.band_stable q) (C.baseFirst.trans pre)
  have e : C.prefixRows++C.band (q+1)=(C.prefixRows++C.band q)++[firstRow C.s C.t C.j (C.j+2+q)] := by
    simp only [Phase.band,replicas,List.append_assoc]
  refine ⟨_,opens F (q+1) m,?_⟩
  rw [e]
  exact row

theorem zero_child {h d : ℕ} (F : Phase h d) (m : ℕ) :
    let b := WideNativePortWarmLanding.copies m
    let C := F.copy 0 b
    ∃ A,E (F.pattern 0) (m+1)=some A ∧ Replay (h+d+2) A (headTarget C) := by
  let b := WideNativePortWarmLanding.copies m
  let C := F.copy 0 b
  have op := opens F 0 m
  change E (F.pattern 0) (m+1)=some (C.prefixRows++C.band 0) at op
  have stem := lead_to_short C.leadTrace C.a C.j (C.j+1) C.stable C.baseFirst
  have head := short_finish C.history C.stable C.baseFirst
  have full := stem.append head
  rw [show h+1+(d+1)=h+d+2 by omega] at full
  have e : C.prefixRows++C.band 0=C.firstPrefix++[C.stem] := by
    simp [Phase.band,replicas,Phase.firstPrefix,List.append_assoc]
  rw [e] at op
  exact ⟨_,op,full⟩

theorem phase_ranked {h d : ℕ} (heads : ∀ F : Phase h d,Ranked (headTarget F)) :
    ∀ q (F : Phase h d),Ranked (F.pattern q)
  | 0,F => ranked_openings (F.is_limit 0) (fun m=>by
    obtain ⟨A,eq,run⟩ := zero_child F m
    exact ⟨A,eq,replay_ranked run (heads _)⟩)
  | q+1,F => ranked_openings (F.is_limit (q+1)) (fun m=>by
    obtain ⟨A,eq,run⟩ := positive_child F q m
    exact ⟨A,eq,replay_ranked run (phase_ranked heads q _)⟩)

end LogicUnity.CrossRepo.WideNativeCapsuleCountdown

#print axioms LogicUnity.CrossRepo.WideNativeCapsuleCountdown.phase_ranked
