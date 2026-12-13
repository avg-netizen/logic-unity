import LogicUnity.Lanes.AstraA8.HistoryCompleteSavedReturns

/-! Archived completion transport also preserves actual complete-world
block certificates. Internal gaps are not necessary: old-context
completion is allowed when its recorded predecessor edges match. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
open LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {H K B : Pat} {q : R} {L : ℕ→Prop} {f : ℕ→ℕ}

theorem Real.archived_M (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B)) (vK : Valid (K++[q]))
    (left : Stable H) (right : Stable K) (saved : ∀ x∈Γ,L x) (rows : OnRows L B)
    (copied_eq : copied (K++[q])=some (K++B.map (mapRow f)))
    (real : Real Complete (Γ.map f) K)
    (cert : Block Complete Γ (H.length+1) ((finish (H++B)).drop H.length)) :
    let Q := K++((finish (H++B)).drop H.length).map (mapRow f)
    M (K++[q])=some Q ∧ Complete Q ∧ Real Complete (Γ.map f) Q ∧
      Receipts Q (Γ.map f)=Receipts K (Γ.map f) := by
  intro Q
  have cv := copied_valid vK copied_eq
  obtain ⟨e,_,on⟩ := archive_completed_append old F v cv left right rows
  obtain ⟨run,w,stable⟩ := finish_copy vK copied_eq
  rw [e] at run w stable
  have h := cert.map_ren (by simpa using F) (by have := F.baseLen;omega) saved on
  have atCut : f (H.length+1)=K.length+1 := by rw [F.shift _ (by omega)];have := F.le;omega
  rw [atCut] at h
  have v0 : Valid K := vK.prefix (List.prefix_of_prefix_length_le vK.starts (List.prefix_append ..)
    (by change 2≤K.length;exact real.base.1)) (List.prefix_append ..)
  have proof := real.extend complete_policy h ⟨w,stable⟩
  have fits : ∀ x∈Γ.map f,x≤K.length := by
    intro x m
    obtain ⟨_,_,_,hi,_,_⟩ := real.split_saved m
    exact hi
  exact ⟨run,⟨w,stable⟩,proof,receipts_persist v0 (List.prefix_append ..) fits⟩

theorem rank_archived_M (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B)) (vK : Valid (K++[q]))
    (left : Stable H) (right : Stable K) (saved : ∀ x∈Γ,L x) (rows : OnRows L B)
    (copied_eq : copied (K++[q])=some (K++B.map (mapRow f)))
    (caseM : Raw.case (K++[q])=.M)
    (real : Real Complete (Γ.map f) K)
    (cert : Block Complete Γ (H.length+1) ((finish (H++B)).drop H.length)) :
    Ranked (K++[q]) := by
  obtain ⟨run,_,certified,_⟩ := real.archived_M F old v vK left right saved rows copied_eq cert
  apply (ranked_iff_acc vK).mpr
  refine Acc.intro _ ?_
  rintro Y ⟨j,go⟩
  rw [step_M caseM run go]
  exact certified.base.2

#print axioms Real.archived_M
#print axioms rank_archived_M
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
