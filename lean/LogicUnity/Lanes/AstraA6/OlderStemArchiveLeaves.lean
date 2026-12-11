import LogicUnity.Lanes.AstraA6.OlderStemArchivePush

/-! Pure outer stem eliminations append the exact word of archived
instructions. This is a statement about every actual reachable leaf,
not only a particular sequence of positive choices. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem WidthAnchorRun.olderStemLeaves_stemArchive {d n : ℕ}
    (C : WidthAnchorRun d n) (k : ℕ) {u : EscapeSite d n}
    (H : u∈C.anchorSite.olderStemLeaves k) :
    ∃ w : List ℕ, (∀ r∈w,0<r) ∧ (0<k→w≠[]) ∧ u=(C.appendStemArchive w).anchorSite := by
  induction k generalizing C with
  | zero=>
    obtain rfl : u=C.anchorSite := H
    have same : C.appendStemArchive []=C := by
      apply WidthAnchorRun.same_site_tail (A:=C.appendStemArchive []) (B:=C) rfl
      simp [WidthAnchorRun.appendStemArchive,stemArchiveRows]
    exact ⟨[],by simp,by omega,congrArg WidthAnchorRun.anchorSite same.symm⟩
  | succ k ih=>
    obtain ⟨m,t,⟨_,q,e,mv⟩,leaf⟩ := H
    let r := (2:ℕ)^(m+1)-1
    let w := List.replicate r (k+1)
    let Y := C.appendStemArchive w
    have Z := C.stemArchive_push_normalizes k m
    change (E (C.anchorSite.olderStemCut (k+1)) (m+1)).bind (moves n)=some (Y.anchorSite.olderStemCut k) at Z
    rw [e,Option.bind_some] at Z
    have same : t=Y.anchorSite :=
      (EscapeSite.olderStemCut_injective k) (Option.some.inj (mv.symm.trans Z))
    rw [same] at leaf
    obtain ⟨z,pz,_,res⟩ := ih Y leaf
    refine ⟨w++z,?_,?_,?_⟩
    · intro j h
      rcases List.mem_append.mp h with h|h
      · have E : j=k+1 := (List.mem_replicate.mp h).2
        omega
      · exact pz j h
    · intro _ empty
      have W : w.length=0 := congrArg List.length (List.append_eq_nil_iff.mp empty).1
      have rp : 0<r := by
        dsimp [r]
        rw [pow_succ]
        have : 0<(2:ℕ)^m := by positivity
        omega
      simp only [w,List.length_replicate] at W
      omega
    · rw [←C.appendStemArchive_append w z]
      exact res

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.olderStemLeaves_stemArchive
