import LogicUnity.Lanes.AstraA6.OlderStemArchivePush

/-! The pure stem archive is well-founded relative to the ranked
rebases of its older mixed base. The finite stem run and its
archived copies are not independent rank obligations. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

private theorem rank_of_normalized_choices {p : Pat} (lim : Raw.case p=.limit)
    (H : ∀ m, ∃ (e q : Pat) (fuel : ℕ) (a : Ordinal),
      E p (m+1)=some e ∧ moves fuel e=some q ∧ HasRankRaw q a) :
    ∃ a, HasRankRaw p a := by
  classical
  have J (m : ℕ) : ∃ e a, E p (m+1)=some e ∧ HasRankRaw e a := by
    obtain ⟨e,q,fuel,a,cp,mv,r⟩ := H m
    exact ⟨e,a,cp,(moves_rank_iff mv).mpr r⟩
  choose e a K using J
  exact ⟨_,HasRankRaw.lim a e lim (fun m=>(K m).1) (fun m=>(K m).2)⟩

theorem WidthAnchorRun.stemArchive_rank_of_baseOrbit {d n : ℕ} (C : WidthAnchorRun d n)
    (base : ∀ B : WidthAnchorRun d n, C.StemBaseOrbit B →
      ∃ a, HasRankRaw (B.anchorSite.olderStemCut 0) a) :
    ∀ (B : WidthAnchorRun d n) (w : List ℕ) (k : ℕ),
      C.StemBaseOrbit B → (∀ r∈w,0<r) →
      ∃ a, HasRankRaw ((B.appendStemArchive w).anchorSite.olderStemCut k) a := by
  let P (x : StemArchiveIndex) : Prop :=
    ∀ B : WidthAnchorRun d n, C.StemBaseOrbit B → (∀ r∈x.stored,0<r) →
      ∃ a, HasRankRaw ((B.appendStemArchive x.stored).anchorSite.olderStemCut x.live) a
  have run (x : StemArchiveIndex) : P x := by
    induction x using StemArchiveIndex.below_wf.induction with
    | h x ih=>
      intro B orbit positive
      rcases x with ⟨w,k⟩
      change (∀ r∈w,0<r) at positive
      change ∃ a, HasRankRaw ((B.appendStemArchive w).anchorSite.olderStemCut k) a
      cases k with
      | zero=>
        rcases List.eq_nil_or_concat' w with rfl|⟨w,r,rfl⟩
        · have same : B.appendStemArchive []=B := by
            apply WidthAnchorRun.same_site_tail (A:=B.appendStemArchive []) (B:=B) rfl
            simp [WidthAnchorRun.appendStemArchive,stemArchiveRows]
          rw [same]
          exact base B orbit
        · have pos : 0<r := positive r (by simp)
          obtain ⟨j,rfl⟩ : ∃ j, r=j+1 := ⟨r-1,by omega⟩
          apply rank_of_normalized_choices ((B.appendStemArchive (w++[j+1])).anchorSite.olderStemCut_case 0)
          intro m
          obtain ⟨D,reach,step⟩ := B.stemArchive_pop_normalizes w j m
          obtain ⟨e,cp,mv⟩ := Option.bind_eq_some_iff.mp step
          have desc : (StemArchiveIndex.mk w j).Below ⟨w++[j+1],0⟩ :=
            StemArchiveIndex.Below.pop w j
          obtain ⟨a,rank⟩ := ih _ desc D (orbit.trans reach)
            (fun i hi=>positive i (List.mem_append_left _ hi))
          exact ⟨e,_,2^(m+1)+n,a,cp,mv,rank⟩
      | succ k=>
        apply rank_of_normalized_choices ((B.appendStemArchive w).anchorSite.olderStemCut_case (k+1))
        intro m
        let q := (2:ℕ)^(m+1)-1
        let x := w++List.replicate q (k+1)
        have pos : ∀ r∈x,0<r := by
          intro r h
          rcases List.mem_append.mp h with old|added
          · exact positive r old
          · rcases List.mem_replicate.mp added with ⟨_,rfl⟩
            exact Nat.succ_pos k
        have desc : (StemArchiveIndex.mk x k).Below ⟨w,k+1⟩ :=
          StemArchiveIndex.Below.push w k q
        obtain ⟨a,rank⟩ := ih _ desc B orbit pos
        have H := (B.appendStemArchive w).stemArchive_push_normalizes k m
        change (E ((B.appendStemArchive w).anchorSite.olderStemCut (k+1)) (m+1)).bind (moves n)=
          some (((B.appendStemArchive w).appendStemArchive (List.replicate q (k+1))).anchorSite.olderStemCut k) at H
        rw [B.appendStemArchive_append] at H
        obtain ⟨e,cp,mv⟩ := Option.bind_eq_some_iff.mp H
        exact ⟨e,_,n,a,cp,mv,rank⟩
  intro B w k orbit pos
  exact run ⟨w,k⟩ B orbit pos

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.stemArchive_rank_of_baseOrbit
