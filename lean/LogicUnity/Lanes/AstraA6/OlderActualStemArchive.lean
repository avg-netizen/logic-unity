import LogicUnity.Lanes.AstraA6.OlderStemArchiveLeaves
import LogicUnity.Lanes.AstraA6.OlderPairReturnsNonempty
import LogicUnity.Lanes.AstraA6.BOMinimalAnchorLimits

/-! On an actual mixed reduction, a final step to the empty word
starts at the single zero block. Its final leaves therefore carry a
nonempty pure-stem archive beyond their older mixed prefix. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem EscapeSite.finalWidthAnchor_eq_anchorSite {d n : ℕ} (s : EscapeSite d n)
    (A : s.FinalWidthAnchor) : ∃ C : WidthAnchorRun d n, s=C.anchorSite := by
  obtain ⟨u,T,h,same,even,legal⟩ := A
  let C : WidthAnchorRun d n := ⟨u,T,even,h ▸ legal⟩
  have pre : s.pre=C.input 1 := by
    change s.pre=C.input (0+1)
    rw [C.input_succ,same,h]
    simp [C,WidthAnchorRun.cut,WidthAnchorRun.input,WidthAnchorRun.body,WidthAnchorRun.anchors,templateBlocks]
  exact ⟨C,EscapeSite.ext_pre_h (s:=s) (t:=C.anchorSite) pre h⟩

theorem EscapeSite.mixedCoreStep_final_stem_archive {d n : ℕ} {s x : EscapeSite d n}
    (B : EntriesBounded s.pre) (A : s.FinalWidthAnchor) (H : s.MixedCoreStep [] 0 x []) :
    ∃ (C : WidthAnchorRun d n) (w : List ℕ), w≠[] ∧ (∀ r∈w,0<r) ∧
      x=(C.appendStemArchive w).anchorSite := by
  obtain ⟨m,v,q,tail,k,p,bv,bx,e,mv,branch,he,leaf⟩ := H
  have empty : tail=[] := by simpa using he.symm
  subst tail
  have pk := EscapeSite.outerBranches_stems_pos branch
  obtain ⟨u,bu,ua,q',eq,mv'⟩ := s.walkPairWord_outer_controlled_child B
    finalWidthAnchor_controlledCopyInvariant A [] 0 m
  obtain rfl : q'=q := Option.some.inj (eq.symm.trans e)
  have uv := EscapeSite.outerPost_injective 0 (Option.some.inj (mv'.symm.trans mv))
  simp only [EscapeSite.walkPairWord_nil] at uv leaf
  obtain ⟨C,cu⟩ := u.finalWidthAnchor_eq_anchorSite ua
  rw [←uv,cu] at leaf
  obtain ⟨w,h,wne,form⟩ := C.olderStemLeaves_stemArchive k leaf
  exact ⟨C,w,wne pk,h,form⟩

theorem MixedBareReach.final_stem_archive {d n : ℕ} {s z : EscapeSite d n} {w : List ℕ}
    (H : MixedBareReach s w z) (B : EntriesBounded s.pre) (A : s.FinalWidthAnchor) (ne : w≠[]) :
    ∃ (C : WidthAnchorRun d n) (w : List ℕ), w≠[] ∧ (∀ r∈w,0<r) ∧
      z=(C.appendStemArchive w).anchorSite := by
  induction H with
  | stop empty=>exact False.elim (ne empty)
  | @step s w x next z h rest ih=>
    obtain ⟨p,r,rfl⟩ := (List.eq_nil_or_concat' w).resolve_left ne
    have S := (s.mixedNext_snoc x p next r).mp h
    by_cases nz : next=[]
    · subst next
      obtain ⟨hp,hr⟩ := EscapeSite.mixedCoreStep_empty_next S
      rw [hp,hr] at S
      have zx : z=x := by
        cases rest with
        | stop _=>rfl
        | step hd _=>exact False.elim hd
      rw [zx]
      exact EscapeSite.mixedCoreStep_final_stem_archive B A S
    · exact ih (EscapeSite.mixedCoreStep_bounded S)
        (EscapeSite.mixedCoreStep_controlled_copy B finalWidthAnchor_controlledCopyInvariant A S) nz

def EscapeSite.EarlierBareStemArchives {d n : ℕ} (s : EscapeSite d n) (r : ℕ) : Prop :=
  ∀ w k, (s.walkPairWord w).olderStemCut k∈s.pairLinkReturns r →
    ∀ y∈(s.walkPairWord w).olderStemLeaves k,
      ∀ v : EscapeSite d n, EntriesBounded v.pre → y=v.walkPairWord w →
        ∀ z, MixedBareReach v w z →
          ∃ (C : WidthAnchorRun d n) (w' : List ℕ), w'≠[] ∧ (∀ r∈w',0<r) ∧
            z=(C.appendStemArchive w').anchorSite

theorem EscapeSite.earlierBare_stem_archives {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (A : s.FinalWidthAnchor) (r : ℕ) :
    s.EarlierBareStemArchives r := by
  intro w k mem y hy v bv eq z reach
  have ne := s.pairLinkReturns_word_nonempty mem
  obtain ⟨u,_,au,ue⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
    (s.walkPairWord_bound B w) finalWidthAnchor_controlledCopyInvariant ⟨s,B,A,rfl⟩ hy
  have vu := EscapeSite.walkPairWord_injective w (eq.symm.trans ue)
  exact reach.final_stem_archive bv (vu.symm ▸ au) ne

theorem firstLimitNormalizedEscapeChild_minimal_stem_archives
    (n m : ℕ) (c : WindowChoices (windowWidthIndex m)) (j : ℕ) :
    ∃ (d : ℕ) (X : WidthState d n),
      firstLimitNormalizedEscapeChild n m c (j+1)=X.1.pattern (widthWord 1 X.2) ∧
      EntriesBounded X.1.pre ∧
      ∀ Y, WidthPath X Y → Y.2=[] →
        Y.1.afterAnchor 1=Y.1.advanceAnchor 1 ∧ ∀ r, Y.1.EarlierBareStemArchives r := by
  obtain ⟨d,X,e,b,H⟩ := firstLimitNormalizedEscapeChild_minimal_width_anchor n m c j
  refine ⟨d,X,e,b,fun Y path empty=>?_⟩
  obtain ⟨same,A⟩ := H Y path empty
  have B := path.endBound b
  have initial : Y.1.FinalWidthAnchor := A [] 0 Y.1 (by simp [EscapeSite.olderStemLeaves])
    Y.1 B (by simp) Y.1 (MixedBareReach.stop rfl)
  exact ⟨same,fun r=>Y.1.earlierBare_stem_archives B initial r⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.MixedBareReach.final_stem_archive

#print axioms LogicUnity.Lanes.AstraA6.firstLimitNormalizedEscapeChild_minimal_stem_archives
