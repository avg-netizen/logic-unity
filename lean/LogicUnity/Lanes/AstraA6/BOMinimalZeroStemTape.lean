import LogicUnity.Lanes.AstraA6.OlderZeroArchiveCopies
import LogicUnity.Lanes.AstraA6.OlderZeroStemRank
import LogicUnity.Lanes.AstraA6.BOMinimalZeroResiduals

/-! On the actual final mixed-zero step, account for all copies of
the zero pair and all subsequent stems on one decreasing tape.
The remaining base cuts precede that entire last mixed step. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

theorem WidthAnchorRun.zeroStemWord_of_positive_stems {d n : ℕ} (C : WidthAnchorRun d n)
    (w : List ℕ) (pos : ∀ k∈w,0<k) :
    C.appendZeroStemWord (w.map fun k=>.stems (k-1))=C.appendStemArchive w := by
  induction w generalizing C with
  | nil=>
    apply WidthAnchorRun.same_site_tail (A:=C) (B:=C.appendStemArchive []) rfl
    simp [WidthAnchorRun.appendStemArchive,stemArchiveRows]
  | cons k w ih=>
    have K : k-1+1=k := by have := pos k (by simp); omega
    change (C.appendStemArchive [k-1+1]).appendZeroStemWord (w.map fun k=>.stems (k-1))=_
    rw [K,ih _ (fun k h=>pos k (List.mem_cons_of_mem _ h)),C.appendStemArchive_append]
    rfl

theorem EscapeSite.mixedCoreStep_final_zeroStemTape {d n : ℕ} {s x : EscapeSite d n}
    (A : s.FinalWidthAnchor) (H : s.MixedCoreStep [] 0 x []) :
    ∃ (D : WidthAnchorRun d n) (w : List ZeroStemEntry), s=D.anchorSite ∧
      w≠[] ∧ x=(D.appendZeroStemWord w).anchorSite := by
  obtain ⟨m,v,q,tail,k,p,_,_,e,mv,_,he,leaf⟩ := H
  have empty : tail=[] := by simpa using he.symm
  subst tail
  obtain ⟨D,sd⟩ := s.finalWidthAnchor_eq_anchorSite A
  let r := (2:ℕ)^(m+1)-1
  let C := D.appendZeroArchives r
  have F := D.zeroOuter_copy_normalizes m
  change (E ((D.anchorSite.walkPairWord [0]).olderStemCut 0) (m+1)).bind (moves (n+1))=
    some C.anchorSite.anchorTerminal at F
  change E ((s.walkPairWord [0]).olderStemCut 0) (m+1)=some q at e
  rw [←sd,e,Option.bind_some] at F
  have uv : C.anchorSite=v := EscapeSite.outerPost_injective 0 (Option.some.inj (F.symm.trans mv))
  simp only [EscapeSite.walkPairWord_nil] at leaf
  rw [←uv] at leaf
  obtain ⟨w,pos,_,form⟩ := C.olderStemLeaves_stemArchive k leaf
  refine ⟨D,List.replicate r .zeroPair++w.map (fun k=>.stems (k-1)),sd,?_,?_⟩
  · intro h
    have z := (List.append_eq_nil_iff.mp h).1
    have ell := congrArg List.length z
    have rp : 0<r := by
      dsimp [r]
      rw [pow_succ]
      have H : 0<(2:ℕ)^m := by positivity
      omega
    simp only [List.length_replicate,List.length_nil] at ell
    omega
  · rw [form,D.appendZeroStemWord_append,C.zeroStemWord_of_positive_stems w pos]

theorem MixedBareReach.final_zeroStemTape {d n : ℕ} {s z : EscapeSite d n} {w : List ℕ}
    (H : MixedBareReach s w z) (B : EntriesBounded s.pre) (A : s.FinalWidthAnchor) (ne : w≠[]) :
    ∃ (D : WidthAnchorRun d n) (w : List ZeroStemEntry), w≠[] ∧ z=(D.appendZeroStemWord w).anchorSite := by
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
      obtain ⟨D,w,_,ne,shape⟩ := EscapeSite.mixedCoreStep_final_zeroStemTape A S
      exact ⟨D,w,ne,zx.trans shape⟩
    · exact ih (EscapeSite.mixedCoreStep_bounded S)
        (EscapeSite.mixedCoreStep_controlled_copy B finalWidthAnchor_controlledCopyInvariant A S) nz

def EscapeSite.EarlierBareZeroStemTapes {d n : ℕ} (s : EscapeSite d n) (r : ℕ) : Prop :=
  ∀ w k, (s.walkPairWord w).olderStemCut k∈s.pairLinkReturns r →
    ∀ y∈(s.walkPairWord w).olderStemLeaves k,
      ∀ v : EscapeSite d n, EntriesBounded v.pre → y=v.walkPairWord w →
        ∀ z, MixedBareReach v w z →
          ∃ X : ZeroStemState d n, X.index.stored≠[] ∧ z.olderStemCut 0=X.pattern ∧
            ((∃ a, HasRankRaw (z.olderStemCut 0) a) ↔ ∀ Y, X.Reach Y → Y.Empty → Y.Ranked)

theorem EscapeSite.earlierBare_zeroStemTapes {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (A : s.FinalWidthAnchor) (r : ℕ) :
    s.EarlierBareZeroStemTapes r := by
  intro w k mem y hy v bv eq z reach
  have ne := s.pairLinkReturns_word_nonempty mem
  obtain ⟨u,_,au,ue⟩ := (s.walkPairWord w).olderStemLeaves_controlled_copy
    (s.walkPairWord_bound B w) finalWidthAnchor_controlledCopyInvariant ⟨s,B,A,rfl⟩ hy
  have vu := EscapeSite.walkPairWord_injective w (eq.symm.trans ue)
  obtain ⟨C,ws,wne,form⟩ := reach.final_zeroStemTape bv (vu.symm ▸ au) ne
  let X : ZeroStemState d n := ⟨C,⟨ws,0⟩⟩
  have pat : z.olderStemCut 0=X.pattern := by rw [form]; rfl
  refine ⟨X,wne,pat,?_⟩
  rw [pat]
  exact X.ranked_iff_reachable_empty

theorem firstLimitNormalizedEscapeChild_minimal_zeroStemTapes
    (n m : ℕ) (c : WindowChoices (windowWidthIndex m)) (j : ℕ) :
    ∃ (d : ℕ) (X : WidthState d n),
      firstLimitNormalizedEscapeChild n m c (j+1)=X.1.pattern (widthWord 1 X.2) ∧
      EntriesBounded X.1.pre ∧
      ∀ Y, WidthPath X Y → Y.2=[] →
        Y.1.afterAnchor 1=Y.1.advanceAnchor 1 ∧ ∀ r, Y.1.EarlierBareZeroStemTapes r := by
  obtain ⟨d,X,e,b,H⟩ := firstLimitNormalizedEscapeChild_minimal_width_anchor n m c j
  refine ⟨d,X,e,b,fun Y path empty=>?_⟩
  obtain ⟨same,A⟩ := H Y path empty
  have B := path.endBound b
  have initial : Y.1.FinalWidthAnchor := A [] 0 Y.1 (by simp [EscapeSite.olderStemLeaves])
    Y.1 B (by simp) Y.1 (MixedBareReach.stop rfl)
  exact ⟨same,fun r=>Y.1.earlierBare_zeroStemTapes B initial r⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.firstLimitNormalizedEscapeChild_minimal_zeroStemTapes
