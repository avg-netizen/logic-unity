import LogicUnity.Lanes.AstraA6.OlderMixedArchiveTransitions

/-! Reduction of rank existence on an arbitrary actual mixed/stem
archive tape to its reachable empty base cuts. The local primitive
copy is exact; for a mixed return all original outer branches are
retained rather than sampling one finite prefix. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

structure MixedArchiveState (d n : ℕ) where
  base : WidthAnchorRun d n
  index : MixedArchiveIndex

namespace MixedArchiveState
variable {d n : ℕ}

def pattern (X : MixedArchiveState d n) : Pat :=
  ((X.base.appendMixedTape X.index.stored).anchorSite.walkPairWord X.index.live.word).olderStemCut X.index.live.stems

def Empty (X : MixedArchiveState d n) : Prop :=
  X.index.stored=[] ∧ X.index.live.word=[] ∧ X.index.live.stems=0

def Proper (X : MixedArchiveState d n) : Prop :=
  ∀ a∈X.index.stored,a.Proper

def Ranked (X : MixedArchiveState d n) : Prop := ∃ a, HasRankRaw X.pattern a

theorem pattern_case (X : MixedArchiveState d n) : Raw.case X.pattern=.limit :=
  EscapeSite.olderStemCut_case _ _

private def Return (p q : Pat) : Prop :=
  Raw.case p=.limit ∧ ∃ m fuel, (E p (m+1)).bind (moves fuel)=some q

private theorem Return.ranked {p q : Pat} (e : Return p q) (r : ∃ a, HasRankRaw p a) :
    ∃ a, HasRankRaw q a := by
  obtain ⟨lim,m,fuel,e⟩ := e
  obtain ⟨a,r⟩ := r
  obtain ⟨p',cp,mv⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨a',_,r'⟩ := below_E m lim cp r
  exact ⟨a',(moves_rank_iff mv).mp r'⟩

private theorem rank_from_choices {p : Pat} (lim : Raw.case p=.limit)
    (h : ∀ m, ∃ (q : Pat) (fuel : ℕ) (a : Ordinal.{0}),
      (E p (m+1)).bind (moves fuel)=some q ∧ HasRankRaw q a) :
    ∃ a, HasRankRaw p a := by
  classical
  have H (m : ℕ) : ∃ e a, E p (m+1)=some e ∧ HasRankRaw e a := by
    obtain ⟨q,fuel,a,mv,r⟩ := h m
    obtain ⟨e,cp,em⟩ := Option.bind_eq_some_iff.mp mv
    exact ⟨e,a,cp,(moves_rank_iff em).mpr r⟩
  choose e a K using H
  exact ⟨_,HasRankRaw.lim a e lim (fun m=>(K m).1) (fun m=>(K m).2)⟩

inductive Edge (X Y : MixedArchiveState d n) : Prop
  | stem (lt : Y.index.Below X.index) (shift : X.base.StemBaseOrbit Y.base)
      (out : Return X.pattern Y.pattern)
  | outer (lt : Y.index.Below X.index) (shift : X.base.StemBaseOrbit Y.base)
      (s : EscapeSite d n) (r : ℕ) (w : List ℕ) (k : ℕ)
      (out : Return X.pattern (s.outerPost r)) (branch : s.outerBranches r w k Y.pattern)

abbrev Reach (X Y : MixedArchiveState d n) : Prop := Relation.ReflTransGen Edge X Y

theorem Edge.ranked {X Y : MixedArchiveState d n} (e : X.Edge Y) (rk : X.Ranked) : Y.Ranked := by
  cases e with
  | stem _ _ mv=>exact mv.ranked rk
  | outer _ _ s r w k mv h=>exact (s.outerPost_rank_iff_branches r).mp (mv.ranked rk) w k _ h

theorem Reach.base_orbit {X Y : MixedArchiveState d n} (h : X.Reach Y) : X.base.StemBaseOrbit Y.base := by
  induction h with
  | refl=>exact .refl
  | tail _ step ih=>
    cases step with
    | stem _ orb _=>exact ih.trans orb
    | outer _ orb _ _ _ _ _ _=>exact ih.trans orb

/-- Propagate an invariant of the actual chart through both kinds of
pop. The coarse orbit relation alone forgets the carried prefix. -/
theorem ranked_iff_reachable_empty_of_invariant (X : MixedArchiveState d n) (p : X.Proper)
    {I : EscapeSite d n → Prop} (init : I X.base.site)
    (advance : ∀ (C : WidthAnchorRun d n) (k : ℕ), I C.site → I (C.after k).site) :
    X.Ranked ↔ ∀ Y, X.Reach Y → Y.Empty → I Y.base.site → Y.Ranked := by
  constructor
  · intro rank Y reach
    suffices H : Y.Ranked from fun _ _=>H
    induction reach with
    | refl=>exact rank
    | tail _ e ih=>exact e.ranked ih
  · have run (idx : MixedArchiveIndex) : ∀ X : MixedArchiveState d n, X.index=idx → X.Proper → I X.base.site →
        (∀ Y, X.Reach Y → Y.Empty → I Y.base.site → Y.Ranked) → X.Ranked := by
      induction idx using MixedArchiveIndex.below_wf.induction with
      | h idx ih=>
        intro X e positive inv H
        have go {Y : MixedArchiveState d n} (h : Y.index.Below X.index) (S : X.Edge Y)
            (pY : Y.Proper) (iy : I Y.base.site) : Y.Ranked :=
          ih Y.index (e ▸ h) Y rfl pY iy (fun Z rz zz=>H Z ((Relation.ReflTransGen.single S).trans rz) zz)
        rcases X with ⟨C,⟨w,⟨u,k⟩⟩⟩
        cases k with
        | zero=>
          rcases List.eq_nil_or_concat' u with rfl|⟨u,r,rfl⟩
          · rcases List.eq_nil_or_concat' w with rfl|⟨w,b,rfl⟩
            · exact H _ .refl ⟨rfl,rfl,rfl⟩ inv
            · have bp := positive b (by simp)
              have rest : ∀ z∈w, z.Proper := fun z h=>positive z (List.mem_append_left _ h)
              rcases b with ⟨v,k⟩
              let A : MixedArchiveState d n := ⟨C,⟨w++[ArchiveMark.mk v k],ArchiveMark.mk [] 0⟩⟩
              change ∃ a, HasRankRaw A.pattern a
              apply rank_from_choices (pattern_case A)
              intro m
              cases k with
              | succ k=>
                obtain ⟨B,orb,site,mv⟩ := C.mixedTape_popStem_origin w v k m
                have bi : I B.site := by
                  rw [←site]
                  apply advance
                  rw [WidthAnchorRun.appendMixedTape_site]
                  exact inv
                let Y : MixedArchiveState d n := ⟨B,⟨w,⟨v,k⟩⟩⟩
                have lt : Y.index.Below ⟨w++[⟨v,k+1⟩],⟨[],0⟩⟩ := .popStem w v k
                obtain ⟨a,rk⟩ := go (Y:=Y) lt (.stem lt orb ⟨pattern_case _,m,2^(m+1)+n,mv⟩) rest bi
                exact ⟨Y.pattern,2^(m+1)+n,a,mv,rk⟩
              | zero=>
                have ne : v≠[] := bp.resolve_right (by simp)
                obtain ⟨v,r,rfl⟩ := (List.eq_nil_or_concat' v).resolve_left ne
                obtain ⟨B,orb,site,mv⟩ := C.mixedTape_popOuter_origin w v r m
                have bi : I B.site := by
                  rw [←site]
                  apply advance
                  rw [WidthAnchorRun.appendMixedTape_site]
                  exact inv
                let t := (B.appendMixedTape w).anchorSite.walkPairWord v
                have R : ∃ a, HasRankRaw (t.outerPost r) a := by
                  apply (t.outerPost_rank_iff_branches r).mpr
                  intro s j q h
                  let Y : MixedArchiveState d n := ⟨B,⟨w,⟨v++s,j⟩⟩⟩
                  have eq : q=Y.pattern := by
                    rw [EscapeSite.outerBranches_cut h]
                    show (t.walkPairWord s).olderStemCut j=
                      ((B.appendMixedTape w).anchorSite.walkPairWord (v++s)).olderStemCut j
                    rw [EscapeSite.walkPairWord_append]
                  have lt : Y.index.Below ⟨w++[⟨v++[r],0⟩],⟨[],0⟩⟩ :=
                    .popOuter w v s r j (EscapeSite.outerBranches_small h)
                  have S := go (Y:=Y) lt
                    (.outer lt orb t r s j ⟨pattern_case _,m,2^(m+1)+olderWordFuel n r,mv⟩ (eq ▸ h)) rest bi
                  exact eq.symm ▸ S
                obtain ⟨a,rk⟩ := R
                exact ⟨_,2^(m+1)+olderWordFuel n r,a,mv,rk⟩
          · apply rank_from_choices (pattern_case ⟨C,⟨w,⟨u++[r],0⟩⟩⟩)
            intro m
            let q := (2:ℕ)^(m+1)-1
            let b : ArchiveMark := ⟨u++[r],0⟩
            let z := w++List.replicate q b
            let t := (C.appendMixedTape z).anchorSite.walkPairWord u
            have pZ : ∀ a∈z,a.Proper := by
              intro a ha
              rcases List.mem_append.mp ha with old|new
              · exact positive a old
              · obtain ⟨_,rfl⟩ := List.mem_replicate.mp new
                exact Or.inl (by simp [b])
            have mv := C.mixedTape_pushOuter w u r m
            have R : ∃ a, HasRankRaw (t.outerPost r) a := by
              apply (t.outerPost_rank_iff_branches r).mpr
              intro s j p h
              let Y : MixedArchiveState d n := ⟨C,⟨z,⟨u++s,j⟩⟩⟩
              have eq : p=Y.pattern := by
                rw [EscapeSite.outerBranches_cut h]
                show (t.walkPairWord s).olderStemCut j=
                  ((C.appendMixedTape z).anchorSite.walkPairWord (u++s)).olderStemCut j
                rw [EscapeSite.walkPairWord_append]
              have lt : Y.index.Below ⟨w,⟨u++[r],0⟩⟩ :=
                .pushOuter w u s r j q (EscapeSite.outerBranches_small h)
              have S := go (Y:=Y) lt
                (.outer lt .refl t r s j ⟨pattern_case _,m,olderWordFuel n r,mv⟩ (eq ▸ h)) pZ inv
              exact eq.symm ▸ S
            obtain ⟨a,rk⟩ := R
            exact ⟨_,olderWordFuel n r,a,mv,rk⟩
        | succ k=>
          apply rank_from_choices (pattern_case ⟨C,⟨w,⟨u,k+1⟩⟩⟩)
          intro m
          let q := (2:ℕ)^(m+1)-1
          let b : ArchiveMark := ⟨u,k+1⟩
          let z := w++List.replicate q b
          let Y : MixedArchiveState d n := ⟨C,⟨z,⟨u,k⟩⟩⟩
          have pZ : Y.Proper := by
            intro a ha
            rcases List.mem_append.mp ha with old|new
            · exact positive a old
            · obtain ⟨_,rfl⟩ := List.mem_replicate.mp new
              exact Or.inr (Nat.succ_pos k)
          have lt : Y.index.Below ⟨w,⟨u,k+1⟩⟩ := .pushStem w u k q
          have mv := C.mixedTape_pushStem w u k m
          obtain ⟨a,rk⟩ := go (Y:=Y) lt (.stem lt .refl ⟨pattern_case _,m,n,mv⟩) pZ inv
          exact ⟨Y.pattern,n,a,mv,rk⟩
    exact run X.index X rfl p init

theorem ranked_iff_reachable_empty (X : MixedArchiveState d n) (p : X.Proper) :
    X.Ranked ↔ ∀ Y, X.Reach Y → Y.Empty → Y.Ranked := by
  simpa using X.ranked_iff_reachable_empty_of_invariant p (I:=fun _=>True)
    trivial (fun _ _ _=>trivial)

end MixedArchiveState
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.MixedArchiveState.ranked_iff_reachable_empty
