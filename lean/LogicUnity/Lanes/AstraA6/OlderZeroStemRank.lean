import LogicUnity.Lanes.AstraA6.OlderZeroStemTransitions

/-! The combined zero-pair and stem phase is well-founded on raw
routes, including the second limit choice after each zero pop. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

structure ZeroStemState (d n : ℕ) where
  base : WidthAnchorRun d n
  index : ZeroStemIndex

namespace ZeroStemState
variable {d n : ℕ}

def pattern (X : ZeroStemState d n) : Pat :=
  (X.base.appendZeroStemWord X.index.stored).anchorSite.olderStemCut X.index.live

def Empty (X : ZeroStemState d n) : Prop :=
  X.index.stored=[] ∧ X.index.live=0

def Ranked (X : ZeroStemState d n) : Prop :=
  ∃ a, HasRankRaw X.pattern a

private def Return (p q : Pat) : Prop :=
  Raw.case p=.limit ∧ ∃ m fuel, (E p (m+1)).bind (moves fuel)=some q

private theorem Return.ranked {p q : Pat} (e : Return p q) (r : ∃ a, HasRankRaw p a) :
    ∃ a, HasRankRaw q a := by
  obtain ⟨lim,m,fuel,e⟩ := e
  obtain ⟨a,r⟩ := r
  obtain ⟨p',cp,mv⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨a',_,r'⟩ := below_E m lim cp r
  exact ⟨a',(moves_rank_iff mv).mp r'⟩

private theorem ranks_of_choices {p : Pat} (lim : Raw.case p=.limit)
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

inductive Edge (X Y : ZeroStemState d n) : Prop
  | one (lt : Y.index.Below X.index) (orbit : X.base.StemBaseOrbit Y.base)
      (first : Return X.pattern Y.pattern)
  | two (lt : Y.index.Below X.index) (orbit : X.base.StemBaseOrbit Y.base) (q : Pat)
      (first : Return X.pattern q) (second : Return q Y.pattern)

abbrev Reach (X Y : ZeroStemState d n) : Prop := Relation.ReflTransGen Edge X Y

theorem pattern_case (X : ZeroStemState d n) : Raw.case X.pattern=.limit :=
  (X.base.appendZeroStemWord X.index.stored).anchorSite.olderStemCut_case X.index.live

theorem Edge.ranked {X Y : ZeroStemState d n} (h : X.Edge Y) (r : X.Ranked) : Y.Ranked := by
  cases h with
  | one _ _ e=>exact e.ranked r
  | two _ _ _ e t=>exact t.ranked (e.ranked r)

theorem Reach.base_orbit {X Y : ZeroStemState d n} (h : X.Reach Y) : X.base.StemBaseOrbit Y.base := by
  induction h with
  | refl=>exact .refl
  | tail _ step ih=>
    cases step with
    | one _ orb _=>exact ih.trans orb
    | two _ orb _ _ _=>exact ih.trans orb

theorem ranked_iff_reachable_empty (X : ZeroStemState d n) :
    X.Ranked ↔ ∀ Y, X.Reach Y → Y.Empty → Y.Ranked := by
  constructor
  · intro rank Y reach
    suffices H : Y.Ranked from fun _=>H
    induction reach with
    | refl=>exact rank
    | tail _ e ih=>exact e.ranked ih
  · have run (idx : ZeroStemIndex) : ∀ X : ZeroStemState d n, X.index=idx →
        (∀ Y, X.Reach Y → Y.Empty → Y.Ranked) → X.Ranked := by
      induction idx using ZeroStemIndex.below_wf.induction with
      | h idx ih=>
        intro X e H
        have descend {Y : ZeroStemState d n} (h : Y.index.Below X.index) (S : X.Edge Y) : Y.Ranked :=
          ih Y.index (e ▸ h) Y rfl (fun Z rz zz=>H Z ((Relation.ReflTransGen.single S).trans rz) zz)
        rcases X with ⟨C,⟨w,k⟩⟩
        cases k with
        | zero=>
          rcases List.eq_nil_or_concat' w with rfl|⟨w,a,rfl⟩
          · exact H _ .refl ⟨rfl,rfl⟩
          · apply ranks_of_choices (pattern_case ⟨C,⟨w++[a],0⟩⟩)
            intro m
            cases a with
            | stems k=>
              obtain ⟨B,orb,mv⟩ := C.zeroStem_popStem w k m
              let Y : ZeroStemState d n := ⟨B,⟨w,k⟩⟩
              have lt : Y.index.Below ⟨w++[.stems k],0⟩ := .popStem w k
              obtain ⟨a,r⟩ := descend (Y:=Y) lt (.one lt orb ⟨pattern_case _,m,2^(m+1)+n,mv⟩)
              exact ⟨Y.pattern,2^(m+1)+n,a,mv,r⟩
            | zeroPair=>
              obtain ⟨B,orb,mv,J⟩ := C.zeroStem_popZero w m
              let q := (B.appendZeroStemWord w).anchorSite.anchorTerminal
              have lim : Raw.case q=.limit := (B.appendZeroStemWord w).anchorSite.anchorTerminal_case
              have R : ∃ a, HasRankRaw q a := by
                apply ranks_of_choices lim
                intro j
                let k := (2:ℕ)^(j+1)-1
                let Y : ZeroStemState d n := ⟨B,⟨w,k⟩⟩
                have lt : Y.index.Below ⟨w++[.zeroPair],0⟩ := .popZero w k
                obtain ⟨a,r⟩ := descend (Y:=Y) lt
                  (.two lt orb q ⟨pattern_case _,m,2^(m+1)+(n+1),mv⟩ ⟨lim,j,n,J j⟩)
                exact ⟨Y.pattern,n,a,J j,r⟩
              obtain ⟨a,r⟩ := R
              exact ⟨q,2^(m+1)+(n+1),a,mv,r⟩
        | succ k=>
          apply ranks_of_choices (pattern_case ⟨C,⟨w,k+1⟩⟩)
          intro m
          let q := (2:ℕ)^(m+1)-1
          let Y : ZeroStemState d n := ⟨C,⟨w++List.replicate q (.stems k),k⟩⟩
          have lt : Y.index.Below ⟨w,k+1⟩ := .push w k q
          have mv := C.zeroStem_push w k m
          obtain ⟨a,r⟩ := descend (Y:=Y) lt (.one lt .refl ⟨pattern_case _,m,n,mv⟩)
          exact ⟨Y.pattern,n,a,mv,r⟩
    exact run X.index X rfl

end ZeroStemState
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.ZeroStemState.ranked_iff_reachable_empty
