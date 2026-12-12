import LogicUnity.Lanes.AstraA6.FourDescent
import LogicUnity.Lanes.AstraA6.FourArchive

/-! The unbounded return is localized at the nonminimal branch.
After that branch even the active span decreases strictly. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

namespace FossilPacketMode

variable {d n : ℕ}

theorem after_side_four {s t : EscapeSite d n} {j : ℕ} (exit : s.SideExit j t)
    {g : FossilPacketMode} {u : EscapeSite d n}
    (path : Relation.ReflTransGen FourStep (g,u) (.anchors,t)) :
    g = .anchors ∧ u.activeSuitable = 0 := by
  have mono {x y : FossilPacketMode × EscapeSite d n}
      (q : Relation.ReflTransGen FourStep y x) :
      (fourMeasure y).1 ≤ (fourMeasure x).1 := by
    induction q with
    | refl => exact le_rfl
    | tail _ e ih =>
      apply ih.trans
      rcases Prod.lex_def.mp e.decreases with lt | ⟨eq,_⟩
      · exact lt.le
      · exact eq.le
  have H := mono path
  cases g <;> simp [fourMeasure,budget,exit.shape.2.1] at H ⊢
  omega

theorem span_after_side {s t : EscapeSite d n} {j : ℕ} (exit : s.SideExit j t)
    {g f : FossilPacketMode} {u v : EscapeSite d n}
    (path : Relation.ReflTransGen FourStep (g,u) (.anchors,t))
    (step : FourStep (f,v) (g,u)) : v.v-v.h < u.v-u.h := by
  obtain ⟨rfl,hu⟩ := after_side_four exit path
  obtain ⟨rfl,hv⟩ := after_side_four exit (path.head step)
  have h := Prod.lex_def.mp step.decreases
  simp only [fourMeasure,budget,hu,hv] at h
  omega

/-- In anchor mode the three-row cap cannot be reduced by this relation. -/
theorem cap_stops (g : FossilPacketMode) (s : EscapeSite d n) :
    ¬ Exposed (g.cap s) ∧ ¬ (g.cap s).FourSpine := by
  refine ⟨g.cap_unexposed s,?_⟩
  rintro ⟨u,k,_,a⟩
  have len : (g.cap s).activeRows.length=3 := by
    rw [EscapeSite.activeRows,List.length_drop,←Nat.add_sub_cancel (g.cap s).pre.length 1,
      (g.cap s).size,g.cap_h,g.cap_v]
    have := s.hv
    omega
  rcases a with e|e <;> rw [e,List.length_map] at len <;> (change 4=3 at len; omega)

/-- Exact terminal tests after one of the two four-row returns. The
unbounded side cones occur only on the shifted branch. -/
def SideLeaves (a : EscapeSite d n) : Prop :=
  ∀ j t, a.SideExit j t → ∀ u : EscapeSite d n,
    Relation.ReflTransGen FourStep (.anchors,u) (.anchors,t) →
    ¬ Exposed u → ¬ u.FourSpine → u.activeSuitable = 0 → anchors.Ranked u

theorem gap_rank_iff_leaves (a : EscapeSite d n) (b : EntriesBounded a.pre) :
    gapThree.Ranked a ↔ anchors.Ranked a ∧ SideLeaves a := by
  rw [ranked_split]
  constructor
  · rintro ⟨side,r⟩
    refine ⟨r,?_⟩
    intro j t ex u path ne nf _
    have rt := (a.nonminimal_rank_iff b j).mp (side j) t ex
    exact (ranked_iff_beyond_four _ _ ex.shape.1).mp rt u path ne nf
  · rintro ⟨r,leaves⟩
    refine ⟨?_,r⟩
    intro j
    apply (a.nonminimal_rank_iff b j).mpr
    intro t ex
    apply (ranked_iff_beyond_four _ _ ex.shape.1).mpr
    intro u path ne nf
    exact leaves j t ex u path ne nf (after_side_four ex path).2

/-- The predecessor retains the original external owner. The new cap
strictly increases the internal owner and includes the entire initial
four-row site in its carried prefix. -/
theorem four_rank_iff_leaves {s t : EscapeSite d n} {five : Bool}
    (F : s.FourFrom t five) (B : EntriesBounded t.pre) :
    let g := fourMode five
    let fuel := if five then 1+(n+1) else 2+n+1
    anchors.Ranked t ↔ ∀ z, t.BareExit z → ∀ m, ∃ v : EscapeSite d n,
      EntriesBounded v.pre ∧ v.h = s.h ∧ t.pre <+: v.pre ∧ z.pre <+: v.pre ∧
      t.h < (g.cap v).h ∧ (g.cap v).h = z.h+4*(2^(m+1)-1) ∧
      (E (z.olderStemCut 0) (m+1)).bind (moves fuel) = some (g.continuation (g.cap v)) ∧
      anchors.Ranked (g.cap v) ∧ (five = true → SideLeaves (g.cap v)) := by
  dsimp only
  have ret := F.rank_iff_bare_children B
  dsimp only at ret
  rw [ret]
  constructor
  · intro r z ex m
    obtain ⟨v,bv,hv,pre,last,e,h⟩ := r z ex m
    obtain ⟨_,_,p,hz⟩ := F.bareExit B ex
    refine ⟨v,bv,hv,p.trans pre,pre,?_,last,e,?_⟩
    · change t.h < ((if five then gapThree else anchors).cap v).h
      rw [last,pow_succ]
      have := Nat.two_pow_pos m
      omega
    · cases five
      · exact ⟨h,by simp⟩
      · have a := (gap_rank_iff_leaves (gapThree.cap v) (gapThree.push_bound v bv)).mp h
        exact ⟨a.1,fun _ => a.2⟩
  · intro r z ex m
    obtain ⟨v,bv,hv,_,pre,_,last,e,h,side⟩ := r z ex m
    refine ⟨v,bv,hv,pre,last,e,?_⟩
    cases five
    · exact h
    · exact (gap_rank_iff_leaves (gapThree.cap v) (gapThree.push_bound v bv)).mpr ⟨h,side rfl⟩

/-- The four initial rows of a side exit remain together until the
entire pure spine normalizes. The owner shifts with these rows. -/
def PureLead (t : EscapeSite d n) : Prop :=
  ∃ (s : EscapeSite d n) (k : ℕ), t.h = s.v+k ∧
    s.pureAnchorSpine.map (mapRow (sh s.v k)) <+: t.activeRows

private theorem PureLead.shift {t u : EscapeSite d n} (h : PureLead t) (a : t.ActiveShift u) :
    PureLead u := by
  obtain ⟨s,k,hk,p⟩ := h
  obtain ⟨j,hj,e⟩ := a
  have eq : sh t.h j ∘ sh s.v k = sh s.v (k+j) := by
    funext x
    simp only [Function.comp_apply,sh]
    split_ifs <;> omega
  refine ⟨s,k+j,by omega,?_⟩
  rw [e]
  have q := p.map (mapRow (sh t.h j))
  rw [List.map_map] at q
  have m : mapRow (sh t.h j) ∘ mapRow (sh s.v k) = mapRow (sh s.v (k+j)) := by
    funext x
    simp [mapRow,List.map_map,eq]
  rwa [m] at q

private theorem PureLead.pop {u : EscapeSite d n} (h : PureLead (anchors.push u)) :
    PureLead u := by
  obtain ⟨s,k,hk,p⟩ := h
  rw [EscapeSite.activeRows_push] at p
  refine ⟨s,k,hk,List.prefix_of_prefix_length_le p (List.prefix_append ..) ?_⟩
  rw [List.length_map]
  change 4 ≤ u.activeRows.length
  have pos : 0 < u.activeRows.length := by
    rw [EscapeSite.activeRows,List.length_drop]
    have := u.size
    have := u.hv
    have := u.dh
    omega
  have tags := p.map Prod.snd
  rw [List.map_append] at tags
  change [3,1,1,1] <+: u.activeRows.map Prod.snd ++ [3,1,1] at tags
  have len : (u.activeRows.map Prod.snd).length = u.activeRows.length := List.length_map _
  generalize u.activeRows.map Prod.snd = xs at len tags
  rw [List.prefix_iff_eq_take] at tags
  cases xs with
  | nil => simp at len; omega
  | cons a xs =>
    cases xs with
    | nil => simp at tags
    | cons b xs =>
      cases xs with
      | nil => simp at tags
      | cons c xs =>
        cases xs with
        | nil => simp at tags
        | cons x xs => simp at len; omega

theorem side_path_shape {s t : EscapeSite d n} {j : ℕ} (exit : s.SideExit j t)
    {g : FossilPacketMode} {u : EscapeSite d n}
    (path : Relation.ReflTransGen FourStep (g,u) (.anchors,t)) :
    PureLead u ∨ ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ u = anchors.cap v := by
  let Q (x : FossilPacketMode × EscapeSite d n) : Prop :=
    PureLead x.2 ∨ ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ x.2 = anchors.cap v
  have init : Q (.anchors,t) := by
    let W := s.beforeLastThree (2^(j+2)-4)
    obtain ⟨_,_,S,k,_,h,e,_⟩ := exit.shape
    have same : anchorOnlyBlock d W.h W.v 3 = W.pureAnchorSpine := by
      simp [anchorOnlyBlock,EscapeSite.pureAnchorSpine,templateBlocks,templateBlock,
        templateRows,escapeAnchor,Nat.add_assoc]
    refine Or.inl ⟨W,k,h,?_⟩
    change _ <+: t.activeRows
    rw [e,same,List.map_append]
    exact List.prefix_append ..
  have step {x y : FossilPacketMode × EscapeSite d n} (e : FourStep y x)
      (h : Relation.ReflTransGen FourStep x (.anchors,t)) (q : Q x) : Q y := by
    have gx := (after_side_four exit (g:=x.1) (u:=x.2) h).1
    have gy := (after_side_four exit (g:=y.1) (u:=y.2) (h.head e)).1
    cases e with
    | old e =>
      cases e with
      | first _ => contradiction
      | side _ _ => contradiction
      | @pop f v w b p =>
        change f=anchors at gy
        subst f
        rcases q with a | ⟨r,_,eq⟩
        · exact Or.inl (a.pop.shift (p.base b v.activeShift_copy (.refl v)).2)
        · exact ((cap_unexposed anchors r) ⟨anchors,v,b,eq.symm⟩).elim
    | @block _ _ _ v five _ _ _ _ bv _ _ _ _ =>
      change fourMode five=anchors at gy
      exact Or.inr ⟨v,bv,congrArg (fun f : FossilPacketMode => f.cap v) gy⟩
  exact path.head_induction_on (motive:=fun x _=>Q x) init step

theorem PureLead.long {u : EscapeSite d n} (lead : PureLead u) (nf : ¬ u.FourSpine) :
    4 < u.v-u.h := by
  obtain ⟨s,k,h,p⟩ := lead
  by_contra! le
  refine nf ⟨s,k,h,Or.inr (p.eq_of_length_le ?_).symm⟩
  rw [EscapeSite.activeRows,List.length_drop,List.length_map]
  change u.pre.length-(u.h-1) ≤ 4
  have := u.size
  omega

/-- A sufficient interface for the original mixed archives. Both
hypotheses are on anchor continuations outside the four-row cases. -/
theorem mixed_archive_rank_of_leaves (X : MixedArchiveState d n) (p : X.Proper)
    (B : EntriesBounded X.base.site.pre) (empty : X.base.tail=[])
    (caps : ∀ g : FossilPacketMode, ∀ v : EscapeSite d n, EntriesBounded v.pre →
      anchors.Ranked (g.cap v))
    (zero : ∀ u : EscapeSite d n, EntriesBounded u.pre → ¬ Exposed u →
      PureLead u → 4 < u.v-u.h → u.activeSuitable = 0 → anchors.Ranked u) :
    X.Ranked := by
  apply X.rank_of_four p B empty
  intro t bt ht
  obtain ⟨s,five,F⟩ := ht.source
  apply (four_rank_iff_leaves F bt).mpr
  intro z ex m
  obtain ⟨bz,Fz,pt,hz⟩ := F.bareExit bt ex
  obtain ⟨v,bv,hv,kept,last,e,mv⟩ := Fz.bare_child bz m
  refine ⟨v,bv,hv,pt.trans kept,kept,?_,last,by rw [e,Option.bind_some,mv]; rfl,caps _ v bv,?_⟩
  · change t.h < ((if five then gapThree else anchors).cap v).h
    rw [last,pow_succ]
    have := Nat.two_pow_pos m
    omega
  · intro _ j a exit u path ne nf hu
    have bounded {x y : FossilPacketMode × EscapeSite d n}
        (h : Relation.ReflTransGen FourStep y x) (b : EntriesBounded x.2.pre) :
        EntriesBounded y.2.pre := by
      induction h with
      | refl => exact b
      | tail _ e ih => exact ih e.bounded
    rcases side_path_shape exit path with lead | ⟨w,bw,rfl⟩
    · exact zero u (bounded path exit.shape.1) ne lead (lead.long nf) hu
    · exact caps anchors w bw

end FossilPacketMode
end LogicUnity.Lanes.AstraA6
