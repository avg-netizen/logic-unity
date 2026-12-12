import LogicUnity.Lanes.AstraA6.OwnerEscapeOlderReturns
import LogicUnity.Lanes.AstraA6.BlockRowBounds

/-! The next fundamental choice at an older return copies the
whole literal suffix at the older pivot, even across the intervening
generated link/anchor blocks. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification

def EntriesBounded (P : Pat) : Prop := ∀ r∈P, ∀ x∈r.1, x≤P.length+1

theorem EntriesBounded.of_rows {P : Pat} (B : BlockRowsBounded P) : EntriesBounded P :=
  blockRowsBounded_entries B

noncomputable def olderSuffixLayout (P : Pat) (h : ℕ)
    (hp : 0<h) (hi : h≤P.length) (bounded : EntriesBounded P) : Layout :=
  suffixLayout h (P.drop (h-1)) (by simp; omega)
    (fun r hr x hx=>by
      have bc := bounded r (List.mem_of_mem_drop hr) x hx
      simp only [List.length_drop]
      omega)

theorem E_at_older_literal_pivot (P : Pat) {h : ℕ}
    (h3 : 3≤h) (hi : h≤P.length) (bounded : EntriesBounded P) (m : ℕ) :
    E (P++[nodeRow h (P.length+1)]) m =
      some (P.take (h-1)++(olderSuffixLayout P h (by omega) hi bounded).blocks h (2^m)) := by
  let U := P.take (h-1)
  let B := P.drop (h-1)
  have join : U++B=P := List.take_append_drop _ _
  have len : U.length+1=h := by simp [U]; omega
  have pos : 0<B.length := by dsimp [B]; simp; omega
  have bd : ∀ r∈B, ∀ x∈r.1, x≤h+B.length := by
    intro r hr x hx
    have bc := bounded r (List.mem_of_mem_drop hr) x hx
    simp only [B,List.length_drop]
    omega
  have H := E_suffix len h3 pos bd (P.length+1) m
  change E ((U++B)++[nodeRow h (P.length+1)]) m = _
    at H
  rw [join] at H
  exact H

theorem older_literal_pivot_child_length (P : Pat) {h : ℕ}
    (hp : 0<h) (hi : h≤P.length) (bounded : EntriesBounded P) (m : ℕ) :
    (P.take (h-1)++(olderSuffixLayout P h hp hi bounded).blocks h (2^m)).length =
      (h-1)+(P.length-(h-1))*2^m := by
  have lc : (olderSuffixLayout P h hp hi bounded).floor≤h := by
    simp [olderSuffixLayout,suffixLayout]
  rw [List.length_append,(olderSuffixLayout P h hp hi bounded).blocks_len lc]
  have L : (olderSuffixLayout P h hp hi bounded).width=P.length-(h-1) := by
    simp [olderSuffixLayout,suffixLayout]
  rw [L,List.length_take,min_eq_left (by omega)]

private theorem link_stems_entries {d h v : ℕ} (dh : d+2<h) (hv : h<v) (k : ℕ) :
    ∀ r∈fixedStemRows [d,d+1,d+2,h] 3 v k, ∀ x∈r.1, x≤v+k := by
  induction k with
  | zero=>simp [fixedStemRows]
  | succ k ih=>
    intro r hr x hx
    rw [fixedStemRows] at hr
    rcases List.mem_append.mp hr with prev|last
    · exact (ih _ prev _ hx).trans (by omega)
    · obtain rfl := List.mem_singleton.mp last
      simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem EscapeSite.linkPrefix_entries {d n : ℕ} (s : EscapeSite d n)
    (bound : EntriesBounded s.pre) (m : ℕ) : EntriesBounded (s.linkPrefix m) := by
  let k := 2^m-1
  have L : (s.linkPrefix m).length+1=s.v+k := by
    simp only [EscapeSite.linkPrefix,List.length_append,fixedStemRows_length,k]
    have H := s.size
    omega
  intro r hr x hx
  rw [L]
  change r∈s.pre++fixedStemRows [d,d+1,d+2,s.h] 3 s.v k at hr
  rcases List.mem_append.mp hr with hr|hr
  · exact (bound r hr x hx).trans (by rw [s.size]; omega)
  · exact link_stems_entries s.dh s.hv k r hr x hx

theorem EscapeSite.older_link_return_children {d n : ℕ} (s : EscapeSite d n)
    (bound : EntriesBounded s.pre) (j m : ℕ) :
    E (s.linkReturn j) m =
      some ((s.linkPrefix j).take (s.h-1)++
        (olderSuffixLayout (s.linkPrefix j) s.h (by have := s.dh; omega)
          (by have := s.hv; have := s.size
              simp only [EscapeSite.linkPrefix,List.length_append,fixedStemRows_length]; omega)
          (s.linkPrefix_entries bound j)).blocks s.h (2^m)) := by
  have L : (s.linkPrefix j).length+1=s.v+(2^j-1) := by
    simp only [EscapeSite.linkPrefix,List.length_append,fixedStemRows_length]
    have H := s.size
    omega
  rw [EscapeSite.linkReturn,←L]
  exact E_at_older_literal_pivot _ (by have := s.dh; omega) _ _ m

/-- Every reachable endpoint of the finite pair/link reduction has a
bounded literal prefix at the same external pivot. -/
theorem EscapeSite.pairLinkReturn_literal_suffix {d n : ℕ} (s : EscapeSite d n)
    (bound : EntriesBounded s.pre) (r : ℕ) {p : Pat} (mem : p∈s.pairLinkReturns r) :
    ∃ P : Pat, ∃ hi : s.h≤P.length, ∃ B : EntriesBounded P,
      p=P++[nodeRow s.h (P.length+1)] ∧ Raw.case p=.limit ∧
      (∀ m, E p m=some (P.take (s.h-1)++
        (olderSuffixLayout P s.h (by have := s.dh; omega) hi B).blocks s.h (2^m))) := by
  induction r generalizing s p with
  | zero=>
    obtain ⟨m,j,rfl⟩ := mem
    let t := s.pairLinkAdvance 0 (2^(m+1)-1)
    let P := t.linkPrefix (j+1)
    have hb : EntriesBounded t.pre := s.pairLinkAdvance_entry_ceiling _ _ bound
    have B : EntriesBounded P := t.linkPrefix_entries hb _
    have old : t.h=s.h := rfl
    have L : P.length+1=t.v+(2^(j+1)-1) := by
      simp only [P,EscapeSite.linkPrefix,List.length_append,fixedStemRows_length]
      have H := t.size
      omega
    have hi : s.h≤P.length := by have H := t.hv; omega
    refine ⟨P,hi,B,?_,t.linkReturn_case _,?_⟩
    · rw [L]
      rfl
    · intro m
      have H := t.older_link_return_children hb (j+1) m
      simpa only [P,old] using H
  | succ r ih=>
    obtain ⟨m,hm⟩ := mem
    exact ih _ (s.pairLinkAdvance_entry_ceiling _ _ bound) hm

theorem older_literal_limit_rank_iff (P : Pat) {h : ℕ} (h3 : 3≤h) (hi : h≤P.length)
    (B : EntriesBounded P) (lim : Raw.case (P++[nodeRow h (P.length+1)])=.limit) :
    (∃ a, HasRankRaw (P++[nodeRow h (P.length+1)]) a) ↔
      ∀ m : ℕ, ∃ a, HasRankRaw
        (P.take (h-1)++(olderSuffixLayout P h (by omega) hi B).blocks h (2^(m+1))) a := by
  classical
  constructor
  · rintro ⟨a,R⟩ m
    cases R with
    | zero no | del no _ | succ no _ | trans no _ _ => rw [lim] at no; contradiction
    | lim f q _ e rank =>
      exact ⟨f m,Option.some.inj ((e m).symm.trans (E_at_older_literal_pivot P h3 hi B (m+1))) ▸ rank m⟩
  · intro every
    choose f F using every
    exact ⟨_,HasRankRaw.lim f _ lim (fun m=>E_at_older_literal_pivot P h3 hi B (m+1)) F⟩

theorem EscapeSite.positive_afterAnchor_factor_bounded {d n : ℕ} (s : EscapeSite d n)
    (B : EntriesBounded s.pre) (k : ℕ) :
    ∃ t : EscapeSite d n, s.afterAnchor (k+1)=t.advanceAnchor 1 ∧ EntriesBounded t.pre := by
  induction k generalizing s with
  | zero => exact ⟨s,rfl,B⟩
  | succ k ih =>
    simpa only [EscapeSite.afterAnchor] using
      ih (s.advanceAnchor (k+1+1)) (s.advanceAnchor_endBound (k+1+1) B)

/-- The actual positive BO exits satisfy the literal ceiling. Ranking them
reduces exactly to ranking the positive copies of their entire older suffix. -/
theorem bo_rank_iff_reachable_older_suffix_children :
    (∃ α, HasRankRaw Named.bo α) ↔
      ∀ n m (c : WindowChoices (windowWidthIndex m)) j,
        ∃ (d : ℕ) (X : WidthState d n),
          firstLimitNormalizedEscapeChild n m c (j+1)=X.1.pattern (widthWord 1 X.2) ∧
          EntriesBounded X.1.pre ∧
          ∀ Y, WidthPath X Y → Y.2=[] → ∀ k l : ℕ,
            ∃ t : EscapeSite d n, Y.1.afterAnchor (2^(k+1)-1)=t.advanceAnchor 1 ∧
              EntriesBounded t.pre ∧
              ∀ p∈t.pairLinkReturns (2^(l+1)-1),
                ∃ P : Pat, ∃ hi : t.h≤P.length, ∃ B : EntriesBounded P,
                  p=P++[nodeRow t.h (P.length+1)] ∧ Raw.case p=.limit ∧
                  ∀ r : ℕ, ∃ α, HasRankRaw
                    (P.take (t.h-1)++
                      (olderSuffixLayout P t.h (by have := t.dh; omega) hi B).blocks
                        t.h (2^(r+1))) α := by
  rw [bo_rank_iff_normalized_escape_children]
  constructor
  · intro H n m c j
    obtain ⟨d,X,E,bounded⟩ := firstLimitNormalizedEscapeChild_width_site_with_bound n m c (j+1)
    have ranked : WidthRanked X := by
      obtain ⟨α,r⟩ := H n m c j
      exact ⟨α,E ▸ r⟩
    have BX := bounded (by omega)
    refine ⟨d,X,E,BX,fun Y path empty k l=>?_⟩
    have low : 2≤(2:ℕ)^(k+1) := by
      rw [pow_succ]
      have : 0<(2:ℕ)^k := by positivity
      omega
    obtain ⟨t,eq,BT⟩ := Y.1.positive_afterAnchor_factor_bounded (path.endBound BX) (2^(k+1)-2)
    rw [show 2^(k+1)-2+1=2^(k+1)-1 by omega] at eq
    refine ⟨t,eq,BT,fun p hp=>?_⟩
    have y := (width_rank_iff_reachable_empty X).mp ranked Y path empty
    unfold WidthRanked at y
    rw [empty] at y
    have live := Y.1.empty_rank_iff_link_returns.mp y k l
    rw [eq,t.advanceAnchor_one_linkReturn] at live
    have pr := (t.pairLink_rank_iff_older_returns _).mp live p hp
    obtain ⟨P,hi,B,e,lim,_⟩ := t.pairLinkReturn_literal_suffix BT _ hp
    rw [e] at pr lim
    exact ⟨P,hi,B,e,e ▸ lim,(older_literal_limit_rank_iff P (by have := t.dh; omega) hi B lim).mp pr⟩
  · intro H n m c j
    obtain ⟨d,X,E,_,R⟩ := H n m c j
    have ranked := (width_rank_iff_reachable_empty X).mpr (fun Y path empty=>by
      unfold WidthRanked
      rw [empty]
      apply Y.1.empty_rank_iff_link_returns.mpr
      intro k l
      obtain ⟨t,eq,_,F⟩ := R Y path empty k l
      rw [eq,t.advanceAnchor_one_linkReturn]
      apply (t.pairLink_rank_iff_older_returns _).mpr
      intro p hp
      obtain ⟨P,hi,B,e,lim,all⟩ := F p hp
      rw [e] at lim ⊢
      exact (older_literal_limit_rank_iff P (by have := t.dh; omega) hi B lim).mpr all)
    obtain ⟨α,r⟩ := ranked
    exact ⟨α,E.symm ▸ r⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.older_link_return_children
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.pairLinkReturn_literal_suffix
#print axioms LogicUnity.Lanes.AstraA6.older_literal_limit_rank_iff
#print axioms LogicUnity.Lanes.AstraA6.bo_rank_iff_reachable_older_suffix_children
