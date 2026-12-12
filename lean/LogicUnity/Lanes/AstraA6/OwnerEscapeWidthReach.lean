import LogicUnity.Lanes.AstraA6.OwnerEscapeWidthRank

/-! Only the reachable empty-template sites are needed, rather
than all admissible abstract sites. The remaining two link returns
can be read directly from those empty sites. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}

abbrev WidthState (d n : ℕ) := EscapeSite d n × List ℕ

def WidthRanked {d n : ℕ} (X : WidthState d n) : Prop :=
  ∃ α, HasRankRaw (X.1.pattern (widthWord 1 X.2)) α

private theorem word_zero (u : List ℕ) : widthWord 1 (u++[0])=widthWord 1 u++[none] := by
  rw [widthWord_append]
  simp [widthWord,windowTemplate]

private def beforeSix (u : List ℕ) (w : ℕ) : EscapeTemplate :=
  widthWord 1 u++windowTemplate (1+(widthWord 1 u).length) w

private theorem word_six (u : List ℕ) (w : ℕ) :
    widthWord 1 (u++[w+1])=beforeSix u w++[some (1+(widthWord 1 u).length)] := by
  rw [widthWord_append]
  simp only [widthWord,List.append_nil,beforeSix,windowTemplate,List.replicate_succ',←List.cons_append,List.append_assoc]

private theorem sixFit (u : List ℕ) (w : ℕ) :
    TemplateFits 1 (beforeSix u w++[some (1+(widthWord 1 u).length)]) := by
  rw [←word_six]
  exact widthWord_fit (by decide) _

def EscapeSite.widthSixSite {d n : ℕ} (s : EscapeSite d n) (u : List ℕ) (w m : ℕ) : EscapeSite d n :=
  s.afterSix (beforeSix u w) (1+(widthWord 1 u).length) (six_fit_p (sixFit u w)).2 (2^(m+1)-1)

inductive WidthStep {d n : ℕ} : WidthState d n → WidthState d n → Prop
  | zero (s : EscapeSite d n) (u : List ℕ) (m : ℕ) :
      WidthStep (s,u++[0]) (s.after (widthWord 1 u) (2^(m+1)-1),u)
  | six (s : EscapeSite d n) (u : List ℕ) (w m : ℕ) (c : WindowChoices w) :
      WidthStep (s,u++[w+1]) (s.widthSixSite u w m,u++activeExitWidths w c)

abbrev WidthPath {d n : ℕ} := Relation.ReflTransGen (WidthStep (d:=d) (n:=n))

theorem WidthStep.measure_lt {d n : ℕ} {X Y : WidthState d n}
    (h : WidthStep X Y) : widthMeasure Y.2<widthMeasure X.2 := by
  cases h with
  | zero s u m=>
    simpa only [List.append_nil] using widthMeasure_replace_lt u [] (r:=0) (by simp)
  | six s u w m c=>
    exact widthMeasure_replace_lt u _ (fun k hk=>(activeExitWidths_le w c k hk).trans_lt (Nat.lt_succ_self w))

private theorem widthSixSite_rank_active {d n : ℕ} (s : EscapeSite d n) (u : List ℕ) (w m : ℕ) :
    (∃ α, HasRankRaw ((s.widthSixSite u w m).sixTerminal (beforeSix u w) (1+(widthWord 1 u).length)) α) ↔
      ∀ c : WindowChoices w, WidthRanked (s.widthSixSite u w m,u++activeExitWidths w c) := by
  unfold beforeSix WidthRanked
  rw [(s.widthSixSite u w m).sixTerminal_is_active]
  simpa only [RelativeActive.boundary_ofSite,widthWord_append] using
    (RelativeActive.ofSite (s.widthSixSite u w m) (widthWord 1 u)).rank_exists_window w

theorem WidthStep.ranked {d n : ℕ} {X Y : WidthState d n}
    (h : WidthStep X Y) (hx : WidthRanked X) : WidthRanked Y := by
  cases h with
  | zero s u m=>
    have fit := widthWord_fit (by decide : 0<(1:ℕ)) (u++[0])
    rw [word_zero] at fit
    obtain ⟨α,r⟩ := hx
    change HasRankRaw (s.pattern (widthWord 1 (u++[0]))) α at r
    rw [word_zero] at r
    obtain ⟨f,hf,_⟩ := (s.strip_five_rank fit).mp r
    exact ⟨f m,hf m⟩
  | six s u w m c=>
    obtain ⟨α,r⟩ := hx
    change HasRankRaw (s.pattern (widthWord 1 (u++[w+1]))) α at r
    rw [word_six] at r
    obtain ⟨f,hf,_⟩ := (s.strip_six_rank (sixFit u w)).mp r
    exact (widthSixSite_rank_active s u w m).mp ⟨f m,hf m⟩ c

private theorem width_rank_of_children {d n : ℕ} (X : WidthState d n) (nonempty : X.2≠[])
    (child : ∀ Y, WidthStep X Y → WidthRanked Y) : WidthRanked X := by
  obtain ⟨s,u⟩ := X
  rcases u.eq_nil_or_concat with rfl|⟨v,w,rfl⟩
  · contradiction
  · simp only [List.concat_eq_append] at child ⊢
    cases w with
    | zero=>
      have fit := widthWord_fit (by decide : 0<(1:ℕ)) (v++[0])
      rw [word_zero] at fit
      have h (m : ℕ) := child _ (WidthStep.zero s v m)
      choose f hf using h
      unfold WidthRanked at *
      simp only [word_zero]
      exact ⟨_,(s.strip_five_rank fit).mpr ⟨f,hf,rfl⟩⟩
    | succ w=>
      have h (m : ℕ) : ∃ α,
          HasRankRaw ((s.widthSixSite v w m).sixTerminal (beforeSix v w) (1+(widthWord 1 v).length)) α :=
        (widthSixSite_rank_active s v w m).mpr (fun c=>child _ (WidthStep.six s v w m c))
      choose f hf using h
      unfold WidthRanked
      rw [word_six]
      exact ⟨_,(s.strip_six_rank (sixFit v w)).mpr ⟨f,hf,rfl⟩⟩

/-- For one actual site, it suffices to solve the empty-template
states reachable by these width-decreasing reductions, not all
abstract sites of the same parent depth. -/
theorem width_rank_iff_reachable_empty {d n : ℕ} (X : WidthState d n) :
    WidthRanked X ↔ ∀ Y, WidthPath X Y → Y.2=[] → WidthRanked Y := by
  constructor
  · intro r Y path
    have h : WidthRanked Y := by
      induction path with
      | refl=>exact r
      | tail _ s ih=>exact s.ranked ih
    exact fun _=>h
  · have H : ∀ a : O, ∀ X : WidthState d n, widthMeasure X.2=a →
        (∀ Y, WidthPath X Y → Y.2=[] → WidthRanked Y) → WidthRanked X := by
      intro a
      induction a using WellFoundedLT.induction with
      | ind a ih=>
        intro X xa h
        by_cases z : X.2=[]
        · exact h X .refl z
        · apply width_rank_of_children X z
          intro Y xy
          have lt := xy.measure_lt.trans_eq xa
          exact ih (widthMeasure Y.2) lt Y rfl (fun Z yz ez=>h Z (yz.head xy) ez)
    exact H (widthMeasure X.2) X rfl

/-- At an empty reachable state, two further exact limit reductions
leave only the older owner-pivot ranks. -/
theorem EscapeSite.empty_rank_iff_link_returns {d n : ℕ} (s : EscapeSite d n) :
    (∃ α, HasRankRaw (s.pattern []) α) ↔
      ∀ m j : ℕ, ∃ α, HasRankRaw ((s.afterAnchor (2^(m+1)-1)).linkReturn (j+1)) α := by
  constructor
  · rintro ⟨α,r⟩ m j
    obtain ⟨f,rf,_⟩ := s.return_anchor_rank.mp r
    obtain ⟨g,rg,_⟩ := (s.afterAnchor (2^(m+1)-1)).linkReturn_rank.mp (rf m)
    exact ⟨g j,rg j⟩
  · intro H
    have out (m : ℕ) : ∃ α, HasRankRaw (s.afterAnchor (2^(m+1)-1)).anchorTerminal α := by
      choose f rf using H m
      exact ⟨_,(s.afterAnchor (2^(m+1)-1)).linkReturn_rank.mpr ⟨f,rf,rfl⟩⟩
    choose g rg using out
    exact ⟨_,s.return_anchor_rank.mpr ⟨g,rg,rfl⟩⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.width_rank_iff_reachable_empty
#print axioms LogicUnity.Lanes.AstraA6.EscapeSite.empty_rank_iff_link_returns
