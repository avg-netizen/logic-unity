import LogicUnity.Lanes.AstraA6.FourLift

/-!
The gap budget can increase at a shifted-five return. Keep only its
zero/nonzero phase together with suitability, then charge the width.
-/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

namespace FossilPacketMode
variable {d n : ℕ}

def fourMode (five : Bool) := if five then gapThree else anchors

/-- Pop and positive choice steps, plus the whole return to the last
replica of either four-row shape. -/
inductive FourStep : FossilPacketMode × EscapeSite d n → FossilPacketMode × EscapeSite d n → Prop
  | old {x y} (step : ChoiceStep y x) : FourStep y x
  | block {s t z v : EscapeSite d n} {five : Bool} {m : ℕ}
      (F : s.FourFrom t five) (B : EntriesBounded t.pre) (ex : t.BareExit z)
      (bv : EntriesBounded v.pre) (owner : v.h = s.h) (pre : z.pre <+: v.pre)
      (last : v.v = z.h+4*(2^(m+1)-1))
      (e : E (z.olderStemCut 0) (m+1) = some (v.fourCap five).pre) :
      FourStep (fourMode five,(fourMode five).cap v) (.anchors,t)

def fourMeasure (x : FossilPacketMode × EscapeSite d n) : ℕ × ℕ :=
  (min 1 (x.2.activeSuitable + x.1.budget), 2*(x.2.v-x.2.h)+x.1.budget)

private theorem source_measure {s t : EscapeSite d n} {five : Bool} (F : s.FourFrom t five) :
    fourMeasure (.anchors,t) = (if five then 1 else 0,8) := by
  obtain ⟨k,h,a⟩ := F
  have len := congrArg List.length a
  rw [EscapeSite.activeRows,List.length_drop,List.length_map] at len
  have sw : (s.fourRows five).length=4 := by cases five <;> rfl
  rw [sw] at len
  have span : t.v-t.h=4 := by have := t.size; have := t.dh; omega
  cases five <;> simp [fourMeasure,EscapeSite.activeSuitable,a,EscapeSite.fourRows,
    EscapeSite.pureAnchorSpine,EscapeSite.shiftedFiveSpine,escapeLink,escapeAnchor,
    escapeRollFive,mapRow,suitable,budget,span]

theorem FourStep.decreases {x y : FossilPacketMode × EscapeSite d n} (p : FourStep y x) :
    Prod.Lex (· < ·) (· < ·) (fourMeasure y) (fourMeasure x) := by
  cases p with
  | old step =>
    cases step with
    | @pop g u t b P =>
      have h := (P.base b u.activeShift_copy (.refl u)).2.count
      have span := P.span (g.push_bound u b)
      cases g <;> simp only [fourMeasure,h,EscapeSite.activeSuitable_push,budget,Nat.add_zero] <;>
        exact Prod.Lex.right _ (by omega)
    | first b =>
      rw [Prod.lex_def]
      simp only [fourMeasure,budget]
      omega
    | side _ p =>
      exact Prod.Lex.left _ _ (by simp [budget,p.shape.2.1])
  | @block s t z v five m F _ _ _ _ _ _ _ =>
    rw [source_measure F]
    cases five
    · have h := (four_pure_choiceMeasure v).2
      simp only [choiceMeasure,budget,Prod.mk.injEq] at h
      simp only [fourMeasure,fourMode,Bool.false_eq_true,if_false,budget,h.1,h.2]
      exact Prod.Lex.right _ (by omega)
    · simp [fourMeasure,fourMode,budget]
      exact Prod.Lex.right _ (by decide)

theorem fourStep_wf : WellFounded (@FourStep d n) :=
  Subrelation.wf (fun p => FourStep.decreases p)
    (InvImage.wf fourMeasure (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

theorem FourStep.bounded {x y : FossilPacketMode × EscapeSite d n} (p : FourStep y x) :
    EntriesBounded y.2.pre := by
  cases p with
  | old step => exact step.bounded
  | @block _ _ _ v five _ _ _ _ bv _ _ _ _ => exact (fourMode five).push_bound v bv

theorem FourStep.ranked {x y : FossilPacketMode × EscapeSite d n} (p : FourStep y x)
    (r : x.1.Ranked x.2) : y.1.Ranked y.2 := by
  cases p with
  | old step => exact step.ranked r
  | @block s t z v five m F B ex _ _ _ _ e =>
    obtain ⟨_,rz⟩ := (t.anchor_continuation_rank_iff_bareExit B).mp r z ex
    obtain ⟨α,_,h⟩ := below_E m (z.olderStemCut_case 0) e rz
    cases five
    · exact ⟨α,(moves_rank_iff v.four_pure_normalizes).mp h⟩
    · exact ⟨α,(moves_rank_iff v.four_shifted_five_normalizes).mp h⟩

/-- The precise remainder after both earlier packet modes and both
four-row shapes are allowed. Includes all positive gap choices. -/
theorem ranked_iff_beyond_four (g : FossilPacketMode) (s : EscapeSite d n)
    (b : EntriesBounded s.pre) :
    g.Ranked s ↔ ∀ t, Relation.ReflTransGen FourStep (.anchors,t) (g,s) →
      ¬ Exposed t → ¬ t.FourSpine → anchors.Ranked t := by
  constructor
  · intro r t path _ _
    have desc {x y : FossilPacketMode × EscapeSite d n} (q : Relation.ReflTransGen FourStep y x)
        (rx : x.1.Ranked x.2) : y.1.Ranked y.2 := by
      induction q with
      | refl => exact rx
      | tail _ e ih => exact ih (e.ranked rx)
    exact desc path r
  · have suff (x : FossilPacketMode × EscapeSite d n) :
        EntriesBounded x.2.pre →
        (∀ t, Relation.ReflTransGen FourStep (.anchors,t) x →
          ¬ Exposed t → ¬ t.FourSpine → anchors.Ranked t) → x.1.Ranked x.2 := by
      induction x using fourStep_wf.induction with
      | h x ih =>
        intro bx endpt
        have next {y} (e : FourStep y x) : y.1.Ranked y.2 :=
          ih y e e.bounded (fun t q => endpt t (q.tail e))
        obtain ⟨g,a⟩ := x
        cases g with
        | anchors =>
          by_cases h : Exposed a
          · obtain ⟨f,u,bu,rfl⟩ := h
            exact (f.push_rank_iff u bu).mpr (fun t p => next (.old (.pop bu p)))
          by_cases h4 : a.FourSpine
          · obtain ⟨s,five,F⟩ := h4.source
            apply (F.rank_iff_bare_children bx).mpr
            intro z ex m
            obtain ⟨bz,Fz,_,_⟩ := F.bareExit bx ex
            obtain ⟨v,bv,hv,kept,last,e,mv⟩ := Fz.bare_child bz m
            refine ⟨v,bv,hv,kept,last,by rw [e,Option.bind_some,mv],?_⟩
            rw [cap_h] at last
            exact next (.block F bx ex bv hv kept last e)
          exact endpt a .refl h h4
        | gapThree =>
          apply (ranked_split .gapThree a).mpr
          refine ⟨?_,next (.old (.first bx))⟩
          intro j
          exact (a.nonminimal_rank_iff bx j).mpr (fun t p => next (.old (.side bx p)))
    exact suff (g,s) b

end FossilPacketMode
end LogicUnity.Lanes.AstraA6
