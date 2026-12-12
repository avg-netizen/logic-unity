import LogicUnity.Lanes.AstraA6.BackedPop

/-! One gap switch is possible, at arbitrary cost. Every other step
removes four rows from the translated active span. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
variable {d n : ℕ}

namespace EscapeSite

def backMeasure (x : Bool × EscapeSite d n) : ℕ × ℕ :=
  (if x.1 then 1 else 0,x.2.v-x.2.h)

theorem BackStep.cost {x y : Bool × EscapeSite d n} (h : BackStep y x) :
    (y.1 = x.1 ∧ y.2.v-y.2.h+4 = x.2.v-x.2.h) ∨
    (x.1 = true ∧ y.1 = false ∧ Backing false y.2) := by
  cases h with
  | @direct five s v t p e =>
    cases e with
    | returned out =>
      have kt : v.Kept t := (out.leaf p.bound v.kept_copy (.refl _)).2
      obtain ⟨u,_,_,_,rfl,_,_,kv,_⟩ := p
      exact .inl ⟨rfl,by dsimp only; rw [kt.span,kv.span,backed_width]⟩
  | switch p e j tail =>
    exact .inr ⟨rfl,rfl,tail.backing (fourBound_of_bound
      (beforeLastThree_bounded _ (e.side_case p.bound).2 _))⟩

theorem BackStep.decreases {x y : Bool × EscapeSite d n} (h : BackStep y x) :
    Prod.Lex (· < ·) (· < ·) (backMeasure y) (backMeasure x) := by
  rcases h.cost with ⟨eq,w⟩|⟨a,b,_⟩
  · unfold backMeasure
    rw [eq]
    exact .right _ (by omega)
  · simp [backMeasure,Prod.lex_def,a,b]

theorem backStep_wf : WellFounded (@BackStep d n) :=
  Subrelation.wf (fun p => BackStep.decreases p)
    (InvImage.wf backMeasure (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

theorem BackStep.bounded {x y : Bool × EscapeSite d n} (h : BackStep y x) :
    EntriesBounded y.2.pre := by
  cases h with
  | direct p e =>
    cases e with
    | returned out => exact (out.leaf p.bound (kept_copy _) (.refl _)).1
  | switch p e _ tail => exact (tail.released (fourBound_of_bound
      (beforeLastThree_bounded _ (e.side_case p.bound).2 _))).1

theorem BackStep.forward {x y : Bool × EscapeSite d n} (h : BackStep y x)
    (r : anchors.Ranked x.2) : anchors.Ranked y.2 := by
  have b : Backing x.1 x.2 := by
    cases h with
    | direct p _ | switch p _ _ _ =>
      obtain ⟨u,_,_,b,e,_⟩ := p
      exact ⟨u,b,e⟩
  exact (backStep_iff b).mp r _ h

theorem rank_iff_back_leaves (x : Bool × EscapeSite d n) :
    anchors.Ranked x.2 ↔ ∀ y, Relation.ReflTransGen BackStep y x →
      ¬ Backing y.1 y.2 → anchors.Ranked y.2 := by
  constructor
  · intro r y path _
    induction path with
    | refl => exact r
    | tail _ step ih => exact ih (step.forward r)
  · induction x using backStep_wf.induction with
    | h x ih =>
      intro all
      by_cases b : Backing x.1 x.2
      · exact (backStep_iff b).mpr (fun z step =>
          ih z step fun y path => all y (path.tail step))
      · exact all x .refl b

theorem ReleaseTarget.backed {t : EscapeSite d n} (h : t.ReleaseTarget) :
    ∃ five, Backing five t := by
  obtain ⟨u,five,q,e⟩ := h
  obtain ⟨_,_,_,b,_,stage⟩ := e.source q.bound.1
  exact ⟨_,stage.backing b⟩

/-- The closure starts on a witnessed packet and stops only when
no matching complete packet can be removed at that mode. -/
def BackLeaf (y : Bool × EscapeSite d n) : Prop :=
  ¬ Backing y.1 y.2 ∧ ∃ x : Bool × EscapeSite d n, x.2.ReleaseTarget ∧
    Backing x.1 x.2 ∧ Relation.ReflTransGen BackStep y x

theorem BackLeaf.last {y : Bool × EscapeSite d n} (h : BackLeaf y) :
    EntriesBounded y.2.pre ∧ ∃ s : EscapeSite d n,
      BackStep y (y.1,s) ∧ y.2.v-y.2.h+4 = s.v-s.h := by
  obtain ⟨stop,x,_,start,path⟩ := h
  have one : ∃ z, BackStep y z := by
    cases Relation.ReflTransGen.cases_head path with
    | inl eq => exact False.elim (stop (eq.symm ▸ start))
    | inr e =>
      obtain ⟨z,step,_⟩ := e
      exact ⟨z,step⟩
  obtain ⟨⟨five,s⟩,step⟩ := one
  refine ⟨step.bounded,s,?_⟩
  rcases step.cost with ⟨eq,w⟩|⟨_,mode,b⟩
  · change y.1 = five at eq
    subst five
    exact ⟨step,w⟩
  · exact False.elim (stop (mode.symm ▸ b))

end EscapeSite

open EscapeSite in
theorem bo_rank_iff_back_leaves :
    (∃ a, HasRankRaw Named.bo a) ↔
      ∀ {d n : ℕ} (y : Bool × EscapeSite d n), BackLeaf y → anchors.Ranked y.2 := by
  rw [bo_rank_iff_released]
  constructor
  · rintro all d n y ⟨stop,x,start,_,path⟩
    exact (rank_iff_back_leaves x).mp (all _ start) _ path stop
  · intro all d n t h
    obtain ⟨five,b⟩ := h.backed
    exact (rank_iff_back_leaves (five,t)).mpr fun y path stop =>
      all y ⟨stop,(five,t),h,b,path⟩

end LogicUnity.Lanes.AstraA6
