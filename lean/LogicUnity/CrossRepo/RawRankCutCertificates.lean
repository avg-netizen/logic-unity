import LogicUnity.CrossRepo.RawLiteralReach
import LogicUnity.Lanes.AstraA7.ParamBO

/-! The already ranked BO problem separates into
a weak upper labelling and a strictly cofinal lower
sweep. Upper labels do not have to decrease on M
or deletion. A lower sweep gives literal witnesses,
not codes in a separate ordinal syntax. -/

namespace LogicUnity.CrossRepo.RawRankCutCertificates
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawCallOrder RawMacroLeaves RawLiteralReach
open LogicUnity.Lanes.AstraA
abbrev O := Ordinal.{0}
variable {P Q : Pat} {α β : O}

theorem rank_below_call (h : HasRankRaw P α) (step : StepR rawStep Q P) :
    ∃ γ≤α,HasRankRaw Q γ := by
  obtain ⟨m,run⟩ := step
  cases h with
  | zero kind => simp [rawStep,kind] at run
  | del kind r =>
    by_cases z : m=0
    · have e : P.dropLast=Q := by simpa [rawStep,kind,z] using run
      exact ⟨_,le_rfl,e ▸ r⟩
    · simp [rawStep,kind,z] at run
  | succ kind r =>
    by_cases z : m=0
    · have e : P.dropLast=Q := by simpa [rawStep,kind,z] using run
      exact ⟨_,le_self_add,e ▸ r⟩
    · simp [rawStep,kind,z] at run
  | @trans p q _ kind ma r =>
    by_cases z : m=0
    · have e : q=Q := by simpa [rawStep,kind,z,ma] using run
      exact ⟨_,le_rfl,e ▸ r⟩
    · simp [rawStep,kind,z] at run
  | lim f q kind e hf =>
    have eq : q m=Q := Option.some.inj ((e m).symm.trans (by simpa [rawStep,kind] using run))
    exact ⟨_,Ordinal.le_iSup f m,eq ▸ hf m⟩

theorem rank_below_reaches (h : HasRankRaw P α) (r : Reaches P Q) :
    ∃ γ≤α,HasRankRaw Q γ := by
  induction r generalizing α with
  | refl => exact ⟨_,le_rfl,h⟩
  | tail _ e ih =>
    obtain ⟨β,ba,hb⟩ := rank_below_call h e
    obtain ⟨γ,gb,hg⟩ := ih hb
    exact ⟨γ,gb.trans ba,hg⟩

/-- There are no ordinal gaps in the ranks of
actual finite descendants of a ranked literal
pattern. This does not compute a path to a given
rank or identify any such value with a named
collapsing ordinal. -/
theorem realize_of_le_rank (h : HasRankRaw P α) (b : β≤α) :
    ∃ Q,Reaches P Q ∧ HasRankRaw Q β := by
  induction h generalizing β with
  | @zero p kind =>
    obtain rfl := le_antisymm b (zero_le : (0:O)≤β)
    exact ⟨p,.refl p,.zero kind⟩
  | @del p a cs h ih =>
    obtain ⟨Q,pre,r⟩ := ih b
    exact ⟨Q,(Reaches.call ⟨0,by simp [rawStep,cs]⟩).trans pre,r⟩
  | @succ p a cs h ih =>
    rcases eq_or_lt_of_le b with rfl|lt
    · exact ⟨p,.refl p,.succ cs h⟩
    rw [←Order.succ_eq_add_one] at lt
    obtain ⟨Q,pre,r⟩ := ih (Order.lt_succ_iff.mp lt)
    exact ⟨Q,(Reaches.call ⟨0,by simp [rawStep,cs]⟩).trans pre,r⟩
  | @trans p q a cs ma h ih =>
    obtain ⟨r,pre,hr⟩ := ih b
    exact ⟨r,(Reaches.call ⟨0,by simp [rawStep,cs,ma]⟩).trans pre,hr⟩
  | @lim p f q cs eq rank ih =>
    rcases eq_or_lt_of_le b with rfl|lt
    · exact ⟨p,.refl p,.lim f q cs eq rank⟩
    have some_ge : ∃ m,β≤f m := by
      by_contra! bad
      exact lt.not_ge (Ordinal.iSup_le fun m=>(bad m).le)
    obtain ⟨m,ge⟩ := some_ge
    obtain ⟨r,pre,hr⟩ := ih m ge
    exact ⟨r,(Reaches.openAt cs (eq m)).trans pre,hr⟩

theorem literal_rank_spectrum (h : HasRankRaw P α) :
    (∃ Q,Reaches P Q ∧ HasRankRaw Q β) ↔ β≤α := by
  constructor
  · rintro ⟨Q,t,s⟩
    obtain ⟨g,le,r⟩ := rank_below_reaches h t
    rwa [hasRankRaw_unique r s] at le
  · exact realize_of_le_rank h

/-- For a pattern already known to have a rank,
an upper label can keep the same value across M
and deletion and need only be weakly greater at
limits. The successor step is the only place
where it must pay one more. -/
def UpperCertificate (P : Pat) (pot : Pat→O) : Prop :=
  ∀ X Y, Reaches P X → StepR rawStep Y X →
    (if Raw.case X=.successor then pot Y+1 else pot Y)≤pot X

theorem UpperCertificate.restrict {P X : Pat} {pot : Pat→O} (cert : UpperCertificate P pot)
    (path : Reaches P X) : UpperCertificate X pot :=
  fun Y Z yz step=>cert Y Z (path.trans yz) step

theorem rank_le_upper (h : HasRankRaw P α) (pot : Pat→O) (cert : UpperCertificate P pot) :
    α≤pot P := by
  induction h with
  | zero _ => exact zero_le
  | @del p a cs _ ih =>
    have e : StepR rawStep p.dropLast p := ⟨0,by simp [rawStep,cs]⟩
    exact (ih (cert.restrict (.call e))).trans (by simpa [cs] using cert _ _ (.refl _) e)
  | @succ p a cs _ ih =>
    have e : StepR rawStep p.dropLast p := ⟨0,by simp [rawStep,cs]⟩
    exact (add_le_add (ih (cert.restrict (.call e))) le_rfl).trans (by simpa [cs] using cert _ _ (.refl _) e)
  | @trans p q a cs ma _ ih =>
    have e : StepR rawStep q p := ⟨0,by simp [rawStep,cs,ma]⟩
    exact (ih (cert.restrict (.call e))).trans (by simpa [cs] using cert _ _ (.refl _) e)
  | @lim p f q cs eq all ih =>
    apply Ordinal.iSup_le
    intro m
    have e : StepR rawStep (q m) p := ⟨m,by simpa [rawStep,cs] using eq m⟩
    exact (ih m (cert.restrict (.call e))).trans (by simpa [cs] using cert _ _ (.refl _) e)

/-- An exact BO identification follows from an
upper labelling and a lower cofinal family of
literal ranks. No strict descent for stuttering
M calls, or equality with a particular normal
form at every small subtree, is required. -/
theorem bo_rank_from_squeeze {μ : O} (pot : Pat→O) (up : UpperCertificate Named.bo pot)
    (top : pot Named.bo≤μ)
    (lower : ∀ z < μ, ∃ Q r,Reaches Named.bo Q ∧ HasRankRaw Q r ∧ z < r) :
    HasRankRaw Named.bo μ := by
  obtain ⟨α,h⟩ := LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.bo_ranked
  have a : α≤μ := (rank_le_upper h pot up).trans top
  have b : μ≤α := by
    by_contra! bad
    obtain ⟨Q,r,path,hr,more⟩ := lower α bad
    exact more.not_ge ((literal_rank_spectrum h).mp ⟨Q,path,hr⟩)
  exact (le_antisymm a b) ▸ h

#print axioms literal_rank_spectrum
#print axioms bo_rank_from_squeeze
end LogicUnity.CrossRepo.RawRankCutCertificates
