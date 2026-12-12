import LogicUnity.CrossRepo.RawCallOrder

/-! A required but undefined raw operation is a genuine defect,
not a leaf. Marking it with a self-loop makes the universal
recursive order an exact test for rank existence. -/
namespace LogicUnity.CrossRepo.CheckedRawCallOrder

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.OmegaLinedSeeds

def needs (p : Pat) (i : ℕ) : Prop :=
  case p=.limit ∨ (case p≠.zero ∧ i=0)

instance needsDecidable (p : Pat) (i : ℕ) : Decidable (needs p i) := by
  unfold needs
  infer_instance

/-- Outer none means no edge; inner none is a fault state. -/
def checkedStep : Option Pat → ℕ → Option (Option Pat)
  | none,i => if i=0 then some none else none
  | some p,i => if needs p i then some (rawStep p i) else none

def checkedStart (i : ℕ) : Option (Option Pat) := (startPattern i).map some

def checkedUniversalStep := rootStep checkedStep checkedStart

def checkedLive (xs : List ℕ) : Bool := (walk checkedUniversalStep none xs).isSome

abbrev CheckedAddress := {s : List ℕ // Live checkedUniversalStep none s}
abbrev CheckedLT (x y : CheckedAddress) := KB x.1 y.1

theorem rank_checked_accessible {p : Pat} {a : Ordinal.{0}} (h : HasRankRaw p a) :
    Acc (StepR checkedStep) (some p) := by
  induction h with
  | @zero p c =>
    refine .intro _ ?_
    rintro q ⟨i,e⟩
    simp [checkedStep,needs,c] at e
  | @del p a c r ih =>
    refine .intro _ ?_
    rintro q ⟨i,e⟩
    by_cases eq : i=0
    · have e' : some p.dropLast=q := by simpa [checkedStep,needs,rawStep,c,eq] using e
      exact e' ▸ ih
    · simp [checkedStep,needs,c,eq] at e
  | @succ p a c r ih =>
    refine .intro _ ?_
    rintro q ⟨i,e⟩
    by_cases eq : i=0
    · have e' : some p.dropLast=q := by simpa [checkedStep,needs,rawStep,c,eq] using e
      exact e' ▸ ih
    · simp [checkedStep,needs,c,eq] at e
  | @trans p q a c m r ih =>
    refine .intro _ ?_
    rintro t ⟨i,e⟩
    by_cases eq : i=0
    · have e' : some q=t := by simpa [checkedStep,needs,rawStep,c,eq,m] using e
      exact e' ▸ ih
    · simp [checkedStep,needs,c,eq] at e
  | @lim p f q c e r ih =>
    refine .intro _ ?_
    rintro t ⟨i,eq⟩
    have e' : some (q i)=t := by simpa [checkedStep,needs,rawStep,c,e i] using eq
    exact e' ▸ ih i

def CheckedRank (q : Option Pat) : Prop :=
  match q with
  | none => False
  | some p => ∃ a,HasRankRaw p a

theorem accessible_checked_rank {q : Option Pat} (h : Acc (StepR checkedStep) q) :
    CheckedRank q := by
  induction h with
  | intro q _ ih =>
    cases q with
    | none =>
      exact ih none ⟨0,by simp [checkedStep]⟩
    | some p =>
      have ok (j : ℕ) (need : needs p j) :
          ∃ q a,rawStep p j=some q ∧ HasRankRaw q a := by
        have a := ih (rawStep p j) ⟨j,by simp [checkedStep,need]⟩
        cases h : rawStep p j with
        | none => rw [h] at a; exact a.elim
        | some q =>
          rw [h] at a
          obtain ⟨u,hu⟩ := a
          exact ⟨q,u,rfl,hu⟩
      change ∃ a,HasRankRaw p a
      cases c : case p with
      | zero => exact ⟨0,.zero c⟩
      | del =>
        obtain ⟨q,a,h,ha⟩ := ok 0 (by simp [needs,c])
        have eq : p.dropLast=q := by simpa [rawStep,c] using h
        exact ⟨a,.del c (eq.symm ▸ ha)⟩
      | successor =>
        obtain ⟨q,a,h,ha⟩ := ok 0 (by simp [needs,c])
        have eq : p.dropLast=q := by simpa [rawStep,c] using h
        exact ⟨a+1,.succ c (eq.symm ▸ ha)⟩
      | M =>
        obtain ⟨q,a,h,ha⟩ := ok 0 (by simp [needs,c])
        exact ⟨a,.trans c (by simpa [rawStep,c] using h) ha⟩
      | limit =>
        classical
        have branches (j : ℕ) : ∃ q a,E p (j+1)=some q ∧ HasRankRaw q a := by
          simpa [rawStep,c] using ok j (by simp [needs,c])
        choose q f hE hR using branches
        exact ⟨⨆ i,f i,.lim f q c hE hR⟩

theorem kb_forces_accessible {S : Type*} {step : S → ℕ → Option S} {p : S}
    (wf : WellFounded (fun a b : {s : List ℕ // Live step p s}=>KB a.1 b.1)) :
    Acc (StepR step) p := by
  have seed : Live step p [] := rfl
  have all (s : {s : List ℕ // Live step p s}) :
      ∀ q,walk step p s.1=some q → Acc (StepR step) q := by
    induction s using wf.induction with
    | h s ih =>
      intro q eq
      refine .intro _ ?_
      rintro r ⟨i,er⟩
      have move : walk step p (s.1++[i])=some r := by
        rw [walk_append,eq,Option.bind_some,walk,er]
        rfl
      have live : Live step p (s.1++[i]) := by simp [Live,move]
      exact ih ⟨s.1++[i],live⟩ (kb_extension _ _) r move
  exact all ⟨[],seed⟩ p rfl

theorem root_descend {S : Type*} {step : S → ℕ → Option S} {start : ℕ → Option S}
    {q : S} (h : Acc (StepR (rootStep step start)) (some q)) : Acc (StepR step) q := by
  suffices all : ∀ r, Acc (StepR (rootStep step start)) r → ∀ q,r=some q → Acc (StepR step) q from
    all _ h q rfl
  intro r h
  induction h with
  | intro r _ ih =>
    rintro q rfl
    refine .intro _ ?_
    rintro t ⟨i,e⟩
    exact ih (some t) ⟨i,by simp [rootStep,e]⟩ t rfl

theorem checkedPatternOrder_iff (p : Pat) :
    WellFounded (fun a b : {s : List ℕ // Live checkedStep (some p) s}=>KB a.1 b.1) ↔
      ∃ a,HasRankRaw p a := by
  exact ⟨fun h=>accessible_checked_rank (kb_forces_accessible h),
    fun ⟨_,h⟩=>kb_wellFounded (rank_checked_accessible h)⟩

theorem checkedOrder_iff_ranks :
    WellFounded CheckedLT ↔ ∀ p,patternSyntax p=true → ∃ a,HasRankRaw p a := by
  constructor
  · intro wf p syntaxOK
    have a : Acc (StepR checkedUniversalStep) none := kb_forces_accessible wf
    have e : checkedStart (Encodable.encode p)=some (some p) := by
      simp [checkedStart,startPattern,syntaxOK]
    have child : Acc (StepR checkedUniversalStep) (some (some p)) :=
      a.inv ⟨Encodable.encode p,by simp [checkedUniversalStep,rootStep,e]⟩
    exact accessible_checked_rank (root_descend child)
  · intro all
    apply kb_wellFounded
    apply root_acc
    intro i p h
    obtain ⟨q,e,rfl⟩ := Option.map_eq_some_iff.mp h
    have syn : patternSyntax q=true := (Option.filter_eq_some_iff.mp e).2
    obtain ⟨a,r⟩ := all q syn
    exact rank_checked_accessible r

end LogicUnity.CrossRepo.CheckedRawCallOrder

#print axioms LogicUnity.CrossRepo.CheckedRawCallOrder.accessible_checked_rank
#print axioms LogicUnity.CrossRepo.CheckedRawCallOrder.checkedOrder_iff_ranks

#print axioms LogicUnity.CrossRepo.CheckedRawCallOrder.checkedPatternOrder_iff
