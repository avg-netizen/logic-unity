import LogicUnity.CrossRepo.WideStoreColdStep
import LogicUnity.CrossRepo.WideStoreWarmStep
import LogicUnity.CrossRepo.WideStoreReaderStep
import LogicUnity.CrossRepo.RawNumericLeaves

/-! The actual archive controller is now a descending
grammar. Its leaves retain only the native read and
its source; no packed-cell case is terminal. -/
namespace LogicUnity.CrossRepo.WideStoreMachine

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideStoreControl WideStoreColdStep WideStoreWarmStep WideStoreReaderStep
open LogicUnity.CrossRepo.WideArchiveStore WideReadChart WideXDrain WidePackedX WidePackedChildStep
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves RawLiteralReach

structure Terminal {k : ℕ} (S : State k) where
  original : Pat
  chart : Chart original
  native : Native chart.source chart.u chart.v chart.parent
  rank : ∀ α : Ordinal.{0},HasRankRaw S.code α ↔ HasRankRaw chart.read α
  reaches : Reaches S.code chart.read

noncomputable def readPlan {P : Pat} (C : Chart P) {k : ℕ} :
    ∀ {d : ℕ} (D : Store k C.source C.u C.v C.parent d),D.good →
      Fan (State.read C D) ⊕ Terminal (State.read C D)
  | _,.native _ N,_ => .inr ⟨P,C,N,C.exactRank,C.reaches⟩
  | _,.seed B O oneRow prior,_ => .inl (seedFan C B O oneRow prior)
  | _,.cell B T prior,ok => .inl (cellFan C B T prior ok.2.1 ok.2.2)

noncomputable def plan {k r : ℕ} (even : k=2*r) :
    ∀ S : State k,S.good→Fan S ⊕ Terminal S
  | @State.x _ s t u v n d F K D linked row reader,_ => .inl (by
    cases n with
    | zero =>
      let V := coldOfFrame F K
      let G := coldFan V D linked row
      refine ⟨G.I,G.child,G.smaller,G.preserves,?_,?_⟩
      · intro α
        change HasRankRaw F.pattern α ↔ _
        have eq : (ColdWord.frame V).pattern=F.pattern := ColdWord.frame_shape V
        have h := G.ranks α
        change HasRankRaw (ColdWord.frame V).pattern α ↔ _ at h
        rw [eq] at h
        exact h
      · intro m
        have h := G.path m
        change Reaches (ColdWord.frame V).pattern (G.child m).code at h
        rw [ColdWord.frame_shape] at h
        exact h
    | succ n =>
      exact xFan F K D linked row (reader.resolve_left (Nat.succ_ne_zero n)))
  | .opened S D ok word,_ => .inl (openedFan S D ok word even)
  | .read C D,good => readPlan C D good

abbrev GoodState (k : ℕ) := {S : State k // S.good}

noncomputable def chosen {k r : ℕ} (even : k=2*r) (S : GoodState k) :
    Fan S.1 ⊕ Terminal S.1 := plan even S.1 S.2

def childAt {k : ℕ} {S : GoodState k} (F : Fan S.1) (i : F.I) : GoodState k :=
  ⟨F.child i,F.preserves i S.2⟩

noncomputable def exit {k r : ℕ} (even : k=2*r) (S : GoodState k) : Option Pat :=
  match chosen even S with
  | .inl _ => none
  | .inr T => some T.chart.read

noncomputable def step {k r : ℕ} (even : k=2*r) (T S : GoodState k) : Prop :=
  match chosen even S with
  | .inl F => ∃ i,childAt (S:=S) F i=T
  | .inr _ => False

noncomputable def grammar {k r : ℕ} (even : k=2*r) : Grammar (GoodState k) where
  code := fun S=>S.1.code
  budget := fun S=>S.1.budget
  exit := exit even
  next := step even
  lower := by
    intro S T move
    cases e : chosen even S with
    | inl F =>
      simp only [step,e] at move
      obtain ⟨i,rfl⟩ := move
      exact F.smaller i
    | inr T => simp [step,e] at move
  noNext := by
    intro S P endAt T move
    cases e : chosen even S with
    | inl F => simp [exit,e] at endAt
    | inr T => simp [step,e] at move
  atExit := by
    intro S P e
    cases branch : chosen even S with
    | inl F => simp [exit,branch] at e
    | inr T =>
      simp only [exit,branch,Option.some.injEq] at e
      subst P
      exact ⟨fun ⟨a,h⟩=>⟨a,(T.rank a).mp h⟩,fun ⟨a,h⟩=>⟨a,(T.rank a).mpr h⟩⟩
  atBranch := by
    intro S e
    cases branch : chosen even S with
    | inr T => simp [exit,branch] at e
    | inl F =>
      refine F.exists_rank.trans ?_
      constructor
      · intro all T move
        simp only [step,branch] at move
        obtain ⟨i,rfl⟩ := move
        exact all i
      · intro all i
        exact all (childAt F i) (by simp only [step,branch]; exact ⟨i,rfl⟩)

theorem terminal_cert {k r : ℕ} (even : k=2*r) {S : GoodState k} {P : Pat}
    (e : (grammar even).exit S=some P) : ∃ T : Terminal S.1,P=T.chart.read := by
  change exit even S=some P at e
  cases br : chosen even S with
  | inl F => simp [exit,br] at e
  | inr T =>
    simp only [exit,br,Option.some.injEq] at e
    exact ⟨T,e.symm⟩

theorem next_path {k r : ℕ} (even : k=2*r) {S T : GoodState k}
    (move : (grammar even).next T S) : Reaches S.1.code T.1.code := by
  change step even T S at move
  cases e : chosen even S with
  | inl F =>
    simp only [step,e] at move
    obtain ⟨i,rfl⟩ := move
    exact F.path i
  | inr H => simp [step,e] at move

theorem path_reaches {k r : ℕ} (even : k=2*r) {S T : GoodState k}
    (path : Relation.ReflTransGen (grammar even).next T S) : Reaches S.1.code T.1.code := by
  induction path with
  | refl => exact .refl _
  | tail _ step ih => exact (next_path even step).trans ih

theorem exit_path {k r : ℕ} (even : k=2*r) {S : GoodState k} {P : Pat}
    (endAt : (grammar even).exit S=some P) : Reaches S.1.code P := by
  obtain ⟨T,rfl⟩ := terminal_cert even endAt
  exact T.reaches

theorem numeric {k r : ℕ} (even : k=2*r) : Numeric (grammar even) where
  atExit := by
    intro S P e hr
    obtain ⟨T,rfl⟩ := terminal_cert even e
    exact (value_eq ((T.rank _).mp (value_rank hr))).symm
  atBranch := by
    intro S e hr
    cases br : chosen even S with
    | inr T =>
      change exit even S=none at e
      simp [exit,br] at e
    | inl F =>
      have eq (T : GoodState k) : (grammar even).next T S ↔ ∃ i,childAt (S:=S) F i=T := by
        change step even T S ↔ _
        rw [step,br]
      obtain ⟨f,h,sup⟩ := (F.ranks _).mp (value_rank hr)
      let g := fun T : {T // (grammar even).next T S}=>value T.1.1.code
      change value S.1.code=⨆ T,g T
      rw [sup]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro i
        have member := (eq (childAt F i)).mpr ⟨i,rfl⟩
        exact (value_eq (h i)).symm.le.trans (Ordinal.le_iSup g ⟨childAt F i,member⟩)
      · apply Ordinal.iSup_le
        rintro ⟨T,member⟩
        obtain ⟨i,rfl⟩ := (eq T).mp member
        exact (value_eq (h i)).le.trans (Ordinal.le_iSup f i)

end LogicUnity.CrossRepo.WideStoreMachine

#print axioms LogicUnity.CrossRepo.WideStoreMachine.terminal_cert
#print axioms LogicUnity.CrossRepo.WideStoreMachine.numeric
