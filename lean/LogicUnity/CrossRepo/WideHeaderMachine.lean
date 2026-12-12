import LogicUnity.CrossRepo.WideHeaderTicketMove
import LogicUnity.CrossRepo.WideHeaderRawPrimitive

/-! The actual tagged header stack is well founded.
Its only exits are calls of the original older companion;
intermediate archived recall is not an unresolved leaf. -/
namespace LogicUnity.CrossRepo.WideHeaderMachine

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideHeaderTicket WideHeaderTicketMove WideHeaderLanding
open LogicUnity.CrossRepo.WideHeaderStackBudget WideNormalizationTrace
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves RawLiteralReach
open LogicUnity.CrossRepo.WideHeaderRawPrimitive (zero_reaches)

inductive State (r : ℕ) (root : Tag)
  | active (X : Active r root)
  | calling (X : Calling r root)

def State.code {r : ℕ} {root : Tag} : State r root→Pat
  | .active X => X.pattern
  | .calling X => X.pattern

def State.jobs {r : ℕ} {root : Tag} : State r root→List Job
  | .active X => X.jobs
  | .calling X => X.jobs

def State.retained {r : ℕ} {root : Tag} : State r root→Pat
  | .active X => X.base.beforeCompanion
  | .calling X => X.data.prefixRows

def State.entryPrefix {r : ℕ} {root : Tag} : State r root→Pat
  | .active X => X.entryPrefix
  | .calling X => X.data.entryPrefix

noncomputable def State.budget {r : ℕ} {root : Tag} (S : State r root) : Ordinal.{0} :=
  stack S.jobs

structure Fan {r : ℕ} {root : Tag} (S : State r root) where
  I : Type
  child : I→State r root
  smaller : ∀ i,Step (child i).jobs S.jobs
  kept : ∀ i,S.retained<+:(child i).retained
  entry : ∀ i,(child i).entryPrefix=S.entryPrefix
  exactRank : ∀ α : Ordinal.{0},HasRankRaw S.code α ↔
    ∃ f : I→Ordinal.{0},(∀ i,HasRankRaw (child i).code (f i)) ∧ α=⨆ i,f i
  actual : ∀ i,Reaches S.code (child i).code

structure Terminal {r : ℕ} {root : Tag} (S : State r root) where
  caller : CallData (Book.root : Book r root root)
  same : S.code=(packed caller).pattern
  retained : S.retained=caller.prefixRows
  entry : S.entryPrefix=caller.entryPrefix

def single {r : ℕ} {root : Tag} {S T : State r root}
    (less : Step T.jobs S.jobs) (kept : S.retained<+:T.retained)
    (entry : T.entryPrefix=S.entryPrefix)
    (rank : ∀ α : Ordinal.{0},HasRankRaw S.code α ↔ HasRankRaw T.code α)
    (raw : Reaches S.code T.code) : Fan S where
  I := PUnit
  child := fun _=>T
  smaller := fun _=>less
  kept := fun _=>kept
  entry := fun _=>entry
  actual := fun _=>raw
  exactRank := by
    intro α
    constructor
    · intro hr
      exact ⟨fun _=>α,fun _=>(rank α).mp hr,by simp⟩
    · rintro ⟨f,hf,eq⟩
      have each : (⨆ u,f u)=f PUnit.unit := by
        apply le_antisymm
        · apply Ordinal.iSup_le
          intro u
          cases u
          exact le_rfl
        · exact Ordinal.le_iSup f PUnit.unit
      rw [eq,each]
      exact (rank _).mpr (hf PUnit.unit)

noncomputable def activePlan {r : ℕ} {root : Tag} (X : Active r root) : Fan (.active X) := by
  cases h : X.words with
  | zero =>
    exact single (S:=.active X) (T:=.calling (X.caller h))
      (by change Step X.book.jobs (.active X.words::X.book.jobs); rw [h]; exact .atom _)
      List.prefix_rfl rfl (fun _=>X.zero_call h) (zero_reaches X h)
  | succ q =>
    let pickChild (m : ℕ) : State r root := .active (spawn X q m (pick X.tile q m))
    refine ⟨ℕ,pickChild,fun m=>spawn_budget X q m h _,fun m=>spawn_keep X q m _,fun _=>rfl,?_,?_⟩
    · intro α
      have cl : case X.pattern=.limit := X.tile.is_limit X.words
      exact limit_rank_iff_replay cl (fun m=>spawn_open X q m h (pick X.tile q m))
        (fun m=>spawn_replay X q m (pick X.tile q m))
    · intro m
      have cl : case X.pattern=.limit := X.tile.is_limit X.words
      exact (Reaches.openAt cl (spawn_open X q m h (pick X.tile q m))).trans
        (replay_reaches (spawn_replay X q m (pick X.tile q m)))

noncomputable def callPlan {r : ℕ} {root tag : Tag} (D : Book r root tag) (F : CallData D) :
    Fan (State.calling (packed F)) ⊕ Terminal (State.calling (packed F)) := by
  cases D with
  | root => exact .inr ⟨F,rfl,rfl,rfl⟩
  | link T B q t rest =>
    cases t with
    | zero =>
      exact .inl (single (S:=.calling (packed F)) (T:=.calling (pop F)) (pop_budget F) List.prefix_rfl rfl (fun _=>(pop_replay F).rank_iff) (replay_reaches (pop_replay F)))
    | succ t =>
      let U := Classical.choice (answer F)
      exact .inl (single (S:=.calling (packed F)) (T:=.active U.active) U.smaller U.retained U.entry (fun _=>U.replay.rank_iff) (replay_reaches U.replay))

noncomputable def plan {r : ℕ} {root : Tag} : (S : State r root)→Fan S ⊕ Terminal S
  | .active X => .inl (activePlan X)
  | .calling X => callPlan X.book X.data

noncomputable def exit {r : ℕ} {root : Tag} (S : State r root) : Option Pat :=
  match plan S with
  | .inl _ => none
  | .inr T => some (packed T.caller).pattern

noncomputable def next {r : ℕ} {root : Tag} (T S : State r root) : Prop :=
  match plan S with
  | .inl F => ∃ i,F.child i=T
  | .inr _ => False

noncomputable def grammar (r : ℕ) (root : Tag) : Grammar (State r root) where
  code := State.code
  budget := State.budget
  exit := exit
  next := next
  lower := by
    intro S T move
    cases h : plan S with
    | inl F =>
      simp only [next,h] at move
      obtain ⟨i,rfl⟩ := move
      exact (F.smaller i).descends
    | inr F => simp [next,h] at move
  noNext := by
    intro S P doneAt T move
    cases h : plan S with
    | inl F => simp [exit,h] at doneAt
    | inr F => simp [next,h] at move
  atExit := by
    intro S P doneAt
    cases h : plan S with
    | inl F => simp [exit,h] at doneAt
    | inr F =>
      simp only [exit,h,Option.some.injEq] at doneAt
      rw [F.same,doneAt]
  atBranch := by
    intro S fresh
    cases h : plan S with
    | inr F => simp [exit,h] at fresh
    | inl F =>
      constructor
      · rintro ⟨α,hr⟩ T mv
        obtain ⟨a,all,_⟩ := (F.exactRank α).mp hr
        simp only [next,h] at mv
        obtain ⟨i,rfl⟩ := mv
        exact ⟨a i,all i⟩
      · intro allow
        have all (i : F.I) : Ranked (F.child i).code := allow _ (by simp only [next,h]; exact ⟨i,rfl⟩)
        classical
        choose a ha using all
        exact ⟨⨆ i,a i,(F.exactRank _).mpr ⟨a,ha,rfl⟩⟩

theorem next_keeps {r : ℕ} {root : Tag} {S T : State r root}
    (move : (grammar r root).next T S) : S.retained<+:T.retained := by
  change next T S at move
  cases e : plan S with
  | inl F =>
    simp only [next,e] at move
    obtain ⟨i,rfl⟩ := move
    exact F.kept i
  | inr F => simp [next,e] at move

theorem path_keeps {r : ℕ} {root : Tag} {S T : State r root}
    (move : Relation.ReflTransGen (grammar r root).next T S) : S.retained<+:T.retained := by
  induction move with
  | refl => exact List.prefix_rfl
  | tail _ step ih => exact (next_keeps step).trans ih

theorem next_entry {r : ℕ} {root : Tag} {S T : State r root}
    (move : (grammar r root).next T S) : T.entryPrefix=S.entryPrefix := by
  change next T S at move
  cases p : plan S with
  | inl F =>
    simp only [next,p] at move
    obtain ⟨i,rfl⟩ := move
    exact F.entry i
  | inr F => simp [next,p] at move

theorem path_entry {r : ℕ} {root : Tag} {S T : State r root}
    (move : Relation.ReflTransGen (grammar r root).next T S) : T.entryPrefix=S.entryPrefix := by
  induction move with
  | refl => rfl
  | tail _ next ih => exact ih.trans (next_entry next)

theorem next_reaches {r : ℕ} {root : Tag} {S T : State r root}
    (move : (grammar r root).next T S) : Reaches S.code T.code := by
  change next T S at move
  cases h : plan S with
  | inl F =>
    simp only [next,h] at move
    obtain ⟨i,rfl⟩ := move
    exact F.actual i
  | inr F => simp [next,h] at move

theorem path_reaches {r : ℕ} {root : Tag} {S T : State r root}
    (move : Relation.ReflTransGen (grammar r root).next T S) : Reaches S.code T.code := by
  induction move with
  | refl => exact .refl _
  | tail _ step ih => exact (next_reaches step).trans ih

theorem terminal_cert {r : ℕ} {root : Tag} {S : State r root} {P : Pat}
    (h : (grammar r root).exit S=some P) :
    ∃ T : Terminal S,P=(packed T.caller).pattern := by
  change exit S=some P at h
  cases e : plan S with
  | inl F => simp [exit,e] at h
  | inr T =>
    simp only [exit,e,Option.some.injEq] at h
    exact ⟨T,h.symm⟩

theorem numeric (r : ℕ) (root : Tag) : Numeric (grammar r root) where
  atExit := by
    intro S P endAt _
    obtain ⟨T,e⟩ := terminal_cert endAt
    change value S.code=value P
    rw [T.same,e]
  atBranch := by
    intro S fresh ⟨a,ha⟩
    change exit S=none at fresh
    cases e : plan S with
    | inr T => simp [exit,e] at fresh
    | inl F =>
      obtain ⟨f,hf,eq⟩ := (F.exactRank a).mp ha
      change value S.code=⨆ t : {t // next t S},value t.1.code
      rw [value_eq (show HasRankRaw S.code a from ha),eq]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro i
        let t : {t // next t S} := ⟨F.child i,by simp only [next,e]; exact ⟨i,rfl⟩⟩
        exact (value_eq (hf i)).symm.trans_le
          (Ordinal.le_iSup (fun t : {t // next t S}=>value t.1.code) t)
      · apply Ordinal.iSup_le
        rintro ⟨t,h⟩
        simp only [next,e] at h
        obtain ⟨i,rfl⟩ := h
        exact (value_eq (hf i)).trans_le (Ordinal.le_iSup f i)

theorem state_numeric {r : ℕ} {root : Tag} (S : State r root) {α : Ordinal.{0}} :
    HasRankRaw S.code α ↔
      (∀ l : Leaves (grammar r root) S,Ranked l.1) ∧ α=⨆ l : Leaves (grammar r root) S,value l.1 :=
by
  have exists_rank : Ranked S.code ↔ ∀ l : Leaves (grammar r root) S,Ranked l.1 := by
    change Ranked ((grammar r root).code S) ↔ _
    rw [(grammar r root).rank_iff_all_exits S]
    exact ⟨fun a ⟨_,t,move,h⟩=>a t _ move h,fun b t P move h=>b ⟨P,t,move,h⟩⟩
  constructor
  · intro h
    exact ⟨exists_rank.mp ⟨α,h⟩,(numeric r root).raw_rank_eq_sup_leaves h⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨a,ha⟩ := exists_rank.mpr h
    exact (numeric r root).raw_rank_eq_sup_leaves ha ▸ ha

end LogicUnity.CrossRepo.WideHeaderMachine

#print axioms LogicUnity.CrossRepo.WideHeaderMachine.state_numeric
