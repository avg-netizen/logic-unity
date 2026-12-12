import LogicUnity.CrossRepo.WideAlternatingSeam

/-! A normalization containing literal deletions as well as
M moves is rank-neutral. This is the transport needed by the
cleanup recurrence, not a proof that the terminal ranks exist. -/
namespace LogicUnity.CrossRepo.WideNormalizationTrace

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6

inductive Replay : ℕ → Pat → Pat → Prop
  | done (P : Pat) : Replay 0 P P
  | transient {n : ℕ} {P Q R : Pat} : case P=.M → M P=some Q →
      Replay n Q R → Replay (n+1) P R
  | remove {n : ℕ} {P R : Pat} : case P=.del →
      Replay n P.dropLast R → Replay (n+1) P R

theorem Replay.append {m n : ℕ} {P Q R : Pat} (h : Replay m P Q)
    (tail : Replay n Q R) : Replay (m+n) P R := by
  induction h with
  | done => simpa using tail
  | transient hc hm _ ih => simpa only [Nat.succ_add] using Replay.transient hc hm (ih tail)
  | remove hc _ ih => simpa only [Nat.succ_add] using Replay.remove hc (ih tail)

theorem Replay.rank_iff {n : ℕ} {P Q : Pat} {α : Ordinal.{0}}
    (h : Replay n P Q) : HasRankRaw P α ↔ HasRankRaw Q α := by
  induction h with
  | done => exact Iff.rfl
  | @transient n P Q R hc hm _ ih =>
    have step : moves 1 P = some Q := by simp [moves,hc,hm]
    exact (moves_rank_iff step).trans ih
  | remove hc _ ih =>
    rw [←ih]
    refine ⟨fun h=>?_,HasRankRaw.del hc⟩
    cases h with
    | zero h | succ h _ | lim _ _ h _ _ | trans h _ _ => rw [hc] at h; cases h
    | del _ hr => exact hr

theorem limit_rank_iff_replay {P : Pat} {start stop : ℕ → Pat} {k : ℕ → ℕ}
    {α : Ordinal.{0}}
    (kind : case P=.limit) (children : ∀ m, E P (m+1)=some (start m))
    (replay : ∀ m, Replay (k m) (start m) (stop m)) :
    HasRankRaw P α ↔
      ∃ f : ℕ → Ordinal.{0}, (∀ m, HasRankRaw (stop m) (f m)) ∧ α=⨆ m,f m := by
  constructor
  · intro h
    cases h with
    | zero h | del h _ | succ h _ | trans h _ _ => rw [kind] at h; cases h
    | lim f old _ E' ranks =>
      refine ⟨f,fun m=>?_,rfl⟩
      have h := Option.some.inj ((E' m).symm.trans (children m))
      exact (replay m).rank_iff.mp (h ▸ ranks m)
  · rintro ⟨f,hr,rfl⟩
    exact .lim f start kind children (fun m=>(replay m).rank_iff.mpr (hr m))

end LogicUnity.CrossRepo.WideNormalizationTrace

#print axioms LogicUnity.CrossRepo.WideNormalizationTrace.Replay.rank_iff
#print axioms LogicUnity.CrossRepo.WideNormalizationTrace.limit_rank_iff_replay
