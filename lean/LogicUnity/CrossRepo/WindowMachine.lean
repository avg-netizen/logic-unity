import LogicUnity.TrackA.RawBLP

/-!
# A raw window machine

A cut reads a window of width `n` at index `i`. Its `E` move records an
extension by `m`, and its `M` move resolves the relocated index in the wider
window. A positive relocated index contributes a successor before the next
cut. The raw states carry Qi's existing operations.
-/

namespace LogicUnity.CrossRepo.Window

open LogicUnity.TrackA
open Raw (Pat HasRankRaw)

/-- The relocation of index `i` in width `n` after extending the width by `m`. -/
structure Machine where
  lift : ℕ → ℕ → ℕ → ℕ

inductive State where
  | raw (p : Pat)
  | cut (n i : ℕ)
  | scan (n i m : ℕ)
  | tick (n i : ℕ)

def State.kind : State → Raw.Case
  | .raw p => Raw.case p
  | .cut _ _ => .limit
  | .scan _ _ _ => .M
  | .tick _ _ => .successor

def State.drop : State → State
  | .raw p => .raw p.dropLast
  | .tick n i => .cut n i
  | s => s

def Machine.E (_D : Machine) : State → ℕ → Option State
  | .raw p, m => (Raw.E p m).map State.raw
  | .cut n i, m => some (.scan n i m)
  | _, _ => none

def Machine.resolve (w j : ℕ) : State :=
  match j with
  | 0 => .raw Raw.base
  | k + 1 => .tick w k

def Machine.M (D : Machine) : State → Option State
  | .raw p => (Raw.M p).map State.raw
  | .scan n i m => some (resolve (n + m) (D.lift n i m))
  | _ => none

/-- Qi's five rank clauses on the extended grammar. -/
inductive Machine.Rank (D : Machine) : State → Ordinal.{0} → Prop where
  | zero {s : State} : s.kind = .zero → Rank D s 0
  | del {s : State} {a : Ordinal.{0}} : s.kind = .del → Rank D s.drop a → Rank D s a
  | succ {s : State} {a : Ordinal.{0}} :
      s.kind = .successor → Rank D s.drop a → Rank D s (a + 1)
  | lim {s : State} (f : ℕ → Ordinal.{0}) (q : ℕ → State) :
      s.kind = .limit → (∀ m, D.E s (m + 1) = some (q m)) →
      (∀ m, Rank D (q m) (f m)) → Rank D s (⨆ m, f m)
  | trans {s q : State} {a : Ordinal.{0}} :
      s.kind = .M → D.M s = some q → Rank D q a → Rank D s a

theorem Machine.rank_base (D : Machine) : D.Rank (.raw Raw.base) 0 :=
  .zero rfl

/-- Every raw rank derivation is preserved in the extended grammar. -/
theorem Machine.rank_of_raw (D : Machine) {p : Pat} {a : Ordinal.{0}}
    (h : HasRankRaw p a) : D.Rank (.raw p) a := by
  induction h with
  | zero hc => exact .zero hc
  | del hc _ ih => exact .del hc ih
  | succ hc _ ih => exact .succ hc ih
  | lim f q hc hE _ ih =>
    exact .lim f (fun m => .raw (q m)) hc (fun m => by simp [Machine.E, hE m]) ih
  | trans hc hM _ ih => exact .trans hc (by simp [Machine.M, hM]) ih

private theorem rank_to_raw {D : Machine} {s : State} {a : Ordinal.{0}}
    (h : D.Rank s a) : ∀ p, s = .raw p → HasRankRaw p a := by
  induction h with
  | zero hc =>
    rintro p rfl
    exact .zero hc
  | del hc _ ih =>
    rintro p rfl
    exact .del hc (ih p.dropLast rfl)
  | succ hc _ ih =>
    rintro p rfl
    exact .succ hc (ih p.dropLast rfl)
  | lim f q hc hE _ ih =>
    rintro p rfl
    let rows m := (Raw.E p (m + 1)).getD Raw.base
    have hrows (m : ℕ) : Raw.E p (m + 1) = some (rows m) ∧ q m = .raw (rows m) := by
      have hm := hE m
      change (Raw.E p (m + 1)).map State.raw = some (q m) at hm
      cases he : Raw.E p (m + 1) with
      | none => simp [he] at hm
      | some r =>
        have hq : .raw r = q m := by simpa [he] using hm
        exact ⟨by simp [rows, he], by simpa [rows, he] using hq.symm⟩
    exact .lim f rows hc (fun m => (hrows m).1) (fun m => ih m _ (hrows m).2)
  | trans hc hM _ ih =>
    rintro p rfl
    change (Raw.M p).map State.raw = some _ at hM
    cases hm : Raw.M p with
    | none => simp [hm] at hM
    | some r =>
      simp [hm] at hM
      exact .trans hc hm (ih r hM.symm)

/-- The extended grammar gives precisely the original ranks on raw patterns. -/
theorem Machine.rank_raw_iff (D : Machine) (p : Pat) (a : Ordinal.{0}) :
    D.Rank (.raw p) a ↔ HasRankRaw p a :=
  ⟨fun h => rank_to_raw h p rfl, D.rank_of_raw⟩

/-- A state has at most one rank. -/
theorem Machine.rank_unique {D : Machine} {s : State} {a b : Ordinal.{0}}
    (h₁ : D.Rank s a) (h₂ : D.Rank s b) : a = b := by
  induction h₁ generalizing b with
  | zero hc =>
    cases h₂ <;> simp_all
  | del hc _ ih =>
    cases h₂ <;> simp_all
    exact ih ‹_›
  | succ hc _ ih =>
    cases h₂ <;> simp_all
    exact ih ‹_›
  | lim f q hc hE _ ih =>
    cases h₂
    case lim g r hr _ hE' =>
      have he : f = g := funext fun m => by
        have hqr : q m = r m := Option.some.inj ((hE m).symm.trans (hE' m))
        exact ih m (hqr ▸ hr m)
      rw [he]
    all_goals simp_all
  | trans hc hM _ ih =>
    cases h₂
    case trans _ hM' hr =>
      have he := Option.some.inj (hM.symm.trans hM')
      exact ih (he ▸ hr)
    all_goals simp_all

/-- `Step D q s` means that the rank clause for `s` calls `q` directly. -/
inductive Machine.Step (D : Machine) : State → State → Prop where
  | del {s : State} : s.kind = .del → Step D s.drop s
  | succ {s : State} : s.kind = .successor → Step D s.drop s
  | lim {s q : State} (m : ℕ) :
      s.kind = .limit → D.E s (m + 1) = some q → Step D q s
  | trans {s q : State} : s.kind = .M → D.M s = some q → Step D q s

/-- Every ranked state is accessible for its rank calls, including calls that preserve rank. -/
theorem Machine.rank_acc {D : Machine} {s : State} {a : Ordinal.{0}}
    (h : D.Rank s a) : Acc D.Step s := by
  induction h with
  | zero hc =>
    refine .intro _ ?_
    intro q hq
    cases hq <;> simp_all
  | del hc _ ih =>
    refine .intro _ ?_
    intro q hq
    cases hq <;> simp_all
  | succ hc _ ih =>
    refine .intro _ ?_
    intro q hq
    cases hq <;> simp_all
  | lim f q hc hE _ ih =>
    refine .intro _ ?_
    intro r hr
    cases hr
    case lim m _ hE' =>
      have he := Option.some.inj ((hE m).symm.trans hE')
      exact he ▸ ih m
    all_goals simp_all
  | trans hc hM _ ih =>
    refine .intro _ ?_
    intro r hr
    cases hr
    case trans _ hM' =>
      have he := Option.some.inj (hM.symm.trans hM')
      exact he ▸ ih
    all_goals simp_all

end LogicUnity.CrossRepo.Window
