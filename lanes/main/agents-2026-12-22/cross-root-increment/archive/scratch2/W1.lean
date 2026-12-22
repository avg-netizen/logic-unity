import LogicUnity.CrossRepo.RoadCrossRootIncSame

/-!
# CROSS-ROOT: words with index letters over a base with the same head
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {U : Pat} {i n : ℕ} {u v : Expr} {s : Cnf} {f : NONote}

/-! ## Digits of Codex's exact sums -/

theorem mem_addOnto {o₂ : Option Expr} {e₂ : NONote} {ys : Cnf} {d : Option Expr × NONote} :
    ∀ xs : Cnf, d ∈ cnfAddOnto o₂ e₂ ys xs → d ∈ xs ∨ d ∈ ys
  | [], h => .inr h
  | (o₁,e₁)::t, h => by
    rw [cnfAddOnto] at h
    split at h
    · exact .inr h
    · rcases List.mem_cons.mp h with rfl|h
      · exact .inl List.mem_cons_self
      · rcases mem_addOnto t h with a|a
        · exact .inl (List.mem_cons_of_mem _ a)
        · exact .inr a

theorem mem_add {xs ys : Cnf} {d : Option Expr × NONote} (h : d ∈ cnfAdd xs ys) :
    d ∈ xs ∨ d ∈ ys := by
  cases ys with
  | nil => exact .inl h
  | cons hd t => exact mem_addOnto xs h

/-- A property of the expressions occurring in the digits of a sum. -/
def Digs (Q : Expr → Prop) (c : Cnf) : Prop := ∀ o e, (o,e) ∈ c → ∀ w, o = some w → Q w

theorem Digs.add {Q : Expr → Prop} {xs ys : Cnf} (a : Digs Q xs) (b : Digs Q ys) :
    Digs Q (cnfAdd xs ys) := by
  intro o e m w ow
  rcases mem_add m with h|h
  · exact a o e h w ow
  · exact b o e h w ow

/-- The NONote one. -/
def nOne : NONote := wDigit 0

theorem nOne_repr : nOne.repr = 1 := by
  rw [nOne,wDigit_repr]
  norm_num

theorem nOne_pos : (0:NONote) < nOne := by
  change (0:NONote).repr < nOne.repr
  rw [nOne_repr]
  exact zero_lt_one

theorem mulPow_one (o : Option Expr) (e : NONote) (t : Cnf) :
    cnfMulPow ((o,e)::t) nOne = [(o,e+nOne)] := by
  change (if (0:NONote) < nOne then [(o,e+nOne)] else (o,e)::t) = _
  rw [if_pos nOne_pos]

theorem Digs.mulOne {Q : Expr → Prop} {xs : Cnf} (a : Digs Q xs) : Digs Q (cnfMulPow xs nOne) := by
  cases xs with
  | nil => exact a
  | cons hd t =>
    obtain ⟨o,e⟩ := hd
    rw [mulPow_one]
    intro o' e' m w ow
    obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    exact a o' e List.mem_cons_self w ow

theorem Digs.print {c : Cnf} (a : Digs (Printable i) c)
    (b : ∀ e, (none,e) ∈ c → 0 < e.repr) : PrintSum i c := by
  induction c with
  | nil => trivial
  | cons hd t ih =>
    obtain ⟨o,e⟩ := hd
    have at' : Digs (Printable i) t := fun o' e' m => a o' e' (List.mem_cons_of_mem _ m)
    have bt : ∀ e, (none,e) ∈ t → 0 < e.repr := fun e' m => b e' (List.mem_cons_of_mem _ m)
    cases o with
    | none => exact ⟨b e List.mem_cons_self,ih at' bt⟩
    | some w => exact ⟨a _ e List.mem_cons_self w rfl,ih at' bt⟩

theorem Digs.clean {c : Cnf} (a : Digs (Clean F) c) : CleanSum F c := by
  induction c with
  | nil => trivial
  | cons hd t ih =>
    obtain ⟨o,e⟩ := hd
    have at' : Digs (Clean F) t := fun o' e' m => a o' e' (List.mem_cons_of_mem _ m)
    cases o with
    | none => exact ih at'
    | some w => exact ⟨a _ e List.mem_cons_self w rfl,ih at'⟩

theorem Digs.stage {c : Cnf} (a : Digs (fun w => lastStage w ≤ n) c) : lastSum c ≤ n := by
  induction c with
  | nil => exact Nat.zero_le n
  | cons hd t ih =>
    obtain ⟨o,e⟩ := hd
    have at' : Digs (fun w => lastStage w ≤ n) t :=
      fun o' e' m => a o' e' (List.mem_cons_of_mem _ m)
    cases o with
    | none => exact ih at'
    | some w =>
      rw [lastSum]
      exact max_le (a _ e List.mem_cons_self w rfl) (ih at')

theorem digs_of_printable : ∀ c : Cnf, PrintableSum i c → Digs (Printable i) c
  | [], _ => fun _ _ m => absurd m List.not_mem_nil
  | (none,_)::_, h => h.elim
  | (some w,e)::t, h => by
    intro o' e' m w' ow
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨rfl,_⟩ := Prod.mk.inj eq
      obtain rfl := Option.some.inj ow
      exact h.1
    · exact digs_of_printable t h.2 o' e' m w' ow

theorem no_none_of_printable : ∀ c : Cnf, PrintableSum i c → ∀ e, (none,e) ∉ c
  | [], _ => fun _ m => absurd m List.not_mem_nil
  | (none,_)::_, h => h.elim
  | (some w,e)::t, h => by
    intro e' m
    rcases List.mem_cons.mp m with eq|m
    · cases (Prod.mk.inj eq).1
    · exact no_none_of_printable t h.2 e' m

theorem digs_of_clean : ∀ c : Cnf, CleanSum F c → Digs (Clean F) c
  | [], _ => fun _ _ m => absurd m List.not_mem_nil
  | (none,_)::t, h => by
    intro o' e' m w' ow
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨rfl,_⟩ := Prod.mk.inj eq
      cases ow
    · exact digs_of_clean t h o' e' m w' ow
  | (some w,e)::t, h => by
    intro o' e' m w' ow
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨rfl,_⟩ := Prod.mk.inj eq
      obtain rfl := Option.some.inj ow
      exact h.1
    · exact digs_of_clean t h.2 o' e' m w' ow

theorem digs_of_stage : ∀ c : Cnf, lastSum c ≤ n → Digs (fun w => lastStage w ≤ n) c
  | [], _ => fun _ _ m => absurd m List.not_mem_nil
  | (none,_)::t, h => by
    intro o' e' m w' ow
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨rfl,_⟩ := Prod.mk.inj eq
      cases ow
    · exact digs_of_stage t h o' e' m w' ow
  | (some w,e)::t, h => by
    rw [lastSum,max_le_iff] at h
    intro o' e' m w' ow
    rcases List.mem_cons.mp m with eq|m
    · obtain ⟨rfl,_⟩ := Prod.mk.inj eq
      obtain rfl := Option.some.inj ow
      exact h.1
    · exact digs_of_stage t h.2 o' e' m w' ow

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
