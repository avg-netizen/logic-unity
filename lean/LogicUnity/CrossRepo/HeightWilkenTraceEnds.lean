import LogicUnity.CrossRepo.HeightWilkenTraceEncode

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

/-!
# The last path of an unmarked forest

The final point may coincide with the ends of several row-one
intervals. Keep the path of last children intact. The complete forest
preceding each child then ends strictly inside its parent's interval.
-/

abbrev Stem := List (ℕ × Trace)

def GoodStem (N i : ℕ) : Stem → Prop
  | [] => True
  | (j,L)::xs => j ≤ i ∧ j < N ∧ Legal N (j+1) L ∧ GoodStem N (j+1) xs ∧ (xs = [] → L = .nil)

def GoodTail (N i : ℕ) (t : TailCode Trace) :=
  Legal N i t.1 ∧ GoodStem N i t.2 ∧ (t.2 = [] → t.1 = .nil)

inductive Ends (R : Rows) : (ℕ → O) → ℕ → Stem → O → O → Prop
  | nil {A : ℕ → O} {i : ℕ} {u y : O} : u ≤ y → Ends R A i [] u y
  | cons {A : ℕ → O} {i j : ℕ} {L : Trace} {xs : Stem} {u c e d y : O} :
      j ≤ i → u < c → Links R A j c →
      Play R (install A j c) (j+1) L c e →
      Ends R (install A j c) (j+1) xs e d →
      R 1 c d → d ≤ y → Ends R A i ((j,L)::xs) u y

def TailRun (R : Rows) (A : ℕ → O) (i : ℕ) (t : TailCode Trace) (u y : O) :=
  ∃ v, Play R A i t.1 u v ∧ Ends R A i t.2 v y

variable {L : Trace} {xs : Stem} {p : TailCode Trace}

theorem GoodStem.parts (h : GoodStem N i ((j,L)::xs)) :
    j ≤ i ∧ j < N ∧ Legal N (j+1) L ∧ GoodStem N (j+1) xs ∧ (xs = [] → L = .nil) := h

theorem GoodStem.change (h : GoodStem N i ((j,L)::xs)) (l : j ≤ k) :
    GoodStem N k ((j,L)::xs) := ⟨l,h.parts.2⟩

theorem GoodStem.mem (h : GoodStem N i xs) :
    xs.map (Prod.map id (tag N)) ∈ Alphabet N (tags N) := by
  induction xs generalizing i with
  | nil => simp [Alphabet]
  | cons p xs ih =>
    obtain ⟨j,L⟩ := p
    obtain ⟨_,hj,hL,hx,_⟩ := h.parts
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨hj,tag_mem hL hj⟩
    · exact ih hx q hq

theorem GoodTail.mem (h : GoodTail N i p) (hi : i ≤ N) :
    encodeTail N p ∈ TailSet N (tags N) := ⟨tag_mem h.1 hi, h.2.1.mem⟩

theorem Ends.le (h : Ends R A i xs u y) : u ≤ y := by
  induction h with
  | nil l => exact l
  | cons _ l _ p _ _ q ih => exact ((l.le.trans p.le).trans ih).trans q

theorem Ends.lt (h : Ends R A i xs u y) (ne : xs ≠ []) : u < y := by
  cases h with
  | nil => exact (ne rfl).elim
  | cons _ l _ p r _ q => exact ((l.trans_le p.le).trans_le r.le).trans_le q

theorem TailRun.le (h : TailRun R A i p u y) : u ≤ y := by
  obtain ⟨_,t,r⟩ := h
  exact t.le.trans r.le

theorem install_agree (c : O) (q : ∀ k < j, A k = B k) :
    ∀ k < j+1, install A j c k = install B j c k := by
  intro k kj
  rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl|kj
  · rw [install_same, install_same]
  · rw [install_before kj, install_before kj, q _ kj]

theorem links_agree (p : Links R A j c) (q : ∀ k < j, A k = B k) : Links R B j c := by
  intro k kj
  rw [← q _ kj]
  exact p _ kj

theorem Ends.congr (h : Ends R A i xs u y) (q : ∀ k < i, A k = B k) : Ends R B i xs u y := by
  induction h generalizing B with
  | nil l => exact .nil l
  | cons ji l p t _ r e ih =>
    have a := fun k kj => q k (lt_of_lt_of_le kj ji)
    exact .cons ji l (links_agree p a) (t.congr (install_agree _ a))
      (ih (install_agree _ a)) r e

theorem Ends.change (h : Ends R A i ((j,L)::xs) u y) (q : ∀ k < j, A k = B k)
    (jk : j ≤ k) (l : v ≤ u) (e : y ≤ b) : Ends R B k ((j,L)::xs) v b := by
  cases h with
  | cons _ m p t x r d =>
    exact .cons jk (l.trans_lt m) (links_agree p q) (t.congr (install_agree _ q))
      (x.congr (install_agree _ q)) r (d.trans e)

theorem TailRun.congr (h : TailRun R A i p u y) (q : ∀ k < i, A k = B k) : TailRun R B i p u y := by
  obtain ⟨v,t,r⟩ := h
  exact ⟨v, t.congr q, r.congr q⟩

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.GoodTail.mem
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Ends.change
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.TailRun.congr

