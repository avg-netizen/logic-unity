import LogicUnity.CrossRepo.HeightWilkenTraceLastPath

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

/-!
# A path to a distinguished point

At each vertex, store the complete portion before the chosen child
and the terminal decomposition after it. The last vertex is the
point itself, with its whole body as terminal decomposition. The
empty path contributes zero to the maximum of the marked positions.
-/

abbrev Path := List (ℕ × Side Trace)

def GoodSide (N i : ℕ) (p : Side Trace) := Legal N i p.1 ∧ GoodTail N i p.2

def GoodPath (N i : ℕ) : Path → Prop
  | [] => True
  | (j,s)::xs => j ≤ i ∧ j < N ∧ GoodSide N (j+1) s ∧
      GoodPath N (j+1) xs ∧ (xs = [] → s.1 = .nil)

def GoodMark (N i : ℕ) (p : Descriptor Trace) :=
  GoodSide N i p.1 ∧ GoodPath N i p.2 ∧ p.2 ≠ []

inductive Focus (R : Rows) : (ℕ → O) → ℕ → Path → O → O → O → Prop
  | nil {A : ℕ → O} {i : ℕ} {u y : O} : u ≤ y → Focus R A i [] u y 0
  | cons {A : ℕ → O} {i j : ℕ} {s : Side Trace} {xs : Path} {u c e w d y x : O} :
      j ≤ i → u < c → Links R A j c →
      Play R (install A j c) (j+1) s.1 c e →
      Focus R (install A j c) (j+1) xs e w x →
      TailRun R (install A j c) (j+1) s.2 w d →
      R 1 c d → d ≤ y → Focus R A i ((j,s)::xs) u y (max c x)

def Marked (R : Rows) (A : ℕ → O) (i : ℕ) (p : Descriptor Trace) (u y x : O) :=
  ∃ e w, Play R A i p.1.1 u e ∧ Focus R A i p.2 e w x ∧ TailRun R A i p.1.2 w y

variable {S : Side Trace} {xs : Path} {p : Descriptor Trace}

theorem GoodPath.parts (h : GoodPath N i ((j,S)::xs)) :
    j ≤ i ∧ j < N ∧ GoodSide N (j+1) S ∧ GoodPath N (j+1) xs ∧
      (xs = [] → S.1 = .nil) := h

theorem GoodPath.change (h : GoodPath N i ((j,S)::xs)) (l : j ≤ k) :
    GoodPath N k ((j,S)::xs) := ⟨l,h.parts.2⟩

theorem GoodSide.mem (h : GoodSide N i S) (hi : i ≤ N) :
    encodeSide N S ∈ SideSet N (tags N) := ⟨tag_mem h.1 hi,h.2.mem hi⟩

theorem GoodPath.mem (h : GoodPath N i xs) :
    xs.map (Prod.map id (encodeSide N)) ∈ Alphabet N (SideSet N (tags N)) := by
  induction xs generalizing i with
  | nil => simp [Alphabet]
  | cons p xs ih =>
    obtain ⟨j,S⟩ := p
    obtain ⟨_,hj,hS,hx,_⟩ := h.parts
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨hj,hS.mem hj⟩
    · exact ih hx q hq

theorem GoodMark.mem (h : GoodMark N i p) (hi : i ≤ N) :
    encode N p ∈ DescriptorSet N (tags N) := ⟨h.1.mem hi,h.2.1.mem⟩

theorem Focus.le (h : Focus R A i xs u y x) : u ≤ y := by
  induction h with
  | nil l => exact l
  | cons _ l _ p _ r _ q ih => exact (((l.le.trans p.le).trans ih).trans r.le).trans q

theorem Focus.within (h : Focus R A i xs u y x) : x ≤ y := by
  induction h with
  | nil => exact zero_le
  | cons _ _ _ p z r _ q ih =>
    exact (max_le (p.le.trans z.le) ih).trans (r.le.trans q)

theorem Focus.above (h : Focus R A i xs u y x) (ne : xs ≠ []) : u < x := by
  cases h with
  | nil => exact (ne rfl).elim
  | cons _ l => exact l.trans_le (le_max_left ..)

theorem Focus.lt (h : Focus R A i xs u y x) (ne : xs ≠ []) : u < y :=
  (h.above ne).trans_le h.within

theorem Marked.le (h : Marked R A i p u y x) : u ≤ y := by
  obtain ⟨_,_,l,z,r⟩ := h
  exact (l.le.trans z.le).trans r.le

theorem Marked.above (h : Marked R A i p u y x) (ne : p.2 ≠ []) : u < x := by
  obtain ⟨_,_,l,z,_⟩ := h
  exact l.le.trans_lt (z.above ne)

theorem Focus.congr (h : Focus R A i xs u y x) (q : ∀ k < i, A k = B k) :
    Focus R B i xs u y x := by
  induction h generalizing B with
  | nil l => exact .nil l
  | cons ji l p t _ r row e ih =>
    have a := fun k kj => q k (lt_of_lt_of_le kj ji)
    exact .cons ji l (links_agree p a) (t.congr (install_agree _ a))
      (ih (install_agree _ a)) (r.congr (install_agree _ a)) row e

theorem Focus.change (h : Focus R A i ((j,S)::xs) u y x) (q : ∀ k < j, A k = B k)
    (jk : j ≤ k) (l : v ≤ u) (e : y ≤ b) : Focus R B k ((j,S)::xs) v b x := by
  cases h with
  | cons _ m p t w r row d =>
    exact .cons jk (l.trans_lt m) (links_agree p q) (t.congr (install_agree _ q))
      (w.congr (install_agree _ q)) (r.congr (install_agree _ q)) row (d.trans e)

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.GoodMark.mem
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Focus.above
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Marked.above
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Focus.change

