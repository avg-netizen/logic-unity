import LogicUnity.CrossRepo.PointerCoverExactCompare

/-!
# Read the literal events behind a compiled mixed pointer word
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}

/-- Parsing does not need the original number of children. Each
occurrence of a child is given its own slot. Links still name absolute
positions in the word, including positions occupied by other links. -/
inductive Event where
  | kid (p : Mixed)
  | link (i : ℕ)

abbrev Events := List Event
variable {s v : Events} {e : Event} {kids : Fin d → Mixed}

def event (kids : Fin d → Mixed) (i : ℕ) : Event :=
  if h : i < d then .kid (kids ⟨i,h⟩) else .link (i-d)

def events (kids : Fin d → Mixed) (w : Word) : Events := w.map (event kids)

def Event.digit : Event → ℕ
  | .kid _ => 0
  | .link i => i+3

def Event.child : Event → Mixed
  | .kid p => p
  | .link _ => .seed

def branch (s : Events) (i : Fin s.length) := s[i].child

def spell (s : Events) : Word :=
  s.mapIdx fun i a => match a with
  | .kid _ => i
  | .link p => s.length+p

theorem event_low (kids : Fin d → Mixed) (i : ℕ) : (event kids i).digit = low d i := by
  unfold event low
  split <;> rfl

theorem events_low (kids : Fin d → Mixed) (w : Word) :
    (events kids w).map Event.digit = lower d w := by
  simp only [events,lower,List.map_map]
  exact List.map_congr_left fun _ _ => event_low ..

theorem events_spell (s : Events) : events (branch s) (spell s) = s := by
  apply List.ext_getElem (by simp [events,spell])
  intro i m h
  simp only [events,spell,List.getElem_map,List.getElem_mapIdx]
  generalize H : s[i] = a
  cases a with
  | kid p => simp [event,h,branch,H,Event.child]
  | link j => simp [event]

def legalEvent (k : ℕ) : Event → Prop
  | .kid p => p.legal
  | .link i => i < k

def proper (k : ℕ) : Events → Prop
  | [] => True
  | e :: t => legalEvent k e ∧ proper (k+1) t

theorem proper_iff (k : ℕ) (s : Events) :
    proper k s ↔ ∀ i (h : i < s.length), legalEvent (k+i) s[i] := by
  induction s generalizing k with
  | nil => simp [proper]
  | cons a t ih =>
    rw [proper,ih]
    constructor
    · rintro ⟨u,v⟩ (_|i) h
      · exact u
      rw [List.getElem_cons_succ,show k+i.succ=k+1+i by omega]
      exact v _ _
    intro u
    refine ⟨u 0 (by simp),?_⟩
    intro i h
    have v := u (i+1) (by simpa)
    simpa [show k+(i+1)=k+1+i by omega] using v

theorem legal_iff (k : ℕ) (e : Event) : legalEvent k e ↔
    e.child.legal ∧ (e.digit = 0 ∨ 3 ≤ e.digit ∧ e.digit < k+3) := by
  cases e <;> simp [legalEvent,Event.digit,Event.child,Mixed.legal]

theorem proper_zero (s : Events) : proper 0 s ↔
    (∀ i, (branch s i).legal) ∧ Allowed (s.map Event.digit) := by
  rw [proper_iff]
  constructor
  · intro h
    constructor
    · exact fun i => ((legal_iff _ _).mp (h i i.isLt)).1
    intro i g
    simp only [List.getElem_map]
    exact (by simpa using ((legal_iff _ _).mp (h i (by simpa using g))).2)
  rintro ⟨l,r⟩ i h
  rw [legal_iff,Nat.zero_add]
  have t := r i (by simpa using h)
  simp only [List.getElem_map] at t
  exact ⟨l ⟨i,h⟩,t⟩

theorem events_proper (h : ∀ i, (kids i).legal) (v : Allowed (lower d w)) :
    proper 0 (events kids w) := by
  rw [proper_zero,events_low]
  refine ⟨?_,v⟩
  intro i
  change ((events kids w)[i.val]'i.isLt).child.legal
  simp only [events,List.getElem_map,event]
  split
  · exact h _
  exact True.intro

def pack (p q : Mixed) (s : Events) : Mixed :=
  .move p q s.length (branch s) (spell s)

theorem pack_legal (u : p.legal) (v : q.legal) (h : proper 0 s) : (pack p q s).legal := by
  obtain ⟨a,b⟩ := (proper_zero s).mp h
  refine ⟨u,v,a,?_⟩
  rw [← events_low (branch s),events_spell]
  exact b

#print axioms events_spell
#print axioms proper_iff
#print axioms proper_zero
#print axioms events_proper
#print axioms pack_legal

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
