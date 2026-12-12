import LogicUnity.CrossRepo.WindowEnumerated
import LogicUnity.CrossRepo.WindowSearch

/-! A finite-code atlas needs only three executable atomic tests to run
the existing I-1 queries. Certification separates the proof that these
tests implement the intended presentation from the executable windows. -/
namespace LogicUnity.CrossRepo.Window.Enumerated

open Ordinal OriginalProblems.Patterns Proofs.N61
private abbrev O := Ordinal.{0}
variable {α : Type*} [LinearOrder α]

/-- Executable atomic tests on the code language. -/
structure Atoms (α : Type*) where
  row : Fin 2 → α → α → Bool
  isZero : α → Bool
  addEq : α → α → α → Bool

structure Faithful (B : Atoms α) (val : α ↪o O) (R : Rows) : Prop where
  row : ∀ k a b, B.row k a b = true ↔ R k (val a) (val b)
  isZero : ∀ a, B.isZero a = true ↔ val a = 0
  addEq : ∀ a b c, B.addEq a b c = true ↔ val a + val b = val c

namespace Atlas
variable (A : Atlas α)

def table (B : Atoms α) (n : ℕ) : SignedDiagram 1 (A.size n) :=
  (fun k i j => B.row k (A.read n i) (A.read n j),
   fun i => B.isZero (A.read n i),
   fun i j l => B.addEq (A.read n i) (A.read n j) (A.read n l))

def run (B : Atoms α) (q : Query) (n : ℕ) : Option State :=
  (search q (A.table B n)).map (fun (i : Fin (A.size n)) => .cut n i.val)

/-- The same code is used in both stages, so every signed bit is
preserved and reflected on the embedded slots. -/
theorem table_row_embed (B : Atoms α) (n m : ℕ) (k : Fin 2) (i j : Fin (A.size n)) :
    (A.table B (n+m)).1 k (A.embed n m i) (A.embed n m j) = (A.table B n).1 k i j := by
  simp [table]

theorem table_zero_embed (B : Atoms α) (n m : ℕ) (i : Fin (A.size n)) :
    (A.table B (n+m)).2.1 (A.embed n m i) = (A.table B n).2.1 i := by
  simp [table]

theorem table_add_embed (B : Atoms α) (n m : ℕ) (i j k : Fin (A.size n)) :
    (A.table B (n+m)).2.2 (A.embed n m i) (A.embed n m j) (A.embed n m k) =
      (A.table B n).2.2 i j k := by
  simp [table]

theorem table_exact {B : Atoms α} {val : α ↪o O} {R : Rows} (h : Faithful B val R) (n : ℕ) :
    A.table B n = signedDiagram R 1 true (val ∘ A.read n) := by
  classical
  apply Prod.ext
  · funext k i j
    exact Bool.eq_iff_iff.2 ((h.row k _ _).trans (by simp [signedDiagram]))
  · apply Prod.ext
    · funext i
      exact Bool.eq_iff_iff.2 ((h.isZero _).trans (by simp [signedDiagram]))
    · funext i j l
      exact Bool.eq_iff_iff.2 ((h.addEq _ _ _).trans (by simp [signedDiagram]))

/-- A value available at any width remains available at every later one. -/
theorem exists_read_of_earlier {val : α ↪o O} {n m : ℕ} (hm : n ≤ m) {b : O}
    (h : b ∈ Set.range (val ∘ A.read n)) : b ∈ Set.range (val ∘ A.read m) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨A.slot m (A.nested hm (A.read_mem n i)), by simp⟩

/-- Any finite package of already enumerated codes occurs in one window. -/
theorem finite_available (s : Finset α) (ever : ∀ a ∈ s, ∃ n, a ∈ A.points n) :
    ∃ n, s ⊆ A.points n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Finset.empty_subset _⟩
  | @insert a s ha ih =>
    obtain ⟨n,hn⟩ := ever a (Finset.mem_insert_self _ _)
    obtain ⟨m,hm⟩ := ih (fun b hb => ever b (Finset.mem_insert_of_mem hb))
    exact ⟨max n m,Finset.insert_subset_iff.2
      ⟨A.nested (le_max_left _ _) hn, fun _ hb => A.nested (le_max_right _ _) (hm hb)⟩⟩

theorem read_range_mono (val : α ↪o O) :
    Monotone (fun n => Set.range (val ∘ A.read n)) :=
  fun _ _ h _ hb => A.exists_read_of_earlier h hb

/-- Exact rank for any long query once its canonical finite witness is
present and the enumeration covers the ordinals below the base.
No finite-minimal-sample witnesses are assumed of the windows. -/
theorem long_rank {B : Atoms α} {val : α ↪o O} {R : Rows}
    (bits : Faithful B val R) (hR : presents (· ≤ 1) true R)
    (n k : ℕ) :
    let x := longMinimum (k+1)
    let y := x ^ (x ^ ((k+1 : ℕ) : O))
    (∀ r : ℕ, 0 < r → r ≤ k+2 → x * (r : O) ∈ Set.range (val ∘ A.read n)) →
    y ∈ Set.range (val ∘ A.read n) →
    y + x * ((k+2 : ℕ) : O) ∈ Set.range (val ∘ A.read n) →
    (∀ b < x, ∃ w, b ∈ Set.range (val ∘ A.read w)) →
    ∃ i : Fin (A.size n), A.run B (.long k) n = some (.cut n i) ∧
      val (A.read n i) = x ∧ A.machine.Rank (.cut n i) x := by
  intro x y hm hy hc cov
  have H := search_long hR (val.strictMono.comp (A.read n).strictMono) k hm hy hc
  obtain ⟨i,hit,hi⟩ := H
  change val (A.read n i) = x at hi
  refine ⟨i,?_,hi,?_⟩
  · simp [run,A.table_exact bits,hit]
  · rw [← hi]
    apply A.rank_of_cover
    intro b hb
    exact cov b (hi ▸ hb)

theorem howard_rank {B : Atoms α} {val : α ↪o O} {R : Rows}
    (bits : Faithful B val R) (hR : presents (· ≤ 1) true R) (n : ℕ)
    (ha : howardThreshold ∈ Set.range (val ∘ A.read n))
    (hb : howardPartner ∈ Set.range (val ∘ A.read n))
    (hc : howardPartner + howardPartner ∈ Set.range (val ∘ A.read n))
    (cov : ∀ b < howardThreshold, ∃ w, b ∈ Set.range (val ∘ A.read w)) :
    ∃ i : Fin (A.size n), A.run B .howard n = some (.cut n i) ∧
      val (A.read n i) = howardThreshold ∧ A.machine.Rank (.cut n i) howardThreshold := by
  obtain ⟨i,hit,hi⟩ := search_howard hR (val.strictMono.comp (A.read n).strictMono) ha hb hc
  refine ⟨i,?_,hi,?_⟩
  · simp [run,A.table_exact bits,hit]
  · rw [← hi]
    apply A.rank_of_cover
    intro b hb
    exact cov b (hi ▸ hb)

end Atlas
end LogicUnity.CrossRepo.Window.Enumerated
