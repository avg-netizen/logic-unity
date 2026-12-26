-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceValid; 61 of 98 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceReading

/-! # HeightWilkenTraceValid

12 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Term`, `omega_mem`, `theta_bound`, `Valid`, `WordOK`, `Node.valid`, `Script.valid`, `Before.good`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

open Wilken2021

open ConeWilkenCompare (Frame Param)

open DotBuchholzWilken (Principal)

variable {F : Frame}

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

abbrev Term (F : Frame) (N : ℕ) := T F.Ω N 0

theorem theta_mem (h : j < N) (t : Term F N x) (b : x < F.Ω (j+2)) :
    Term F N (theta F.Ω N j x) := by
  cases j with
  | zero => exact Hull.self b t
  | succ k => exact Hull.high (Nat.zero_lt_succ _) h b t

theorem omega_mem (F : Frame) (h : j < N) : Term F N (F.Ω j) := by
  rw [← theta_zero h F.ladder]
  exact theta_mem h (Hull.zero_mem F.ladder) (F.ladder.pos _)

theorem theta_bound (h : j < N) (t : Term F N x) : theta F.Ω N j x < F.Ω (j+1) :=
  theta_lt_of_Tp F.ladder h (Wilken2021.lift F.ladder (Nat.zero_le j) h zero_le t)

structure Valid (F : Frame) (N j : ℕ) (s : Trace) (x : O) : Prop where
  rank : j < N
  body : Legal N (j+1) s
  term : Term F N x
  low : x < F.Ω (j+1)
  parse : ∃ u, F.Ω j ≤ u ∧ Term F N u ∧ x = theta F.Ω N j u

structure WordOK (F : Frame) (N i : ℕ) (s : Trace) (x : O) : Prop where
  legal : Legal N i s
  term : Term F N x
  low : x < F.Ω (i+1)

theorem Valid.stretched (h : Valid F N k a x) (ki : k ≤ i) :
    Term F N (stretch F N i k x) ∧ stretch F N i k x < F.Ω (i+1) := by
  have l := h.low.trans_le (F.ladder.strictMono.monotone (Nat.succ_le_succ ki))
  unfold stretch
  split
  · rename_i q
    exact ⟨theta_mem q.2 h.term (l.trans (F.ladder.lt_succ _)), theta_bound q.2 h.term⟩
  · exact ⟨h.term, l⟩

theorem empty_word (F : Frame) (N i : ℕ) : WordOK F N i .nil 0 :=
  ⟨trivial, Hull.zero_mem F.ladder, F.ladder.pos _⟩

theorem WordOK.cons (ki : k ≤ i) (p : Valid F N k a x) (q : WordOK F N i r y) :
    WordOK F N i (.cons k a r) (stretch F N i k x + y) :=
  ⟨⟨ki, p.rank, p.body, q.legal⟩, Hull.add (p.stretched ki).1 q.term,
    F.ladder.principal _ (p.stretched ki).2 q.low⟩

theorem Node.valid (H : Node F N j s x) : Valid F N j s x := by
  induction H using Node.rec
      (motive_2 := fun j _ _ y _ => Term F N y ∧ y < F.Ω (j+1))
      (motive_3 := fun i t y _ => WordOK F N i t y) with
  | inheritAt v _ _ _ ih => exact { ih with body := v }
  | @direct j s u x y h _ _ _ _ ip is' =>
    have t : Term F N (input F j x y) := Hull.add (Hull.add (omega_mem F h) is'.term) ip.1
    have b : input F j x y < F.Ω (j+2) :=
      F.ladder.principal _ (F.ladder.principal _
        (F.ladder.strictMono (show j < j+2 by omega)) is'.low) (ip.2.trans (F.ladder.lt_succ _))
    exact ⟨h, is'.legal, theta_mem h t b, theta_bound h t,
      _, le_self_add.trans le_self_add, t, rfl⟩
  | zero => exact ⟨Hull.zero_mem F.ladder, F.ladder.pos _⟩
  | use _ _ ih => exact ⟨ih.term, ih.low⟩
  | nil => exact empty_word ..
  | cons l _ _ ih it => exact it.cons l ih

theorem Script.valid (H : Script F N i t y) : WordOK F N i t y := by
  induction t generalizing y with
  | nil => cases H; exact empty_word ..
  | cons k p r _ ih =>
    cases H with
    | cons l h t => exact (ih t).cons l h.valid

theorem Before.good (h : Before F N j s u y) : Term F N y ∧ y < F.Ω (j+1) := by
  cases h with
  | zero => exact ⟨Hull.zero_mem F.ladder, F.ladder.pos _⟩
  | use _ m => exact ⟨m.valid.term, m.valid.low⟩

end LogicUnity.CrossRepo.HeightWilkenTrace
