-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeWilkenCompareWords; 74 of 108 lines, cut by cut.py.
-- Author: Codex (note A-R1805, which presents the file).
import LogicUnity.CrossRepo.ConeWilkenCompareReading
import LogicUnity.CrossRepo.Wilken2021Compare

/-! # ConeWilkenCompareWords

11 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeWilkenCompare:
`from_letters`, `Word.in_T`, `Word.collapses`, `Represented`, `represented`.
-/

namespace LogicUnity.CrossRepo.ConeWilkenCompare

open Ordinal Wilken2021 ConeBuchholzNCardinal

open O6Gain2 (E ep plus pow)

open DotBuchholzWilken (sumL Desc Principal Heads merge merge_desc merge_sum merge_mem parts_injective parts_ex head_le_sumL sumL_lt_of)

open scoped Ordinal

private abbrev O := Ordinal.{0}

variable {N i j k n m : ℕ} {a b d x y : O}

variable {F : Frame}

variable {p q : Letter} {xs ys : List Letter}

theorem from_letters {P : O → Prop} (hzero : P 0)
    (hadd : ∀ x y, P x → P y → P (x+y)) (h : ∀ p ∈ xs, P p.src) :
    P (source xs) := by
  induction xs with
  | nil => exact hzero
  | cons p xs ih =>
    exact hadd _ _ (h _ List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem Word.in_T (w : Word F N n xs) : T F.Ω N 0 (source xs) := by
  induction n generalizing xs with
  | zero =>
    refine from_letters (Hull.zero_mem F.ladder) (fun _ _ => Hull.add) ?_
    exact fun p hp => False.elim (w.2 p hp)
  | succ n ih =>
    refine from_letters (Hull.zero_mem F.ladder) (fun _ _ => Hull.add) ?_
    intro p hp
    obtain ⟨j, ys, hj, hy, b, rfl⟩ := (w.2 _ hp).unfold
    cases j with
    | zero => exact Hull.self b (ih hy)
    | succ j => exact Hull.high (Nat.zero_lt_succ j) hj b (ih hy)

theorem Word.in_Tp (w : Word F N n xs) (hj : j < N) : Tp F.Ω N j (source xs) :=
  Wilken2021.lift F.ladder (Nat.zero_le j) hj zero_le w.in_T

theorem Word.collapses (w : Word F N n xs) (hj : j < N) :
    theta F.Ω N j (source xs) < F.Ω (j+1) :=
  theta_lt_of_Tp F.ladder hj (w.in_Tp hj)

theorem lift_letters (l : List O) (h : ∀ a ∈ l, ∃ p, LetterOK F N n p ∧ p.src = a) :
    ∃ xs : List Letter, xs.map Letter.src = l ∧ ∀ p ∈ xs, LetterOK F N n p := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨p, hp, e⟩ := h x List.mem_cons_self
    obtain ⟨xs, he, v⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨p::xs, by rw [List.map_cons, he, e], ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hp
    · exact v q hq

theorem join_words (vx : Word F N n xs) (vy : Word F N m ys) :
    ∃ zs, Word F N (max n m) zs ∧ source zs = source xs + source ys := by
  let l := merge (xs.map Letter.src) (ys.map Letter.src)
  obtain ⟨zs, eq, valid⟩ := lift_letters (F := F) (N := N) (n := max n m) l (by
    intro a ha
    rcases merge_mem ha with h|h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact ⟨p, (vx.2 _ hp).mono (le_max_left ..), rfl⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact ⟨p, (vy.2 _ hp).mono (le_max_right ..), rfl⟩)
  exact ⟨zs, ⟨eq.symm ▸ merge_desc vx.1 vy.1, valid⟩,
    (congrArg sumL eq).trans (merge_sum vx.1 vy.heads)⟩

def Represented (F : Frame) (N : ℕ) (x : O) := ∃ n xs, Word F N n xs ∧ source xs = x

theorem represented_zero (N : ℕ) : Represented F N 0 :=
  ⟨0, [], ⟨by simp, by simp⟩, rfl⟩

theorem Represented.step (h : Represented F N x) (hj : j < N) (b : x < F.Ω (j+2)) :
    Represented F N (theta F.Ω N j x) := by
  obtain ⟨n, xs, vx, rfl⟩ := h
  refine ⟨n+1, [collapse F N j xs], ⟨by simp, ?_⟩, ?_⟩
  · intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨j, xs, hj, vx, b, rfl⟩
  · rw [source_cons, source_nil, add_zero]
    rfl

theorem represented (hN : 0 < N) (h : T F.Ω N 0 x) : Represented F N x := by
  induction h with
  | lowΩ h =>
    rw [F.zero] at h
    rw [Order.lt_one_iff.mp h]
    exact represented_zero _
  | lowβ h => exact (not_lt_of_ge zero_le h).elim
  | add _ _ a b =>
    obtain ⟨n, xs, vx, rfl⟩ := a
    obtain ⟨m, ys, vy, rfl⟩ := b
    exact ⟨_, join_words vx vy⟩
  | high _ hj b _ ih => exact ih.step hj b
  | self b _ ih => exact ih.step hN b

end LogicUnity.CrossRepo.ConeWilkenCompare
