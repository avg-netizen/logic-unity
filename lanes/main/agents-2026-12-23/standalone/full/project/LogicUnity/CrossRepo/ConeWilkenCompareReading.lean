-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeWilkenCompareReading; 79 of 144 lines, cut by cut.py.
-- Author: Codex (note A-R1805, which presents the file).
import LogicUnity.CrossRepo.ConeBuchholzNCardinal
import LogicUnity.CrossRepo.DotBuchholzWilken
import LogicUnity.CrossRepo.Wilken2021Theta

/-! # ConeWilkenCompareReading

26 of the 31 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeWilkenCompare:
`Letter`, `Frame`, `source`, `target`, `peak`, `code`, `collapse`, `Admissible`, `LetterOK`, `Word`,
`LetterOK.unfold`, `LetterOK.mono`, `Word.tail`, `LetterOK.principal`, `LetterOK.image`, `Word.heads`,
`source_nil`, `source_cons`, `prior_higher`, `prior_same` and 5 more.
-/

namespace LogicUnity.CrossRepo.ConeWilkenCompare

open Ordinal Wilken2021 ConeBuchholzNCardinal

open O6Gain2 (E ep plus pow)

open DotBuchholzWilken (sumL Desc Principal Heads merge merge_desc merge_sum merge_mem parts_injective parts_ex head_le_sumL sumL_lt_of)

open scoped Ordinal

private abbrev O := Ordinal.{0}

variable {N i j k n m : ℕ} {a b d x y : O}

structure Letter where
  src : O
  dst : O
  prior : ℕ → O

/-- A Wilken ladder over the base ordinal 1. -/
structure Frame where
  Ω : ℕ → O
  ladder : Ladder Ω
  zero : Ω 0 = 1

variable {F : Frame}

variable {p q : Letter} {xs ys : List Letter}

def source (xs : List Letter) : O := sumL (xs.map Letter.src)

def target (xs : List Letter) : O := sumL (xs.map Letter.dst)

noncomputable def peak (i : ℕ) (xs : List Letter) : O := xs.foldr (fun p u => max (p.prior i) u) 0

noncomputable def code (i : ℕ) (xs : List Letter) : O := peak i xs + ω ^ target xs

noncomputable def collapse (F : Frame) (N j : ℕ) (xs : List Letter) : Letter where
  src := theta F.Ω N j (source xs)
  dst := psiN N j (code j xs)
  prior i := if i < j then peak i xs else if i = j then code j xs else 0

def Admissible (P : Letter → Prop) (xs : List Letter) : Prop :=
  Desc (xs.map Letter.src) ∧ ∀ p ∈ xs, P p

def LetterOK (F : Frame) (N : ℕ) : ℕ → Letter → Prop
  | 0, _ => False
  | n+1, p => ∃ j xs, j < N ∧ Admissible (LetterOK F N n) xs ∧
      source xs < F.Ω (j+2) ∧ p = collapse F N j xs

abbrev Word (F : Frame) (N n : ℕ) := Admissible (LetterOK F N n)

theorem LetterOK.unfold (h : LetterOK F N (n+1) p) :
    ∃ j xs, j < N ∧ Word F N n xs ∧ source xs < F.Ω (j+2) ∧ p = collapse F N j xs := h

theorem LetterOK.mono (h : LetterOK F N n p) (l : n ≤ m) : LetterOK F N m p := by
  induction n generalizing m p with
  | zero => exact False.elim h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨j, xs, hj, hx, b, rfl⟩ := h.unfold
      exact ⟨j, xs, hj, ⟨hx.1, fun p hp => ih (hx.2 p hp) (by omega)⟩, b, rfl⟩

theorem Word.tail (h : Word F N n (p::xs)) : Word F N n xs :=
  ⟨h.1.tail, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩

theorem LetterOK.principal (h : LetterOK F N n p) : Principal p.src := by
  cases n with
  | zero => exact False.elim h
  | succ n =>
    obtain ⟨j, xs, hj, _, _, rfl⟩ := h.unfold
    exact ⟨(F.ladder.pos _).trans_le (Omega_le_theta hj F.ladder), theta_principal hj F.ladder⟩

theorem LetterOK.image (h : LetterOK F N n p) : E p.dst := by
  cases n with
  | zero => exact False.elim h
  | succ n =>
    obtain ⟨j, xs, _, _, _, rfl⟩ := h.unfold
    exact psiN_E ..

theorem Word.heads (h : Word F N n xs) : Heads (xs.map Letter.src) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact (h.2 p hp).principal

theorem source_nil : source [] = 0 := rfl

theorem source_cons (p : Letter) (xs : List Letter) : source (p::xs) = p.src + source xs := rfl

theorem prior_higher (h : i < j) :
    (collapse F N j xs).prior i = peak i xs := if_pos h

theorem prior_same (N i : ℕ) (xs : List Letter) :
    (collapse F N i xs).prior i = code i xs := by simp [collapse]

theorem prior_lower (h : j < i) :
    (collapse F N j xs).prior i = 0 := by simp [collapse, h.not_gt, h.ne']

theorem lt_code (i : ℕ) (xs : List Letter) : peak i xs < code i xs :=
  lt_add_of_pos_right _ (opow_pos _ omega0_pos)

theorem code_pos (i : ℕ) (xs : List Letter) : 0 < code i xs :=
  zero_le.trans_lt (lt_code ..)

theorem peak_lt (hd : 0 < d) (h : ∀ p ∈ xs, p.prior i < d) :
    peak i xs < d := by
  induction xs with
  | nil => exact hd
  | cons p xs ih =>
    exact max_lt (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem prior_le_peak (i : ℕ) (h : p ∈ xs) : p.prior i ≤ peak i xs := by
  induction xs with
  | nil => simp at h
  | cons q xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

end LogicUnity.CrossRepo.ConeWilkenCompare
