import LogicUnity.CrossRepo.ConeWilkenCompareSums

/-!
# Ordered traces of Wilken letters

Keep a witness tree for each descending principal expansion. We will
place its nodes in the original row structure. All ordinal comparisons
use the Wilken collapse and the finite system T itself.
-/

namespace LogicUnity.CrossRepo.HeightWilkenPattern

open Ordinal Wilken2021 ConeWilkenCompare
open DotBuchholzWilken (Principal sumL_lt_of head_le_sumL)
open scoped Ordinal
abbrev O := Ordinal.{0}

variable {F : Frame} {N i j k n m : ℕ} {x y b : O}

inductive Trace where
  | nil
  | cons (rank : ℕ) (arg rest : Trace)

variable {t s r a z : Trace} {xs ys : List Letter}

def single (j : ℕ) (a : Trace) : Trace := .cons j a .nil

def width : Trace → ℕ
  | .nil => 2
  | .cons _ a r => width a + width r + 1

noncomputable def letters (F : Frame) (N : ℕ) : Trace → List Letter
  | .nil => []
  | .cons j a r => collapse F N j (letters F N a) :: letters F N r

noncomputable def value (F : Frame) (N : ℕ) (t : Trace) : O :=
  source (letters F N t)

noncomputable def headV (F : Frame) (N j : ℕ) (t : Trace) : O :=
  theta F.Ω N j (value F N t)

def Good (F : Frame) (N : ℕ) : Trace → Prop
  | .nil => True
  | .cons j a r => j < N ∧ Good F N a ∧ value F N a < F.Ω (j+2) ∧
      Good F N r ∧ ∀ p ∈ letters F N r, p.src ≤ headV F N j a

theorem value_nil (F : Frame) (N : ℕ) : value F N .nil = 0 := rfl
theorem value_cons (F : Frame) (N j : ℕ) (a r : Trace) :
    value F N (.cons j a r) = headV F N j a + value F N r := rfl
theorem value_single (F : Frame) (N j : ℕ) (a : Trace) :
    value F N (single j a) = headV F N j a := by
  rw [single, value_cons, value_nil, add_zero]

theorem width_pos (t : Trace) : 0 < width t := by cases t <;> simp [width]

theorem Good.parts (h : Good F N (.cons j a r)) :
    j < N ∧ Good F N a ∧ value F N a < F.Ω (j+2) ∧
      Good F N r ∧ ∀ p ∈ letters F N r, p.src ≤ headV F N j a := h

theorem Good.letter (hj : j < N) (ha : Good F N a) (b : value F N a < F.Ω (j+2)) :
    Good F N (single j a) :=
  ⟨hj, ha, b, trivial, by simp [letters]⟩

theorem Good.word (v : Good F N t) : ∃ n, Word F N n (letters F N t) := by
  induction t with
  | nil => exact ⟨0, ⟨by simp [letters], by simp [letters]⟩⟩
  | cons j a r iha ihr =>
    obtain ⟨hj, ha, b, hr, l⟩ := v.parts
    obtain ⟨u, va⟩ := iha ha
    obtain ⟨w, vr⟩ := ihr hr
    have p : LetterOK F N (u+1) (collapse F N j (letters F N a)) :=
      ⟨j, _, hj, va, b, rfl⟩
    refine ⟨max (u+1) w, ⟨List.pairwise_cons.mpr ⟨?_, vr.1⟩, ?_⟩⟩
    · intro z hz
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
      exact l q hq
    · intro z hz
      rcases List.mem_cons.mp hz with h|h
      · rw [h]
        exact p.mono (le_max_left ..)
      · exact (vr.2 z h).mono (le_max_right ..)

theorem Good.in_T (v : Good F N t) : T F.Ω N 0 (value F N t) := by
  obtain ⟨_, w⟩ := v.word
  exact w.in_T

theorem Good.upper (v : Good F N t) (hj : j < N) : headV F N j t < F.Ω (j+1) := by
  obtain ⟨_, w⟩ := v.word
  exact w.collapses hj

theorem Good.rank_le (h : Good F N (.cons j a r)) (l : value F N (.cons j a r) < F.Ω (i+1)) :
    j ≤ i := by
  have u : headV F N j a < F.Ω (i+1) := le_self_add.trans_lt l
  exact le_of_not_gt (fun e => u.not_ge (Omega_succ_le_theta_high F.ladder e h.parts.1 _))

theorem word_witness (w : Word F N n xs) :
    ∃ t, Good F N t ∧ letters F N t = xs := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨.nil, trivial, rfl⟩
    | cons p xs => exact False.elim (w.2 p List.mem_cons_self)
  | succ n ih =>
    induction xs with
    | nil => exact ⟨.nil, trivial, rfl⟩
    | cons p xs ihr =>
      obtain ⟨j, ys, hj, v, b, rfl⟩ := (w.2 p List.mem_cons_self).unfold
      obtain ⟨a, va, rfl⟩ := ih v
      obtain ⟨r, vr, rfl⟩ := ihr w.tail
      refine ⟨.cons j a r, ⟨hj, va, b, vr, ?_⟩, rfl⟩
      exact fun q hq => w.head_bound (List.mem_cons_of_mem _ hq)

theorem below_threshold (F : Frame) (hN : 0 < N) (h : x < thetaSup F.Ω N 0) :
    ∃ t, Good F N t ∧ value F N t = x := by
  have m := (T_iff_lt_thetaSup F.ladder hN (h.trans (thetaSup_lt F.ladder hN))).mpr h
  obtain ⟨_, xs, w, e⟩ := represented hN m
  obtain ⟨t, v, rfl⟩ := word_witness w
  exact ⟨t, v, e⟩

theorem Good.unique (v : Good F N t) (w : Good F N s) (h : value F N t = value F N s) :
    t = s := by
  induction t generalizing s with
  | nil =>
    obtain ⟨_, p⟩ := v.word
    obtain ⟨_, q⟩ := w.word
    have e := p.unique q h
    cases s with
    | nil => rfl
    | cons => simp [letters] at e
  | cons i a r iha ihr =>
    obtain ⟨_, p⟩ := v.word
    obtain ⟨_, q⟩ := w.word
    have e := p.unique q h
    cases s with
    | nil => simp [letters] at e
    | cons j b s =>
      obtain ⟨l, d⟩ := List.cons.inj e
      obtain ⟨hi, va, _, vr, _⟩ := v.parts
      obtain ⟨hj, vb, _, vs, _⟩ := w.parts
      obtain ⟨rfl, g⟩ := theta_unique hi hj (va.upper hi) (vb.upper hj) (congrArg Letter.src l)
      rw [iha va vb g, ihr vr vs (congrArg source d)]

end LogicUnity.CrossRepo.HeightWilkenPattern

#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.Good.word
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.below_threshold
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.Good.unique

