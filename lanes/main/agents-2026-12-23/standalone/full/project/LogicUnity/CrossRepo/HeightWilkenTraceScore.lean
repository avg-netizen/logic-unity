-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceScore; 109 of 165 lines, cut by cut.py.
-- Author: Codex (note A-R1814, which presents the file).
import LogicUnity.CrossRepo.HeightWilkenTraceOccurrence

/-! # HeightWilkenTraceScore

25 of the 25 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Score`, `Score.call`, `read`, `mass`, `peak`, `call`, `atom`, `mass_cons`, `mass_single`, `call_eq`,
`call_nil`, `Occ.le_peak`, `peak_mem`, `peak_le`, `peak_lt`, `previous_lt`, `call_pos`, `Occ.le_call`,
`Occ.lt_call`, `Exposed.le_call`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

open ConeBuchholzNCardinal hiding O

open O6Gain2 (E ep plus pow)

open ConeDownUniformLower (psiN_mono)

open DotBuchholzWilken (Principal)

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

structure Score where
  total : O
  peak : ℕ → Bool → O

noncomputable def Score.call (S : Score) (j : ℕ) : O :=
  max (S.peak j false + ω ^ S.total) (S.peak j true)

noncomputable def keep (p : Prop) [Decidable p] (x : O) : O := if p then x else 0

noncomputable def read (N : ℕ) : Trace → Score
  | .nil => ⟨0, fun _ _ => 0⟩
  | .cons k p r =>
    let P := read N p
    let T := read N r
    ⟨psiN N k (P.call k) + T.total, fun j h =>
      max (T.peak j h) (max (keep (j = k ∧ blank r = h) (P.call k))
        (max (keep (j ≤ k ∧ false = h) (P.peak j false))
             (keep (j ≤ k ∧ blank r = h) (P.peak j true))))⟩

noncomputable def mass (N : ℕ) (t : Trace) : O := (read N t).total

noncomputable def peak (N j : ℕ) (h : Bool) (t : Trace) : O := (read N t).peak j h

noncomputable def call (N j : ℕ) (t : Trace) : O := (read N t).call j

noncomputable def atom (N j : ℕ) (t : Trace) : O := psiN N j (call N j t)

theorem mass_nil (N : ℕ) : mass N .nil = 0 := rfl

theorem mass_cons (N k : ℕ) (s r : Trace) : mass N (.cons k s r) = atom N k s + mass N r := rfl

theorem mass_single (N k : ℕ) (s : Trace) : mass N (single k s) = atom N k s := by
  rw [single, mass_cons, mass_nil, add_zero]

theorem call_eq (N j : ℕ) (t : Trace) :
    call N j t = max (peak N j false t + ω ^ mass N t) (peak N j true t) := rfl

theorem peak_nil (N j : ℕ) (h : Bool) : peak N j h .nil = 0 := rfl

theorem call_nil (N j : ℕ) : call N j .nil = 1 := by
  rw [call_eq, peak_nil, peak_nil, mass_nil, opow_zero, zero_add, max_eq_left zero_le]

theorem peak_cons (N j k : ℕ) (h : Bool) (s r : Trace) :
    peak N j h (.cons k s r) =
      max (peak N j h r) (max (keep (j = k ∧ blank r = h) (call N k s))
        (max (keep (j ≤ k ∧ false = h) (peak N j false s))
             (keep (j ≤ k ∧ blank r = h) (peak N j true s)))) := rfl

variable {h : Bool}

theorem le_keep {p : Prop} [Decidable p] (hp : p) (x : O) : x ≤ keep p x :=
  (if_pos hp).symm.le

theorem Occ.le_peak (g : Occ j a h t) (N : ℕ) : call N j a ≤ peak N j h t := by
  induction g with
  | here =>
    rw [peak_cons]
    exact (le_keep ⟨rfl, rfl⟩ _).trans ((le_max_left ..).trans (le_max_right ..))
  | rest _ ih =>
    rw [peak_cons]
    exact ih.trans (le_max_left ..)
  | @inner r p k h jk _ ih =>
    rw [peak_cons]
    apply le_trans _ ((le_max_right ..).trans (le_max_right ..))
    cases h
    · exact (ih.trans (le_keep ⟨jk, rfl⟩ _)).trans (le_max_left ..)
    · exact (ih.trans (le_keep ⟨jk, rfl⟩ _)).trans (le_max_right ..)

theorem peak_mem (N j : ℕ) (h : Bool) (t : Trace) :
    peak N j h t = 0 ∨ ∃ a, Occ j a h t ∧ peak N j h t = call N j a := by
  induction t generalizing h with
  | nil => exact .inl rfl
  | cons k p r hp hr =>
    generalize e : peak N j h (.cons k p r) = x
    rw [peak_cons] at e
    have step {a b : O} (eq : max a b = x) : a = x ∨ b = x := by
      rcases le_total a b with l|l
      · exact .inr ((max_eq_right l).symm.trans eq)
      · exact .inl ((max_eq_left l).symm.trans eq)
    rcases step e with q|q
    · rcases hr h with v|⟨a, g, m⟩
      · exact .inl (q.symm.trans v)
      · exact .inr ⟨_, g.rest, q.symm.trans m⟩
    rcases step q with u|u
    · unfold keep at u
      split at u
      · rename_i h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr ⟨_, .here, u.symm⟩
      · exact .inl u.symm
    rcases step u with v|v
    · unfold keep at v
      split at v
      · rename_i h
        obtain ⟨jk, rfl⟩ := h
        rcases hp false with z|⟨a, g, m⟩
        · exact .inl (v.symm.trans z)
        · exact .inr ⟨_, g.inner jk, v.symm.trans m⟩
      · exact .inl v.symm
    · unfold keep at v
      split at v
      · rename_i h
        obtain ⟨jk, rfl⟩ := h
        rcases hp true with z|⟨a, g, m⟩
        · exact .inl (v.symm.trans z)
        · exact .inr ⟨_, g.inner jk, v.symm.trans m⟩
      · exact .inl v.symm

theorem peak_le (f : ∀ a, Occ j a h t → call N j a ≤ x) : peak N j h t ≤ x := by
  rcases peak_mem N j h t with e|⟨a, g, e⟩
  · exact e.trans_le zero_le
  · exact e.trans_le (f _ g)

theorem peak_lt (pos : 0 < x) (f : ∀ a, Occ j a h t → call N j a < x) :
    peak N j h t < x := by
  rcases peak_mem N j h t with e|⟨a, g, e⟩
  · exact e.trans_lt pos
  · exact e.trans_lt (f _ g)

theorem previous_lt (N j : ℕ) (t : Trace) : peak N j false t < call N j t :=
  (lt_add_of_pos_right _ (opow_pos _ omega0_pos)).trans_le (le_max_left ..)

theorem call_pos (N j : ℕ) (t : Trace) : 0 < call N j t := zero_le.trans_lt (previous_lt ..)

theorem Occ.le_call (g : Occ j a h t) (N : ℕ) : call N j a ≤ call N j t := by
  cases h
  · exact ((g.le_peak N).trans_lt (previous_lt ..)).le
  · exact (g.le_peak N).trans (le_max_right ..)

theorem Occ.lt_call (g : Occ j a false t) (N : ℕ) : call N j a < call N j t :=
  (g.le_peak N).trans_lt (previous_lt ..)

theorem Exposed.le_call (g : Exposed j a t) (N : ℕ) : call N j a ≤ call N j t := by
  obtain ⟨_, p⟩ := g
  exact p.le_call N

end LogicUnity.CrossRepo.HeightWilkenTrace
