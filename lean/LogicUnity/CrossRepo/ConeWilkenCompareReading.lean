import LogicUnity.CrossRepo.DotBuchholzWilken
import LogicUnity.CrossRepo.Wilken2021Segment
import LogicUnity.CrossRepo.ConeDownJointStack

/-!
# Reading Wilken terms in the plain finite collapse hierarchy

A principal letter records its Wilken ordinal and its image. The third
field, indexed by i, records the largest argument used at rank i along
paths that have passed only through higher ranks. When forming a new
rank i letter, put this maximum in front of the principal term
ω^(image of the argument). The prefix puts all visible old rank i
calls strictly earlier. The principal suffix lets us compare two calls
whenever the Wilken argument increases and those old calls are small.
-/

namespace LogicUnity.CrossRepo.ConeWilkenCompare
open Ordinal Wilken2021 ConeBuchholzNCardinal
open O6Gain2 (E ep plus pow)
open ConeDownUniformLower (psiN_mono)
open ConeDownJointStack (nestN nestN_of_lt nestN_of_ge nestN_bounds)
open DotBuchholzWilken (sumL Desc Principal Heads merge merge_desc merge_sum merge_mem
  parts_injective parts_ex head_le_sumL sumL_lt_of)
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

theorem Word.mono (h : Word F N n xs) (l : n ≤ m) : Word F N m xs :=
  ⟨h.1, fun p hp => (h.2 p hp).mono l⟩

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
theorem target_nil : target [] = 0 := rfl
theorem target_cons (p : Letter) (xs : List Letter) : target (p::xs) = p.dst + target xs := rfl
theorem peak_nil (i : ℕ) : peak i [] = 0 := rfl
theorem peak_cons (i : ℕ) (p : Letter) (xs : List Letter) :
    peak i (p::xs) = max (p.prior i) (peak i xs) := rfl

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

#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.LetterOK.mono
#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.Word.heads
#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.lt_code

