import LogicUnity.CrossRepo.PointerCoverNormalSource

/-!
# Rank-free syntactic proofs of (S2), its eight constituent lemmas, (S3), (S4), and (8b)

Formalizes the FINITE PROOF targets from `CLOSE.md` §1 and `UPPER.md` §4:
- `(BL)` (`bl_scoped`, `bl_pure`)
- `(REN)` (`ren_read`)
- `(PROC)` (`proc_scriptToCnf`)
- `(PROC-N)` (`proc_cnf`)
- `(APP-N)` (`app_cnf`)
- `(JOIN)` (`cnf_read_join`)
- `(RAISE)` (`cnf_read_raise`)
- `(PW)` (`cnf_read_powerWord`)
- `(S2)` (`scriptToCnf_read_digit`)
- `(S3)` (`read_append_of_bound`, `cnf_read_plus`)
- `(R0)` (`raises_toExpr`)
- `(S4)` (`foldl_cnfAdd_singleton_eq`)
- `(8b)` (`realize_toExpr`)

None of these proofs invoke `Mixed.rank`, `HasRankRaw`, `Expr.val`, `Script.eval`,
`Script.size`, `Val`, `amount`, or `Jumps`. The only occurrence of `Ordinal` is
isolated in Part 1 via Mathlib's `NONote.repr_inj` for elementary `< ε₀` Cantor
normal form identities (note that Mathlib defines `LT NONote` itself via `ONote.repr`).
-/

namespace LogicUnity.CrossRepo.GeminiFiniteProofS2

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawFrozenSuffixCopy
open LogicUnity.CrossRepo.BOPath.Above.Words
open LogicUnity.CrossRepo.PointerCover
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Script
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

/-! ## Part 1: Elementary `< ε₀` `NONote` arithmetic identities -/

section NONoteArith

open Ordinal
open scoped Ordinal

private theorem nonote_ext_repr {a b : NONote} (h : a.repr = b.repr) : a = b :=
  le_antisymm (show a.repr ≤ b.repr from h.le) (show b.repr ≤ a.repr from h.ge)

private theorem nonote_repr_zero : (0 : NONote).repr = 0 := rfl

private theorem nonote_repr_ofNat_one : (NONote.ofNat 1).repr = 1 := by
  change ONote.repr (ONote.ofNat 1) = 1
  simp

theorem nonote_add_zero (a : NONote) : a + 0 = a :=
  nonote_ext_repr (by rw [NONote.repr_add, nonote_repr_zero, add_zero])

theorem nonote_zero_add (a : NONote) : 0 + a = a :=
  nonote_ext_repr (by rw [NONote.repr_add, nonote_repr_zero, zero_add])

theorem nonote_add_assoc (a b c : NONote) : (a + b) + c = a + (b + c) :=
  nonote_ext_repr (by simp only [NONote.repr_add, add_assoc])

theorem nonote_zero_mul (a : NONote) : 0 * a = 0 :=
  nonote_ext_repr (by rw [NONote.repr_mul, nonote_repr_zero, zero_mul])

theorem nonote_one_mul (a : NONote) : NONote.ofNat 1 * a = a :=
  nonote_ext_repr (by rw [NONote.repr_mul, nonote_repr_ofNat_one, one_mul])

theorem nonote_mul_one (a : NONote) : a * NONote.ofNat 1 = a :=
  nonote_ext_repr (by rw [NONote.repr_mul, nonote_repr_ofNat_one, mul_one])

theorem nonote_mul_assoc (a b c : NONote) : (a * b) * c = a * (b * c) :=
  nonote_ext_repr (by simp only [NONote.repr_mul, mul_assoc])

theorem nonote_pow_zero : pow 0 = NONote.ofNat 1 :=
  nonote_ext_repr (by rw [repr_pow, nonote_repr_zero, opow_zero, nonote_repr_ofNat_one])

theorem nonote_pow_add (a b : NONote) : pow (a + b) = pow a * pow b :=
  nonote_ext_repr (by rw [repr_pow, NONote.repr_add, opow_add, NONote.repr_mul, repr_pow, repr_pow])

theorem nonote_one_pos : (0 : NONote) < NONote.ofNat 1 := by
  change (0 : Ordinal.{0}) < (NONote.ofNat 1).repr
  rw [nonote_repr_ofNat_one]
  exact zero_lt_one

theorem nonote_pow_pos (a : NONote) : (0 : NONote) < pow a := by
  change (0 : Ordinal.{0}) < (pow a).repr
  rw [repr_pow]
  exact opow_pos _ omega0_pos

theorem nonote_eq_zero_of_not_pos {a : NONote} (h : ¬ ((0 : NONote) < a)) : a = 0 :=
  nonote_ext_repr (by
    rw [nonote_repr_zero]
    exact le_antisymm (le_of_not_gt h) zero_le)

theorem nonote_pos_iff_ne_zero (a : NONote) : (0 : NONote) < a ↔ a ≠ 0 := by
  constructor
  · intro h heq
    subst heq
    exact lt_irrefl _ h
  · intro hne
    by_contra h
    exact hne (nonote_eq_zero_of_not_pos h)

theorem nonote_add_pos_iff (a b : NONote) :
    (0 : NONote) < a + b ↔ (0 : NONote) < a ∨ (0 : NONote) < b := by
  change (0 : Ordinal.{0}) < (a + b).repr ↔ (0 : Ordinal.{0}) < a.repr ∨ (0 : Ordinal.{0}) < b.repr
  rw [NONote.repr_add]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have ha : a.repr = 0 := le_antisymm hnot.1 zero_le
    have hb : b.repr = 0 := le_antisymm hnot.2 zero_le
    rw [ha, hb, add_zero] at h
    exact lt_irrefl _ h
  · rintro (ha | hb)
    · exact ha.trans_le le_self_add
    · exact hb.trans_le le_add_self

theorem nonote_mul_pos_iff (a b : NONote) :
    (0 : NONote) < a * b ↔ (0 : NONote) < a ∧ (0 : NONote) < b := by
  change (0 : Ordinal.{0}) < (a * b).repr ↔ (0 : Ordinal.{0}) < a.repr ∧ (0 : Ordinal.{0}) < b.repr
  rw [NONote.repr_mul]
  simp only [pos_iff_ne_zero, mul_ne_zero_iff]

def addCopies (x : NONote) : ℕ → NONote
  | 0 => 0
  | n + 1 => addCopies x n + x

theorem repr_addCopies (x : NONote) (n : ℕ) : (addCopies x n).repr = x.repr * (n : Ordinal.{0}) := by
  induction n with
  | zero =>
    rw [addCopies, nonote_repr_zero, Nat.cast_zero, mul_zero]
  | succ n ih =>
    rw [addCopies, NONote.repr_add, ih, Nat.cast_succ, mul_add_one]

theorem nonote_oadd_eq {a b : ONote} (k : ℕ+) (ha : a.NF) (hb : b.NF)
    (h : (ONote.oadd a k b).NF) :
    addCopies (pow ⟨a, ha⟩) k.val + ⟨b, hb⟩ = ⟨.oadd a k b, h⟩ :=
  nonote_ext_repr (by
    rw [NONote.repr_add, repr_addCopies, repr_pow]
    change (ω : Ordinal.{0}) ^ a.repr * (k.val : Ordinal.{0}) + b.repr =
      ONote.repr (.oadd a k b)
    rfl)

end NONoteArith

/-! ## Part 2: Skeletons, `(BL)`, and `(REN)` -/

/-- A `Script` skeleton replaces every loop exponent with its `NONote` `cnf`. -/
inductive Skel where
  | nil
  | say (p : ℕ)
  | seq (s t : Skel)
  | loop (s : Skel) (e : NONote)

namespace Skel

def map (f : ℕ → ℕ) : Skel → Skel
  | nil => nil
  | say p => say (f p)
  | seq s t => seq (s.map f) (t.map f)
  | loop s e => loop (s.map f) e

def live : Skel → Bool
  | nil => false
  | say _ => true
  | seq s t => s.live || t.live
  | loop s _ => s.live

def occurs (i : ℕ) : Skel → Prop
  | nil => False
  | say p => p = i
  | seq s t => s.occurs i ∨ t.occurs i
  | loop s _ => s.occurs i

def select (i : ℕ) (b : Bool) : Skel → Skel
  | nil => nil
  | say p => if (p == i) = b then say p else nil
  | seq s t => seq (s.select i b) (t.select i b)
  | loop s e => loop (s.select i b) e

def scnf : Skel → NONote
  | nil => 0
  | say _ => NONote.ofNat 1
  | seq s t => s.scnf + t.scnf
  | loop s e => s.scnf * pow e

def sprocess (i : ℕ) (x : Skel) : Skel → Skel
  | nil => x
  | say p => if p = i then loop x (NONote.ofNat 1) else seq x (say p)
  | seq s t => sprocess i (sprocess i x s) t
  | loop s e =>
    if (0 : NONote) < e then
      let b := s.select i true
      let c := s.select i false
      if b.live then loop (seq x c) (b.scnf * pow e) else seq x (loop c e)
    else sprocess i x s

def toCnf (d : ℕ) (kids : Fin d → Expr) : Skel → Cnf
  | nil => []
  | say p => if h : p < d then [(some (kids ⟨p, h⟩), 0)] else [(none, 0)]
  | seq s t => cnfAdd (s.toCnf d kids) (t.toCnf d kids)
  | loop s e => cnfMulPow (s.toCnf d kids) e

theorem live_map (f : ℕ → ℕ) (s : Skel) : (s.map f).live = s.live := by
  induction s with
  | nil | say => rfl
  | seq s t ihs iht => simp [map, live, ihs, iht]
  | loop s _ ihs => exact ihs

theorem scnf_map (f : ℕ → ℕ) (s : Skel) : (s.map f).scnf = s.scnf := by
  induction s with
  | nil | say => rfl
  | seq s t ihs iht => simp [map, scnf, ihs, iht]
  | loop s _ ihs => simp [map, scnf, ihs]

theorem occurs_map_iff (f : ℕ → ℕ) (s : Skel) (q : ℕ) :
    (s.map f).occurs q ↔ ∃ p, s.occurs p ∧ f p = q := by
  induction s with
  | nil => simp [map, occurs]
  | say p =>
    simp only [map, occurs]
    exact ⟨fun h => ⟨p, rfl, h⟩, fun ⟨r, hr, hf⟩ => hr ▸ hf⟩
  | seq s t ihs iht =>
    simp only [map, occurs, ihs, iht]
    constructor
    · rintro (⟨p, hp, hf⟩ | ⟨p, hp, hf⟩)
      · exact ⟨p, Or.inl hp, hf⟩
      · exact ⟨p, Or.inr hp, hf⟩
    · rintro ⟨p, (hp | hp), hf⟩
      · exact Or.inl ⟨p, hp, hf⟩
      · exact Or.inr ⟨p, hp, hf⟩
  | loop s _ ihs => exact ihs

theorem select_map (f : ℕ → ℕ) (i j : ℕ) (b : Bool) (s : Skel)
    (h : ∀ p, s.occurs p → (f p = j ↔ p = i)) :
    (s.map f).select j b = (s.select i b).map f := by
  induction s with
  | nil => rfl
  | say p =>
    simp only [map, select]
    have hp : (f p == j) = (p == i) := by
      cases h1 : (f p == j) <;> cases h2 : (p == i) <;> simp_all [h p rfl]
    rw [hp]
    split <;> rfl
  | seq s t ihs iht =>
    simp only [map, select,
      ihs (fun p hp => h p (Or.inl hp)),
      iht (fun p hp => h p (Or.inr hp))]
  | loop s e ihs =>
    simp only [map, select, ihs h]

theorem sprocess_map (f : ℕ → ℕ) (i j : ℕ) (x t : Skel)
    (h : ∀ p, t.occurs p → (f p = j ↔ p = i)) :
    (sprocess i x t).map f = sprocess j (x.map f) (t.map f) := by
  induction t generalizing x with
  | nil => rfl
  | say p =>
    simp only [sprocess, map]
    have hp : f p = j ↔ p = i := h p rfl
    by_cases hpi : p = i
    · rw [if_pos hpi, if_pos (hp.mpr hpi)]; rfl
    · rw [if_neg hpi, if_neg (mt hp.mp hpi)]; rfl
  | seq s t ihs iht =>
    simp only [sprocess, map]
    rw [iht _ (fun p hp => h p (Or.inr hp)), ihs _ (fun p hp => h p (Or.inl hp))]
  | loop s e ihs =>
    simp only [sprocess, map]
    by_cases he : (0 : NONote) < e
    · simp only [he, ↓reduceIte]
      rw [select_map f i j true s h, select_map f i j false s h, live_map, scnf_map]
      split_ifs <;> rfl
    · simp only [he, ↓reduceIte]
      exact ihs x h

end Skel

def sk : Script → Skel
  | .nil => .nil
  | .say p => .say p
  | .seq s t => .seq (sk s) (sk t)
  | .loop s a => .loop (sk s) (cnf a)

theorem sk_live (s : Script) : (sk s).live = s.live := by
  induction s with
  | nil | say => rfl
  | seq s t ihs iht => simp [sk, Skel.live, Script.live, ihs, iht]
  | loop s _ ihs => exact ihs

theorem sk_occurs (i : ℕ) (s : Script) : (sk s).occurs i ↔ occurs i s := by
  induction s with
  | nil | say => rfl
  | seq s t ihs iht => simp [sk, Skel.occurs, occurs, ihs, iht]
  | loop s _ ihs => exact ihs

theorem sk_cnf (s : Script) : (sk s).scnf = cnf s := by
  induction s with
  | nil | say => rfl
  | seq s t ihs iht => simp [sk, Skel.scnf, cnf, ihs, iht]
  | loop s a ihs _ => simp [sk, Skel.scnf, cnf, ihs]

theorem sk_toCnf (d : ℕ) (kids : Fin d → Expr) (s : Script) :
    (sk s).toCnf d kids = scriptToCnf d kids s := by
  induction s with
  | nil | say => rfl
  | seq s t ihs iht => simp [sk, Skel.toCnf, scriptToCnf, ihs, iht]
  | loop s a ihs _ => simp [sk, Skel.toCnf, scriptToCnf, ihs]

theorem sk_select (i : ℕ) (b : Bool) (s : Script) :
    sk (select i b s) = (sk s).select i b := by
  induction s with
  | nil => rfl
  | say p =>
    simp only [select, sk, Skel.select]
    split <;> rfl
  | seq s t ihs iht => simp [select, sk, Skel.select, ihs, iht]
  | loop s a ihs _ => simp [select, sk, Skel.select, ihs]

theorem live_iff_cnf_pos (s : Script) : s.live = true ↔ (0 : NONote) < cnf s := by
  induction s with
  | nil =>
    simp only [Script.live, cnf, Bool.false_eq_true, false_iff]
    exact lt_irrefl _
  | say _ =>
    simp only [Script.live, cnf, true_iff]
    exact nonote_one_pos
  | seq s t ihs iht =>
    simp only [Script.live, cnf, Bool.or_eq_true, ihs, iht, nonote_add_pos_iff]
  | loop s a ihs _ =>
    simp only [Script.live, cnf, ihs, nonote_mul_pos_iff, nonote_pow_pos, and_true]

theorem cnf_eq_zero_of_live_false {s : Script} (h : s.live = false) : cnf s = 0 := by
  apply nonote_eq_zero_of_not_pos
  intro hpos
  have := (live_iff_cnf_pos s).mpr hpos
  rw [h] at this
  exact Bool.false_ne_true this

theorem sk_process (i : ℕ) (x t : Script) :
    sk (process i x t) = Skel.sprocess i (sk x) (sk t) := by
  induction t generalizing x with
  | nil => rfl
  | say p =>
    simp only [process, sk, Skel.sprocess]
    split <;> rfl
  | seq s t ihs iht =>
    simp only [process, sk, Skel.sprocess, iht, ihs]
  | loop s a ihs _ =>
    simp only [process, sk, Skel.sprocess]
    cases ha : a.live with
    | false =>
      have hnotpos : ¬ ((0 : NONote) < cnf a) := fun hp => by
        have := (live_iff_cnf_pos a).mpr hp
        rw [ha] at this
        exact Bool.false_ne_true this
      simp only [Bool.false_eq_true, ↓reduceIte, hnotpos, ihs]
    | true =>
      have hpos : (0 : NONote) < cnf a := (live_iff_cnf_pos a).mp ha
      simp only [↓reduceIte, hpos]
      rw [← sk_select, ← sk_select, sk_live]
      cases hb : (select i true s).live with
      | false => simp [sk]
      | true => simp [sk, cnf, sk_cnf]

private theorem occurs_select_false_imp (i q : ℕ) (s : Script) :
    occurs q (select i false s) → occurs q s := by
  induction s with
  | nil => exact id
  | say p =>
    simp only [select, occurs]
    split
    · exact id
    · exact False.elim
  | seq s t ihs iht =>
    simp only [select, occurs]
    exact Or.imp ihs iht
  | loop s _ ihs => exact ihs

theorem occurs_process_imp (i q : ℕ) (x t : Script) :
    occurs q (process i x t) → occurs q x ∨ occurs q t := by
  induction t generalizing x with
  | nil => exact fun h => Or.inl h
  | say p =>
    simp only [process]
    split
    · exact fun h => Or.inl h
    · exact id
  | seq s t ihs iht =>
    intro h
    rcases iht _ h with h' | ht
    · rcases ihs _ h' with hx | hs
      · exact Or.inl hx
      · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr ht)
  | loop s a ihs _ =>
    simp only [process]
    split
    · split
      · exact fun h => Or.imp id (occurs_select_false_imp i q s) h
      · exact fun h => Or.imp id (occurs_select_false_imp i q s) h
    · exact ihs x

theorem occurs_read_mem (i : ℕ) (w : Word) : ∀ q, occurs q (Script.read i w) → q ∈ w := by
  induction w generalizing i with
  | nil => intro q h; exact False.elim h
  | cons p w ih =>
    intro q h
    rcases occurs_process_imp i q (.say p) (Script.read (i + 1) w) h with rfl | h'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem p (ih (i + 1) q h')

/-- `(BL)` for scoped words (rank-free wrapper over `bound_free`). -/
theorem bl_scoped {d p : ℕ} {w : Word} (hw : Scoped d w) (hp : occurs p (Script.read d w)) :
    p < d :=
  bound_free hw hp

/-- `(BL)` for pure (`Allowed`) words: every base letter of `read 3 w` is `0`. -/
theorem bl_pure {p : ℕ} {w : Word} (hw : Allowed w) (hp : occurs p (Script.read 3 w)) :
    p = 0 := by
  have hlt : p < 3 := bound_free (scoped_of_allowed hw) hp
  have hmem : p ∈ w := occurs_read_mem 3 w p hp
  rcases List.getElem_of_mem hmem with ⟨k, hk, rfl⟩
  rcases hw k hk with h0 | ⟨hge, _⟩
  · exact h0
  · omega

/-- `(REN)`: renaming letters of a word commutes with `Script.read` up to skeleton `sk`. -/
theorem ren_read (f : ℕ → ℕ) (d j : ℕ) (a : Word)
    (h : ∀ m p, p ∈ a → (f p = j + m ↔ p = d + m)) :
    sk (Script.read j (a.map f)) = (sk (Script.read d a)).map f := by
  induction a generalizing d j with
  | nil => rfl
  | cons p a ih =>
    rw [List.map_cons, Script.read, Script.read, sk_process, sk_process]
    have htail : ∀ m q, q ∈ a → (f q = (j + 1) + m ↔ q = (d + 1) + m) := by
      intro m q hq
      have := h (m + 1) q (List.mem_cons_of_mem p hq)
      simpa only [show j + (m + 1) = (j + 1) + m by omega,
                  show d + (m + 1) = (d + 1) + m by omega] using this
    rw [ih (d + 1) (j + 1) htail]
    have hocc : ∀ q, (sk (Script.read (d + 1) a)).occurs q → (f q = j ↔ q = d) := by
      intro q hq
      have hmem : q ∈ a := occurs_read_mem (d + 1) a q ((sk_occurs q _).mp hq)
      simpa using h 0 q (List.mem_cons_of_mem p hmem)
    exact (Skel.sprocess_map f d j (.say p) (sk (Script.read (d + 1) a)) hocc).symm

theorem cnf_read_map (f : ℕ → ℕ) (d j : ℕ) (a : Word)
    (h : ∀ m p, p ∈ a → (f p = j + m ↔ p = d + m)) :
    cnf (Script.read j (a.map f)) = cnf (Script.read d a) := by
  rw [← sk_cnf, ren_read f d j a h, Skel.scnf_map, sk_cnf]

theorem occurs_read_map (f : ℕ → ℕ) (d j : ℕ) (a : Word)
    (h : ∀ m p, p ∈ a → (f p = j + m ↔ p = d + m)) (q : ℕ) :
    occurs q (Script.read j (a.map f)) ↔ ∃ p, occurs p (Script.read d a) ∧ f p = q := by
  rw [← sk_occurs, ren_read f d j a h, Skel.occurs_map_iff]
  exact exists_congr fun p => and_congr_left fun _ => sk_occurs p _

/-! ## Part 3: `(PROC)` and `(PROC-N)` -/

/-- Every base letter occurring in `s` equals `i`. -/
def AllOccursEq (i : ℕ) (s : Script) : Prop :=
  ∀ q, occurs q s → q = i

theorem select_true_of_allOccursEq {i : ℕ} {s : Script} (h : AllOccursEq i s) :
    select i true s = s := by
  induction s with
  | nil => rfl
  | say p =>
    have hp : p = i := h p rfl
    subst hp
    simp [select]
  | seq s t ihs iht =>
    simp [select, ihs (fun q hq => h q (Or.inl hq)), iht (fun q hq => h q (Or.inr hq))]
  | loop s a ihs _ =>
    simp [select, ihs h]

theorem not_live_select_false_of_allOccursEq {i : ℕ} {s : Script} (h : AllOccursEq i s) :
    (select i false s).live = false := by
  induction s with
  | nil => rfl
  | say p =>
    have hp : p = i := h p rfl
    subst hp
    simp [select, Script.live]
  | seq s t ihs iht =>
    simp [select, Script.live,
      ihs (fun q hq => h q (Or.inl hq)),
      iht (fun q hq => h q (Or.inr hq))]
  | loop s _ ihs => exact ihs h

theorem scriptToCnf_eq_nil_of_live_false {d : ℕ} {kids : Fin d → Expr} {s : Script}
    (h : s.live = false) : scriptToCnf d kids s = [] := by
  induction s with
  | nil => rfl
  | say _ => exact absurd h (by simp [Script.live])
  | seq s t ihs iht =>
    simp only [Script.live, Bool.or_eq_false_iff] at h
    simp [scriptToCnf, ihs h.1, iht h.2, cnfAdd]
  | loop s a ihs _ =>
    simp [scriptToCnf, ihs h, cnfMulPow]

/-- `(PROC)`: processing a script `Z` whose base letters are all `i` adds `cnf Z` to the
exponent of a single-term `scriptToCnf`. -/
theorem proc_scriptToCnf {d i : ℕ} {kids : Fin d → Expr} {o : Option Expr} {e : NONote}
    {x Z : Script} (hZ : AllOccursEq i Z) (hx : scriptToCnf d kids x = [(o, e)]) :
    scriptToCnf d kids (process i x Z) = [(o, e + cnf Z)] := by
  induction Z generalizing x e with
  | nil =>
    simp only [process, cnf, nonote_add_zero, hx]
  | say p =>
    have hp : p = i := hZ p rfl
    subst hp
    simp only [process, ↓reduceIte, scriptToCnf, hx, cnf, cnfMulPow, nonote_one_pos]
  | seq s t ihs iht =>
    rw [process, cnf, ← nonote_add_assoc]
    exact iht (fun q hq => hZ q (Or.inr hq)) (ihs (fun q hq => hZ q (Or.inl hq)) hx)
  | loop s a ihs _ =>
    simp only [process]
    cases ha : a.live with
    | false =>
      have hca : cnf a = 0 := cnf_eq_zero_of_live_false ha
      simp only [Bool.false_eq_true, ↓reduceIte, cnf, hca, nonote_pow_zero, nonote_mul_one]
      exact ihs hZ hx
    | true =>
      have hZs : AllOccursEq i s := hZ
      simp only [↓reduceIte]
      rw [select_true_of_allOccursEq hZs]
      have hc0 : scriptToCnf d kids (select i false s) = [] :=
        scriptToCnf_eq_nil_of_live_false (not_live_select_false_of_allOccursEq hZs)
      cases hs : s.live with
      | false =>
        have hcs : cnf s = 0 := cnf_eq_zero_of_live_false hs
        simp only [Bool.false_eq_true, ↓reduceIte, scriptToCnf, hx, hc0, cnfMulPow, cnfAdd,
          cnf, hcs, nonote_zero_mul, nonote_add_zero]
      | true =>
        have hcs : (0 : NONote) < cnf s := (live_iff_cnf_pos s).mp hs
        have hmul : (0 : NONote) < cnf s * pow (cnf a) :=
          (nonote_mul_pos_iff _ _).mpr ⟨hcs, nonote_pow_pos _⟩
        simp only [↓reduceIte, scriptToCnf, hx, hc0, cnfAdd, cnf, cnfMulPow, hmul]

/-- `(PROC-N)`: processing a script `Z` whose base letters are all `i` multiplies `cnf x`
by `ω^(cnf Z)`. -/
theorem proc_cnf {i : ℕ} {x Z : Script} (hZ : AllOccursEq i Z) :
    cnf (process i x Z) = cnf x * pow (cnf Z) := by
  induction Z generalizing x with
  | nil =>
    simp only [process, cnf, nonote_pow_zero, nonote_mul_one]
  | say p =>
    have hp : p = i := hZ p rfl
    subst hp
    simp only [process, ↓reduceIte, cnf]
  | seq s t ihs iht =>
    rw [process, iht (fun q hq => hZ q (Or.inr hq)), ihs (fun q hq => hZ q (Or.inl hq)),
      cnf, nonote_pow_add, nonote_mul_assoc]
  | loop s a ihs _ =>
    simp only [process]
    cases ha : a.live with
    | false =>
      have hca : cnf a = 0 := cnf_eq_zero_of_live_false ha
      simp only [Bool.false_eq_true, ↓reduceIte, cnf, hca, nonote_pow_zero, nonote_mul_one]
      exact ihs hZ
    | true =>
      have hZs : AllOccursEq i s := hZ
      simp only [↓reduceIte]
      rw [select_true_of_allOccursEq hZs]
      have hc0 : cnf (select i false s) = 0 :=
        cnf_eq_zero_of_live_false (not_live_select_false_of_allOccursEq hZs)
      cases hs : s.live with
      | false =>
        have hcs : cnf s = 0 := cnf_eq_zero_of_live_false hs
        simp only [Bool.false_eq_true, ↓reduceIte, cnf, hc0, hcs, nonote_zero_mul,
          nonote_add_zero, nonote_pow_zero, nonote_mul_one]
      | true =>
        simp only [↓reduceIte, cnf, hc0, nonote_add_zero]

/-! ## Part 4: `app`, `(APP-N)`, and `(S3)` -/

/-- Append a script `Z` on the right of `x` in the exact shape produced by `process i x Z`
when `i` does not occur in `Z`. -/
def app (x : Script) : Script → Script
  | .nil => x
  | .say p => .seq x (.say p)
  | .seq s t => app (app x s) t
  | .loop s a => if a.live then .seq x (.loop s a) else app x s

private theorem not_live_select_true_of_not_occurs {i : ℕ} {s : Script} (h : ¬ occurs i s) :
    (select i true s).live = false := by
  induction s with
  | nil => rfl
  | say p =>
    have hne : p ≠ i := h
    simp [select, Script.live, hne]
  | seq s t ihs iht =>
    simp [select, Script.live, ihs (fun hs => h (Or.inl hs)), iht (fun ht => h (Or.inr ht))]
  | loop s _ ihs => exact ihs h

private theorem select_false_of_not_occurs {i : ℕ} {s : Script} (h : ¬ occurs i s) :
    select i false s = s := by
  induction s with
  | nil => rfl
  | say p =>
    have hne : p ≠ i := h
    simp [select, hne]
  | seq s t ihs iht =>
    simp [select, ihs (fun hs => h (Or.inl hs)), iht (fun ht => h (Or.inr ht))]
  | loop s a ihs _ =>
    simp [select, ihs h]

theorem process_eq_app_of_not_occurs {i : ℕ} {x Z : Script} (h : ¬ occurs i Z) :
    process i x Z = app x Z := by
  induction Z generalizing x with
  | nil => rfl
  | say p =>
    have hne : p ≠ i := h
    simp [process, app, hne]
  | seq s t ihs iht =>
    simp [process, app, ihs (fun hs => h (Or.inl hs)), iht (fun ht => h (Or.inr ht))]
  | loop s a ihs _ =>
    have hs : ¬ occurs i s := h
    simp only [process, app]
    cases ha : a.live with
    | false => simp [ihs hs]
    | true =>
      simp only [↓reduceIte]
      rw [not_live_select_true_of_not_occurs hs, select_false_of_not_occurs hs]
      simp

theorem process_app_of_not_occurs {i : ℕ} {x A Z : Script} (h : ¬ occurs i Z) :
    process i x (app A Z) = app (process i x A) Z := by
  induction Z generalizing A with
  | nil => rfl
  | say p =>
    have hne : p ≠ i := h
    simp [app, process, hne]
  | seq s t ihs iht =>
    simp only [app]
    rw [iht (fun ht => h (Or.inr ht)), ihs (fun hs => h (Or.inl hs))]
  | loop s a ihs _ =>
    have hs : ¬ occurs i s := h
    simp only [app]
    cases ha : a.live with
    | false => exact ihs hs
    | true =>
      simp only [↓reduceIte, process, ha]
      rw [not_live_select_true_of_not_occurs hs, select_false_of_not_occurs hs]
      simp

theorem app_assoc (x y z : Script) : app x (app y z) = app (app x y) z := by
  induction z generalizing y with
  | nil => rfl
  | say p => rfl
  | seq s t ihs iht => simp only [app, iht, ihs]
  | loop s a ihs _ =>
    simp only [app]
    cases ha : a.live with
    | false => exact ihs y
    | true => simp [app, ha]

/-- `(APP-N)`: `cnf (app x Z) = cnf x + cnf Z`. -/
theorem app_cnf (x Z : Script) : cnf (app x Z) = cnf x + cnf Z := by
  induction Z generalizing x with
  | nil => exact (nonote_add_zero _).symm
  | say p => rfl
  | seq s t ihs iht =>
    simp only [app, iht, ihs, cnf, nonote_add_assoc]
  | loop s a ihs _ =>
    simp only [app]
    cases ha : a.live with
    | false =>
      have hca : cnf a = 0 := cnf_eq_zero_of_live_false ha
      simp only [Bool.false_eq_true, ↓reduceIte, ihs, cnf, hca, nonote_pow_zero, nonote_mul_one]
    | true => rfl

/-- `(S3)` (general form): reading `w ++ z'` when `w ≠ []` and `read (d + w.length) z'`
only uses base letters `< d` equals `app (read d w) (read (d + w.length) z')`. -/
theorem read_append_of_bound (d : ℕ) (w z' : Word) (hw : w ≠ [])
    (hz : ∀ q, occurs q (Script.read (d + w.length) z') → q < d) :
    Script.read d (w ++ z') = app (Script.read d w) (Script.read (d + w.length) z') := by
  induction w generalizing d with
  | nil => exact absurd rfl hw
  | cons p w ih =>
    cases w with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.length_singleton, Script.read]
      have hnot : ¬ occurs d (Script.read (d + 1) z') := fun hd => Nat.lt_irrefl d (hz d hd)
      exact process_eq_app_of_not_occurs hnot
    | cons p' w' =>
      have hw' : p' :: w' ≠ [] := List.cons_ne_nil _ _
      have hlen : d + (p :: p' :: w').length = (d + 1) + (p' :: w').length := by simp; omega
      have hz' : ∀ q, occurs q (Script.read ((d + 1) + (p' :: w').length) z') → q < d + 1 := by
        intro q hq
        rw [← hlen] at hq
        exact Nat.lt_succ_of_lt (hz q hq)
      have hnot : ¬ occurs d (Script.read (d + (p :: p' :: w').length) z') :=
        fun hd => Nat.lt_irrefl d (hz d hd)
      rw [List.cons_append, Script.read, Script.read, ih (d + 1) hw' hz', ← hlen]
      exact process_app_of_not_occurs hnot

/-- Helper for `(8b)`: appending `process i y Z` onto `x` when `AllOccursEq i Z` and
`app x y` compiles as `cnfAdd (scriptToCnf x) [(o, e)]`. -/
theorem app_proc_scriptToCnf {d i : ℕ} {kids : Fin d → Expr} {o : Option Expr} {e : NONote}
    {x y Z : Script} (hZ : AllOccursEq i Z)
    (hy : scriptToCnf d kids y = [(o, e)])
    (hxy : scriptToCnf d kids (app x y) = cnfAdd (scriptToCnf d kids x) [(o, e)]) :
    scriptToCnf d kids (app x (process i y Z)) =
      cnfAdd (scriptToCnf d kids x) [(o, e + cnf Z)] := by
  induction Z generalizing y e with
  | nil =>
    simp only [process, cnf, nonote_add_zero, hxy]
  | say p =>
    have hp : p = i := hZ p rfl
    subst hp
    simp only [process, ↓reduceIte, app, Script.live, scriptToCnf, hy, cnf, cnfMulPow,
      nonote_one_pos]
  | seq s t ihs iht =>
    rw [process, cnf, ← nonote_add_assoc]
    have hs := fun q hq => hZ q (Or.inl hq)
    have ht := fun q hq => hZ q (Or.inr hq)
    exact iht ht (proc_scriptToCnf hs hy) (ihs hs hy hxy)
  | loop s a ihs _ =>
    simp only [process]
    cases ha : a.live with
    | false =>
      have hca : cnf a = 0 := cnf_eq_zero_of_live_false ha
      simp only [Bool.false_eq_true, ↓reduceIte, cnf, hca, nonote_pow_zero, nonote_mul_one]
      exact ihs hZ hy hxy
    | true =>
      have hZs : AllOccursEq i s := hZ
      simp only [↓reduceIte]
      rw [select_true_of_allOccursEq hZs]
      have hc0 : scriptToCnf d kids (select i false s) = [] :=
        scriptToCnf_eq_nil_of_live_false (not_live_select_false_of_allOccursEq hZs)
      cases hs : s.live with
      | false =>
        have hcs : cnf s = 0 := cnf_eq_zero_of_live_false hs
        simp only [Bool.false_eq_true, ↓reduceIte, app, ha, scriptToCnf, hxy, hc0,
          cnfMulPow, cnfAdd, cnf, hcs, nonote_zero_mul, nonote_add_zero]
      | true =>
        have hcs : (0 : NONote) < cnf s := (live_iff_cnf_pos s).mp hs
        have hmul : (0 : NONote) < cnf s * pow (cnf a) :=
          (nonote_mul_pos_iff _ _).mpr ⟨hcs, nonote_pow_pos _⟩
        simp only [↓reduceIte, app, Script.live, hs, scriptToCnf, hy, hc0, cnfAdd, cnf,
          cnfMulPow, hmul]

/-! ## Part 5: `(JOIN)`, `(RAISE)`, `(PW)`, and `(S2)` -/

theorem allowed_join {u v : Word} (hu : Allowed u) (hv : Allowed v) :
    Allowed (PointerCover.join u v) := by
  intro k hk
  unfold PointerCover.join at hk ⊢
  by_cases hlt : k < u.length
  · rw [List.getElem_append_left hlt]
    exact hu k hlt
  · rw [List.getElem_append_right (by omega), List.getElem_map]
    simp only [List.length_append, List.length_map] at hk
    rcases hv (k - u.length) (by omega) with h0 | ⟨hge, hup⟩
    · left; simp [sh, h0]
    · right; unfold sh; split <;> omega

/-- `(JOIN)`: `cnf (read 3 (join u v)) = cnf (read 3 u) + cnf (read 3 v)` for pure words. -/
theorem cnf_read_join {u v : Word} (hu : Allowed u) (hv : Allowed v) :
    cnf (Script.read 3 (PointerCover.join u v)) =
      cnf (Script.read 3 u) + cnf (Script.read 3 v) := by
  by_cases hnil : u = []
  · subst hnil
    have hmap : v.map (sh 3 0) = v := by
      have h0 : ∀ x, sh 3 0 x = x := fun x => by unfold sh; split <;> omega
      exact (List.map_congr_left (fun x _ => h0 x)).trans (List.map_id v)
    simp [PointerCover.join, hmap, Script.read, cnf, nonote_zero_add]
  · have hsh : ∀ m p, p ∈ v → (sh 3 u.length p = (3 + u.length) + m ↔ p = 3 + m) := by
      intro m p _
      unfold sh
      split <;> omega
    have hbd : ∀ q, occurs q (Script.read (3 + u.length) (v.map (sh 3 u.length))) → q < 3 := by
      intro q hq
      rcases (occurs_read_map (sh 3 u.length) 3 (3 + u.length) v hsh q).mp hq with ⟨p, hp, rfl⟩
      have hp0 : p = 0 := bl_pure hv hp
      subst hp0
      unfold sh; split <;> omega
    unfold PointerCover.join
    rw [read_append_of_bound 3 u (v.map (sh 3 u.length)) hnil hbd, app_cnf,
      cnf_read_map (sh 3 u.length) 3 (3 + u.length) v hsh]

theorem allowed_raise {u : Word} (hu : Allowed u) : Allowed (0 :: rise 4 u) := by
  intro k hk
  cases k with
  | zero => left; rfl
  | succ k =>
    simp only [List.length_cons, rise_len] at hk
    simp only [List.getElem_cons_succ, rise, List.getElem_map, high]
    rcases hu k (by omega) with h0 | ⟨hge, hup⟩
    · right; simp [h0]
    · right; split <;> omega

/-- `(RAISE)`: `cnf (read 3 (0 :: rise 4 u)) = pow (cnf (read 3 u))` for pure `u`. -/
theorem cnf_read_raise {u : Word} (hu : Allowed u) :
    cnf (Script.read 3 (0 :: rise 4 u)) = pow (cnf (Script.read 3 u)) := by
  have hhi : ∀ m p, p ∈ u → (high 4 p = 4 + m ↔ p = 3 + m) := by
    intro m p hp
    rcases List.getElem_of_mem hp with ⟨k, hk, rfl⟩
    rcases hu k hk with h0 | ⟨hge, _⟩
    · simp [high, h0]; omega
    · unfold high; split <;> omega
  have hall : AllOccursEq 3 (Script.read 4 (rise 4 u)) := by
    intro q hq
    rcases (occurs_read_map (high 4) 3 4 u hhi q).mp hq with ⟨p, hp, rfl⟩
    have hp0 : p = 0 := bl_pure hu hp
    subst hp0
    rfl
  rw [Script.read, proc_cnf hall, rise, cnf_read_map (high 4) 3 4 u hhi]
  exact nonote_one_mul _

theorem allowed_copies {w : Word} (hw : Allowed w) (n : ℕ) : Allowed (Mixed.Normal.copies w n) := by
  induction n with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ n ih => exact allowed_join ih hw

theorem cnf_read_copies {w : Word} (hw : Allowed w) (n : ℕ) :
    cnf (Script.read 3 (Mixed.Normal.copies w n)) = addCopies (cnf (Script.read 3 w)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Mixed.Normal.copies, cnf_read_join (allowed_copies hw n) hw, ih, addCopies]

/-- `(PW)` (pureness + value): for every `o : ONote` in normal form `h : o.NF`,
`powerWord o` is pure (`Allowed`) and `cnf (read 3 (powerWord o)) = ⟨o, h⟩`. -/
theorem powerWord_spec (o : ONote) (h : o.NF) :
    Allowed (powerWord o) ∧ cnf (Script.read 3 (powerWord o)) = ⟨o, h⟩ := by
  induction o with
  | zero =>
    refine ⟨fun k hk => absurd hk (Nat.not_lt_zero _), rfl⟩
  | oadd a k b iha ihb =>
    have ha : a.NF := h.fst
    have hb : b.NF := h.snd
    obtain ⟨hau, hac⟩ := iha ha
    obtain ⟨hbu, hbc⟩ := ihb hb
    have hru := allowed_raise hau
    have hrc : cnf (Script.read 3 (0 :: rise 4 (powerWord a))) = pow ⟨a, ha⟩ := by
      rw [cnf_read_raise hau, hac]
    have hcu := allowed_copies hru k.val
    have hcc : cnf (Script.read 3 (Mixed.Normal.copies (0 :: rise 4 (powerWord a)) k.val)) =
        addCopies (pow ⟨a, ha⟩) k.val := by
      rw [cnf_read_copies hru k.val, hrc]
    refine ⟨allowed_join hcu hbu, ?_⟩
    rw [powerWord, cnf_read_join hcu hbu, hcc, hbc]
    exact nonote_oadd_eq k ha hb h

theorem allowed_powerWord (f : NONote) : Allowed (powerWord f.val) :=
  (powerWord_spec f.val f.property).1

theorem cnf_read_powerWord (f : NONote) : cnf (Script.read 3 (powerWord f.val)) = f :=
  (powerWord_spec f.val f.property).2

private theorem allOccursEq_read_target (d : ℕ) (f : NONote) :
    AllOccursEq d (Script.read (d + 1) ((powerWord f.val).map (target d))) := by
  intro q hq
  rcases (occurs_read_map (target d) 3 (d + 1) (powerWord f.val)
    (fun m p _ => by unfold target; split <;> omega) q).mp hq with ⟨p, hp, rfl⟩
  have hp0 : p = 0 := bl_pure (allowed_powerWord f) hp
  subst hp0
  rfl

/-- `(S2)`: rank-free syntactic proof that `scriptToCnf d kids (read d (digit d k f))`
returns the single term `[(some (kids ⟨k, hk⟩), f)]`. -/
theorem scriptToCnf_read_digit (d k : ℕ) (hk : k < d) (kids : Fin d → Expr) (f : NONote) :
    scriptToCnf d kids (Script.read d (digit d k f)) = [(some (kids ⟨k, hk⟩), f)] := by
  rw [digit, term, Script.read]
  have hall := allOccursEq_read_target d f
  have hsay : scriptToCnf d kids (.say k) = [(some (kids ⟨k, hk⟩), 0)] := by
    simp [scriptToCnf, hk]
  rw [proc_scriptToCnf hall hsay, nonote_zero_add,
    cnf_read_map (target d) 3 (d + 1) (powerWord f.val)
      (fun m p _ => by unfold target; split <;> omega),
    cnf_read_powerWord f]

theorem scriptToCnf_app_read_digit (d k : ℕ) (hk : k < d) (kids : Fin d → Expr)
    (x : Script) (f : NONote) :
    scriptToCnf d kids (app x (Script.read d (digit d k f))) =
      cnfAdd (scriptToCnf d kids x) [(some (kids ⟨k, hk⟩), f)] := by
  rw [digit, term, Script.read]
  have hall := allOccursEq_read_target d f
  have hsay : scriptToCnf d kids (.say k) = [(some (kids ⟨k, hk⟩), 0)] := by
    simp [scriptToCnf, hk]
  have hxy : scriptToCnf d kids (app x (.say k)) =
      cnfAdd (scriptToCnf d kids x) [(some (kids ⟨k, hk⟩), 0)] := by
    simp [app, scriptToCnf, hk]
  rw [app_proc_scriptToCnf hall hsay hxy, nonote_zero_add,
    cnf_read_map (target d) 3 (d + 1) (powerWord f.val)
      (fun m p _ => by unfold target; split <;> omega),
    cnf_read_powerWord f]

/-! ## Part 6: `(R0)`, `(S4)`, and Print-Then-Compile `(8b)` -/

/-- `(R0)`: `(raises m k).toExpr i = m.toExpr (i + k)`. -/
theorem raises_toExpr (m : Mixed) (i k : ℕ) : (raises m k).toExpr i = m.toExpr (i + k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [raises, Mixed.toExpr, ih (i + 1), show i + 1 + k = i + (k + 1) by omega]

namespace Skel

def sapp (x : Skel) : Skel → Skel
  | nil => x
  | say p => seq x (say p)
  | seq s t => sapp (sapp x s) t
  | loop s e => if (0 : NONote) < e then seq x (loop s e) else sapp x s

theorem map_id_of_occurs (f : ℕ → ℕ) (s : Skel) (h : ∀ p, s.occurs p → f p = p) :
    s.map f = s := by
  induction s with
  | nil => rfl
  | say p => simp [map, h p rfl]
  | seq s t ihs iht =>
    simp [map, ihs (fun p hp => h p (Or.inl hp)), iht (fun p hp => h p (Or.inr hp))]
  | loop s e ihs =>
    simp [map, ihs h]

end Skel

theorem sk_app (x Z : Script) : sk (app x Z) = Skel.sapp (sk x) (sk Z) := by
  induction Z generalizing x with
  | nil => rfl
  | say p => rfl
  | seq s t ihs iht => simp [app, sk, Skel.sapp, iht, ihs]
  | loop s a ihs _ =>
    simp only [app, sk, Skel.sapp]
    cases ha : a.live with
    | false =>
      have hnotpos : ¬ ((0 : NONote) < cnf a) := fun hp => by
        have := (live_iff_cnf_pos a).mpr hp
        rw [ha] at this
        exact Bool.false_ne_true this
      simp [hnotpos, ihs]
    | true =>
      have hpos : (0 : NONote) < cnf a := (live_iff_cnf_pos a).mp ha
      simp [hpos, sk]

theorem sk_read_shift_scoped (d n : ℕ) (z : Word) (hz : Scoped d z) :
    sk (Script.read (d + n) (z.map (sh d n))) = sk (Script.read d z) := by
  have hsh : ∀ m p, p ∈ z → (sh d n p = (d + n) + m ↔ p = d + m) := by
    intro m p _
    unfold sh
    split <;> omega
  rw [ren_read (sh d n) d (d + n) z hsh]
  apply Skel.map_id_of_occurs
  intro p hp
  have hlt : p < d := bl_scoped hz ((sk_occurs p _).mp hp)
  simp [sh, hlt]

/-- Pairwise non-increasing `Cnf` under `cmpOptExp`. -/
def PairwiseSorted (s : Cnf) : Prop :=
  List.Pairwise (fun a b => cmpOptExp a.1 a.2 b.1 b.2 ≠ .lt) s

mutual
  /-- Hereditarily pairwise-sorted `Expr`: every `Cnf` at every depth is `PairwiseSorted`. -/
  def HeredPairwise : Expr → Prop
    | .seed => True
    | .move _ p q c => HeredPairwise p ∧ HeredPairwise q ∧ PairwiseSorted c ∧ HeredPairwiseSum c

  def HeredPairwiseSum : Cnf → Prop
    | [] => True
    | (none, _) :: t => HeredPairwiseSum t
    | (some u, _) :: t => HeredPairwise u ∧ HeredPairwiseSum t
end

private theorem cnfAddOnto_append_singleton {xs : Cnf} {b : Option Expr × NONote}
    (h : ∀ a ∈ xs, cmpOptExp a.1 a.2 b.1 b.2 ≠ .lt) :
    cnfAddOnto b.1 b.2 [b] xs = xs ++ [b] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha : cmpOptExp a.1 a.2 b.1 b.2 ≠ .lt := h a (List.mem_cons_self ..)
    have hxs : ∀ c ∈ xs, cmpOptExp c.1 c.2 b.1 b.2 ≠ .lt :=
      fun c hc => h c (List.mem_cons_of_mem a hc)
    unfold cnfAddOnto
    cases hcmp : cmpOptExp a.1 a.2 b.1 b.2 with
    | lt => exact absurd hcmp ha
    | eq => simp [ih hxs]
    | gt => simp [ih hxs]

private theorem foldl_cnfAdd_append {acc s : Cnf}
    (hacc : ∀ a ∈ acc, ∀ b ∈ s, cmpOptExp a.1 a.2 b.1 b.2 ≠ .lt)
    (hs : PairwiseSorted s) :
    s.foldl (fun x t => cnfAdd x [t]) acc = acc ++ s := by
  induction s generalizing acc with
  | nil => simp
  | cons b s ih =>
    unfold PairwiseSorted at hs
    rw [List.pairwise_cons] at hs
    rw [List.foldl_cons]
    have hstep : cnfAdd acc [b] = acc ++ [b] :=
      cnfAddOnto_append_singleton (fun a ha => hacc a ha b (List.mem_cons_self ..))
    rw [hstep]
    rw [ih (fun a ha c hc => by
      rcases List.mem_append.mp ha with ha' | ha'
      · exact hacc a ha' c (List.mem_cons_of_mem b hc)
      · rw [List.mem_singleton] at ha'
        subst ha'
        exact hs.1 c hc) hs.2]
    simp [List.append_assoc]

/-- `(S4)`: for any pairwise-sorted `Cnf`, left-folding `cnfAdd · [t]` over its terms
recovers `s` verbatim. -/
theorem foldl_cnfAdd_singleton_eq {s : Cnf} (hs : PairwiseSorted s) :
    s.foldl (fun acc t => cnfAdd acc [t]) [] = s := by
  simpa using foldl_cnfAdd_append (acc := []) (by simp) hs

private theorem scriptToCnf_app_read_digits {d : ℕ} {kids : Fin d → Expr} :
    ∀ (i : ℕ) (s : Cnf) (x : Script) (hlen : i + s.length ≤ d),
      (∀ k (hk : k < s.length), s[k].1 = some (kids ⟨i + k, by omega⟩)) →
      scriptToCnf d kids (app x (Script.read d (digits d i s))) =
        s.foldl (fun acc t => cnfAdd acc [t]) (scriptToCnf d kids x)
  | _, [], x, _, _ => rfl
  | i, (o, f) :: s, x, hlen, hkids => by
    simp only [List.length_cons] at hlen
    have ho : o = some (kids ⟨i, by omega⟩) := by
      have := hkids 0 (by simp)
      simpa using this
    subst ho
    have hkids' : ∀ k (hk : k < s.length), s[k].1 = some (kids ⟨i + 1 + k, by omega⟩) := by
      intro k hk
      have h1 := hkids (k + 1) (by simpa using hk)
      simp only [List.getElem_cons_succ] at h1
      have hfin : (⟨i + (k + 1), by omega⟩ : Fin d) = ⟨i + 1 + k, by omega⟩ :=
        Fin.ext (show i + (k + 1) = i + 1 + k by omega)
      rw [← hfin]
      exact h1
    have hwnil : digit d i f ≠ [] := by simp [digit, term]
    have hzsc : Scoped d (digits d (i + 1) s) := digits_scope (by omega)
    have hbd : ∀ q, occurs q (Script.read (d + (digit d i f).length)
        ((digits d (i + 1) s).map (sh d (digit d i f).length))) → q < d := by
      intro q hq
      rw [← sk_occurs, sk_read_shift_scoped d (digit d i f).length _ hzsc, sk_occurs] at hq
      exact bl_scoped hzsc hq
    rw [digits, plus, read_append_of_bound d (digit d i f) _ hwnil hbd, app_assoc]
    have hsk : sk (app (app x (Script.read d (digit d i f)))
        (Script.read (d + (digit d i f).length)
          ((digits d (i + 1) s).map (sh d (digit d i f).length)))) =
        sk (app (app x (Script.read d (digit d i f))) (Script.read d (digits d (i + 1) s))) := by
      simp only [sk_app, sk_read_shift_scoped d (digit d i f).length _ hzsc]
    rw [← sk_toCnf, hsk, sk_toCnf]
    rw [scriptToCnf_app_read_digits (i + 1) s (app x (Script.read d (digit d i f))) (by omega) hkids']
    rw [scriptToCnf_app_read_digit d i (by omega) kids x f]
    rfl

theorem scriptToCnf_read_digits {d i : ℕ} {kids : Fin d → Expr} {s : Cnf}
    (hlen : i + s.length ≤ d)
    (hkids : ∀ k (hk : k < s.length), s[k].1 = some (kids ⟨i + k, by omega⟩)) :
    scriptToCnf d kids (Script.read d (digits d i s)) =
      s.foldl (fun acc t => cnfAdd acc [t]) [] := by
  cases s with
  | nil => rfl
  | cons hd s =>
    rcases hd with ⟨o, f⟩
    simp only [List.length_cons] at hlen
    have ho : o = some (kids ⟨i, by omega⟩) := by
      have := hkids 0 (by simp)
      simpa using this
    subst ho
    have hkids' : ∀ k (hk : k < s.length), s[k].1 = some (kids ⟨i + 1 + k, by omega⟩) := by
      intro k hk
      have h1 := hkids (k + 1) (by simpa using hk)
      simp only [List.getElem_cons_succ] at h1
      have hfin : (⟨i + (k + 1), by omega⟩ : Fin d) = ⟨i + 1 + k, by omega⟩ :=
        Fin.ext (show i + (k + 1) = i + 1 + k by omega)
      rw [← hfin]
      exact h1
    have hwnil : digit d i f ≠ [] := by simp [digit, term]
    have hzsc : Scoped d (digits d (i + 1) s) := digits_scope (by omega)
    have hbd : ∀ q, occurs q (Script.read (d + (digit d i f).length)
        ((digits d (i + 1) s).map (sh d (digit d i f).length))) → q < d := by
      intro q hq
      rw [← sk_occurs, sk_read_shift_scoped d (digit d i f).length _ hzsc, sk_occurs] at hq
      exact bl_scoped hzsc hq
    rw [digits, plus, read_append_of_bound d (digit d i f) _ hwnil hbd]
    have hsk : sk (app (Script.read d (digit d i f))
        (Script.read (d + (digit d i f).length)
          ((digits d (i + 1) s).map (sh d (digit d i f).length)))) =
        sk (app (Script.read d (digit d i f)) (Script.read d (digits d (i + 1) s))) := by
      simp only [sk_app, sk_read_shift_scoped d (digit d i f).length _ hzsc]
    rw [← sk_toCnf, hsk, sk_toCnf]
    rw [scriptToCnf_app_read_digits (i + 1) s (Script.read d (digit d i f)) (by omega) hkids']
    rw [scriptToCnf_read_digit d i (by omega) kids f]
    rfl

private theorem realize_toExpr_pair (n : ℕ) :
    (∀ i u, Expr.wt u < n → Printable i u → HeredPairwise u →
      (realize i u).toExpr i = u) ∧
    (∀ i s, cnfWt s < n → PrintableSum i s → HeredPairwiseSum s →
      ∀ k (hk : k < s.length), s[k].1 = some ((realizeKid i s k).toExpr i)) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
           fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨ihE, ihS⟩ := ih
    constructor
    · intro i u hwt hpr hpw
      cases u with
      | seed => rfl
      | move j a b s =>
        rw [Expr.wt] at hwt
        obtain ⟨hij, hpra, hprb, hprs⟩ := hpr
        obtain ⟨hpwa, hpwb, hsort, hpws⟩ := hpw
        rw [realize, raises_toExpr, Nat.add_sub_of_le hij, Mixed.toExpr]
        rw [ihE j a (by omega) hpra hpwa, ihE j b (by omega) hprb hpwb]
        congr 1
        rw [scriptToCnf_read_digits (by simp) (fun k hk => by
          simpa only [Nat.zero_add] using ihS j s (by omega) hprs hpws k hk)]
        exact foldl_cnfAdd_singleton_eq hsort
    · intro i s hwt hpr hpw k hk
      cases s with
      | nil => exact absurd hk (Nat.not_lt_zero _)
      | cons hd t =>
        rcases hd with ⟨o, f⟩
        cases o with
        | none => exact False.elim hpr
        | some u =>
          rw [cnfWt] at hwt
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero, realizeKid]
            exact congrArg some (ihE i u (by omega) hpr.1 hpw.1).symm
          | succ k =>
            simp only [List.getElem_cons_succ, realizeKid]
            exact ihS i t (by omega) hpr.2 hpw.2 k (by simpa using hk)

/-- `(8b)` (print-then-compile, rank-free): for any printable, hereditarily
pairwise-sorted expression `e`, compiling `realize i e` back to an `Expr` recovers `e`. -/
theorem realize_toExpr {i : ℕ} {e : Expr} (hp : Printable i e) (hs : HeredPairwise e) :
    (realize i e).toExpr i = e :=
  (realize_toExpr_pair (e.wt + 1)).1 i e (Nat.lt_succ_self _) hp hs

/-! ## Part 7: Axiom audit -/

#print axioms bl_scoped
#print axioms bl_pure
#print axioms ren_read
#print axioms proc_scriptToCnf
#print axioms proc_cnf
#print axioms app_cnf
#print axioms read_append_of_bound
#print axioms cnf_read_join
#print axioms cnf_read_raise
#print axioms cnf_read_powerWord
#print axioms scriptToCnf_read_digit
#print axioms raises_toExpr
#print axioms foldl_cnfAdd_singleton_eq
#print axioms realize_toExpr

end LogicUnity.CrossRepo.GeminiFiniteProofS2
