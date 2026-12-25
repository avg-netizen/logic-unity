import LogicUnity.CrossRepo.RoadMixedCostCompare
import LogicUnity.CrossRepo.RoadMixedCostShare

/-!
# MIXED, FAST 4: evaluation of words without copies of the exponents

The library turns a word into a script (`read`), and evaluates the script (`scriptToCnf`). The script can be exponentially large, because exponents are copied. Here a script keeps the *value* of each exponent instead of the exponent (`FS`). The translation `ab` commutes with every step, so the results are the same (`readF_eq`, `sumF_eq`).

## Cost model

A program returns a pair (result, number of steps). One step is one visit of a node of a script or of a notation below ε₀, one recursive call of a comparison, or one term of a sum written. What an operation of the library costs is added as a formula in the sizes of its arguments (`nsz` = number of terms of a notation, nested ones included).

* Notations: `cmpN`, `addN`, `mulN` count the calls of the comparison, the sum, and the product with a power; the charge `nop a = 3 * nsz a + 4` is at least as large (`cmpN_le`, `addN_le`, `mulN_le`).
* Comparison of expressions: `chE u v` is the bound `2 * |u| * |v|` for the number of calls (`nE_le`), plus `|u| + |v| + 1` for the fuel, times `2 * (esz u + esz v) + 3`: one for the call, the rest for the at most two comparisons of notations below ε₀ in it (`cmpN_both`; the notations are parts of `u` and `v`, and `esz` counts them).
* A test whether an exponent is 0 is one step, since the value is stored.
* Coefficients are natural numbers; an operation with them is one step. They are at most the number of letters of the word.
-/

namespace LogicUnity.CrossRepo.RoadMixedFast

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.RoadMixedCost
open Script

/-! ## Operations on notations -/

/-- Calls of the comparison (an upper bound: both parts are always counted). -/
def cmpN : ONote → ONote → ℕ
  | .oadd e₁ _ a₁, .oadd e₂ _ a₂ => 1 + cmpN e₁ e₂ + cmpN a₁ a₂
  | _, _ => 1

/-- Calls of the sum and of its comparisons. -/
def addN : ONote → ONote → ℕ
  | .zero, _ => 1
  | .oadd e _ a, o => 1 + addN a o + (match a + o with | .zero => 0 | .oadd e' _ _ => cmpN e e')

/-- Calls of the product with `ω^f`. -/
def mulN : ONote → ONote → ℕ
  | .zero, _ => 1
  | .oadd e _ _, f => 2 + addN e f

/-- The charge for one operation with the left argument `a`. -/
def nop (a : NONote) : ℕ := 3 * nsz a.1 + 4

theorem cmpN_le : ∀ a b, cmpN a b ≤ 2 * nsz a + 1
  | .zero, _ => by simp [cmpN]
  | .oadd _ _ _, .zero => by simp [cmpN]
  | .oadd e₁ _ a₁, .oadd e₂ _ a₂ => by
    have := cmpN_le e₁ e₂; have := cmpN_le a₁ a₂; rw [cmpN, nsz]; omega

theorem cmpN_both : ∀ a b, cmpN a b ≤ nsz a + nsz b + 1
  | .zero, _ => by simp [cmpN]
  | .oadd _ _ _, .zero => by simp [cmpN]
  | .oadd e₁ _ a₁, .oadd e₂ _ a₂ => by
    have := cmpN_both e₁ e₂; have := cmpN_both a₁ a₂; rw [cmpN, nsz, nsz]; omega

theorem addN_le : ∀ a b, addN a b ≤ 3 * nsz a + 1
  | .zero, _ => by simp [addN]
  | .oadd e _ a, o => by
    have := addN_le a o
    rw [addN, nsz]
    split
    · omega
    · next e' _ _ _ => have := cmpN_le e e'; omega

theorem mulN_le (a f : ONote) : mulN a f ≤ 3 * nsz a + 4 := by
  cases a with
  | zero => simp [mulN]
  | oadd e _ a => have := addN_le e f; rw [mulN, nsz]; omega

theorem nsz_add : ∀ a b : ONote, nsz (a + b) ≤ nsz a + nsz b
  | .zero, b => by change nsz b ≤ _; omega
  | .oadd e n a, b => by
    have h := nsz_add a b
    change nsz (ONote.addAux e n (a + b)) ≤ _
    rw [nsz]
    cases r : a + b with
    | zero => change 1 + nsz e + nsz .zero ≤ _; rw [nsz]; omega
    | oadd e' n' a' =>
      rw [r, nsz] at h
      unfold ONote.addAux
      dsimp only
      split <;> simp only [nsz] <;> omega

/-! ## Scripts with stored exponents -/

inductive FS where
  | nil
  | say (p : ℕ)
  | seq (s t : FS)
  | loop (s : FS) (e : NONote)

/-- Forget how an exponent was built. -/
def ab : Script → FS
  | .nil => .nil
  | .say p => .say p
  | .seq s t => .seq (ab s) (ab t)
  | .loop s a => .loop (ab s) (cnf a)

def FS.sz : FS → ℕ
  | .nil => 1
  | .say _ => 1
  | .seq s t => 1 + s.sz + t.sz
  | .loop s _ => 1 + s.sz

def FS.live : FS → Bool
  | .nil => false
  | .say _ => true
  | .seq s t => s.live || t.live
  | .loop s _ => s.live

def FS.select (i : ℕ) (b : Bool) : FS → FS
  | .nil => .nil
  | .say p => if (p == i) = b then .say p else .nil
  | .seq s t => .seq (s.select i b) (t.select i b)
  | .loop s e => .loop (s.select i b) e

/-- The value of a script below ε₀, with counter. -/
def FS.cnf : FS → NONote × ℕ
  | .nil => (0, 1)
  | .say _ => (NONote.ofNat 1, 1)
  | .seq s t => let a := s.cnf; let b := t.cnf; (a.1 + b.1, a.2 + b.2 + nop a.1)
  | .loop s e => let a := s.cnf; (a.1 * pow e, a.2 + nop a.1)

def isZero (e : NONote) : Bool := match e.1 with
  | .zero => true
  | .oadd _ _ _ => false

/-- One step of the reader of words (`Script.process`), with counter. -/
def FS.process (i : ℕ) (x : FS) : FS → FS × ℕ
  | .nil => (x, 1)
  | .say p => (if p = i then .loop x (NONote.ofNat 1) else .seq x (.say p), 1)
  | .seq s t => let y := FS.process i x s; let z := FS.process i y.1 t; (z.1, 1 + y.2 + z.2)
  | .loop s e =>
    if isZero e then let y := FS.process i x s; (y.1, 1 + y.2)
    else
      let b := s.select i true
      let c := s.select i false
      if b.live then let v := b.cnf; (.loop (.seq x c) (v.1 * pow e), 3 * s.sz + v.2 + nop v.1)
      else (.seq x (.loop c e), 1 + 3 * s.sz)

/-- The script of a word (`Script.read`), with counter. -/
def FS.read (i : ℕ) : List ℕ → FS × ℕ
  | [] => (.nil, 1)
  | p :: u => let t := FS.read (i + 1) u; let r := FS.process i (.say p) t.1; (r.1, t.2 + r.2)

theorem ab_sz (s : Script) : (ab s).sz = ac s := by
  induction s with
  | nil => rfl
  | say => rfl
  | seq s t h k => rw [ab, FS.sz, ac, h, k]
  | loop s a h _ => rw [ab, FS.sz, ac, h]

theorem ab_live (s : Script) : (ab s).live = s.live := by
  induction s with
  | nil => rfl
  | say => rfl
  | seq s t h k => rw [ab, FS.live, Script.live, h, k]
  | loop s a h _ => rw [ab, FS.live, Script.live, h]

theorem ab_select (i : ℕ) (b : Bool) (s : Script) : (ab s).select i b = ab (s.select i b) := by
  induction s with
  | nil => rfl
  | say p => rw [ab, FS.select, Script.select]; split <;> rfl
  | seq s t h k => rw [ab, FS.select, Script.select, h, k, ab]
  | loop s a h _ => rw [ab, FS.select, Script.select, h, ab]

theorem ab_cnf (s : Script) : (ab s).cnf.1 = cnf s := by
  induction s with
  | nil => rfl
  | say => rfl
  | seq s t h k => rw [ab, FS.cnf, cnf]; dsimp only; rw [h, k]
  | loop s a h _ => rw [ab, FS.cnf, cnf]; dsimp only; rw [h]

theorem isZero_live (a : Script) : isZero (cnf a) = !a.live := by
  have h := dead a
  rw [← cnf_exact] at h
  have z : isZero (cnf a) = true ↔ (cnf a).repr = 0 := by
    unfold isZero
    rcases cnf a with ⟨_ | ⟨e, n, b⟩, nf⟩
    · exact iff_of_true rfl rfl
    · refine iff_of_false (by simp) ?_
      change ONote.repr (.oadd e n b) ≠ 0
      exact (lt_of_lt_of_le (Ordinal.opow_pos _ Ordinal.omega0_pos) (ONote.omega0_le_oadd e n b)).ne'
  cases l : a.live with
  | false => exact z.mpr (h.mp l)
  | true =>
    cases q : isZero (cnf a) with
    | false => rfl
    | true => rw [h.mpr (z.mp q)] at l; cases l

theorem ab_process (i : ℕ) (t : Script) : ∀ x, (FS.process i (ab x) (ab t)).1 = ab (Script.process i x t) := by
  induction t with
  | nil => intro x; rfl
  | say p => intro x; rw [ab, FS.process, Script.process]; dsimp only; split <;> rfl
  | seq s t h k => intro x; rw [ab, FS.process, Script.process]; dsimp only; rw [h, k]
  | loop s a h _ =>
    intro x
    rw [ab, FS.process, Script.process, isZero_live]
    cases a.live with
    | false => simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]; exact h x
    | true =>
      simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false, ab_select, ab_live]
      cases (Script.select i true s).live with
      | false => rfl
      | true => simp only [if_true, ab_cnf]; rfl

/-- **The script is the library's**, with its exponents evaluated. -/
theorem readF_eq : ∀ (u : List ℕ) (i : ℕ), (FS.read i u).1 = ab (Script.read i u)
  | [], _ => rfl
  | p :: u, i => by
    rw [FS.read, Script.read]; dsimp only; rw [readF_eq u (i + 1)]
    exact ab_process i _ (.say p)

/-! ## The cost of the script -/

variable {N : ℕ}

theorem Vb.mono {M : ℕ} {t : Script} (h : Vb N t) (l : N ≤ M) : Vb M t := fun s m => (h s m).trans l

theorem nop_le {t : Script} (h : Vb N t) : nop (cnf t) ≤ 3 * N + 4 := by
  have := nsz_le (cnf t).1
  have := h t (self_subs t)
  unfold nop; omega

theorem cnf_cost {t : Script} (h : Vb N t) : (ab t).cnf.2 ≤ ac t * (3 * N + 5) := by
  induction t with
  | nil => rw [ab, FS.cnf, ac]; omega
  | say => rw [ab, FS.cnf, ac]; omega
  | seq s t a b =>
    have hs : Vb N s := fun z m => h z (by rw [subs]; simp [m])
    have ht : Vb N t := fun z m => h z (by rw [subs]; simp [m])
    have := a hs; have := b ht; have := nop_le hs
    rw [ab, FS.cnf, ac]; dsimp only; rw [ab_cnf, Nat.add_mul, Nat.add_mul]; omega
  | loop s e a _ =>
    have hs : Vb N s := fun z m => h z (by rw [subs]; simp [m])
    have := a hs; have := nop_le hs
    rw [ab, FS.cnf, ac]; dsimp only; rw [ab_cnf, Nat.add_mul]; omega

theorem process_sub (i : ℕ) (t : Script) : ∀ x, subs x ⊆ subs (Script.process i x t) := by
  induction t with
  | nil => intro x; exact subset_rfl
  | say p => intro x z m; rw [Script.process]; split <;> · rw [subs]; simp [m]
  | seq s t h k => intro x; rw [Script.process]; exact (h x).trans (k _)
  | loop s a h _ =>
    intro x z m
    rw [Script.process]
    split
    · dsimp only
      split
      · rw [subs, subs]; simp [m]
      · rw [subs]; simp [m]
    · exact h x m

theorem process_cost (i : ℕ) (t : Script) : ∀ x, Vb N (Script.process i x t) → (FS.process i (ab x) (ab t)).2 ≤ ac t * (3 * N + 12) := by
  induction t with
  | nil => intro x _; rw [ab, FS.process, ac]; omega
  | say p => intro x _; rw [ab, FS.process, ac]; omega
  | seq s t h k =>
    intro x v
    rw [Script.process] at v
    have a := h x (fun z m => v z (process_sub i t _ m))
    have b := k _ v
    rw [ab, FS.process, ac]; dsimp only; rw [ab_process, Nat.add_mul, Nat.add_mul]; omega
  | loop s a h _ =>
    intro x v
    rw [Script.process] at v
    rw [ab, FS.process, isZero_live, ac, Nat.add_mul]
    cases l : a.live with
    | false =>
      rw [l, if_neg (by simp)] at v
      have := h x v
      simp only [Bool.not_false, if_true]; omega
    | true =>
      rw [l, if_pos rfl] at v
      simp only [Bool.not_true, Bool.false_eq_true, if_false, ab_select, ab_live]
      have ea : ac s * (3 * N + 12) = ac s * (3 * N + 5) + 7 * ac s := by ring
      cases lb : (Script.select i true s).live with
      | false => simp only [Bool.false_eq_true, if_false, ab_sz]; omega
      | true =>
        dsimp only at v
        rw [lb, if_pos rfl] at v
        have vb : Vb N (Script.select i true s) := fun z m => v z (by simp only [subs, Finset.mem_insert, Finset.mem_union]; exact .inr (.inr (.inr (.inl m))))
        have := cnf_cost vb
        have := nop_le vb
        simp only [if_true, ab_sz, ab_cnf]
        rw [ac_select] at *
        omega

/-- The number of steps to build the script of a word with `n` letters. -/
theorem readF_cost : ∀ (u : List ℕ) (i : ℕ), (∀ k (h : k < u.length), u[k] < i + k) → u.length ≤ N →
    (FS.read i u).2 ≤ 1 + u.length * ((2 * N + 1) * (3 * N + 12))
  | [], _, _, _ => by rw [FS.read]; simp
  | p :: u, i, sc, l => by
    rw [List.length_cons] at l
    have sc' : ∀ k (h : k < u.length), u[k] < i + 1 + k := fun k h => by
      have := sc (k + 1) (by simpa using h)
      simp only [List.getElem_cons_succ] at this; omega
    have a := readF_cost u (i + 1) sc' (by omega)
    have v := Vb.mono (read_val (p :: u) i sc) (show (p :: u).length ≤ N by simpa using l)
    rw [Script.read] at v
    have b := process_cost i (Script.read (i + 1) u) (.say p) v
    have c := Nat.mul_le_mul_right (3 * N + 12) ((read_ac u (i + 1)).trans (show 2 * u.length + 1 ≤ 2 * N + 1 by omega))
    rw [FS.read, List.length_cons, Nat.add_mul]; dsimp only; rw [readF_eq]
    change _ + (FS.process i (ab (.say p)) _).2 ≤ _
    omega

end LogicUnity.CrossRepo.RoadMixedFast
