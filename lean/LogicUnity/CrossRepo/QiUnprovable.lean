import LogicUnity.CrossRepo.QiControl
import LogicUnity.CrossRepo.RawValidCallOrder

/-! The finite part of "Z₂ does not prove that Qi's f is total".

Outside Lean stands one theorem, on formal proofs (hzyhhzy, `first-row-unprovability`, after Goucher's `z2_eq_bm4`): *if Z₂ proves
`∀ a, ∃ b, C a b`, with `C` a bounded formula, then for every polynomial `u` the search for `C` has a certificate*, that is, a
Bashicu matrix `s` such that every search path with labels `≤ u (n + i)`, `n` large, is matched by as many blocks of expansions
from `(s, n)`: `Certified (SearchEdge C) u`. Here:

* **`no_certificate`**: if `C a b` implies that b bounds the values f(T, m) for all tapes `T` with code `≤ a` and all `m ≤ a`, then the
  search for `C` has no certificate. No hypothesis is made on `∀ a, ∃ b, C a b`, and none on ranks or cardinals.
* `test`, `test_total_iff`: such a `C` that can be computed, with `(∀ a, ∃ b, C a b) ↔ f is total`. (It is not a bounded formula as it
  stands: for that `b` has to be the number of a table of the whole computation. `BoundsF` is all that is used of `C`.)
* `no_certificate_test`; **`no_certificate_true`**: the same for `C a b ∨ ∃ z ≤ b, ¬ χ z`, if `χ` holds for all numbers. This is what true
  Π⁰₁ sentences `∀ z, χ z` as additional axioms need.
* `no_certificate_number`: the same for matrices given by their numbers (`PatMat.Mx`). -/
namespace LogicUnity.CrossRepo.QiUnprovable

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.ParentMatrix LogicUnity.CrossRepo.RoadMatrixCovers LogicUnity.CrossRepo.RoadMatrixBridge
open LogicUnity.CrossRepo.OmegaLinedSeeds (patternSyntax)
open LogicUnity.CrossRepo.MatrixTape LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.QiEvaluator
open Relation

/-- The point `j` of the search that starts at `a`. -/
def label (a j : ℕ) : ℕ := (a + j) * (a + j) + a

/-- One step of the search for some `c` with `C a c`: from `j` to `j + 1`, as long as no `c ≤ j` was found. -/
def SearchEdge (C : ℕ → ℕ → Prop) (y x : ℕ) : Prop :=
  ∃ a ≤ y, ∃ j ≤ y, x = label a j ∧ y = label a (j + 1) ∧ ¬ ∃ c ≤ j, C a c

/-- A matrix that controls all paths of `R` with labels `≤ u (n + i)`. -/
def Certified (R : ℕ → ℕ → Prop) (u : ℕ → ℕ) : Prop :=
  ∃ s : Mat, Good s ∧ ∃ N, ∀ n, N ≤ n → ∀ (a : ℕ → ℕ) (L : ℕ), (∀ i < L, a i ≤ u (n + i)) →
    (∀ i, i + 1 < L → R (a (i + 1)) (a i)) → ∃ b y, Walk s n b y L

/-- `C a b` implies that `b` bounds f(T, m), for the tapes with code at most `a` and `m ≤ a`. -/
def BoundsF (code : ℕ → Option Pat) (C : ℕ → ℕ → Prop) : Prop :=
  ∀ a b, C a b → ∀ e ≤ a, ∀ T, code e = some T → Valid T → ∀ m ≤ a, 0 < m → ∃ v ≤ b, Computes T m v

theorem long_path (C : ℕ → ℕ → Prop) (n v : ℕ) (h : ∀ c < v, ¬ C n c) :
    (∀ i < v + 1, label n i ≤ (n + i) * (n + i) + (n + i)) ∧ ∀ i, i + 1 < v + 1 → SearchEdge C (label n (i + 1)) (label n i) := by
  refine ⟨fun i _ => by unfold label; omega, fun i hi => ⟨n, by unfold label; omega, i, ?_, rfl, rfl, ?_⟩⟩
  · unfold label
    have : n + (i + 1) ≤ (n + (i + 1)) * (n + (i + 1)) := Nat.le_mul_self _
    omega
  · rintro ⟨c, ci, hc⟩
    exact h c (by omega) hc

/-- **The search has no certificate**, whatever matrix is offered. -/
theorem no_certificate {code : ℕ → Option Pat} (onto : ∀ T, Valid T → ∃ e, code e = some T) {C : ℕ → ℕ → Prop} (hC : BoundsF code C) :
    ¬ Certified (SearchEdge C) fun z => z * z + z := by
  rintro ⟨s, gs, N, h⟩
  have gE := good_enc gs
  set T := tape (lay (height (enc s)) (enc s)) with hT
  have vT : Valid T := valid_tape (ok_matrix gE.left)
  obtain ⟨e, he⟩ := onto T vT
  let n := N + e + 1
  obtain ⟨v, hv⟩ := Value.total gE (show 0 < n by omega)
  have none : ∀ c < v, ¬ C n c := fun c cv hc => by
    obtain ⟨w, wc, hw⟩ := hC n c hc e (by omega) T he vT n le_rfl (by omega)
    have := hv.le_prefix gE (List.prefix_refl _) le_rfl (value_matrix gE.left hw)
    omega
  obtain ⟨lab, edge⟩ := long_path C n v none
  obtain ⟨b, y, W⟩ := h n (by omega) (label n) (v + 1) lab edge
  have := walk_le gs W hv
  omega

/-! ### A computable `C`, with "f is total" as `∀ a, ∃ b, C a b` -/

def code (e : ℕ) : Option Pat := Encodable.decode e

theorem code_onto (T : Pat) : ∃ e, code e = some T := ⟨Encodable.encode T, Encodable.encodek T⟩

/-- For all tapes with code `≤ a` and all positive `m ≤ a`, the evaluation with depth `b` ends, with a value `≤ b`. -/
def test (a b : ℕ) : Bool :=
  (List.range (a + 1)).all fun e => match code e with
    | none => true
    | some T => !patternSyntax T || (List.range a).all fun i => match eval b T (i + 1) with
      | none => false
      | some v => decide (v ≤ b)

theorem test_iff {a b : ℕ} : test a b = true ↔
    ∀ e ≤ a, ∀ T, code e = some T → Valid T → ∀ m ≤ a, 0 < m → ∃ v ≤ b, eval b T m = some v := by
  unfold test
  rw [List.all_eq_true]
  constructor
  · intro h e ea T he vT m ma hm
    have h := h e (by simpa [Nat.lt_succ_iff] using ea)
    rw [he] at h
    simp only [valid_iff_syntax.1 vT, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h
    have h := h (m - 1) (by omega)
    rw [Nat.sub_add_cancel hm] at h
    split at h
    · simp at h
    · rename_i v hv; exact ⟨v, by simpa using h, hv⟩
  · intro h e he
    cases hc : code e with
    | none => rfl
    | some T =>
      simp only
      by_cases vT : Valid T
      · simp only [valid_iff_syntax.1 vT, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range]
        intro i hi
        obtain ⟨v, vb, hv⟩ := h e (by simpa [Nat.lt_succ_iff] using he) T hc vT (i + 1) (by omega) (by omega)
        rw [hv]; simpa using vb
      · have : patternSyntax T = false := by
          rw [← Bool.not_eq_true]; exact fun h => vT (valid_iff_syntax.2 h)
        simp [this]

theorem test_bounds : BoundsF code fun a b => test a b = true := fun a b h e ea T he vT m ma hm => by
  obtain ⟨v, vb, hv⟩ := test_iff.1 h e ea T he vT m ma hm
  exact ⟨v, vb, eval_sound hv⟩

/-- **f is total if and only if `∀ a, ∃ b, test a b`.** -/
theorem test_total_iff : (∀ a, ∃ b, test a b = true) ↔ ∀ T, Valid T → ∀ m, 0 < m → ∃ v, Computes T m v := by
  constructor
  · intro h T vT m hm
    obtain ⟨e, he⟩ := code_onto T
    obtain ⟨b, hb⟩ := h (max e m)
    obtain ⟨v, _, hv⟩ := test_bounds _ _ hb e (le_max_left _ _) T he vT m (le_max_right _ _) hm
    exact ⟨v, hv⟩
  · intro h a
    have one : ∀ e m : ℕ, ∃ B, ∀ b ≥ B, ∀ T, code e = some T → Valid T → 0 < m → ∃ v ≤ b, eval b T m = some v := by
      intro e m
      by_cases c : ∃ T, code e = some T ∧ Valid T ∧ 0 < m
      · obtain ⟨T, he, vT, hm⟩ := c
        obtain ⟨v, hv⟩ := h T vT m hm
        obtain ⟨B, hB⟩ := hv.eventual_eval
        refine ⟨max B v, fun b hb T' he' _ _ => ?_⟩
        obtain rfl : T = T' := Option.some.inj (he.symm.trans he')
        exact ⟨v, (le_max_right _ _).trans hb, hB b ((le_max_left _ _).trans hb)⟩
      · exact ⟨0, fun b _ T he vT hm => absurd ⟨T, he, vT, hm⟩ c⟩
    choose B hB using one
    let b := (Finset.range (a + 1)).sup fun e => (Finset.range (a + 1)).sup fun m => B e m
    refine ⟨b, test_iff.2 fun e ea T he vT m ma hm => hB e m b ?_ T he vT hm⟩
    have h1 : B e m ≤ (Finset.range (a + 1)).sup fun m => B e m :=
      Finset.le_sup (f := fun m => B e m) (by simp; omega)
    exact h1.trans (Finset.le_sup (f := fun e => (Finset.range (a + 1)).sup fun m => B e m) (by simp; omega))

theorem no_certificate_test : ¬ Certified (SearchEdge fun a b => test a b = true) fun z => z * z + z :=
  no_certificate (fun T _ => code_onto T) test_bounds

/-- **With a true Π⁰₁ sentence `∀ z, χ z` added.** -/
theorem no_certificate_true {χ : ℕ → Prop} (hχ : ∀ z, χ z) {C : ℕ → ℕ → Prop} (hC : BoundsF code C) :
    ¬ Certified (SearchEdge fun a b => C a b ∨ ∃ z ≤ b, ¬ χ z) fun z => z * z + z :=
  no_certificate (fun T _ => code_onto T) fun a b h => hC a b (h.resolve_right fun ⟨z, _, hz⟩ => hz (hχ z))

/-! ### Matrices given by numbers -/

open PatMat (Mx)

def BlockN {N : ℕ} (K : ℕ) : Mx N → Mx N → Prop := TransGen fun P Q => P ≠ [] ∧ ∃ i ≤ K, Q = PatMat.expand P i

inductive WalkN {N : ℕ} (s : Mx N) (n : ℕ) : Mx N → ℕ → ℕ → Prop
  | start : WalkN s n s n 0
  | extend {a b x y K L} : WalkN s n a x L → BlockN K a b → 4 ≤ x → x ≤ y → K + y ≤ 2 ^ x → WalkN s n b y (L + 1)

theorem WalkN.form {N : ℕ} {s b : Mx N} {n y L : ℕ} (h : WalkN s n b y L) : Walk (form s) n (form b) y L := by
  induction h with
  | start => exact .start
  | extend _ B h1 h2 h3 ih =>
    refine .extend ih (B.lift RoadMatrixBridge.form ?_) h1 h2 h3
    rintro P Q ⟨ne, i, iK, rfl⟩
    exact ⟨form_ne ne, i, iK, form_expand P i⟩

def CertifiedN (R : ℕ → ℕ → Prop) (u : ℕ → ℕ) : Prop :=
  ∃ (N : ℕ) (s : Mx N) (n₀ : ℕ), ∀ n, n₀ ≤ n → ∀ (a : ℕ → ℕ) (L : ℕ), (∀ i < L, a i ≤ u (n + i)) →
    (∀ i, i + 1 < L → R (a (i + 1)) (a i)) → ∃ b y, WalkN s n b y L

theorem CertifiedN.certified {R : ℕ → ℕ → Prop} {u : ℕ → ℕ} : CertifiedN R u → Certified R u := by
  rintro ⟨N, s, n₀, h⟩
  refine ⟨form s, good_form s, n₀, fun n hn a L h1 h2 => ?_⟩
  obtain ⟨b, y, W⟩ := h n hn a L h1 h2
  exact ⟨_, _, W.form⟩

theorem no_certificate_number {χ : ℕ → Prop} (hχ : ∀ z, χ z) {C : ℕ → ℕ → Prop} (hC : BoundsF code C) :
    ¬ CertifiedN (SearchEdge fun a b => C a b ∨ ∃ z ≤ b, ¬ χ z) fun z => z * z + z :=
  fun h => no_certificate_true hχ hC h.certified

end LogicUnity.CrossRepo.QiUnprovable

